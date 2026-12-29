use anyhow::{Context, Result};
use libc::{killpg, SIGKILL};
use redis::{AsyncCommands, RedisError};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::io::{BufReader, Read};
use std::os::unix::process::CommandExt;
use std::process::{Command, Stdio};

/// What `boogie -version` and `z3 --version` print, written when the image is built.
const TOOL_VERSIONS_FILE: &str = "/opt/tool-versions";

#[derive(Serialize, Debug)]
pub struct ProverResponse {
    pub out: String,
    pub err: String,
    pub status: i32,
    pub cached: bool,
}

pub struct ProverHandler {
    redis_client: Option<redis::Client>,
    cache_lifetime_seconds: u64,
    tool_versions: String,
}

impl ProverHandler {
    pub fn new() -> Result<Self> {
        Self::with_tool_versions(std::fs::read_to_string(TOOL_VERSIONS_FILE).unwrap_or_default())
    }

    /// With no versions the cache is off: a stored answer could come from other tools.
    fn with_tool_versions(tool_versions: String) -> Result<Self> {
        let cache_lifetime_seconds = std::env::var("CACHE_LIFETIME_SECONDS")
            .unwrap_or_else(|_| "172800".to_string())
            .parse::<u64>()
            .context("Invalid CACHE_LIFETIME_SECONDS value")?;

        let tools_unknown = tool_versions.trim().is_empty();
        if tools_unknown {
            println!("Cache is off: {TOOL_VERSIONS_FILE} is missing or empty");
        }

        if tools_unknown || std::env::var("REDIS_HOST").is_err() {
            return Ok(Self {
                redis_client: None,
                cache_lifetime_seconds,
                tool_versions,
            });
        }

        let redis_host =
            std::env::var("REDIS_HOST").context("REDIS_HOST environment variable not set")?;
        let redis_port = std::env::var("REDIS_PORT")
            .unwrap_or_else(|_| "6379".to_string())
            .parse::<u16>()
            .context("Invalid REDIS_PORT value")?;

        let info = redis::ConnectionInfo {
            addr: redis::ConnectionAddr::TcpTls {
                host: redis_host,
                port: redis_port,
                insecure: true,
                tls_params: None,
            },
            redis: redis::RedisConnectionInfo::default(),
        };

        let redis_client =
            Some(redis::Client::open(info).context("Failed to create Redis client")?);

        Ok(Self {
            redis_client,
            cache_lifetime_seconds,
            tool_versions,
        })
    }

    pub fn generate_hash(file_text: &str) -> String {
        let mut hasher = Sha256::new();
        hasher.update(file_text.as_bytes());
        format!("{:x}", hasher.finalize())
    }

    /// The options are sorted because sui-prover sends them in a random order.
    fn cache_key(tool_versions: &str, file_text: &str, options: &[String]) -> Result<String> {
        let mut options = options.to_vec();
        options.sort();
        Ok(Self::generate_hash(&serde_json::to_string(&(
            tool_versions,
            file_text,
            options,
        ))?))
    }

    /// A run that stopped early, or whose solver died, says nothing about the file: the next
    /// request runs it again. Boogie can exit 0 without its summary line.
    fn is_answer(out: &str, status: i32) -> bool {
        status == 0
            && out.contains("Boogie program verifier finished with")
            && !out.contains("solver exception")
            && !out.contains("out of memory")
    }

    async fn check_cache(&self, hash: &str) -> Result<Option<(String, String, i32)>> {
        if let Some(redis_client) = &self.redis_client {
            let mut conn = redis_client
                .get_multiplexed_async_connection()
                .await
                .context("Failed to get Redis connection")?;

            let result: Option<String> = conn.get(hash).await?;
            let deserialized: Option<(String, String, i32)> = match result {
                Some(data) => serde_json::from_str(&data).ok(),
                None => None,
            };

            Ok(deserialized)
        } else {
            Ok(None)
        }
    }

    async fn cache_result(&self, hash: &str, out: &str, err: &str, status: i32) -> Result<()> {
        if let Some(redis_client) = &self.redis_client {
            let mut conn = redis_client
                .get_multiplexed_async_connection()
                .await
                .context("Failed to get Redis connection")?;

            let serialized = serde_json::to_string(&(out, err, status))?;
            let result: Result<(), RedisError> = conn
                .set_ex(hash, serialized, self.cache_lifetime_seconds)
                .await;
            result?;
        }

        Ok(())
    }

    fn get_option_key(option: &str) -> &str {
        if let Some(eq_pos) = option.find('=') {
            &option[..eq_pos]
        } else if let Some(colon_pos) = option.rfind(':') {
            let after_colon = &option[colon_pos + 1..];
            if after_colon.chars().next().map_or(false, |c| {
                c.is_ascii_digit() || after_colon.starts_with('/') || after_colon.starts_with('.')
            }) {
                &option[..colon_pos]
            } else {
                option
            }
        } else {
            option
        }
    }

    fn get_boogie_command(&self, boogie_file_name: &str, args: Vec<String>) -> Result<Vec<String>> {
        let boogie_exe =
            std::env::var("BOOGIE_EXE").context("BOOGIE_EXE environment variable not set")?;
        let z3_exe = std::env::var("Z3_EXE").context("Z3_EXE environment variable not set")?;

        let mut result = vec![boogie_exe];

        result.extend(args);
        result.push(format!("-proverOpt:PROVER_PATH={z3_exe}"));
        result.push(boogie_file_name.to_string());

        Ok(result)
    }

    async fn execute_boogie(
        &self,
        temp_file_path: &str,
        remote_args: Vec<String>,
    ) -> Result<(String, String, i32)> {
        let args = self.get_boogie_command(temp_file_path, remote_args)?;

        let mut child = unsafe {
            Command::new(&args[0])
                .args(&args[1..])
                .stdin(Stdio::null())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .pre_exec(|| {
                    libc::setsid();
                    Ok(())
                })
                .spawn()
                .context("Failed to spawn command")
        }?;

        let pid = child.id() as i32;
        println!("Spawned process with PID {}", pid);

        // Capture stdout/stderr in separate threads
        let stdout = child.stdout.take().unwrap();
        let stderr = child.stderr.take().unwrap();

        let mut stdout_reader = BufReader::new(stdout);
        let mut stderr_reader = BufReader::new(stderr);

        let mut stdout_buf = String::new();
        let mut stderr_buf = String::new();

        // Read stdout and stderr
        let status = child.wait().context("Failed to wait for child")?;

        stdout_reader.read_to_string(&mut stdout_buf).ok();
        stderr_reader.read_to_string(&mut stderr_buf).ok();

        println!("Captured stdout:\n{}", stdout_buf);
        println!("Captured stderr:\n{}", stderr_buf);
        println!("Process exited with: {}", status);

        // Kill the whole process group
        println!("Killing process group...");
        unsafe {
            let result = killpg(pid, SIGKILL);
            if result != 0 {
                println!("Failed to kill process group {}", result);
            }
        }

        Ok((stdout_buf, stderr_buf, status.code().unwrap_or(-1)))
    }

    pub async fn process(
        &self,
        file_text: String,
        remote_args: Vec<String>,
    ) -> Result<ProverResponse> {
        let hash = Self::cache_key(&self.tool_versions, &file_text, &remote_args)?;

        if let Some((out, err, status)) = self.check_cache(&hash).await? {
            return Ok(ProverResponse {
                out,
                err,
                status,
                cached: true,
            });
        }

        let mut temp_file = tempfile::Builder::new()
            .suffix(".bpl")
            .tempfile()
            .context("Failed to create temporary file")?;

        use std::io::Write;
        temp_file
            .write_all(file_text.as_bytes())
            .context("Failed to write to temporary file")?;

        let temp_file_path = temp_file.path().to_string_lossy().to_string();

        let (out, err, status) = match self.execute_boogie(&temp_file_path, remote_args).await {
            Ok(output) => output,
            Err(e) => (
                String::new(),
                format!("Error executing boogie remotely: {}", e),
                -1,
            ),
        };

        if !Self::is_answer(&out, status) {
            println!("Not cached, Boogie did not finish (status {})", status);
        } else if let Err(e) = self.cache_result(&hash, &out, &err, status).await {
            println!("Failed to cache result: {}", e);
        } else {
            println!("Result cached successfully for hash: {}", hash);
        }

        temp_file.close()?;

        Ok(ProverResponse {
            out,
            err,
            status: status,
            cached: false,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TOOLS: &str = "Boogie program verifier version 3.5.5.0\nZ3 version 4.15.3\n";

    fn key(file_text: &str, options: &[&str]) -> String {
        let options: Vec<String> = options.iter().map(|o| o.to_string()).collect();
        ProverHandler::cache_key(TOOLS, file_text, &options).unwrap()
    }

    #[test]
    fn the_same_file_and_options_share_a_key() {
        let one = key("procedure p();", &["-infer:j", "-vcsCores:4"]);
        assert_eq!(one, key("procedure p();", &["-infer:j", "-vcsCores:4"]));
        assert_eq!(one, key("procedure p();", &["-vcsCores:4", "-infer:j"]));
    }

    #[test]
    fn a_generate_only_answer_is_not_found_by_a_real_check() {
        assert_ne!(
            key("procedure p();", &["-infer:j", "-noVerify"]),
            key("procedure p();", &["-infer:j"])
        );
    }

    #[test]
    fn a_changed_option_or_file_changes_the_key() {
        let one = key("procedure p();", &["-loopUnroll:2"]);
        assert_ne!(one, key("procedure p();", &["-loopUnroll:3"]));
        assert_ne!(one, key("procedure q();", &["-loopUnroll:2"]));
    }

    #[test]
    fn another_tool_version_changes_the_key() {
        for other in [("3.5.5.0", "3.5.6.0"), ("4.15.3", "4.15.4")] {
            let tools = TOOLS.replace(other.0, other.1);
            assert_ne!(
                ProverHandler::cache_key(&tools, "procedure p();", &[]).unwrap(),
                key("procedure p();", &[])
            );
        }
    }

    #[test]
    fn without_tool_versions_the_cache_is_off() {
        std::env::set_var("REDIS_HOST", "localhost");
        for (tool_versions, cached) in [(TOOLS, true), ("", false), ("\n", false)] {
            let handler = ProverHandler::with_tool_versions(tool_versions.to_string()).unwrap();
            assert_eq!(handler.redis_client.is_some(), cached, "{tool_versions:?}");
        }
    }

    #[test]
    fn text_moved_across_a_boundary_changes_the_key() {
        assert_ne!(key("ab", &["c"]), key("a", &["bc"]));
        assert_ne!(key("a", &["bc"]), key("a", &["b", "c"]));
        assert_ne!(key("a", &["b", ""]), key("a", &["b"]));
        assert_ne!(key("a\",[\"b", &[]), key("a", &["b"]));
    }

    #[test]
    fn only_a_finished_check_is_cached() {
        let summary = "Boogie program verifier finished with";
        for (out, status, cached) in [
            (format!("{summary} 2 verified, 0 errors"), 0, true),
            (format!("\n{summary} 0 errors\n"), 0, true), // -noVerify
            (format!("{summary} 1 verified, 1 error"), 0, true),
            (format!("{summary} 0 errors, 1 time out"), 0, true),
            (format!("{summary} 0 errors, 1 solver exceptions"), 0, false),
            (format!("{summary} 0 errors, 1 out of memory"), 0, false),
            (String::new(), 0, false),
            (String::new(), -1, false),
        ] {
            assert_eq!(ProverHandler::is_answer(&out, status), cached, "{out}");
        }
    }

    #[test]
    fn generate_hash_is_plain_sha256() {
        assert_eq!(
            ProverHandler::generate_hash("abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
    }
}
