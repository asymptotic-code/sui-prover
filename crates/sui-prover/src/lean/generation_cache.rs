//! Whether one generation may reuse another's result, and under which key.
//!
//! The key is taken after the package is resolved and before anything is
//! compiled, from what generation is about to read: every resolved package's
//! manifest, sources and addresses, the proof overlay's layout and native
//! models, the flags and environment that change output, the model bundle and
//! vendored automation the binary resolved, and the binary itself. A hit
//! therefore skips the model build, the IR pipeline and the render. What the
//! proof shards say is not keyed: a hit applies the proof sources to the
//! overlay as it is, the way a render does. The entries themselves, and how
//! one is published into a tree, are `lean_pipeline::render::generation_cache`.
//!
//! The same inputs are read again when a render has finished, under its
//! locks, and the project is kept only if they still are what was keyed:
//! nothing but another sui-prover honours those locks, so an edit made while a
//! generation ran would otherwise be stored under the key of the tree before
//! it. Content alone does not show an edit that was put back before the
//! second read, so each input's identity is compared as well
//! (`entries::identity`): which file it is and when it last changed.
//!
//! The cache exists only inside an inherited Lake store. Nothing in here can
//! fail a generation: every error is a logged miss.

use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use lean_pipeline::render::generation_cache as entries;
use lean_pipeline::render::RenderedProject;
use move_package::resolution::resolution_graph::ResolvedGraph;
use move_stackless_bytecode::target_filter::TargetFilterOptions;
use sha2::{Digest, Sha256};

use crate::lean::prove::{LeanConfig, LeanGenerationMode};
use crate::prove::{BuildConfig, TestConfig};

const KEY_VERSION: &str = "sui-lean generation cache v4";

/// `off`, `0` or `false` here makes every run generate, and store nothing.
const SWITCH: &str = "SUI_LEAN_GENERATION_CACHE";

/// Variables whose value changes what is generated, or which toolchain and
/// dependency checkouts generation resolves.
const KEYED_ENVIRONMENT: [&str; 9] = [
    "SUI_PROVER_FRAMEWORK_PATH",
    "FOXY_DISABLE_LABEL_ANALYSIS",
    "MOVE_HOME",
    "MOVE_BUILD_ENV",
    "MOVE_BYTECODE_VERSION",
    "ELAN_HOME",
    "ELAN_TOOLCHAIN",
    "LEAN_SYSROOT",
    "LAKE_HOME",
];

/// Debugging switches: they print or dump on the side, which a hit would not
/// replay, so a run with one set is generated every time.
const UNCACHED_ENVIRONMENT: [&str; 18] = [
    "DEBUG_DUMP_IDS",
    "DEBUG_DUMP_IR",
    "FOXY_DEBUG_LABEL_ANALYSIS",
    "FOXY_DEBUG_LABEL_ANALYSIS_TRACE",
    "FOXY_DEBUG_LABELED",
    "FOXY_DEBUG_PIPELINE_TRACE",
    "FOXY_DECOMPOSE_DEBUG",
    "FOXY_DUMP_STAGE1",
    "FOXY_TRACE_STAGE7",
    "GHOST_DBG",
    "PROBE_BYTECODE",
    "PROBE_CFG",
    "PROBE_CFG_ACTIVE",
    "PROBE_CONV",
    "PROBE_LOOPS",
    "SUI_LEAN_GHOST_SLOT_AUDIT",
    "SUI_LEAN_KEEP_QUERY_WORKSPACE",
    "SUI_LEAN_TRACE_SPEC_GLOBAL",
];

type Environment = Box<dyn Fn(&str) -> Option<OsString>>;

fn feed(digest: &mut Sha256, bytes: &[u8]) {
    digest.update((bytes.len() as u64).to_be_bytes());
    digest.update(bytes);
}

/// The flags of a cacheable generation, spelled out for the key, or why this
/// run is not one. Every config struct is taken apart field by field so that
/// a new flag does not compile until it is either keyed or refused here.
/// (`main` takes the top-level `Args` apart the same way: what is not one of
/// these structs is the package path, the output directory, which is keyed
/// by its place relative to the package, and a mode that never generates.)
fn flags_fingerprint(
    general: &LeanConfig,
    build: &BuildConfig,
    filter: &TargetFilterOptions,
    test_config: &TestConfig,
) -> Result<String, &'static str> {
    let LeanConfig {
        keep_temp,
        generate_only,
        verbose,
        dump_bytecode,
        stats,
        ci,
        build_olean_seed,
        generation_mode,
        include_all,
        strict,
        audit_proofs,
        audit_existing,
        audit_strict_statements,
        audit_clean_room,
        clean_room_generation,
        // Whether a miss generates, not what: such a run hits what others keep.
        generation_cache_only: _,
        dump_ir,
        dump_ir_stages,
        dump_ir_function,
    } = general;
    let BuildConfig {
        install_dir,
        force_recompilation,
        lock_file,
        fetch_deps_only,
        skip_fetch_latest_git_deps,
        default_edition,
        deps_as_root,
        additional_named_addresses,
        test,
    } = build;
    let TestConfig {
        filter: test_filter,
        num_threads,
        type_check_only,
        per_test_timeout_secs,
        results_toml,
    } = test_config;
    if *clean_room_generation || *audit_clean_room {
        return Err("clean-room runs read no cache");
    }
    if *audit_proofs || *audit_existing {
        return Err("an audit run is not a plain generation");
    }
    if generation_mode != &LeanGenerationMode::All || !*generate_only {
        return Err("only `--generation-mode all --generate-only` is cached");
    }
    if *test || *stats || *fetch_deps_only || build_olean_seed.is_some() {
        return Err("the run does not generate a proof project");
    }
    if test_filter.is_some()
        || num_threads.is_some()
        || *type_check_only
        || *per_test_timeout_secs != 0
        || results_toml.is_some()
    {
        return Err("the run sets a `--test` option");
    }
    if *dump_bytecode || dump_ir.is_some() || dump_ir_stages.is_some() || dump_ir_function.is_some()
    {
        return Err("the run dumps intermediate state");
    }
    if install_dir.is_some() || lock_file.is_some() {
        return Err("the run redirects the Move build directory or lock file");
    }
    Ok(format!(
        "keep_temp={keep_temp} verbose={verbose} ci={ci} include_all={include_all} \
         strict={strict} strict_statements={audit_strict_statements} \
         force={force_recompilation} skip_fetch={skip_fetch_latest_git_deps} \
         edition={default_edition:?} deps_as_root={deps_as_root} \
         addresses={additional_named_addresses:?} filter={filter:?}"
    ))
}

/// The running binary's bytes. It is read once: a process cannot become a
/// different binary while it runs.
fn executable_digest() -> Result<String, String> {
    static DIGEST: std::sync::OnceLock<Result<String, String>> = std::sync::OnceLock::new();
    DIGEST
        .get_or_init(|| {
            let path =
                std::env::current_exe().map_err(|error| format!("locate sui-prover: {error}"))?;
            let mut file = std::fs::File::open(&path)
                .map_err(|error| format!("open {}: {error}", path.display()))?;
            let mut digest = Sha256::new();
            std::io::copy(&mut file, &mut digest)
                .map_err(|error| format!("read {}: {error}", path.display()))?;
            Ok(format!("{:x}", digest.finalize()))
        })
        .clone()
}

/// The `lake` a render's Lean queries would start: the first on `PATH`.
fn lake_on_path(path: Option<OsString>) -> Option<PathBuf> {
    let name = if cfg!(windows) { "lake.exe" } else { "lake" };
    std::env::split_paths(&path?)
        .map(|directory| directory.join(name))
        .find(|candidate| candidate.is_file())
        .map(|candidate| candidate.canonicalize().unwrap_or(candidate))
}

/// Everything in the key that the package does not decide, or why this
/// environment is not cached at all.
fn fixed_inputs(flags: &str, environment: &Environment) -> Result<String, String> {
    if let Some(value) = environment(SWITCH) {
        let value = value.to_string_lossy().trim().to_ascii_lowercase();
        if ["off", "0", "false"].contains(&value.as_str()) {
            return Err(format!("{SWITCH}={value}"));
        }
    }
    if let Some(name) = UNCACHED_ENVIRONMENT
        .iter()
        .find(|name| environment(name).is_some())
    {
        return Err(format!("{name} is set"));
    }
    let mut digest = Sha256::new();
    feed(&mut digest, KEY_VERSION.as_bytes());
    feed(&mut digest, env!("CARGO_PKG_VERSION").as_bytes());
    feed(&mut digest, executable_digest()?.as_bytes());
    feed(&mut digest, flags.as_bytes());
    for name in KEYED_ENVIRONMENT {
        match environment(name) {
            Some(value) => feed(&mut digest, value.as_encoded_bytes()),
            None => digest.update([0xff]),
        }
    }
    match lake_on_path(environment("PATH")) {
        Some(lake) => feed(&mut digest, lake.as_os_str().as_encoded_bytes()),
        None => digest.update([0xff]),
    }
    let lemmas = crate::lean::prove::resolved_lemmas_dir().map_err(|error| format!("{error:#}"))?;
    let bundle = entries::model_bundle_digest(&lemmas)
        .map_err(|error| format!("model bundle: {error:?}"))?;
    feed(&mut digest, bundle.as_bytes());
    Ok(format!("{:x}", digest.finalize()))
}

struct Sources {
    digest: String,
    /// Not in the key: what `Session::store_outcome` compares besides.
    identity: String,
}

fn feed_identity(digest: &mut Sha256, path: &Path) -> anyhow::Result<()> {
    let metadata =
        std::fs::metadata(path).map_err(|error| anyhow::anyhow!("{}: {error}", path.display()))?;
    feed(digest, path.as_os_str().as_encoded_bytes());
    feed(digest, entries::identity(&metadata).as_bytes());
    Ok(())
}

/// The Move inputs of the model, as resolved: for every package in the graph
/// its name, where it was found, its address tables, its manifest, and each
/// file the model builder will hand the compiler, by path, content and the
/// package name generation will take for it. Local dependencies are named
/// relative to the package and remote ones by their checkout, so two
/// worktrees of one project agree, and a dependency whose checkout moved (a
/// branch-pinned framework) does not. Relative paths are read from
/// `package_dir`, which is where resolution left the process.
///
/// Resolution read the manifests and sources before this does, and the graph
/// is what it made of them, so the digest it took then is keyed beside the
/// bytes read now: a tree that moved in between gets a key that no tree
/// resolved and read in one state has.
///
/// The identity covers each manifest and source read here and every
/// directory between a source and its package, where a file added or removed
/// would change what the compiler is handed or which manifest names a module.
fn sources(graph: &ResolvedGraph, package_dir: &Path) -> anyhow::Result<Sources> {
    use crate::lean::package_name::package_name_of_source;

    let mut digest = Sha256::new();
    let mut identity = Sha256::new();
    feed(&mut digest, graph.root_package().as_str().as_bytes());
    for (name, package) in &graph.package_table {
        feed(&mut digest, name.as_str().as_bytes());
        feed(
            &mut digest,
            package.package_path.as_os_str().as_encoded_bytes(),
        );
        feed(
            &mut digest,
            format!("{:?}", package.resolved_table).as_bytes(),
        );
        feed(&mut digest, format!("{:?}", package.renaming).as_bytes());
        feed(&mut digest, package.source_digest.as_str().as_bytes());
        let located = {
            let mut located = package.clone();
            located.package_path = package_dir.join(&package.package_path);
            located
        };
        let manifest = located.package_path.join("Move.toml");
        feed_identity(&mut identity, &manifest)?;
        feed(&mut digest, &std::fs::read(manifest)?);
        let mut files = located.get_sources(&graph.build_options)?;
        if files.is_empty() {
            files = located.get_bytecodes()?;
        }
        let mut files: Vec<PathBuf> = files
            .iter()
            .map(|file| PathBuf::from(file.as_str()))
            .collect();
        files.sort();
        digest.update((files.len() as u64).to_be_bytes());
        let mut directories = std::collections::BTreeSet::new();
        for file in files {
            let named = file
                .strip_prefix(&located.package_path)
                .map(|within| package.package_path.join(within))
                .unwrap_or_else(|_| file.clone());
            directories.extend(
                file.ancestors()
                    .skip(1)
                    .take_while(|above| *above != located.package_path)
                    .filter(|above| above.starts_with(&located.package_path))
                    .map(Path::to_path_buf),
            );
            feed_identity(&mut identity, &file)?;
            feed(&mut digest, named.as_os_str().as_encoded_bytes());
            match package_name_of_source(package_dir, &named) {
                Some(package_name) => feed(&mut digest, package_name.as_bytes()),
                None => digest.update([0xff]),
            }
            feed(&mut digest, &std::fs::read(&file)?);
        }
        for directory in directories {
            feed_identity(&mut identity, &directory)?;
            let nested = directory.join("Move.toml");
            if nested.is_file() {
                feed_identity(&mut identity, &nested)?;
            }
        }
    }
    Ok(Sources {
        digest: format!("{:x}", digest.finalize()),
        identity: format!("{:x}", identity.finalize()),
    })
}

fn short(key: &str) -> &str {
    &key[..16]
}

struct Inputs {
    fixed: String,
    sources: Sources,
    package: entries::PackageInputs,
}

impl Inputs {
    fn key(&self) -> String {
        let mut digest = Sha256::new();
        feed(&mut digest, self.fixed.as_bytes());
        feed(&mut digest, self.sources.digest.as_bytes());
        feed(&mut digest, self.package.digest().as_bytes());
        format!("{:x}", digest.finalize())
    }
}

pub(crate) struct Session {
    root: PathBuf,
    environment: Environment,
    flags: String,
    graph: ResolvedGraph,
    package_dir: PathBuf,
    output_dir: PathBuf,
    keyed: Inputs,
    key: String,
    key_took: Duration,
}

pub(crate) enum Restored {
    Hit,
    /// No usable entry: generate, and keep the result.
    Miss(Box<Session>),
    /// The cache is out of this run: generate, and keep nothing.
    Unusable,
}

impl Session {
    /// `None` when this run does not use the cache: silently when no Lake
    /// store was inherited, with one line saying why otherwise.
    pub(crate) fn open(
        general: &LeanConfig,
        build: &BuildConfig,
        filter: &TargetFilterOptions,
        test_config: &TestConfig,
        graph: &ResolvedGraph,
        package_dir: &Path,
        output_dir: &Path,
    ) -> Option<Self> {
        let root = entries::inherited_root()?;
        let opened = flags_fingerprint(general, build, filter, test_config)
            .map_err(str::to_string)
            .and_then(|flags| {
                Self::open_in(
                    root,
                    Box::new(|name| std::env::var_os(name)),
                    flags,
                    graph,
                    package_dir,
                    output_dir,
                )
            });
        match opened {
            Ok(session) => Some(session),
            Err(reason) => {
                eprintln!("generation cache: not-cached ({reason})");
                None
            }
        }
    }

    fn open_in(
        root: PathBuf,
        environment: Environment,
        flags: String,
        graph: &ResolvedGraph,
        package_dir: &Path,
        output_dir: &Path,
    ) -> Result<Self, String> {
        let started = Instant::now();
        let mut session = Self {
            root,
            environment,
            flags,
            graph: graph.clone(),
            package_dir: package_dir.to_path_buf(),
            output_dir: output_dir.to_path_buf(),
            keyed: Inputs {
                fixed: String::new(),
                sources: Sources {
                    digest: String::new(),
                    identity: String::new(),
                },
                package: entries::PackageInputs::default(),
            },
            key: String::new(),
            key_took: Duration::ZERO,
        };
        session.keyed = session.read_inputs()?;
        session.key = session.keyed.key();
        session.key_took = started.elapsed();
        Ok(session)
    }

    fn overlay(&self) -> PathBuf {
        self.package_dir.join("lean")
    }

    fn read_inputs(&self) -> Result<Inputs, String> {
        Ok(Inputs {
            fixed: fixed_inputs(&self.flags, &self.environment)?,
            sources: sources(&self.graph, &self.package_dir)
                .map_err(|error| format!("{error:#}"))?,
            package: entries::package_inputs(
                &self.output_dir,
                &self.overlay(),
                &self.package_dir.join("loop_termination.txt"),
            )
            .map_err(|error| format!("{error:?}"))?,
        })
    }

    /// Publish the entry for this run's inputs, if there is a sound one.
    pub(crate) fn restore(self) -> Restored {
        let started = Instant::now();
        let outcome = self.restore_locked();
        let key_took = self.key_took.as_millis();
        match outcome {
            Ok(()) => {
                eprintln!(
                    "generation cache: hit {} (restored in {}ms, key {key_took}ms)",
                    short(&self.key),
                    started.elapsed().as_millis()
                );
                Restored::Hit
            }
            Err(Some(reason)) => {
                eprintln!(
                    "generation cache: miss {} ({reason}, key {key_took}ms)",
                    short(&self.key)
                );
                Restored::Miss(Box::new(self))
            }
            Err(None) => {
                eprintln!(
                    "generation cache: not-cached (the inputs changed while the key {} was taken)",
                    short(&self.key)
                );
                Restored::Unusable
            }
        }
    }

    /// `Err(None)` when the inputs no longer are what was keyed. The key and
    /// the resolution it was taken from are then both stale, so this run
    /// neither reads nor writes the cache.
    fn restore_locked(&self) -> Result<(), Option<String>> {
        if !entries::present(&self.root, &self.key) {
            return Err(Some("no entry".to_string()));
        }
        std::fs::create_dir_all(&self.output_dir)
            .map_err(|error| format!("create {}: {error}", self.output_dir.display()))?;
        let overlay = self.overlay();
        let lock = lean_pipeline::render::acquire_render_output_lock(
            &self.output_dir,
            Some(&overlay),
            Some(&overlay),
        )
        .map_err(|error| format!("output lock: {error:?}"))?;
        if self.read_inputs()?.key() != self.key {
            return Err(None);
        }
        match entries::restore(
            &self.root,
            &self.key,
            &self.output_dir,
            Some(&overlay),
            &lock,
        ) {
            Ok(entries::Restore::Hit) => Ok(()),
            Ok(entries::Restore::Absent) => Err(Some("no entry".to_string())),
            Ok(entries::Restore::Discarded(why)) => Err(Some(format!("entry discarded: {why}"))),
            Err(error) => Err(Some(format!("entry not applied: {error:?}"))),
        }
    }

    /// Keep `project`, which this run just rendered. The caller still holds
    /// the render's locks. Everything the key was taken from is read again
    /// first: the model was built and the overlay and the model bundle were
    /// rendered from after the key was taken, and an edit in between would
    /// put this project under the key of the tree before the edit. An edit
    /// that was put back in time reads as the keyed content again, so the
    /// Move inputs and the overlay must also be the files that were keyed,
    /// unchanged since.
    pub(crate) fn store(&self, project: &RenderedProject) {
        eprintln!("generation cache: {}", self.store_outcome(project));
    }

    fn store_outcome(&self, project: &RenderedProject) -> String {
        let started = Instant::now();
        let key = short(&self.key);
        let now = match self.read_inputs() {
            Ok(now) => now,
            Err(reason) => return format!("not stored {key} ({reason})"),
        };
        if now.fixed != self.keyed.fixed
            || now.sources.digest != self.keyed.sources.digest
            || now.sources.identity != self.keyed.sources.identity
            || !now.package.follows(&self.keyed.package, project)
        {
            return format!("not stored {key} (the inputs changed while generating)");
        }
        let mut private_paths = vec![self.package_dir.clone(), self.output_dir.clone()];
        private_paths.extend(
            self.graph
                .package_table
                .values()
                .filter(|package| package.package_path.is_relative())
                .map(|package| self.package_dir.join(&package.package_path)),
        );
        let canonical: Vec<PathBuf> = private_paths
            .iter()
            .filter_map(|path| path.canonicalize().ok())
            .collect();
        private_paths.extend(canonical);
        private_paths.sort();
        private_paths.dedup();
        match entries::store(&self.root, &self.key, project, &private_paths) {
            Ok(entries::Store::Stored) => {
                format!("stored {key} in {}ms", started.elapsed().as_millis())
            }
            Ok(entries::Store::Present) => {
                format!("not stored {key} (a peer stored the same inputs first)")
            }
            Ok(entries::Store::Skipped(why)) => format!("not stored {key} ({why})"),
            Err(error) => format!("not stored {key} ({error:?})"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use clap::Parser;
    use std::collections::BTreeSet;

    #[derive(Parser)]
    struct Cli {
        #[clap(flatten)]
        general: crate::prove::GeneralConfig,
        #[clap(flatten)]
        lean: LeanConfig,
        #[clap(flatten)]
        build: BuildConfig,
        #[clap(flatten)]
        filter: TargetFilterOptions,
        #[clap(flatten)]
        test: TestConfig,
    }

    const GENERATION: [&str; 6] = [
        "sui-prover",
        "--backend",
        "lean",
        "--generation-mode",
        "all",
        "--generate-only",
    ];

    fn fingerprint_of(run: &[&str]) -> Result<String, &'static str> {
        let cli = Cli::parse_from(run);
        let lean = cli.lean.with_general(&cli.general);
        flags_fingerprint(&lean, &cli.build, &cli.filter, &cli.test)
    }

    fn fingerprint(extra: &[&str]) -> Result<String, &'static str> {
        let run: Vec<&str> = GENERATION.iter().chain(extra).copied().collect();
        fingerprint_of(&run)
    }

    #[test]
    fn the_pipeline_generation_call_is_cacheable() {
        assert!(fingerprint(&[]).is_ok());
        assert!(fingerprint(&["--skip-fetch-latest-git-deps"]).is_ok());
        assert_eq!(
            fingerprint(&["--generation-cache-only"]),
            fingerprint(&[]),
            "a run that only restores looks for what a generating run keeps"
        );
    }

    #[test]
    fn clean_room_audit_and_test_runs_are_never_cached() {
        for flags in [
            vec!["--clean-room-generation"],
            vec!["--audit-proofs"],
            vec!["--audit-proofs", "--audit-clean-room"],
            vec!["--test"],
            vec!["--test-filter", "math"],
            vec!["--test-threads", "2"],
            vec!["--type-check-only"],
            vec!["--test-timeout", "5"],
            vec!["--test-results-toml", "results.toml"],
            vec!["--stats"],
            vec!["--dump-bytecode"],
            vec!["--dump-ir", "ir.txt"],
            vec!["--dump-ir-stages", "stages"],
            vec!["--install-dir", "elsewhere"],
            vec!["--build-olean-seed", "seed"],
        ] {
            assert!(fingerprint(&flags).is_err(), "{flags:?}");
        }
        for run in [
            vec![
                "sui-prover",
                "--backend",
                "lean",
                "--generation-mode",
                "all",
            ],
            vec![
                "sui-prover",
                "--backend",
                "lean",
                "--generation-mode",
                "module",
                "--generate-only",
            ],
        ] {
            assert!(fingerprint_of(&run).is_err(), "{run:?}");
        }
    }

    #[test]
    fn every_flag_that_changes_output_changes_the_fingerprint() {
        let mut seen = BTreeSet::from([fingerprint(&[]).unwrap()]);
        for flags in [
            vec!["--strict"],
            vec!["--include-all"],
            vec!["--ci"],
            vec!["--skip-fetch-latest-git-deps"],
            vec!["--force"],
            vec!["--dependencies-are-root"],
            vec!["--default-move-edition", "2024"],
            vec!["--modules", "pool"],
            vec!["--functions", "swap_spec"],
        ] {
            assert!(seen.insert(fingerprint(&flags).unwrap()), "{flags:?}");
        }
    }

    fn write(path: &Path, contents: &str) {
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, contents).unwrap();
    }

    /// A checkout: a package and the local dependency beside it.
    fn checkout(root: &Path) -> PathBuf {
        write(
            &root.join("dep/Move.toml"),
            "[package]\nname = \"dep\"\nedition = \"2024\"\n[addresses]\ndep = \"0x5\"\n",
        );
        write(&root.join("dep/sources/d.move"), "module dep::d {}");
        write(
            &root.join("pkg/Move.toml"),
            "[package]\nname = \"keyed\"\nedition = \"2024\"\n\
             [dependencies]\ndep = { local = \"../dep\" }\n[addresses]\nkeyed = \"0x0\"\n",
        );
        write(&root.join("pkg/sources/a.move"), "module keyed::a {}");
        write(&root.join("pkg/lean/keyed/A_Proofs/a.lean"), "theorem a");
        write(&root.join("pkg/lean/native_model_policy.toml"), "");
        root.join("pkg")
    }

    /// The graph the binary resolves: it enters the package first, so the
    /// package is `.` and a local dependency a path relative to it.
    fn resolved(package: &Path) -> ResolvedGraph {
        let mut graph = move_package::BuildConfig::default()
            .resolution_graph_for_package(package, None, &mut Vec::new())
            .unwrap();
        for located in graph.package_table.values_mut() {
            let within = located.package_path.strip_prefix(package).unwrap();
            located.package_path = Path::new(".").join(within);
        }
        graph
    }

    fn environment(set: &'static [(&'static str, &'static str)]) -> Environment {
        Box::new(move |name| {
            set.iter()
                .find(|(key, _)| *key == name)
                .map(|(_, value)| OsString::from(value))
        })
    }

    fn session_with(
        cache: &Path,
        package: &Path,
        set: &'static [(&'static str, &'static str)],
        flags: &[&str],
    ) -> Result<Session, String> {
        Session::open_in(
            cache.to_path_buf(),
            environment(set),
            fingerprint(flags).unwrap(),
            &resolved(package),
            package,
            &package.join("output"),
        )
    }

    fn session(cache: &Path, package: &Path) -> Session {
        session_with(cache, package, &[], &[]).unwrap()
    }

    #[test]
    fn two_checkouts_of_one_tree_share_a_key_and_any_input_moves_it() {
        let cache = tempfile::tempdir().unwrap();
        let one = tempfile::tempdir().unwrap();
        let two = tempfile::tempdir().unwrap();
        let (one, two) = (
            checkout(one.path()),
            checkout(&two.path().join("deeper/down")),
        );
        let key = |package: &Path| session(cache.path(), package).key;
        assert_eq!(key(&one), key(&two));

        let mut seen = BTreeSet::from([key(&one)]);
        write(&two.join("../dep/sources/d.move"), "module dep::d { }");
        assert!(seen.insert(key(&two)), "a dependency's source");
        write(&two.join("sources/a.move"), "module keyed::a { }");
        assert!(seen.insert(key(&two)), "the package's source");
        write(&two.join("lean/keyed/A_Proofs/a.lean"), "theorem a'");
        assert!(!seen.insert(key(&two)), "what a proof source says");
        write(&two.join("lean/keyed/A_Proofs/b.lean"), "theorem b");
        assert!(seen.insert(key(&two)), "a proof source added");
        write(&two.join("lean/natives/ANatives.lean"), "def model := 1");
        assert!(seen.insert(key(&two)), "a native model");
        write(&two.join("lean/native_model_policy.toml"), "# policy");
        assert!(seen.insert(key(&two)), "the policy file");
        write(&two.join("loop_termination.txt"), "loop");
        assert!(seen.insert(key(&two)), "the loop registry");
        let elsewhere = Session::open_in(
            cache.path().to_path_buf(),
            environment(&[]),
            fingerprint(&[]).unwrap(),
            &resolved(&two),
            &two,
            &two.join("../generated"),
        )
        .unwrap();
        assert!(seen.insert(elsewhere.key), "where the output lies");
    }

    #[test]
    fn the_environment_and_the_flags_are_part_of_the_key() {
        let cache = tempfile::tempdir().unwrap();
        let temp = tempfile::tempdir().unwrap();
        let package = checkout(temp.path());
        let key = |set, flags: &[&str]| {
            session_with(cache.path(), &package, set, flags)
                .unwrap()
                .key
        };
        let mut seen = BTreeSet::from([key(&[], &[])]);
        assert!(!seen.insert(key(&[("UNRELATED", "1")], &[])));
        assert!(seen.insert(key(&[("SUI_PROVER_FRAMEWORK_PATH", "/frameworks/a")], &[])));
        assert!(seen.insert(key(&[("SUI_PROVER_FRAMEWORK_PATH", "/frameworks/b")], &[])));
        assert!(seen.insert(key(&[("FOXY_DISABLE_LABEL_ANALYSIS", "1")], &[])));
        assert!(seen.insert(key(&[("MOVE_HOME", "/move")], &[])));
        assert!(seen.insert(key(&[("ELAN_TOOLCHAIN", "nightly")], &[])));
        assert!(seen.insert(key(&[("LEAN_SYSROOT", "/lean")], &[])));
        assert!(seen.insert(key(&[("LAKE_HOME", "/lake")], &[])));
        assert!(seen.insert(key(&[], &["--strict"])));
        assert!(seen.insert(key(&[], &["--modules", "a"])));

        let refused = session_with(cache.path(), &package, &[("GHOST_DBG", "1")], &[]);
        assert!(refused.is_err_and(|reason| reason.contains("GHOST_DBG")));
    }

    #[test]
    fn the_switch_turns_the_cache_off() {
        let cache = tempfile::tempdir().unwrap();
        let temp = tempfile::tempdir().unwrap();
        let package = checkout(temp.path());
        for off in [
            &[(SWITCH, "off")],
            &[(SWITCH, "0")],
            &[(SWITCH, "false")],
            &[(SWITCH, " OFF ")],
        ] as [&'static [(&str, &str)]; 4]
        {
            let refused = session_with(cache.path(), &package, off, &[]);
            assert!(
                refused.is_err_and(|reason| reason.contains(SWITCH)),
                "{off:?}"
            );
        }
        for on in
            [&[(SWITCH, "on")], &[(SWITCH, "1")], &[(SWITCH, "")]] as [&'static [(&str, &str)]; 3]
        {
            assert!(
                session_with(cache.path(), &package, on, &[]).is_ok(),
                "{on:?}"
            );
        }
        assert!(!cache.path().join("entries").exists());
    }

    #[test]
    fn a_project_is_kept_only_if_the_inputs_still_are_what_was_keyed() {
        let rendered = RenderedProject::default();
        for (edit, contents) in [
            ("lean/native_model_policy.toml", "# edited while generating"),
            ("lean/Proofs/Helper.lean", "a helper added while generating"),
            ("sources/a.move", "module keyed::a { fun f() {} }"),
            ("../dep/sources/d.move", "module dep::d { fun f() {} }"),
            ("loop_termination.txt", "a registry added while generating"),
        ] {
            let cache = tempfile::tempdir().unwrap();
            let temp = tempfile::tempdir().unwrap();
            let package = checkout(temp.path());
            let keyed = session(cache.path(), &package);
            write(&package.join(edit), contents);
            let outcome = keyed.store_outcome(&rendered);
            assert!(
                outcome.contains("the inputs changed while generating"),
                "{edit}: {outcome}"
            );
            assert!(!entries::present(cache.path(), &keyed.key), "{edit}");
        }
    }

    /// Past one tick of a filesystem clock that stamps changes by the tick,
    /// so that the next change is stamped later than the last.
    fn next_tick() {
        std::thread::sleep(Duration::from_millis(30));
    }

    #[test]
    fn an_input_changed_and_put_back_while_generating_is_not_kept() {
        let rendered = RenderedProject::default();
        for (edit, replaced) in [
            ("lean/native_model_policy.toml", false),
            ("sources/a.move", false),
            ("sources/a.move", true),
            ("../dep/sources/d.move", false),
            ("Move.toml", false),
            ("../dep/Move.toml", false),
            ("loop_termination.txt", false),
            ("loop_termination.txt", true),
        ] {
            let cache = tempfile::tempdir().unwrap();
            let temp = tempfile::tempdir().unwrap();
            let package = checkout(temp.path());
            write(&package.join("loop_termination.txt"), "loop");
            let path = package.join(edit);
            let clean = std::fs::read(&path).unwrap();
            let keyed = session(cache.path(), &package);
            if replaced {
                let aside = temp.path().join("aside");
                std::fs::write(&aside, "what generation read").unwrap();
                std::fs::rename(&aside, &path).unwrap();
                std::fs::write(&aside, &clean).unwrap();
                std::fs::rename(&aside, &path).unwrap();
            } else {
                next_tick();
                std::fs::write(&path, "what generation read").unwrap();
                std::fs::write(&path, &clean).unwrap();
            }
            assert_eq!(session(cache.path(), &package).key, keyed.key, "{edit}");
            let outcome = keyed.store_outcome(&rendered);
            assert!(
                outcome.contains("the inputs changed while generating"),
                "{edit} (replaced: {replaced}): {outcome}"
            );
            assert!(!entries::present(cache.path(), &keyed.key), "{edit}");
        }
    }

    #[test]
    fn a_file_added_and_taken_away_while_generating_is_not_kept() {
        let rendered = RenderedProject::default();
        for (added, created) in [
            ("sources/extra.move", None),
            ("sources/inner/Move.toml", Some("sources/inner")),
            ("../dep/sources/extra.move", None),
            ("lean/keyed/A_Proofs/extra.lean", None),
            ("lean/Proofs/Helper.lean", Some("lean/Proofs")),
        ] {
            let cache = tempfile::tempdir().unwrap();
            let temp = tempfile::tempdir().unwrap();
            let package = checkout(temp.path());
            let keyed = session(cache.path(), &package);
            next_tick();
            write(&package.join(added), "what generation read");
            match created {
                Some(directory) => std::fs::remove_dir_all(package.join(directory)).unwrap(),
                None => std::fs::remove_file(package.join(added)).unwrap(),
            }
            assert_eq!(session(cache.path(), &package).key, keyed.key, "{added}");
            let outcome = keyed.store_outcome(&rendered);
            assert!(
                outcome.contains("the inputs changed while generating"),
                "{added}: {outcome}"
            );
            assert!(!entries::present(cache.path(), &keyed.key), "{added}");
        }
    }

    /// Generation names a module's package after the nearest manifest above
    /// its source file, which need not be the package's own.
    #[test]
    fn a_manifest_nested_under_the_sources_is_part_of_the_key() {
        let cache = tempfile::tempdir().unwrap();
        let temp = tempfile::tempdir().unwrap();
        let nested = |root: &str, name: &str| {
            let package = checkout(&temp.path().join(root));
            write(&package.join("sources/inner/b.move"), "module keyed::b {}");
            write(
                &package.join("sources/inner/Move.toml"),
                &format!("[package]\nname = \"{name}\"\n"),
            );
            package
        };
        let (one, same, other) = (
            nested("one", "inner"),
            nested("same", "inner"),
            nested("other", "renamed"),
        );
        let key = |package: &Path| session(cache.path(), package).key;
        assert_eq!(key(&one), key(&same));
        assert_ne!(key(&one), key(&other));

        let stored = session(cache.path(), &same).store_outcome(&RenderedProject::default());
        assert!(stored.starts_with("stored"), "{stored}");
        let keyed = session(cache.path(), &one);
        write(
            &one.join("sources/inner/Move.toml"),
            "[package]\nname = \"renamed\"\n",
        );
        assert!(matches!(keyed.restore(), Restored::Unusable));
    }

    /// Resolution reads the manifests before the key does. A manifest that
    /// moved in between is keyed as neither the tree before nor the one after.
    #[test]
    fn a_manifest_that_moved_after_resolution_is_keyed_as_no_clean_tree() {
        let cache = tempfile::tempdir().unwrap();
        let temp = tempfile::tempdir().unwrap();
        let manifest = |edition: &str| {
            format!(
                "[package]\nname = \"keyed\"\nedition = \"{edition}\"\n\
                 [dependencies]\ndep = {{ local = \"../dep\" }}\n[addresses]\nkeyed = \"0x0\"\n"
            )
        };
        let before = checkout(&temp.path().join("before"));
        let after = checkout(&temp.path().join("after"));
        write(&after.join("Move.toml"), &manifest("legacy"));
        let moved = checkout(&temp.path().join("moved"));
        let stale = resolved(&moved);
        write(&moved.join("Move.toml"), &manifest("legacy"));
        let key_of = |graph: &ResolvedGraph, package: &Path| {
            Session::open_in(
                cache.path().to_path_buf(),
                environment(&[]),
                fingerprint(&[]).unwrap(),
                graph,
                package,
                &package.join("output"),
            )
            .unwrap()
            .key
        };
        let moved_key = key_of(&stale, &moved);
        assert_ne!(moved_key, key_of(&resolved(&before), &before));
        assert_ne!(moved_key, key_of(&resolved(&after), &after));
    }

    #[test]
    fn what_one_checkout_stores_another_hits_until_its_inputs_move() {
        let cache = tempfile::tempdir().unwrap();
        let temp = tempfile::tempdir().unwrap();
        let one = checkout(&temp.path().join("one"));
        let two = checkout(&temp.path().join("two"));
        let three = checkout(&temp.path().join("three"));

        let stored = session(cache.path(), &one).store_outcome(&RenderedProject::default());
        assert!(stored.starts_with("stored"), "{stored}");
        let again = session(cache.path(), &one).store_outcome(&RenderedProject::default());
        assert!(
            again.contains("a peer stored the same inputs first"),
            "{again}"
        );

        assert!(matches!(
            session(cache.path(), &two).restore(),
            Restored::Hit
        ));
        assert!(two.join("output/.sui-lean-generated-files.toml").is_file());
        write(&two.join("lean/keyed/A_Proofs/a.lean"), "theorem proved");
        assert!(
            matches!(session(cache.path(), &two).restore(), Restored::Hit),
            "a proof edit hits"
        );

        let keyed = session(cache.path(), &three);
        write(&three.join("lean/native_model_policy.toml"), "# moved");
        assert!(matches!(keyed.restore(), Restored::Unusable));
        assert!(!three.join("output/.sui-lean-generated-files.toml").exists());
        assert!(matches!(
            session(cache.path(), &three).restore(),
            Restored::Miss(_)
        ));
    }

    fn rust_sources(directory: &Path, out: &mut Vec<PathBuf>) {
        for entry in std::fs::read_dir(directory).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                rust_sources(&path, out);
            } else if path.extension().is_some_and(|extension| extension == "rs") {
                out.push(path);
            }
        }
    }

    /// Variables generation reads that do not decide what it writes: where
    /// caches live, how long a Lake call may run, what the bundle, the seed
    /// and `lake` resolve to (keyed by what they resolve to, or applied after
    /// a hit too), the cache's own switch, and the audit's knobs.
    const UNRELATED_ENVIRONMENT: [&str; 15] = [
        "PATH",
        "HOME",
        "USERPROFILE",
        "XDG_CACHE_HOME",
        "FOXY_LAKE_TIMEOUT_SECS",
        "LAKE_ARTIFACT_CACHE",
        "LAKE_CACHE_DIR",
        "SUI_LEAN_QUERY_CACHE_DIR",
        "SUI_LEAN_LEMMAS_DIR",
        "SUI_LEAN_OLEAN_SEED",
        "SUI_LEAN_GENERATION_CACHE",
        "SUI_LEAN_KEEP_AUDIT_PROJECT",
        "SUI_LEAN_AUDIT_STATEMENT_HEARTBEATS",
        "SUI_LEAN_AUDIT_QUERY_JOBS",
        "SUI_LEAN_AUDIT_ELABORATION_JOBS",
    ];

    /// Reads whose argument is not a string literal, by file and argument,
    /// with the variables each can name. A read not listed here fails the
    /// test below, as does a listed name that is not classified.
    const INDIRECT_READS: [(&str, &str, &[&str]); 7] = [
        ("sui-prover/src/lean/generation_cache.rs", "name", &[]),
        (
            "sui-prover/src/lean/prove.rs",
            "OLEAN_SEED_ENV",
            &["SUI_LEAN_OLEAN_SEED"],
        ),
        (
            "sui-prover/src/lean/prove.rs",
            "QUERY_CACHE_ENVIRONMENT",
            &["SUI_LEAN_QUERY_CACHE_DIR"],
        ),
        (
            "sui-prover/src/lean/audit.rs",
            "KEEP_AUDIT_PROJECT_ENV",
            &["SUI_LEAN_KEEP_AUDIT_PROJECT"],
        ),
        (
            "sui-prover/src/lean/audit.rs",
            "STATEMENT_HEARTBEATS_ENV",
            &["SUI_LEAN_AUDIT_STATEMENT_HEARTBEATS"],
        ),
        (
            "sui-prover/src/lean/audit.rs",
            "name",
            &[
                "SUI_LEAN_AUDIT_QUERY_JOBS",
                "SUI_LEAN_AUDIT_ELABORATION_JOBS",
            ],
        ),
        (
            "lean-pipeline/src/stage_04_ghost/mod.rs",
            "audit::AUDIT_ENV",
            &["SUI_LEAN_GHOST_SLOT_AUDIT"],
        ),
    ];

    /// A new environment read in a generation crate must be classified
    /// before this passes: keyed, refused, or shown not to matter. A read
    /// through a constant or a variable has to be listed with what it names.
    #[test]
    fn every_environment_variable_the_generation_crates_read_is_classified() {
        let crates = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let mut files = Vec::new();
        rust_sources(&crates.join("lean-pipeline/src"), &mut files);
        rust_sources(&crates.join("sui-prover/src/lean"), &mut files);
        for shared in [
            "build_model.rs",
            "legacy_builder.rs",
            "system_dependencies.rs",
        ] {
            files.push(crates.join("sui-prover/src").join(shared));
        }
        let read = regex::Regex::new(&format!(
            r#"\b{}(?:_os)?\(\s*("[^"]*"|[^),]*)"#,
            ["env", "::var"].concat()
        ))
        .unwrap();
        let known: BTreeSet<&str> = KEYED_ENVIRONMENT
            .into_iter()
            .chain(UNCACHED_ENVIRONMENT)
            .chain(UNRELATED_ENVIRONMENT)
            .collect();
        let mut unclassified = BTreeSet::new();
        let mut reads = 0;
        for file in files {
            if file.components().any(|part| part.as_os_str() == "tests") {
                continue;
            }
            let within = file.strip_prefix(crates).unwrap().to_str().unwrap();
            let source = std::fs::read_to_string(&file).unwrap();
            for capture in read.captures_iter(&source) {
                reads += 1;
                let argument = capture[1].trim();
                let names: Vec<&str> = match argument.strip_prefix('"') {
                    Some(literal) => vec![literal.trim_end_matches('"')],
                    None => match INDIRECT_READS
                        .iter()
                        .find(|(listed, read, _)| *listed == within && *read == argument)
                    {
                        Some((_, _, names)) => names.to_vec(),
                        None => {
                            unclassified.insert(format!("`{argument}` in {within}"));
                            continue;
                        }
                    },
                };
                for name in names {
                    if !known.contains(name) {
                        unclassified.insert(format!("{name} in {within}"));
                    }
                }
            }
        }
        assert!(reads > 30, "the scan found only {reads} reads");
        assert!(unclassified.is_empty(), "{unclassified:#?}");
    }
}
