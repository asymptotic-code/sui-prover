// Copyright (c) The Diem Core Contributors
// Copyright (c) The Move Contributors
// SPDX-License-Identifier: Apache-2.0

//! Wrapper around the boogie program. Allows to call boogie and analyze the output.

use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque},
    fs,
    num::ParseIntError,
    option::Option::None,
    time::Duration,
};

use anyhow::anyhow;
use bimap::btree::BiBTreeMap;
use codespan::{ByteIndex, ColumnIndex, LineIndex, Location, Span};
use codespan_reporting::diagnostic::{Diagnostic, Label};
use itertools::Itertools;
use log::{debug, info, warn};
use num::{BigInt, BigUint};
use pretty::RcDoc;
use regex::Regex;
use reqwest;
use serde::Deserialize;
use serde_json::json;
use std::sync::LazyLock;

use move_binary_format::file_format::FunctionDefinitionIndex;
use move_model::{
    code_writer::CodeWriter,
    model::{
        EnumEnv, FunId, GlobalEnv, Loc, ModuleId, NodeId, QualifiedId, StructEnv, StructOrEnumEnv,
    },
    ty::{PrimitiveType, Type},
};
use move_stackless_bytecode::{
    ast::TempIndex,
    function_target_pipeline::{FunctionTargetsHolder, FunctionVariant},
};

use crate::boogie_backend::{
    boogie_helpers::{
        boogie_enum_name, boogie_enum_name_prefix, boogie_inst_suffix, boogie_struct_name,
        boogie_struct_name_prefix,
    },
    options::{BoogieOptions, RemoteOptions, VectorTheory},
    runner,
};

/// A type alias for the way how we use crate `pretty`'s document type. `pretty` is a
/// Wadler-style pretty printer. Our simple usage doesn't require any lifetime management.
type PrettyDoc = RcDoc<'static, ()>;

// -----------------------------------------------
// # Boogie Wrapper

/// Represents the boogie wrapper.
pub struct BoogieWrapper<'env> {
    pub env: &'env GlobalEnv,
    pub targets: &'env FunctionTargetsHolder,
    pub writer: &'env CodeWriter,
    pub options: &'env BoogieOptions,
    pub types: &'env BiBTreeMap<Type, String>,
    /// The `#[spec(timeout = N)]` of the spec this file verifies, when it declares
    /// one. Threaded from `FileOptions::timeout`, i.e. the same lookup that fed
    /// `{:timeLimit}` into the generated Boogie, so a diagnostic can name the limit
    /// the goal actually ran under instead of the global `--timeout`.
    pub spec_timeout: Option<u64>,
    /// The check this run decides and the source it belongs to. A failure of the run
    /// itself (killed, crashed, cut short) has no location of its own and is reported here.
    pub target_name: &'env str,
    pub loc: Loc,
}

/// Output of a boogie run.
pub struct BoogieOutput {
    /// All errors which could be parsed from the output.
    pub errors: Vec<BoogieError>,

    /// Full output as a string.
    pub all_output: String,
}

/// Kind of boogie error.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum BoogieErrorKind {
    Assertion,
    Inconclusive,
    Inconsistency,
    Internal,
}

impl BoogieErrorKind {
    fn is_from_verification(self) -> bool {
        use BoogieErrorKind::*;
        matches!(self, Assertion)
    }
}

/// A boogie error.
pub struct BoogieError {
    pub kind: BoogieErrorKind,
    pub loc: Loc,
    pub message: String,
    pub execution_trace: Vec<TraceEntry>,
    pub model: Option<Model>,
    pub secondary_labels: Vec<(Loc, String)>,
}

/// A trace entry.
pub enum TraceEntry {
    AtLocation(Loc),
    Temporary(QualifiedId<FunId>, TempIndex, Option<Type>, ModelValue),
    Result(QualifiedId<FunId>, usize, Option<Type>, ModelValue),
    Abort(QualifiedId<FunId>, ModelValue),
    Exp(NodeId, ModelValue),
    SubExp(NodeId, ModelValue),
    GlobalMem(NodeId, ModelValue),
    InfoLine(String),
    Ghost(Type, Option<Type>, ModelValue),
}

// Error message matching
static VERIFICATION_DIAG_STARTS: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"(?m)^assert_failed\((?P<args>[^)]*)\): (?P<msg>.*)$").unwrap());

/// Matches `assert {:msg "assert_failed(file_idx,start,end): message"}` in .bpl files.
static BPL_ASSERT_MSG: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r#"assert \{:msg "assert_failed\((?P<args>[^)]*)\): (?P<msg>[^"]*)"\}"#).unwrap()
});

/// Matches `checking split N/M (line NNNN)` in Boogie trace output.
static CHECKING_SPLIT: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"checking split (?P<n>\d+)/(?P<total>\d+) \(line (?P<line>\d+)\)").unwrap()
});

static INCONCLUSIVE_DIAG_STARTS: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(?m)^.*\((?P<line>\d+),(?P<col>\d+)\).*Verification(?P<str>.*)(inconclusive|out of resource|timed out|out of memory|solver exception).*$")
        .unwrap()
});

/// The only output that is a pass: Boogie got to its summary, and the summary counts no
/// failure of any kind (failures other than errors follow as `, 1 time out`). The exit
/// code does not say it: Boogie also exits 0 when it stops before verifying anything.
static CLEAN_SUMMARY: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(?m)^Boogie program verifier finished with (\d+ verified, )?0 errors\r?$").unwrap()
});

static INCONSISTENCY_DIAG_STARTS: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"(?m)^inconsistency_detected\((?P<args>[^)]*)\)").unwrap());

/// Matches Boogie verbose/trace output lines produced by `-trace -traceverify` flags.
/// These are informational progress indicators, not verification diagnostics.
static BOOGIE_TRACE_NOISE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(
        r"(?m)^(Parsing |Coalescing blocks|Inlining|Verifying .+ \.\.\.|.*checking split |.*-->.*split|.*finished with |Boogie program verifier finished|New lambda:|Old lambda:|Desugaring of lambda|Running abstract interpretation|Implementation .* verified|\s*\[[\d.]+ s)",
    )
    .unwrap()
});

/// Matches secondary label annotations embedded in error messages: ` @{(file,start,end):message}`
static SECONDARY_LABEL: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r" @\{\((?P<file>\d+),(?P<start>\d+),(?P<end>\d+)\):(?P<msg>[^}]*)\}").unwrap()
});

/// Matches procedure declarations in .bpl files, capturing the procedure name.
static BPL_PROC_DECL: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"^procedure\s+(?:\{[^}]*\}\s+)*(\$\S+)\(").unwrap());

/// Matches call statements in .bpl files, capturing the called procedure name.
static BPL_CALL_STMT: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"call\s+(?:.*:=\s+)?(\$[a-zA-Z0-9_'$#]+)\(").unwrap());

/// Matches `$at(file_idx,start,end)` location annotations in .bpl files.
static BPL_AT_LOC: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r#"\$at\((\d+),(\d+),(\d+)\)"#).unwrap());

/// Information about an assertion in a .bpl file, for trace output.
struct AssertInfo {
    /// Human-readable description, e.g., "ensures does not hold (at sources/module.move:42)"
    description: String,
    /// Index of the procedure containing this assertion in `BplAnalysis::procedures`.
    containing_proc_idx: Option<usize>,
}

/// Parsed information about a Boogie procedure in a .bpl file.
struct BplProcInfo {
    name: String,
    start_line: usize,
    end_line: usize,
    calls: Vec<(String, Option<(u16, u32, u32)>)>,
    first_at: Option<(u16, u32, u32)>,
    is_inline: bool,
}

/// Complete analysis of a .bpl file for trace output. Contains parsed procedure
/// information and call graphs, allowing call traces to be computed on-the-fly
/// when the verification entry point is known.
struct BplAnalysis {
    /// Map from BPL line number to assertion info.
    assertions: HashMap<usize, AssertInfo>,
    /// Parsed procedure information.
    procedures: Vec<BplProcInfo>,
    /// Map from Boogie procedure name to index in `procedures`.
    proc_by_name: HashMap<String, usize>,
    /// Reverse call graph: callee index -> Vec<(caller index, call-site $at)>.
    reverse_calls: HashMap<usize, Vec<(usize, Option<(u16, u32, u32)>)>>,
    /// Map from procedure index to Move function name.
    proc_to_func_name: HashMap<usize, String>,
    /// Pre-formatted location strings for $at annotations, so trace formatting
    /// does not require access to GlobalEnv at callback time.
    loc_strings: HashMap<(u16, u32, u32), String>,
    /// Sorted `(bpl_line, (file_idx, start, end))` pairs for every
    /// `assume {:print "$at(...)"}` statement in the .bpl file. Used to map
    /// plain-trace bpl line numbers back to Move source locations when Boogie
    /// does not emit an augmented execution trace.
    at_markers: Vec<(usize, (u16, u32, u32))>,
}

impl BplAnalysis {
    /// Resolves a BPL line number to its most relevant source location by
    /// finding the nearest preceding `$at(...)` marker within the same procedure.
    /// Returns `None` if no such marker exists (e.g., the line is outside any
    /// procedure, or the procedure has no `$at` annotations before the line).
    fn resolve_bpl_line(&self, bpl_line: usize) -> Option<(u16, u32, u32)> {
        let proc = self
            .procedures
            .iter()
            .find(|p| bpl_line >= p.start_line && bpl_line <= p.end_line)?;
        let idx = self
            .at_markers
            .partition_point(|(l, _)| *l <= bpl_line)
            .checked_sub(1)?;
        let (marker_line, marker) = self.at_markers[idx];
        if marker_line >= proc.start_line && marker_line <= proc.end_line {
            Some(marker)
        } else {
            None
        }
    }

    /// Computes and formats the call trace for an assertion, given the entry procedure
    /// that is currently being verified.
    fn format_call_trace(
        &self,
        containing_proc_idx: usize,
        entry_proc_idx: Option<usize>,
    ) -> Vec<String> {
        let raw_trace = compute_call_trace(
            containing_proc_idx,
            entry_proc_idx,
            &self.procedures,
            &self.reverse_calls,
            &self.proc_to_func_name,
        );
        raw_trace
            .iter()
            .map(|(idx, call_site_at)| {
                let name = self
                    .proc_to_func_name
                    .get(idx)
                    .cloned()
                    .unwrap_or_else(|| "?".to_string());
                if let Some(at) = call_site_at {
                    let loc = self
                        .loc_strings
                        .get(at)
                        .cloned()
                        .unwrap_or_else(|| "?".to_string());
                    format!("{} ({})", name, loc)
                } else {
                    name
                }
            })
            .collect()
    }
}

#[derive(Deserialize, Debug)]
pub struct RemoteProverResponse {
    pub out: String,
    pub err: String,
    pub status: i32,
    pub cached: bool,
}

#[derive(Deserialize, Debug)]
pub struct RemoteProverResponseWrapper {
    pub body: String,
    #[serde(rename = "statusCode")]
    pub status_code: i32,
}

/// Computes the call trace for an assertion in an inline procedure by BFS
/// backward through the reverse call graph to find the entry point, producing
/// entry → ... → assertion_proc.
///
/// If `entry_proc_idx` is Some, targets that specific entry point.
/// Otherwise falls back to the nearest non-inline caller.
///
/// For assertions in non-inline (entry) procedures, returns an empty trace
/// since no meaningful call chain exists.
///
/// Returns (proc_index, call_site_at) pairs. The first entry has `None` for location.
fn compute_call_trace(
    assertion_proc_idx: usize,
    entry_proc_idx: Option<usize>,
    procedures: &[BplProcInfo],
    reverse_calls: &HashMap<usize, Vec<(usize, Option<(u16, u32, u32)>)>>,
    proc_to_func_name: &HashMap<usize, String>,
) -> Vec<(usize, Option<(u16, u32, u32)>)> {
    if !procedures[assertion_proc_idx].is_inline {
        return vec![];
    }

    // BFS backward to find entry.
    let mut found_entry: Option<usize> = None;
    let mut visited: HashSet<usize> = HashSet::new();
    // parent[node] = (discovered_from, call_site_at): node was discovered from
    // discovered_from via a call edge where node calls discovered_from at call_site_at.
    let mut parent: HashMap<usize, (usize, Option<(u16, u32, u32)>)> = HashMap::new();
    let mut queue: VecDeque<usize> = VecDeque::new();

    queue.push_back(assertion_proc_idx);
    visited.insert(assertion_proc_idx);

    while found_entry.is_none() {
        let current = match queue.pop_front() {
            Some(c) => c,
            None => break,
        };
        if let Some(callers) = reverse_calls.get(&current) {
            for &(caller_idx, call_site_at) in callers {
                if !visited.contains(&caller_idx) {
                    visited.insert(caller_idx);
                    parent.insert(caller_idx, (current, call_site_at));
                    if let Some(target) = entry_proc_idx {
                        // Target a specific entry point.
                        if caller_idx == target {
                            found_entry = Some(caller_idx);
                            break;
                        }
                    } else if !procedures[caller_idx].is_inline {
                        // Fallback: stop at any non-inline procedure.
                        found_entry = Some(caller_idx);
                        break;
                    }
                    queue.push_back(caller_idx);
                }
            }
        }
    }

    // Reconstruct path from entry to assertion procedure.
    // parent[node] = (child, call_site_at) where child is closer to assertion_proc.
    // Following parent from entry walks toward assertion_proc.
    if let Some(entry) = found_entry {
        let mut path: Vec<(usize, Option<(u16, u32, u32)>)> = vec![(entry, None)];
        let mut current = entry;
        while current != assertion_proc_idx {
            if let Some(&(child, call_site_at)) = parent.get(&current) {
                path.push((child, call_site_at));
                current = child;
            } else {
                break;
            }
        }

        // Deduplicate consecutive entries with the same Move function name
        // (e.g., $foo$verify and $foo$asserts both map to "foo").
        let mut deduped: Vec<(usize, Option<(u16, u32, u32)>)> = Vec::new();
        let mut last_name: Option<String> = None;
        for (proc_idx, call_site_at) in path {
            if let Some(name) = proc_to_func_name.get(&proc_idx) {
                if last_name.as_ref().map_or(true, |last| last != name) {
                    last_name = Some(name.clone());
                    deduped.push((proc_idx, call_site_at));
                }
            }
        }
        deduped
    } else {
        vec![]
    }
}

impl<'env> BoogieWrapper<'env> {
    async fn call_remote(
        &self,
        boogie_file: &str,
        remote_opt: &RemoteOptions,
        remote_args: Vec<String>,
        individual_timeout: Option<u64>,
    ) -> RemoteProverResponse {
        let err = |msg: String, status: i32| RemoteProverResponse {
            out: String::new(),
            err: msg,
            status,
            cached: false,
        };

        let file_text = match fs::read_to_string(boogie_file) {
            Ok(text) => text,
            Err(e) => {
                return err(
                    format!("Failed to read boogie file '{}': {}", boogie_file, e),
                    1,
                )
            }
        };

        let client = match reqwest::Client::builder()
            .timeout(Duration::from_secs(individual_timeout.unwrap_or(600)))
            .build()
        {
            Ok(client) => client,
            Err(e) => return err(format!("Failed to build HTTP client: {}", e), 1),
        };

        let is_remote = remote_opt.url.as_str().contains("https://");

        let request_body = json!({
            "file_text": file_text,
            "options": remote_args,
        });

        let request = if is_remote {
            request_body
        } else {
            json!({
                "body": request_body.to_string(),
                "headers": {
                    "Content-Type": "application/json",
                    "Authorization": remote_opt.api_key.as_str()
                },
                "httpMethod": "POST",
                "path": "/",
            })
        };

        let response = match client
            .post(remote_opt.url.as_str())
            .header("Authorization", remote_opt.api_key.as_str())
            .json(&request)
            .send()
            .await
        {
            Ok(resp) => resp,
            Err(e) => {
                return err(
                    format!("HTTP request timed out. Status '{}': {}", remote_opt.url, e),
                    1,
                )
            }
        };

        if !response.status().is_success() {
            let status_code = response.status().as_u16() as i32;
            let error_text = response
                .text()
                .await
                .unwrap_or_else(|_| "Unable to read response body".to_string());
            return err(
                format!("HTTP request timed out. {}: {}", status_code, error_text),
                status_code,
            );
        }

        let response_body = match response.text().await {
            Ok(body) => body,
            Err(e) => return err(format!("Failed to read response body: {}", e), 1),
        };

        if is_remote {
            serde_json::from_str(&response_body)
                .unwrap_or_else(|e| err(format!("Failed to parse response body JSON: {}", e), 1))
        } else {
            let response_json: RemoteProverResponseWrapper =
                match serde_json::from_str(&response_body) {
                    Ok(resp) => resp,
                    Err(e) => return err(format!("Failed to read response body: {}", e), 1),
                };

            serde_json::from_str(&response_json.body)
                .unwrap_or_else(|e| err(format!("Failed to parse response body JSON: {}", e), 1))
        }
    }

    pub async fn call_remote_boogie(
        &self,
        boogie_file: &str,
        remote_opt: &RemoteOptions,
        individual_timeout: Option<u64>,
        individual_options: Option<String>,
    ) -> anyhow::Result<BoogieOutput> {
        let remote_args =
            self.options
                .get_boogie_command(boogie_file, individual_options.clone(), true)?;

        if self.options.ci {
            println!("Boogie Execution Params: {}", remote_args.iter().join(" "));
            if individual_timeout.is_some() {
                println!("Individual Timeout: {:?}", individual_timeout.unwrap());
            }
            if individual_options.is_some() {
                println!(
                    "Individual Boogie Options: {:?}",
                    individual_options.unwrap()
                );
            }
        }

        let res = self
            .call_remote(boogie_file, remote_opt, remote_args, individual_timeout)
            .await;
        self.analyze_output(&res.out, &res.err, res.status, true, boogie_file)
    }

    /// Parses a .bpl file and builds the analysis data needed for trace output.
    /// Returns a `BplAnalysis` containing assertion descriptions, procedure info,
    /// and call graphs. Call traces are computed on-the-fly via `format_call_trace`
    /// when the verification entry point is known.
    fn build_bpl_analysis(&self, boogie_file: &str) -> BplAnalysis {
        let empty = BplAnalysis {
            assertions: HashMap::new(),
            procedures: Vec::new(),
            proc_by_name: HashMap::new(),
            reverse_calls: HashMap::new(),
            proc_to_func_name: HashMap::new(),
            loc_strings: HashMap::new(),
            at_markers: Vec::new(),
        };
        let content = match fs::read_to_string(boogie_file) {
            Ok(c) => c,
            Err(_) => return empty,
        };
        let lines: Vec<&str> = content.lines().collect();

        // Phase 1: Parse procedure boundaries, calls, first $at, inline flag,
        // and per-line $at markers.
        let (procedures, at_markers) = Self::parse_bpl_procedures(&lines);

        // Phase 2: Build call graphs.
        let proc_by_name: HashMap<String, usize> = procedures
            .iter()
            .enumerate()
            .map(|(i, p)| (p.name.clone(), i))
            .collect();
        let mut reverse_calls: HashMap<usize, Vec<(usize, Option<(u16, u32, u32)>)>> =
            HashMap::new();
        for (i, proc) in procedures.iter().enumerate() {
            for (callee_name, call_site_at) in &proc.calls {
                if let Some(&callee_idx) = proc_by_name.get(callee_name) {
                    reverse_calls
                        .entry(callee_idx)
                        .or_default()
                        .push((i, *call_site_at));
                }
            }
        }

        // Phase 3: Map each procedure to its Move function name via $at location.
        let proc_to_func_name: HashMap<usize, String> = procedures
            .iter()
            .enumerate()
            .filter_map(|(i, p)| {
                let (file_idx, start, end) = p.first_at?;
                let file_id = self.env.file_idx_to_id(file_idx);
                let loc = Loc::new(file_id, Span::new(start, end));
                let func_env = self.env.get_enclosing_function(&loc)?;
                Some((i, func_env.get_simple_name_string().to_string()))
            })
            .collect();

        // Phase 4: For each assertion, record its description and containing procedure.
        let mut assertions = HashMap::new();
        for (idx, line) in lines.iter().enumerate() {
            if let Some(cap) = BPL_ASSERT_MSG.captures(line) {
                let msg = cap.name("msg").unwrap().as_str();
                let args = cap.name("args").unwrap().as_str();
                let loc_str = self.format_source_loc(args);
                let line_num = idx + 1; // 1-based
                let description = format!("{} ({})", msg, loc_str);

                let containing_proc_idx = procedures
                    .iter()
                    .position(|p| line_num >= p.start_line && line_num <= p.end_line);

                assertions.insert(
                    line_num,
                    AssertInfo {
                        description,
                        containing_proc_idx,
                    },
                );
            }
        }

        // Pre-format all call-site locations so trace formatting doesn't need GlobalEnv.
        let mut loc_strings: HashMap<(u16, u32, u32), String> = HashMap::new();
        for proc in &procedures {
            if let Some(at) = proc.first_at {
                loc_strings
                    .entry(at)
                    .or_insert_with(|| self.format_at_loc(at.0, at.1, at.2));
            }
            for (_, call_site_at) in &proc.calls {
                if let Some(at) = call_site_at {
                    loc_strings
                        .entry(*at)
                        .or_insert_with(|| self.format_at_loc(at.0, at.1, at.2));
                }
            }
        }

        BplAnalysis {
            assertions,
            procedures,
            proc_by_name,
            reverse_calls,
            proc_to_func_name,
            loc_strings,
            at_markers,
        }
    }

    /// Parses procedure declarations from .bpl file lines, extracting boundaries,
    /// call statements, first `$at` annotation, and whether the procedure is inlined.
    /// Also returns a sorted list of per-line `$at` markers across the file.
    fn parse_bpl_procedures(lines: &[&str]) -> (Vec<BplProcInfo>, Vec<(usize, (u16, u32, u32))>) {
        let mut procedures: Vec<BplProcInfo> = Vec::new();
        let mut at_markers: Vec<(usize, (u16, u32, u32))> = Vec::new();
        let mut current_name: Option<String> = None;
        let mut current_start: usize = 0;
        let mut current_calls: Vec<(String, Option<(u16, u32, u32)>)> = Vec::new();
        let mut current_first_at: Option<(u16, u32, u32)> = None;
        let mut current_is_inline = false;
        let mut last_at: Option<(u16, u32, u32)> = None;
        let mut brace_depth: i32 = 0;
        let mut in_body = false;

        for (idx, line) in lines.iter().enumerate() {
            let line_num = idx + 1;

            if let Some(cap) = BPL_PROC_DECL.captures(line) {
                // Finalize previous procedure if it wasn't closed.
                if let Some(name) = current_name.take() {
                    procedures.push(BplProcInfo {
                        name,
                        start_line: current_start,
                        end_line: line_num - 1,
                        calls: std::mem::take(&mut current_calls),
                        first_at: current_first_at.take(),
                        is_inline: current_is_inline,
                    });
                }
                current_name = Some(cap[1].to_string());
                current_start = line_num;
                current_calls = Vec::new();
                current_first_at = None;
                current_is_inline = line.contains("{:inline");
                last_at = None;
                brace_depth = 0;
                in_body = false;
            }

            if current_name.is_some() {
                // Count braces (attributes like {:inline 1} are balanced).
                for ch in line.chars() {
                    match ch {
                        '{' => brace_depth += 1,
                        '}' => brace_depth -= 1,
                        _ => {}
                    }
                }

                if !in_body && brace_depth > 0 {
                    in_body = true;
                }

                if in_body {
                    // Track $at annotations — used both for function name resolution
                    // (first_at) and for call-site locations (last_at before each call).
                    if let Some(cap) = BPL_AT_LOC.captures(line) {
                        if let (Ok(f), Ok(s), Ok(e)) = (
                            cap[1].parse::<u16>(),
                            cap[2].parse::<u32>(),
                            cap[3].parse::<u32>(),
                        ) {
                            last_at = Some((f, s, e));
                            at_markers.push((line_num, (f, s, e)));
                            if current_first_at.is_none() {
                                current_first_at = last_at;
                            }
                        }
                    }

                    // Collect call targets with their call-site $at location.
                    if let Some(cap) = BPL_CALL_STMT.captures(line) {
                        let callee = cap[1].to_string();
                        if !current_calls.iter().any(|(name, _)| name == &callee) {
                            current_calls.push((callee, last_at.take()));
                        }
                    }

                    // Procedure body ended when brace depth returns to 0.
                    if brace_depth == 0 {
                        let name = current_name.take().unwrap();
                        procedures.push(BplProcInfo {
                            name,
                            start_line: current_start,
                            end_line: line_num,
                            calls: std::mem::take(&mut current_calls),
                            first_at: current_first_at.take(),
                            is_inline: current_is_inline,
                        });
                        in_body = false;
                    }
                }
            }
        }

        // Finalize last procedure if file ended without closing brace.
        if let Some(name) = current_name.take() {
            procedures.push(BplProcInfo {
                name,
                start_line: current_start,
                end_line: lines.len(),
                calls: std::mem::take(&mut current_calls),
                first_at: current_first_at.take(),
                is_inline: current_is_inline,
            });
        }

        (procedures, at_markers)
    }

    /// Formats a parsed `$at(file_idx, start, end)` location into a readable string.
    fn format_at_loc(&self, file_idx: u16, start: u32, end: u32) -> String {
        let file_id = self.env.file_idx_to_id(file_idx);
        let loc = Loc::new(file_id, Span::new(start, end));
        loc.display_line_only(self.env).to_string()
    }

    /// Formats a source location from "file_idx,start,end" args into a readable string.
    fn format_source_loc(&self, args: &str) -> String {
        let elems: Vec<&str> = args.split(',').collect();
        if elems.len() == 3 {
            if let (Ok(file_idx), Ok(start), Ok(end)) = (
                elems[0].parse::<u16>(),
                elems[1].parse::<u32>(),
                elems[2].parse::<u32>(),
            ) {
                let file_id = self.env.file_idx_to_id(file_idx);
                let loc = Loc::new(file_id, Span::new(start, end));
                return loc.display_line_only(self.env).to_string();
            }
        }
        "unknown location".to_string()
    }

    /// Calls boogie on the given file. On success, returns a struct representing the analyzed
    /// output of boogie.
    fn call_boogie(
        &self,
        boogie_file: &str,
        individual_timeout: Option<u64>,
        individual_options: Option<String>,
    ) -> anyhow::Result<BoogieOutput> {
        let args =
            self.options
                .get_boogie_command(boogie_file, individual_options.clone(), false)?;

        if self.options.ci {
            println!("Boogie Execution Command: {}", args.iter().join(" "));
            if individual_timeout.is_some() {
                println!("Individual Timeout: {:?}", individual_timeout.unwrap());
            }
            if individual_options.is_some() {
                println!(
                    "Individual Boogie Options: {:?}",
                    individual_options.unwrap()
                );
            }
        }
        info!("running solver");
        debug!("command line: {}", args.iter().join(" "));

        if !self.options.sequential_task {
            return Err(anyhow!(
                "Parallel boogie execution is not supported in the current environment."
            ));
        }

        let timeout =
            Duration::from_secs(individual_timeout.unwrap_or(self.options.vc_timeout as u64));

        let output_res = if self.options.trace {
            let analysis = self.build_bpl_analysis(boogie_file);
            // Reverse map: description -> Vec<(split_n, split_total, call_trace)>
            let loc_to_splits: std::sync::Mutex<
                HashMap<String, Vec<(String, String, Vec<String>)>>,
            > = std::sync::Mutex::new(HashMap::new());
            // Number of extra lines (beyond the main split line) printed for
            // the current split.  Used to erase them before printing the next one.
            let extra_lines = std::sync::atomic::AtomicUsize::new(0);
            let in_split = std::sync::atomic::AtomicBool::new(false);
            // Tracks the Boogie procedure currently being verified, so we can
            // compute call traces relative to the correct entry point.
            let current_verify_proc = std::sync::Mutex::new(String::new());

            // Erase the current split block (main line + any extra lines).
            let erase_split = |extra: usize| {
                // Clear each extra line, then clear the main line.
                for _ in 0..extra {
                    print!("\x1B[2K\x1B[A"); // clear, then move up
                }
                print!("\r\x1B[2K"); // cursor to beginning of line, then clear
            };

            let mut timeouts = Vec::new();
            let mut prev_bpl_line = 0;
            let on_line = |line: &str| {
                let trimmed = line.trim();
                if trimmed.starts_with("Verifying ") {
                    if in_split.load(std::sync::atomic::Ordering::Relaxed) {
                        erase_split(extra_lines.load(std::sync::atomic::Ordering::Relaxed));
                        extra_lines.store(0, std::sync::atomic::Ordering::Relaxed);
                        in_split.store(false, std::sync::atomic::Ordering::Relaxed);
                    }
                    let proc_name = trimmed
                        .trim_start_matches("Verifying ")
                        .trim_end_matches(" ...");
                    if let Ok(mut name) = current_verify_proc.lock() {
                        *name = proc_name.to_string();
                    }
                    println!("    \u{22a2}  {}", proc_name);
                } else if trimmed.contains("finished with") {
                    if in_split.load(std::sync::atomic::Ordering::Relaxed) {
                        erase_split(extra_lines.load(std::sync::atomic::Ordering::Relaxed));
                        extra_lines.store(0, std::sync::atomic::Ordering::Relaxed);
                        in_split.store(false, std::sync::atomic::Ordering::Relaxed);
                    }
                    // Skip "Boogie program verifier finished with N errors" summary
                    if !trimmed.starts_with("Boogie program verifier") {
                        // "finished with N verified, M errors" -> "N verified" or show errors
                        if trimmed.contains("0 errors") {
                            let verified = trimmed.split_whitespace().nth(2).unwrap_or("?");
                            println!("    \u{2705} {} verified", verified);
                        } else {
                            println!("    \u{274c} {}", trimmed);
                        }
                    }
                } else if trimmed.starts_with("--> split #") {
                    // status line
                    if trimmed.ends_with("TimeOut") {
                        if let Some(info) = analysis.assertions.get(&prev_bpl_line) {
                            timeouts.push(info.description.clone())
                        }
                    }
                } else if let Some(cap) = CHECKING_SPLIT.captures(trimmed) {
                    // Erase previous split block before printing the new one.
                    if in_split.load(std::sync::atomic::Ordering::Relaxed) {
                        erase_split(extra_lines.load(std::sync::atomic::Ordering::Relaxed));
                    }
                    extra_lines.store(0, std::sync::atomic::Ordering::Relaxed);
                    in_split.store(true, std::sync::atomic::Ordering::Relaxed);
                    let n = cap.name("n").unwrap().as_str();
                    let total = cap.name("total").unwrap().as_str();
                    let bpl_line: usize = cap.name("line").unwrap().as_str().parse().unwrap_or(0);
                    prev_bpl_line = bpl_line;
                    // Look up the current verification entry point for trace computation.
                    let verify_name = current_verify_proc
                        .lock()
                        .ok()
                        .map(|n| n.clone())
                        .unwrap_or_default();
                    let entry_idx = analysis.proc_by_name.get(verify_name.as_str()).copied();
                    if let Some(info) = analysis.assertions.get(&bpl_line) {
                        let call_trace = info
                            .containing_proc_idx
                            .map(|idx| analysis.format_call_trace(idx, entry_idx))
                            .unwrap_or_default();
                        print!(
                            "\r\x1B[2K    \u{1f4cc} split {}/{}: {}",
                            n, total, info.description
                        );
                        // Skip the entry point (first element) since it's shown
                        // on the "Verifying" line; print each callee on its own line.
                        let steps = if call_trace.len() > 1 {
                            &call_trace[1..]
                        } else {
                            &[]
                        };
                        for step in steps {
                            print!("\n\x1B[2K       \u{2192} {}", step);
                        }
                        extra_lines.store(steps.len(), std::sync::atomic::Ordering::Relaxed);
                        // Record which splits check which source location
                        if let Ok(mut map) = loc_to_splits.lock() {
                            map.entry(info.description.clone()).or_default().push((
                                n.to_string(),
                                total.to_string(),
                                call_trace,
                            ));
                        }
                    } else {
                        print!("\r\x1B[2K    \u{1f4cc} split {}/{}", n, total);
                    }
                    use std::io::Write;
                    let _ = std::io::stdout().flush();
                }
            };
            let res = if self.options.force_timeout {
                runner::run_with_timeout_and_line_callback(&args, timeout, on_line)
            } else {
                runner::run_with_line_callback(&args, on_line)
            };
            // After Boogie finishes, print which splits failed
            if let Ok(ref output) = res {
                for s in timeouts {
                    println!("\u{23f0} Timed out: {}", s);
                }
                let stdout = String::from_utf8_lossy(&output.stdout);
                let failed_locs: Vec<String> = VERIFICATION_DIAG_STARTS
                    .captures_iter(&stdout)
                    .map(|cap| {
                        let args = cap.name("args").unwrap().as_str();
                        let msg = cap.name("msg").unwrap().as_str();
                        format!("{} ({})", msg, self.format_source_loc(args))
                    })
                    .collect();
                if !failed_locs.is_empty() {
                    if let Ok(map) = loc_to_splits.lock() {
                        let mut printed = HashSet::new();
                        for loc_desc in &failed_locs {
                            if let Some(splits) = map.get(loc_desc) {
                                for (n, total, call_trace) in splits {
                                    let key = format!("{}/{}", n, total);
                                    if printed.insert(key) {
                                        println!(
                                            "    \u{274c} split {}/{}: {}",
                                            n, total, loc_desc
                                        );
                                        for step in call_trace.iter().skip(1) {
                                            println!("       \u{2192} {}", step);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            res
        } else if self.options.force_timeout {
            runner::run_with_timeout(&args, timeout)
        } else {
            runner::run(&args)
        };

        let output = match output_res {
            Err(err) => {
                if err.kind() == std::io::ErrorKind::TimedOut {
                    return Ok(BoogieOutput {
                        errors: vec![self.run_error(
                            BoogieErrorKind::Internal,
                            format!(
                                "Boogie execution exceeded hard timeout of {}s",
                                timeout.as_secs(),
                            ),
                        )],
                        all_output: "".to_string(),
                    });
                } else {
                    panic!("cannot execute boogie `{:?}`: {}", args, err)
                }
            }
            Ok(out) => out,
        };

        debug!("analyzing boogie output");
        let out = String::from_utf8_lossy(&output.stdout).to_string();
        let err = String::from_utf8_lossy(&output.stderr).to_string();

        self.analyze_output(
            &out,
            &err,
            output.status.code().unwrap_or(-1),
            false,
            boogie_file,
        )
    }

    /// A failure of the Boogie run itself rather than of a goal in it.
    fn run_error(&self, kind: BoogieErrorKind, message: String) -> BoogieError {
        BoogieError {
            kind,
            loc: self.loc.clone(),
            message: format!("{}: {}", self.target_name, message),
            execution_trace: vec![],
            model: None,
            secondary_labels: vec![],
        }
    }

    fn analyze_output(
        &self,
        out: &str,
        err: &str,
        status: i32,
        is_remote: bool,
        boogie_file: &str,
    ) -> anyhow::Result<BoogieOutput> {
        if out
            .trim()
            .starts_with("Fatal Error: ProverException: Cannot find specified prover")
        {
            return Err(anyhow!(
                "The configured prover `{}` could not be found{}",
                if self.options.use_cvc5 {
                    &self.options.cvc5_exe
                } else {
                    &self.options.z3_exe
                },
                if self.options.use_cvc5 {
                    " (--use-cvc5 is set)"
                } else {
                    ""
                }
            ));
        }
        if status != 0 {
            let error = if !is_remote || out.to_lowercase().contains("http request timed out") {
                self.run_error(
                    BoogieErrorKind::Internal,
                    format!("Boogie error ({}): {}\n\nstderr:\n{}", status, out, err),
                )
            } else {
                self.run_error(
                    BoogieErrorKind::Inconclusive,
                    "cloud verification out of resources/timeout".to_string(),
                )
            };
            return Ok(BoogieOutput {
                errors: vec![error],
                all_output: out.to_owned(),
            });
        }
        if out.trim().starts_with("Unable to monomorphize") {
            return Err(anyhow!("Boogie error: {}\n\nstderr:\n{}", out, err));
        }
        // Boogie output contains the string "errors detected in" whenever parsing,
        // resolution, or type checking errors are discovered.
        if out.contains("errors detected in") {
            return Err(anyhow!(
                "[internal] boogie exited with compilation errors:\n{}",
                out
            ));
        }
        if out.contains("Prover error:") {
            return Err(anyhow!(
                "[internal] boogie exited with prover errors:\n{}",
                out
            ));
        }
        let mut errors = self.extract_verification_errors(&out, boogie_file);
        errors.extend(self.extract_inconclusive_errors(&out));
        errors.extend(self.extract_inconsistency_errors(&out));
        if errors.is_empty() && !CLEAN_SUMMARY.is_match(out) {
            errors.push(self.run_error(
                BoogieErrorKind::Internal,
                format!(
                    "Boogie did not report a clean result: {}\n\nstderr:\n{}",
                    out, err
                ),
            ));
        }

        Ok(BoogieOutput {
            errors,
            all_output: out.to_owned(),
        })
    }

    /// Calls boogie and analyzes output. Returns whether the check failed.
    pub fn call_boogie_and_verify_output(
        &self,
        boogie_file: &str,
        individual_timeout: Option<u64>,
        individual_options: Option<String>,
    ) -> anyhow::Result<bool> {
        let output = self.call_boogie(boogie_file, individual_timeout, individual_options)?;
        self.verify_boogie_output(&output, boogie_file)
    }

    pub async fn call_remote_boogie_and_verify_output(
        &self,
        boogie_file: &str,
        remote_opt: &RemoteOptions,
        individual_timeout: Option<u64>,
        individual_options: Option<String>,
    ) -> anyhow::Result<bool> {
        let output = self
            .call_remote_boogie(
                boogie_file,
                remote_opt,
                individual_timeout,
                individual_options,
            )
            .await?;
        self.verify_boogie_output(&output, boogie_file)
    }

    /// Reports the errors of a run and returns whether there were any. The caller must not
    /// ask the environment instead: it drops a diagnostic equal to one already reported,
    /// so the second of two checks that fail alike would look like a pass.
    pub fn verify_boogie_output(
        &self,
        boogie_output: &BoogieOutput,
        boogie_file: &str,
    ) -> anyhow::Result<bool> {
        let boogie_log_file = self.options.get_boogie_log_file(boogie_file);
        let log_file_existed = std::path::Path::new(&boogie_log_file).exists();
        debug!("writing boogie log to {}", boogie_log_file);
        fs::write(&boogie_log_file, &boogie_output.all_output)?;

        for error in &boogie_output.errors {
            self.add_error(error);
        }

        if !log_file_existed && !self.options.keep_artifacts {
            std::fs::remove_file(boogie_log_file).unwrap_or_default();
        }

        Ok(!boogie_output.errors.is_empty())
    }

    /// Helper to add a boogie error as a codespan Diagnostic.
    fn add_error(&self, error: &BoogieError) {
        // Create the error
        let label = Label::primary(error.loc.file_id(), error.loc.span());
        let mut labels = vec![label];
        for (loc, msg) in &error.secondary_labels {
            labels.push(Label::secondary(loc.file_id(), loc.span()).with_message(msg));
        }
        let mut diag = Diagnostic::error()
            .with_message(error.message.clone())
            .with_labels(labels);

        // Now add trace diagnostics.
        if error.kind.is_from_verification() && !error.execution_trace.is_empty() {
            let mut display = vec![];
            let mut last_loc = self.env.unknown_loc();
            let mut is_last_loc = false;
            let mut abort_in_progress = None;
            let print_loc = |loc: &Loc, last_loc: &mut Loc, display: &mut Vec<String>| {
                let info = if let Some(fun) = self.env.get_enclosing_function(loc) {
                    format!(": {}", fun.get_name().display(self.env.symbol_pool()),)
                } else {
                    "".to_string()
                };
                // Brute-force filter out "at" entries which look alike. This is cheaper than
                // avoiding producing them, because of the step of converting locations to line
                // numbers.
                let display_str = format!("    {}{}", loc.display_line_only(self.env), info);
                if display.is_empty() || display[display.len() - 1] != display_str {
                    display.push(display_str);
                }
                *last_loc = loc.clone();
            };

            let mut subexp_map = BTreeMap::new();
            let mut global_mem_map = BTreeMap::new();
            for entry in &error.execution_trace {
                use TraceEntry::*;
                if abort_in_progress.is_some() && !matches!(entry, Exp(..)) {
                    // Once abort happened, only allow expression traces.
                    continue;
                }
                match entry {
                    AtLocation(loc) => {
                        if loc != &last_loc && !is_last_loc {
                            print_loc(loc, &mut last_loc, &mut display);
                        }
                    }
                    Temporary(fun, idx, ty, value) if error.model.is_some() => {
                        let fun_env = self.env.get_function(*fun);
                        let fun_target = self
                            .targets
                            .get_target(&fun_env, &FunctionVariant::Baseline);
                        if *idx < fun_target.get_local_count() {
                            let var_name = fun_target
                                .get_local_name(*idx)
                                .display(self.env.symbol_pool())
                                .to_string();
                            let var_name =
                                if self.options.stable_test_output && var_name.contains('$') {
                                    // Redact the name.
                                    // TODO(wrwg): There is some non-determinism in how the Move compiler
                                    //   generates temporaries resulting from if-expressions. They also
                                    //   happen with the assert-builtin, which the compilers maps to an if.
                                    //   We should fix those in the Move compiler instead of working around her.
                                    "<redacted>".to_string()
                                } else {
                                    var_name
                                };
                            let pretty = value.pretty_or_raw(
                                self,
                                error.model.as_ref().unwrap(),
                                ty.as_ref()
                                    .unwrap_or_else(|| fun_target.get_local_type(*idx)),
                            );
                            display.extend(self.make_trace_entry(var_name, pretty));
                        }
                    }
                    Result(fun, idx, ty, value) if error.model.is_some() => {
                        let fun_env = self.env.get_function(*fun);
                        let fun_target = self
                            .targets
                            .get_target(&fun_env, &FunctionVariant::Baseline);
                        let n = fun_target.get_return_count();
                        if *idx < n {
                            let var_name = if n > 1 {
                                format!("result_{}", idx.saturating_add(1))
                            } else {
                                "result".to_string()
                            };
                            let pretty = value.pretty_or_raw(
                                self,
                                error.model.as_ref().unwrap(),
                                &ty.as_ref()
                                    .unwrap_or_else(|| fun_target.get_return_type(*idx)),
                            );
                            display.extend(self.make_trace_entry(var_name, pretty));
                        }
                    }
                    Abort(_, value) => {
                        display.push("        ABORTED".to_string());
                        abort_in_progress = Some((last_loc.clone(), value));
                    }
                    Exp(node_id, value) => {
                        let loc = self.env.get_node_loc(*node_id);
                        if loc != last_loc {
                            print_loc(&loc, &mut last_loc, &mut display);
                        }
                        let ty = self.env.get_node_type(*node_id);
                        let value = value.pretty_or_raw(self, error.model.as_ref().unwrap(), &ty);
                        let exp_str = self.get_abbreviated_source(*node_id);
                        display.extend(self.make_trace_entry(exp_str, value));
                    }
                    SubExp(node_id, value) => {
                        let exp_loc = self.env.get_node_loc(*node_id);
                        if error.loc.is_enclosing(&exp_loc) {
                            // This sub-expression trace is related to the error, remember it.
                            // Notice that if a sub-expression with the same denotation appears
                            // twice we take the latest one. This treatment depends on that the
                            // sub-exp instrumentation in model/spec_translator does not decent
                            // in old expressions; rather it displays the old as an atomic value.
                            // Hence we can assume denotational and semantic equivalence.
                            let loc = self.env.get_node_loc(*node_id);
                            let denotation = self.env.get_source(&loc).unwrap_or("??");
                            subexp_map.insert(denotation.to_string(), (*node_id, value.clone()));
                        }
                    }
                    GlobalMem(node_id, ModelValue::List(elems)) => {
                        // The bytecode track_global_memory takes the form
                        // "($Memory_107864 |T@[Int]Bool!val!2| |T@[Int]$1_DiemTimestamp_CurrentTimeMicroseconds!val!0|)"
                        // so the extracted list has three values where elems[2] is the reference to the model
                        // of the corresponding global memory array while elems[1] is the reference to the array to denote
                        // whether the memory exists
                        if elems.len() == 3 {
                            if let ModelValue::Literal(s) = &elems[2] {
                                // Extract the struct name from elems[2]
                                // e.g., $1_DiemTimestamp_CurrentTimeMicroseconds
                                let struct_name_str =
                                    &s[s.find('_').unwrap() + 1..s.find('!').unwrap()];
                                global_mem_map.insert(
                                    struct_name_str.to_string(),
                                    (*node_id, elems[1].clone(), elems[2].clone()),
                                );
                            }
                        }
                    }
                    InfoLine(info_line) => {
                        // information that should be displayed to the user
                        display.push(format!("    {}", info_line));
                    }
                    TraceEntry::Ghost(ty, value_type, value) if error.model.is_some() => {
                        let var_name =
                            format!("ghost<{}>", ty.display(&self.env.get_type_display_ctx()));
                        let pretty = value.pretty_or_raw(
                            self,
                            error.model.as_ref().unwrap(),
                            value_type
                                .as_ref()
                                .unwrap_or(&Type::Primitive(PrimitiveType::Num)),
                        );
                        display.extend(self.make_trace_entry(var_name, pretty));
                    }
                    _ => {}
                }
                is_last_loc = matches!(entry, AtLocation { .. })
            }
            if let Some((abort_loc, value)) = abort_in_progress {
                let code = if let Some(c) = value.extract_i128() {
                    if c == -1 {
                        " with execution failure".to_string()
                    } else {
                        format!(" with code 0x{:X}", c)
                    }
                } else {
                    "".to_string()
                };
                diag = diag.with_labels(vec![Label::secondary(
                    abort_loc.file_id(),
                    abort_loc.span(),
                )
                .with_message(&format!("abort happened here{}", code))]);
            }

            // Inject information about sub-expressions of this failure
            if !subexp_map.is_empty() {
                let mut trace_display = std::mem::take(&mut display);
                display.push("Related Bindings: ".to_string());
                for (denotation, (id, value)) in subexp_map {
                    let ty = self.env.get_node_type(id);
                    let pretty = value.pretty_or_raw(self, error.model.as_ref().unwrap(), &ty);
                    display.extend(self.make_trace_entry(denotation, pretty));
                }
                display.push("Execution Trace:".to_string());
                display.append(&mut trace_display)
            }

            // Inject information about the global memory of the function where this failure happens
            if !global_mem_map.is_empty() {
                let mut trace_display = std::mem::take(&mut display);
                display.push("Related Global Memory: ".to_string());
                // Extract the domain information from the model
                // Each memory slot has a corresponding domain flag
                // Print the slot when the flag is set to true
                let domain_info = extract_domain(error.model.as_ref().unwrap());
                for (struct_name_str, (id, domain_value, mem_value)) in global_mem_map {
                    let ty = self.env.get_node_type(id);
                    let pretty = mem_value
                        .pretty_mem(
                            self,
                            &domain_value,
                            &domain_info,
                            error.model.as_ref().unwrap(),
                            &ty,
                        )
                        .unwrap();
                    display.extend(self.make_mem_entry(struct_name_str, pretty));
                }
                display.append(&mut trace_display)
            }

            diag = diag.with_notes(display);
        }
        self.env.add_diag(diag);
    }

    fn get_abbreviated_source(&self, node_id: NodeId) -> String {
        let loc = self.env.get_node_loc(node_id);
        let res = if let Ok(src) = self.env.get_source(&loc) {
            let src = src.lines().map(|s| s.trim()).join(" ");
            let l = src.len();
            if l > 70 {
                format!("{} ..", &src[0..67])
            } else {
                src
            }
        } else {
            loc.display(self.env).to_string()
        };
        format!("`{}`", res)
    }

    fn make_trace_entry(&self, var_name: String, value: PrettyDoc) -> Vec<String> {
        self.render(
            PrettyDoc::text(var_name)
                .append(PrettyDoc::space())
                .append(PrettyDoc::text("="))
                .append(PrettyDoc::line().append(value).nest(2).group()),
        )
        .lines()
        .map(|s| "        ".to_string() + s)
        .collect()
    }

    fn make_mem_entry(&self, var_name: String, value: PrettyDoc) -> Vec<String> {
        self.render(
            PrettyDoc::text("Resource name: ".to_string() + &var_name)
                .append(PrettyDoc::space())
                .append(PrettyDoc::line().append(PrettyDoc::text("Values: ")))
                .append(PrettyDoc::line().append(value).nest(2).group()),
        )
        .lines()
        .map(|s| "        ".to_string() + s)
        .collect()
    }

    /// Renders the doc.
    fn render(&self, doc: PrettyDoc) -> String {
        let mut lines = vec![];
        doc.render(70, &mut lines).unwrap();
        String::from_utf8_lossy(&lines).to_string()
    }

    /// Extracts verification errors from Boogie output.
    fn extract_verification_errors(&self, out: &str, boogie_file: &str) -> Vec<BoogieError> {
        let mut errors = vec![];
        let mut at = 0;
        // Lazily built: only when we need to enrich a plain trace fallback,
        // and only once per call.
        let mut bpl_analysis: Option<BplAnalysis> = None;
        while let Some(cap) = VERIFICATION_DIAG_STARTS.captures(&out[at..]) {
            let inbetween = out[at..at + cap.get(0).unwrap().start()].trim();
            at = usize::saturating_add(at, cap.get(0).unwrap().end());
            let msg = cap.name("msg").unwrap().as_str();

            // Filter diags that we know and will be processed later (e.g., inconclusive).
            // Other unknown diags will be reported as unexpected boogie output.
            if !inbetween.is_empty()
                && !INCONCLUSIVE_DIAG_STARTS.is_match(inbetween)
                && !INCONSISTENCY_DIAG_STARTS.is_match(inbetween)
                // In trace mode, Boogie's `-traceverify` dumps verbose output (lambda
                // bodies, axioms, etc.) between diagnostic lines. We treat the entire
                // chunk as noise if any known trace-noise pattern appears in it, since
                // enumerating every possible Boogie internal output line is infeasible.
                && !(self.options.trace && BOOGIE_TRACE_NOISE.is_match(inbetween))
            {
                // This is unexpected text and we report it as an internal error
                errors.push(BoogieError {
                    kind: BoogieErrorKind::Internal,
                    loc: self.env.unknown_loc(),
                    message: format!(
                        "unexpected boogie output: `{} ..`",
                        &inbetween[0..inbetween.len().min(70)]
                    ),
                    execution_trace: vec![],
                    model: None,
                    secondary_labels: vec![],
                })
            }

            let args = cap.name("args").unwrap().as_str();
            let loc = self.report_error(self.extract_loc(args), self.env.unknown_loc());
            let plain_trace = self.extract_execution_trace(out, &mut at);
            let mut execution_trace = self.extract_augmented_trace(out, &mut at);
            let mut model = Model::new(self);
            if execution_trace.is_empty() {
                let analysis =
                    bpl_analysis.get_or_insert_with(|| self.build_bpl_analysis(boogie_file));
                execution_trace = self.enrich_plain_trace_fallback(&plain_trace, analysis);
            } else {
                self.extract_model(&mut model, out, &mut at);
            }

            if msg != "expected to fail" {
                // Extract secondary labels embedded as @{(file,start,end):message}
                let (clean_msg, secondary_labels) = self.extract_secondary_labels(msg);
                // Only add this if it is not a negative test. We still needed to parse it.
                errors.push(BoogieError {
                    kind: BoogieErrorKind::Assertion,
                    loc,
                    message: clean_msg,
                    execution_trace,
                    model: if model.is_empty() { None } else { Some(model) },
                    secondary_labels,
                });
            }
        }
        errors
    }

    fn report_error<A>(&self, res: Result<A, ModelParseError>, default: A) -> A {
        match res {
            Ok(a) => a,
            Err(ModelParseError(s)) => {
                warn!("[boogie model] {}", s);
                default
            }
        }
    }

    /// Extracts the model.
    fn extract_model(&self, model: &mut Model, out: &str, at: &mut usize) {
        static MODEL_REGION: LazyLock<Regex> = LazyLock::new(|| {
            Regex::new(r"(?m)^\*\*\* MODEL$(?P<mod>(?s:.)*?^\*\*\* END_MODEL$)").unwrap()
        });

        if let Some(cap) = MODEL_REGION.captures(&out[*at..]) {
            *at = usize::saturating_add(*at, cap.get(0).unwrap().end());

            // Cuts out the state info block which is not used currently.
            let re = Regex::new(r"(?m)\*\*\* STATE(?s:.)*?\*\*\* END_STATE\n").unwrap();
            let remnant = re.replace(cap.name("mod").unwrap().as_str(), "");

            match model.parse(self, remnant.as_ref()) {
                Ok(_) => {}
                Err(parse_error) => {
                    let context_module = self
                        .env
                        .symbol_pool()
                        .string(self.env.get_modules().last().unwrap().get_name().name());
                    warn!(
                        "[boogie model] failed to parse boogie model (module context `{}`): {}",
                        context_module, parse_error.0
                    );
                }
            }
        }
    }

    /// Extracts the plain execution trace. Each entry is
    /// `(bpl_line_opt, formatted_line)` where `bpl_line_opt` is the bpl line
    /// number parsed from the trace entry's `(line,col)` suffix (used for
    /// mapping back to source locations), and `formatted_line` is the raw
    /// `file(line,col): label` form for display fallback.
    fn extract_execution_trace(&self, out: &str, at: &mut usize) -> Vec<(Option<usize>, String)> {
        static TRACE_START: LazyLock<Regex> =
            LazyLock::new(|| Regex::new(r"(?m)^Execution trace:\s*$").unwrap());
        static TRACE_ENTRY: LazyLock<Regex> = LazyLock::new(|| {
            Regex::new(r"^\s+(?P<name>[^(]+)\((?P<args>[^)]*)\): (?P<value>.*)\n").unwrap()
        });
        let mut result = vec![];
        if let Some(m) = TRACE_START.find(&out[*at..]) {
            *at = usize::saturating_add(*at, m.end());
            while let Some(cap) = TRACE_ENTRY.captures(&out[*at..]) {
                *at = usize::saturating_add(*at, cap.get(0).unwrap().end());
                let name = cap.name("name").unwrap().as_str();
                let args = cap.name("args").unwrap().as_str();
                let value = cap.name("value").unwrap().as_str();
                let bpl_line = args
                    .split(',')
                    .next()
                    .and_then(|s| s.trim().parse::<usize>().ok());
                result.push((bpl_line, format!("{}({}): {}", name, args, value)))
            }
        }
        result
    }

    /// Builds a `TraceEntry` list when Boogie did not emit an augmented
    /// execution trace. Maps each plain-trace bpl line to the nearest
    /// preceding `$at` marker in the same procedure (via `BplAnalysis`) and
    /// emits `AtLocation` entries so the diagnostic shows Move source
    /// locations instead of raw bpl line numbers. If nothing resolves, falls
    /// back to the original informational dump.
    fn enrich_plain_trace_fallback(
        &self,
        plain_trace: &[(Option<usize>, String)],
        analysis: &BplAnalysis,
    ) -> Vec<TraceEntry> {
        let mut resolved: Vec<TraceEntry> = Vec::new();
        let mut last_marker: Option<(u16, u32, u32)> = None;
        for (bpl_line, _) in plain_trace {
            let marker = bpl_line.and_then(|l| analysis.resolve_bpl_line(l));
            if let Some(m) = marker {
                if Some(m) == last_marker {
                    continue;
                }
                let file_id = self.env.file_idx_to_id(m.0);
                let loc = Loc::new(file_id, Span::new(m.1, m.2));
                resolved.push(TraceEntry::AtLocation(loc));
                last_marker = Some(m);
            }
        }
        if resolved.is_empty() {
            let dump = plain_trace
                .iter()
                .map(|(_, s)| s.as_str())
                .collect::<Vec<_>>()
                .join("\n");
            vec![TraceEntry::InfoLine(format!(
                "Boogie does not return any augmented executed trace. \
                See the plain trace below:\n{}",
                dump
            ))]
        } else {
            resolved
        }
    }

    /// Extracts augmented execution trace.
    fn extract_augmented_trace(&self, out: &str, at: &mut usize) -> Vec<TraceEntry> {
        static TRACE_START: LazyLock<Regex> =
            LazyLock::new(|| Regex::new(r"(?m)^Augmented execution trace:\s*$").unwrap());
        static TRACE_ENTRY: LazyLock<Regex> = LazyLock::new(|| {
            Regex::new(r"^\s*\$(?P<name>[a-zA-Z_]+)\((?P<args>[^)]*)\)(:(?P<value>.*))?\n").unwrap()
        });
        let mut result = vec![];
        if let Some(m) = TRACE_START.find(&out[*at..]) {
            *at = usize::saturating_add(*at, m.end());
            while let Some(cap) = TRACE_ENTRY.captures(&out[*at..]) {
                *at = usize::saturating_add(*at, cap.get(0).unwrap().end());
                let name = cap.name("name").unwrap().as_str();
                let args = cap.name("args").unwrap().as_str();
                let value = cap.name("value").map(|m| m.as_str());
                match self.extract_augmented_entry(name, args, value) {
                    Ok(entry) => {
                        result.push(entry);
                    }
                    Err(parse_error) => {
                        let context_module = self
                            .env
                            .symbol_pool()
                            .string(self.env.get_modules().last().unwrap().get_name().name());
                        warn!(
                            "[boogie model] failed to parse augmented execution trace (module context `{}`): {}",
                            context_module, parse_error.0
                        );
                    }
                }
            }
        }
        result
    }

    fn extract_augmented_entry(
        &self,
        name: &str,
        args: &str,
        value: Option<&str>,
    ) -> Result<TraceEntry, ModelParseError> {
        if !self.options.debug_trace {
            match name {
                "at" => Ok(TraceEntry::AtLocation(self.extract_loc(args)?)),
                "info" => match value {
                    Some(info_line) => Ok(TraceEntry::InfoLine(info_line.trim().to_string())),
                    None => Ok(TraceEntry::InfoLine("".to_string())),
                },
                "track_local" => {
                    let (fun, idx, ty) = self.extract_fun_and_index(args)?;
                    let value = self.extract_value(value)?;
                    Ok(TraceEntry::Temporary(fun, idx, ty, value))
                }
                "track_ghost" => {
                    let elems = args.split(',').collect_vec();
                    if elems.len() == 2 {
                        Ok(TraceEntry::Ghost(
                            self.extract_type(elems[0])
                                .ok_or(ModelParseError("invalid ghost variable".to_string()))?,
                            self.extract_type(elems[1]),
                            self.extract_value(value)?,
                        ))
                    } else {
                        Err(ModelParseError(
                            "invalid ghost type and value type".to_string(),
                        ))
                    }
                }
                _ => Err(ModelParseError::new(&format!(
                    "unrecognized augmented trace entry `{}`",
                    name
                ))),
            }
        } else {
            match name {
                "at" => Ok(TraceEntry::AtLocation(self.extract_loc(args)?)),
                "track_local" => {
                    let (fun, idx, ty) = self.extract_fun_and_index(args)?;
                    let value = self.extract_value(value)?;
                    Ok(TraceEntry::Temporary(fun, idx, ty, value))
                }
                "track_return" => {
                    let (fun, idx, ty) = self.extract_fun_and_index(args)?;
                    let value = self.extract_value(value)?;
                    Ok(TraceEntry::Result(fun, idx, ty, value))
                }
                "track_abort" => {
                    let fun = self.extract_fun(args)?;
                    let value = self.extract_value(value)?;
                    Ok(TraceEntry::Abort(fun, value))
                }
                "track_exp" => {
                    let node_id = self.extract_node_id(args)?;
                    let value = self.extract_value(value)?;
                    Ok(TraceEntry::Exp(node_id, value))
                }
                "track_exp_sub" => {
                    let node_id = self.extract_node_id(args)?;
                    let value = self.extract_value(value)?;
                    Ok(TraceEntry::SubExp(node_id, value))
                }
                "track_global_mem" => {
                    let node_id = self.extract_node_id(args)?;
                    let value = self.extract_value(value)?;
                    Ok(TraceEntry::GlobalMem(node_id, value))
                }
                "info" => match value {
                    Some(info_line) => Ok(TraceEntry::InfoLine(info_line.trim().to_string())),
                    None => Ok(TraceEntry::InfoLine("".to_string())),
                },
                "track_ghost" => {
                    let elems = args.split(',').collect_vec();
                    if elems.len() == 2 {
                        Ok(TraceEntry::Ghost(
                            self.extract_type(elems[0])
                                .ok_or(ModelParseError("invalid ghost variable".to_string()))?,
                            self.extract_type(elems[1]),
                            self.extract_value(value)?,
                        ))
                    } else {
                        Err(ModelParseError(
                            "invalid ghost type and value type".to_string(),
                        ))
                    }
                }
                _ => Err(ModelParseError::new(&format!(
                    "unrecognized augmented trace entry `{}`",
                    name
                ))),
            }
        }
    }

    fn extract_node_id(&self, args: &str) -> Result<NodeId, ModelParseError> {
        let index = args.parse::<usize>()?;
        self.env
            .index_to_node_id(index)
            .ok_or_else(|| ModelParseError::new("undefined node id"))
    }

    fn extract_loc(&self, args: &str) -> Result<Loc, ModelParseError> {
        let elems = args.split(',').collect_vec();
        if elems.len() == 3 {
            let file_idx = elems[0].parse::<u16>()?;
            let start = elems[1].parse::<u32>()?;
            let end = elems[2].parse::<u32>()?;
            let file_id = self.env.file_idx_to_id(file_idx);
            let loc = Loc::new(file_id, Span::new(start, end));
            Ok(loc)
        } else {
            Err(ModelParseError("invalid location triple".to_string()))
        }
    }

    /// Extracts secondary labels from an error message and returns the cleaned message
    /// and the list of secondary labels. Secondary labels are encoded as
    /// ` @{(file,start,end):message}` suffixes in the error message.
    fn extract_secondary_labels(&self, msg: &str) -> (String, Vec<(Loc, String)>) {
        let mut labels = vec![];
        let clean_msg = SECONDARY_LABEL
            .replace_all(msg, |caps: &regex::Captures| {
                if let (Ok(file_idx), Ok(start), Ok(end)) = (
                    caps["file"].parse::<u16>(),
                    caps["start"].parse::<u32>(),
                    caps["end"].parse::<u32>(),
                ) {
                    let file_id = self.env.file_idx_to_id(file_idx);
                    let loc = Loc::new(file_id, Span::new(start, end));
                    labels.push((loc, caps["msg"].to_string()));
                }
                ""
            })
            .to_string();
        (clean_msg, labels)
    }

    fn extract_fun(&self, args: &str) -> Result<QualifiedId<FunId>, ModelParseError> {
        let elems = args.split(',').collect_vec();
        if elems.len() == 2 {
            let module_idx = elems[0].parse::<usize>()?;
            index_range_check(self.env.get_module_count())(module_idx)?;
            let module_env = self.env.get_module(ModuleId::new(module_idx));
            let fun_idx = elems[1].parse::<u16>()?;
            if let Some(fun_id) =
                module_env.try_get_function_id(FunctionDefinitionIndex::new(fun_idx))
            {
                return Ok(module_env.get_id().qualified(fun_id));
            }
        }
        Err(ModelParseError("invalid function id".to_string()))
    }

    fn extract_fun_and_index(
        &self,
        args: &str,
    ) -> Result<(QualifiedId<FunId>, usize, Option<Type>), ModelParseError> {
        let elems = args.split(',').collect_vec();
        if elems.len() == 4 {
            let fun = self.extract_fun(&elems[0..2].join(","))?;
            let idx = elems[2].parse::<usize>()?;
            let ty = self.extract_type(elems[3]);
            return Ok((fun, idx, ty));
        }
        Err(ModelParseError("invalid function id and index".to_string()))
    }

    fn extract_type(&self, args: &str) -> Option<Type> {
        self.types.get_by_right(args).map(|t| t.clone())
    }

    fn extract_value(&self, value: Option<&str>) -> Result<ModelValue, ModelParseError> {
        let input = value.unwrap_or("");
        if !input.is_empty() {
            let mut parser = ModelParser { input, at: 0 };
            parser.parse_value()
        } else {
            Ok(ModelValue::error())
        }
    }

    /// The VC time limit that actually governed the goal reported at `loc`, and
    /// whether the spec set it.
    ///
    /// This must agree with the `{:timeLimit}` attribute `generate_function_sig`
    /// emits for the procedure, which is `get_spec_timeout(fn)` falling back to
    /// the global `vc_timeout` -- so both read the same source, and neither
    /// applies `adjust_timeout` (the attribute is written unadjusted).
    fn governing_vc_timeout(&self, loc: &Loc) -> (u64, bool) {
        if let Some(timeout) = self.spec_timeout {
            return (timeout, true);
        }
        // A module-level file carries several procedures and is verified with no
        // file-level limit, so resolve the failing one from its source location.
        if let Some(func_env) = self.env.get_enclosing_function(loc) {
            if let Some(timeout) = self.targets.get_spec_timeout(&func_env.get_qualified_id()) {
                return (*timeout, true);
            }
        }
        (self.options.vc_timeout as u64, false)
    }

    /// Extracts errors for goals the solver did not decide (timeout, crash, ...).
    fn extract_inconclusive_errors(&self, out: &str) -> Vec<BoogieError> {
        INCONCLUSIVE_DIAG_STARTS
            .captures_iter(out)
            .filter_map(|cap| {
                let str = cap.name("str").unwrap().as_str();
                if str.contains("$verify_inconsistency") {
                    // Masks the timeout from the negative test for the inconsistency checking, and
                    // skips the error report of this instance.
                    None
                } else {
                    let line = cap.name("line").unwrap().as_str();
                    let col = cap.name("col").unwrap().as_str();
                    let msg = cap.get(0).unwrap().as_str();
                    let loc = self
                        .get_loc_from_pos(make_position(line, col))
                        .unwrap_or_else(|| self.env.unknown_loc());
                    let message = if msg.contains("out of memory")
                        || msg.contains("solver exception")
                    {
                        "the solver died or ran out of memory before it finished".to_string()
                    } else if msg.contains("out of resource") || msg.contains("timed out") {
                        let (timeout, from_spec) = self.governing_vc_timeout(&loc);
                        if from_spec {
                            format!(
                                "verification out of resources/timeout (limit {}s, from this spec's #[spec(timeout = {})])",
                                timeout, timeout
                            )
                        } else {
                            format!(
                                "verification out of resources/timeout (limit {}s, from the global --timeout; this spec sets no #[spec(timeout = N)])",
                                timeout
                            )
                        }
                    } else {
                        "verification inconclusive".to_string()
                    };
                    Some(BoogieError {
                        kind: BoogieErrorKind::Inconclusive,
                        loc,
                        message,
                        execution_trace: vec![],
                        model: None,
                        secondary_labels: vec![],
                    })
                }
            })
            .collect_vec()
    }

    /// Extracts inconsistency errors.
    fn extract_inconsistency_errors(&self, out: &str) -> Vec<BoogieError> {
        INCONSISTENCY_DIAG_STARTS
            .captures_iter(out)
            .map(|cap| {
                let args = cap.name("args").unwrap().as_str();
                let loc = self.report_error(self.extract_loc(args), self.env.unknown_loc());
                BoogieError {
                    kind: BoogieErrorKind::Inconsistency,
                    loc,
                    message: "there is an inconsistent assumption in the function, which may allow any post-condition (including false) to be proven".to_string(),
                    execution_trace: vec![],
                    model: None,
                    secondary_labels: vec![],
                }
            })
            .collect_vec()
    }

    /// Gets the code byte index and source location (if available) from a target line/column
    /// position.
    fn get_loc_from_pos(&self, pos: Location) -> Option<Loc> {
        let index = self
            .writer
            .get_output_byte_index(pos.line, pos.column)
            .unwrap_or(ByteIndex(0));
        self.writer.get_source_location(index)
    }
}

/// Creates a position (line/column pair) from strings which are known to consist only of digits.
fn make_position(line_str: &str, col_str: &str) -> Location {
    // This will crash on overflow.
    let mut line = line_str.parse::<u32>().unwrap();
    let col = col_str.parse::<u32>().unwrap();
    if line > 0 {
        line = u32::saturating_sub(line, 1);
    }
    Location::new(LineIndex(line), ColumnIndex(col))
}

fn deduct_table_name(map_key: &str) -> Option<String> {
    // The generic representation of map keys is `|T@[Int]<X>!val!0` where `<X>` is the
    // vector element type.
    let i = map_key.find(']')?;
    let j = map_key.find('!')?;
    let suffix = &map_key[i + 1..j];
    Some(format!("Select__T@[Int]{}_", suffix))
}

fn deduct_update_table_name(map_key: &str) -> Option<String> {
    let i = map_key.find(']')?;
    let j = map_key.find('!')?;
    let suffix = &map_key[i + 1..j];
    Some(format!("Store__T@[Int]{}_", suffix))
}

/// Transpose the domain map in the model by aggregating values in it by the key into a standalone map
fn create_domain_map(
    model_map: &BTreeMap<ModelValue, ModelValue>,
    update_map_opt: Option<&BTreeMap<ModelValue, ModelValue>>,
) -> Option<(
    BTreeMap<ModelValue, BTreeMap<usize, bool>>,
    Option<ModelValue>,
    bool,
)> {
    let mut map: BTreeMap<ModelValue, BTreeMap<usize, bool>> = BTreeMap::new();

    let mut default_domain = None;

    let mut insert_map = |elems: &Vec<ModelValue>, val: &ModelValue| -> Option<()> {
        map.entry(elems[0].clone()).or_default();
        map.get_mut(&elems[0])
            .unwrap()
            .insert(elems[1].extract_number()?, extract_bool(val)?);
        Some(())
    };

    // Each entry in model_map takes the form:
    // key: |T@[Int]Bool!val!3| 153
    // value: true
    // elems[1] is the index of the array
    // value represents whether the memory indexed by elems[1] exists
    let mut default = false;
    for (key, value) in model_map {
        if let ModelValue::List(elems) = key {
            if elems.len() == 2 {
                insert_map(elems, value);
            }
        } else if let ModelValue::Literal(_) = key {
            default = extract_bool(value)?;
        }
    }

    // Each entry in update_map takes the form:
    // |T@[Int]Bool!val!2| 0 true -> |T@[Int]Bool!val!3|
    // else -> |T@[Int]Bool!val!3|
    if let Some(update_map) = update_map_opt {
        for (key, value) in update_map {
            if let ModelValue::List(elems) = key {
                if elems.len() == 3 {
                    insert_map(elems, &elems[2]);
                }
            } else {
                default_domain = Some(value.clone());
            }
        }
    }

    // map: mapping from memory slot to the domain flag
    // default_domain: used when the slot is not in the domain map, extracted from the update_map
    // default: default value in the domain map
    Some((map, default_domain, default))
}

/// Extract domain from the model
fn extract_domain(
    model: &Model,
) -> Option<(
    BTreeMap<ModelValue, BTreeMap<usize, bool>>,
    Option<ModelValue>,
    bool,
)> {
    let domain_table_name = "]Bool!".to_string();

    // Retrieve the domain map in the model
    let domain_map = model
        .vars
        .get(&ModelValue::literal(&deduct_table_name(
            &domain_table_name,
        )?))?
        .extract_map()?;

    // Retrieve update of the domain map in the model
    let domain_update_map_opt = model
        .vars
        .get(&ModelValue::literal(&deduct_update_table_name(
            &domain_table_name,
        )?))
        .and_then(|update_map| update_map.extract_map());

    create_domain_map(domain_map, domain_update_map_opt)
}

/// extract boolean value from ModelValue
fn extract_bool(value: &ModelValue) -> Option<bool> {
    let bool_value = value.extract_literal()?;
    if bool_value == "true" {
        Some(true)
    } else if bool_value == "false" {
        Some(false)
    } else {
        None
    }
}

// -----------------------------------------------
// # Boogie Model Analysis

/// Represents a boogie model.
#[derive(Debug)]
pub struct Model {
    vars: BTreeMap<ModelValue, ModelValue>,
    vector_theory: VectorTheory,
}

impl Model {
    /// Create a new model.
    fn new(wrapper: &BoogieWrapper<'_>) -> Self {
        Model {
            vars: Default::default(),
            vector_theory: wrapper.options.vector_theory,
        }
    }

    fn is_empty(&self) -> bool {
        self.vars.is_empty()
    }

    /// Parses the given string into a model. The string is expected to end with MODULE_END_MARKER.
    fn parse(&mut self, _wrapper: &BoogieWrapper<'_>, input: &str) -> Result<(), ModelParseError> {
        let mut model_parser = ModelParser { input, at: 0 };
        model_parser
            .parse_map()
            .and_then(|m| {
                model_parser.expect(MODEL_END_MARKER)?;
                Ok(m)
            })
            .and_then(|m| match m {
                ModelValue::Map(vars) => {
                    self.vars.extend(vars);
                    Ok(())
                }
                _ => Err(ModelParseError("expected ModelValue::Map".to_string())),
            })
    }
}

/// Represents a model value.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum ModelValue {
    Literal(String),
    List(Vec<ModelValue>),
    Map(BTreeMap<ModelValue, ModelValue>),
}

/// Represents a spare representation of a model value vector.
#[derive(Debug)]
pub struct ModelValueVector {
    /// The size of the vector.
    size: usize,
    /// Those indices 0..size which have a value appear here.
    values: BTreeMap<usize, ModelValue>,
    /// Others in this range have assigned this value.
    default: ModelValue,
}

#[derive(Debug)]
pub struct ModelValueTable {
    /// The known keys. This might be more than we know a value for.
    keys: BTreeSet<usize>,
    /// The known value assignments
    values: BTreeMap<usize, ModelValue>,
    /// Whether the table is open, i.e. has more entries than the model determined.
    open: bool,
}

impl ModelValue {
    /// Makes a literal from a str.
    fn literal(s: &str) -> ModelValue {
        ModelValue::Literal(s.to_string())
    }

    // Makes an error value.
    fn error() -> ModelValue {
        ModelValue::List(vec![ModelValue::literal("Error")])
    }

    /// Extracts a vector from its representation.
    ///
    /// If the representation uses arrays it is defined by `(Vec* map_key size)`. The function
    /// follows indirections in the model. We find the array map at `Select_[$int]$Value`.
    /// This has e.g. the form
    /// ```model
    ///   Select_[$int]$Value -> {
    ///      |T@[Int]Value!val!1| 0 -> (Integer 2)
    ///      |T@[Int]Value!val!1| 22 -> (Integer 2)
    ///      else -> (Integer 0)
    ///    }
    /// ```
    /// If the value array is represented by a sequence instead, there are no indirections.
    /// It has the form
    /// ```(seq.++ (seq.unit (Integer 0)) (seq.unit (Integer 1)))```
    /// or
    /// ```(as seq.empty (Seq T@$Value))```
    /// depending on whether it is an empty or nonempty sequence, respectively.
    fn extract_vector(&self, model: &Model, _elem_ty: &Type) -> Option<ModelValueVector> {
        if matches!(model.vector_theory, VectorTheory::SmtSeq) {
            // Implementation of vectors using sequences
            let mut values = BTreeMap::new();
            if let Some(elems) = self.extract_list("as") {
                if elems.is_empty() {
                    return None;
                }
            } else if let Some(elem) = self.extract_seq_unit() {
                values.insert(0, elem);
            } else if let Some(elems) = self.extract_list("seq.++") {
                for (i, e) in elems.iter().enumerate() {
                    values.insert(i, e.extract_seq_unit()?);
                }
            } else {
                return None;
            };
            Some(ModelValueVector {
                size: values.len(),
                values,
                default: ModelValue::error(),
            })
        } else {
            // Implementation of vectors using arrays
            let args = self.extract_list_ctor_prefix("Vec_")?;
            if args.len() != 2 {
                return None;
            }
            let size = args[1].extract_number()?;
            let map_key = &args[0];
            let value_array_map = model
                .vars
                .get(&ModelValue::literal(&deduct_table_name(
                    map_key.extract_literal()?,
                )?))?
                .extract_map()?;
            let mut values = BTreeMap::new();
            let mut default = ModelValue::error();
            for (key, value) in value_array_map {
                if let ModelValue::List(elems) = key {
                    if elems.len() == 2 && &elems[0] == map_key {
                        if let Some(idx) = elems[1].extract_number() {
                            values.insert(idx, value.clone());
                        }
                    }
                } else if key == &ModelValue::literal("else") {
                    default = value.clone();
                }
            }
            Some(ModelValueVector {
                size,
                values,
                default,
            })
        }
    }

    /// Extracts a table from a model value.
    fn extract_table(
        &self,
        model: &Model,
        _key_ty: &Type,
        _val_ty: &Type,
    ) -> Option<ModelValueTable> {
        let args = self.extract_list_ctor_prefix("Table_")?;
        if args.len() != 3 {
            return None;
        }
        let (val_map, _val_default) = args[0].extract_select_int_map(model)?;
        let (dom_map, dom_default) = args[1].extract_select_int_map(model)?;
        let size = args[2].extract_number()?;
        let key_exists_by_default = extract_bool(&dom_default).unwrap_or(false);
        let mut keys = BTreeSet::new();
        let mut values = BTreeMap::new();
        for (key, exists) in dom_map {
            if extract_bool(&exists).unwrap_or(false) {
                keys.insert(key);
            }
        }
        for (key, value) in val_map {
            if key_exists_by_default {
                keys.insert(key);
            }
            if keys.contains(&key) {
                values.insert(key, value);
            }
        }
        let open = values.len() < size;
        Some(ModelValueTable { keys, values, open })
    }

    /// Extract memory content from the model
    fn extract_mem_vector(
        &self,
        model: &Model,
        domain: &ModelValue,
        domain_info_opt: &Option<(
            BTreeMap<ModelValue, BTreeMap<usize, bool>>,
            Option<ModelValue>,
            bool,
        )>,
    ) -> Option<ModelValueVector> {
        let mut size = 0;
        let domain_info = (*domain_info_opt).as_ref()?;
        let domain_idx_map = &domain_info.0;
        let default_domain_model_opt = &domain_info.1;
        let default_domain_flag = domain_info.2;

        let value_array_map = model
            .vars
            .get(&ModelValue::literal(&deduct_table_name(
                self.extract_literal()?,
            )?))?
            .extract_map()?;

        // In the model, the Store_ represents the update of that map
        let value_update_map_opt = model
            .vars
            .get(&ModelValue::literal(&deduct_update_table_name(
                self.extract_literal()?,
            )?))
            .and_then(|update_map| update_map.extract_map());

        let mut domain_exists_map_opt = domain_idx_map.get(domain);
        if domain_exists_map_opt.is_none() {
            if let Some(default_domain_model) = default_domain_model_opt {
                domain_exists_map_opt = domain_idx_map.get(default_domain_model);
            }
        }

        let mut values = BTreeMap::new();
        let mut default = ModelValue::error();

        let mut insert_values = |elem_opt: &ModelValue, new_value: &ModelValue| {
            if let Some(idx) = elem_opt.extract_number() {
                if let Some(domain_exists_map) = domain_exists_map_opt {
                    let mut flag = default_domain_flag;
                    if let Some(domain_exists_value) = domain_exists_map.get(&idx) {
                        flag = *domain_exists_value;
                    }
                    if flag {
                        // Only print the memory locations in the domain
                        values.insert(idx, new_value.clone());
                        size += 1;
                    }
                }
            }
        };

        // Each entry in value_array_map takes the form:
        // key: |T@[Int]$1_Bug7_BallotCounter!val!0| 0
        // value: ($1_Bug7_BallotCounter 18446744073709522257)
        // elems[1] is index to represent the instance of the memory
        for (key, value) in value_array_map {
            if let ModelValue::List(elems) = key {
                if elems.len() == 2 && &elems[0] == self {
                    insert_values(&elems[1], value);
                }
            } else if key == &ModelValue::literal("else") {
                // Currently, we assume existence of default memory locations print out the value.
                if default_domain_flag {
                    default = value.clone();
                }
            }
        }

        // Traverse the update map to obtain the updated value
        if let Some(value_update_map) = value_update_map_opt {
            for up_k in value_update_map.keys() {
                if let ModelValue::List(elems) = up_k {
                    // We only consider the case
                    // Where elems has three elements: Array symbol, position, updated value
                    if elems.len() == 3 && &elems[0] == self {
                        insert_values(&elems[1], &elems[2]);
                    }
                }
            }
        }

        Some(ModelValueVector {
            size,
            values,
            default,
        })
    }

    fn extract_seq_unit(&self) -> Option<ModelValue> {
        self.extract_list("seq.unit").and_then(|elems| {
            if elems.is_empty() {
                None
            } else {
                Some(elems[0].clone())
            }
        })
    }

    /// Extracts a $Select map with self the variable in the model.
    fn extract_select_int_map(
        &self,
        model: &Model,
    ) -> Option<(BTreeMap<usize, ModelValue>, ModelValue)> {
        let map = model
            .vars
            .get(&ModelValue::literal(&deduct_table_name(
                self.extract_literal()?,
            )?))?
            .extract_map()?;
        let mut values = BTreeMap::new();
        let mut default = Self::error();
        for (key, value) in map {
            if let ModelValue::List(elems) = key {
                if elems.len() == 2 && &elems[0] == self {
                    if let Some(idx) = elems[1].extract_number() {
                        values.insert(idx, value.clone());
                    }
                }
            } else if key == &ModelValue::literal("else") {
                default = value.clone();
            }
        }
        Some((values, default))
    }

    /// Extract a reverse mapping of values encoded by integers.
    fn extract_encoding_map(&self) -> Option<BTreeMap<usize, ModelValue>> {
        let mut res = BTreeMap::new();
        for (key, val) in self.extract_map()? {
            if key != &ModelValue::literal("else") {
                res.insert(val.extract_number()?, key.clone());
            }
        }
        Some(res)
    }

    fn extract_map(&self) -> Option<&BTreeMap<ModelValue, ModelValue>> {
        if let ModelValue::Map(map) = self {
            Some(map)
        } else {
            None
        }
    }

    /// Extract the arguments of a list of the form `(<ctor> element...)`.
    fn extract_list(&self, ctor: &str) -> Option<&[ModelValue]> {
        if let ModelValue::List(elems) = self {
            if !elems.is_empty() && elems[0] == ModelValue::literal(ctor) {
                return Some(&elems[1..]);
            }
        }
        None
    }

    /// Extract the arguments of a list of the form `(<ctor> element...)`.
    fn extract_list_ctor_prefix(&self, ctor_prefix: &str) -> Option<&[ModelValue]> {
        if let ModelValue::List(elems) = self {
            if !elems.is_empty() && elems[0].extract_literal()?.starts_with(ctor_prefix) {
                return Some(&elems[1..]);
            }
        }
        None
    }

    /// Extract a $Value box value.
    fn extract_box(&self) -> &ModelValue {
        if let ModelValue::List(elems) = self {
            if elems.len() == 2 {
                return &elems[1];
            }
        }
        self
    }

    /// Extract a number from a literal.
    fn extract_number(&self) -> Option<usize> {
        if let Ok(n) = self.extract_literal()?.parse::<usize>() {
            Some(n)
        } else {
            None
        }
    }

    fn extract_integer(&self) -> Option<BigInt> {
        if let Some(values) = self.extract_list("-") {
            if values.len() == 1 {
                Some(-values[0].extract_integer()?)
            } else {
                None
            }
        } else {
            self.extract_literal()?.parse().ok()
        }
    }

    fn extract_real(&self) -> Option<String> {
        if let Some(values) = self.extract_list("/") {
            if values.len() == 2 {
                let num = values[0].extract_literal()?;
                let denom = values[1].extract_literal()?;
                Some(format!("{}/{}", num, denom))
            } else {
                None
            }
        } else {
            self.extract_literal().map(|s| s.clone())
        }
    }

    /// Extract a i128 from a literal.
    fn extract_i128(&self) -> Option<i128> {
        if let Some(value) = self.extract_list("-").and_then(|values| {
            if values.len() == 1 {
                values[0].extract_i128().map(i128::saturating_neg)
            } else {
                None
            }
        }) {
            Some(value)
        } else if let Ok(n) = self.extract_literal()?.parse::<i128>() {
            Some(n)
        } else {
            None
        }
    }

    /// Extract a literal.
    fn extract_literal(&self) -> Option<&String> {
        if let ModelValue::Literal(s) = self {
            Some(s)
        } else {
            None
        }
    }

    /// Pretty prints the given model value which has given type. If printing fails, falls
    /// back to print the debug value.
    pub fn pretty_or_raw(&self, wrapper: &BoogieWrapper, model: &Model, ty: &Type) -> PrettyDoc {
        if wrapper.options.stable_test_output {
            return PrettyDoc::text("<redacted>");
        }
        self.pretty(wrapper, model, ty).unwrap_or_else(|| {
            // Print the raw debug value.
            PrettyDoc::text(format!("<? {:?}>", self))
        })
    }

    /// Pretty prints the given model value which has given type.
    pub fn pretty(&self, wrapper: &BoogieWrapper, model: &Model, ty: &Type) -> Option<PrettyDoc> {
        if self.extract_list("Error").is_some() {
            // This is an undefined value
            return Some(PrettyDoc::text("<undef>"));
        }
        match ty {
            Type::Primitive(PrimitiveType::U8) => Some(PrettyDoc::text(format!(
                "{}u8",
                self.extract_literal().and_then(|s| s.parse::<u8>().ok())?
            ))),
            Type::Primitive(PrimitiveType::U16) => Some(PrettyDoc::text(format!(
                "{}u16",
                self.extract_literal().and_then(|s| s.parse::<u16>().ok())?
            ))),
            Type::Primitive(PrimitiveType::U32) => Some(PrettyDoc::text(format!(
                "{}u32",
                self.extract_literal().and_then(|s| s.parse::<u32>().ok())?
            ))),
            Type::Primitive(PrimitiveType::U64) => Some(PrettyDoc::text(format!(
                "{}u64",
                self.extract_literal().and_then(|s| s.parse::<u64>().ok())?
            ))),
            Type::Primitive(PrimitiveType::U128) => Some(PrettyDoc::text(format!(
                "{}u128",
                self.extract_literal()
                    .and_then(|s| s.parse::<u128>().ok())?
            ))),
            Type::Primitive(PrimitiveType::U256) => Some(PrettyDoc::text(format!(
                "{}u256",
                self.extract_literal()
                    .and_then(|s| s.parse::<BigUint>().ok())?
            ))),
            Type::Primitive(PrimitiveType::Num) => {
                Some(PrettyDoc::text(format!("{}", self.extract_integer()?)))
            }
            Type::Primitive(PrimitiveType::Bool) => Some(PrettyDoc::text(
                self.extract_literal()
                    .and_then(|s| s.parse::<bool>().ok())?
                    .to_string(),
            )),
            Type::Primitive(PrimitiveType::Address) => {
                let addr = BigInt::parse_bytes(&self.extract_literal()?.clone().into_bytes(), 10)?;
                Some(PrettyDoc::text(format!("0x{}", &addr.to_str_radix(16))))
            }
            Type::Primitive(PrimitiveType::Signer) => {
                let l = self.extract_list("$signer")?;
                let addr = BigInt::parse_bytes(&l[0].extract_literal()?.clone().into_bytes(), 10)?;
                Some(PrettyDoc::text(format!(
                    "signer{{0x{}}}",
                    &addr.to_str_radix(16)
                )))
            }
            Type::Vector(param) => self.pretty_vector(wrapper, model, param),
            Type::Datatype(module_id, struct_id, params) => {
                match wrapper
                    .env
                    .get_struct_or_enum_qid(module_id.qualified(*struct_id))
                {
                    StructOrEnumEnv::Struct(struct_env) => {
                        if struct_env.is_native()
                            && struct_env.get_full_name_str() == "integer::Integer"
                        {
                            Some(PrettyDoc::text(format!("{}", self.extract_integer()?)))
                        } else if struct_env.is_native()
                            && struct_env.get_full_name_str() == "real::Real"
                        {
                            Some(PrettyDoc::text(format!("{}", self.extract_real()?)))
                        } else {
                            self.pretty_struct(wrapper, model, &struct_env, params)
                        }
                    }
                    StructOrEnumEnv::Enum(enum_env) => {
                        self.pretty_enum(wrapper, model, &enum_env, params)
                    }
                }
            }
            Type::Reference(_, bt) => {
                Some(PrettyDoc::text("&").append(self.pretty(wrapper, model, bt)?))
            }
            Type::TypeParameter(_) => {
                // The value of a generic cannot be easily displayed because we do not know the
                // actual type unless we parse it out from the model (via the type value parameter)
                // and convert into a Type. However, since the value is parametric and cannot
                // effect the verification outcome, we may not have much need for seeing it.
                None
            }
            Type::Primitive(PrimitiveType::Range) | Type::Primitive(PrimitiveType::EventStore) => {
                unreachable!("unexpected type in ModelValue::pretty: {:?}", ty)
            }
            Type::Tuple(_)
            | Type::Fun(_, _)
            | Type::TypeDomain(_)
            | Type::ResourceDomain(_, _, _)
            | Type::Error
            | Type::Var(_) => None,
        }
    }

    /// Pretty prints the body of a struct or vector, enclosed in braces.
    pub fn pretty_vec_or_struct_body(entries: Vec<PrettyDoc>) -> PrettyDoc {
        PrettyDoc::text("{")
            .append(
                PrettyDoc::line_()
                    .append(PrettyDoc::intersperse(
                        entries,
                        PrettyDoc::text(",").append(PrettyDoc::line()),
                    ))
                    .nest(2)
                    .group(),
            )
            .append(PrettyDoc::text("}"))
    }

    /// Pretty prints a vector.
    pub fn pretty_vector(
        &self,
        wrapper: &BoogieWrapper,
        model: &Model,
        param: &Type,
    ) -> Option<PrettyDoc> {
        let values = self.extract_vector(model, param)?;
        let mut entries = vec![];
        let mut next = 0;
        let mut sparse = false;
        for idx in values.values.keys().sorted() {
            if *idx >= values.size {
                // outside of domain, ignore.
                continue;
            }
            let mut p = values
                .values
                .get(idx)?
                .extract_box()
                .pretty_or_raw(wrapper, model, param);
            if *idx > next {
                p = PrettyDoc::text(format!("{}: ", idx)).append(p);
                sparse = true;
            }
            next = usize::saturating_add(*idx, 1);
            entries.push(p);
        }
        if next < values.size || sparse {
            let default = values
                .default
                .extract_box()
                .pretty(wrapper, model, param)
                .unwrap_or_else(|| PrettyDoc::text("undef"));
            entries.insert(0, PrettyDoc::text(format!("(size): {}", values.size)));
            entries.push(PrettyDoc::text("default: ").append(default));
        }
        Some(PrettyDoc::text("vector").append(Self::pretty_vec_or_struct_body(entries)))
    }

    /// Pretty prints a struct.
    pub fn pretty_struct(
        &self,
        wrapper: &BoogieWrapper,
        model: &Model,
        struct_env: &StructEnv,
        inst: &[Type],
    ) -> Option<PrettyDoc> {
        let entries = if struct_env.is_native() {
            let mut rep = self.extract_literal()?.to_string();
            if rep.starts_with("T@") {
                if let Some(i) = rep.rfind('!') {
                    rep = format!("#{}", &rep[i + 1..])
                }
            }
            vec![PrettyDoc::text(rep)]
        } else {
            let struct_name = &boogie_struct_name(struct_env, inst);
            let struct_name_prefix = boogie_struct_name_prefix(struct_env);
            let values = self
                .extract_list(struct_name)
                // It appears sometimes keys are represented witout, sometimes with enclosing
                // bars?
                .or_else(|| self.extract_list(&format!("|{}|", struct_name)))
                // if the instantiated type constructor is not an exact match,
                // check if the type constructor without type parameters is a
                // prefix. This can happen in a function with type parameters
                // that are instantiated. The type instances are not recovered,
                // so the fields of the struct with parametric types are displayed
                // in debug format.
                .or_else(|| self.extract_list_ctor_prefix(&struct_name_prefix))
                // like before, check with '|' as well
                .or_else(|| self.extract_list_ctor_prefix(&format!("|{}", struct_name_prefix)))?;
            struct_env
                .get_fields()
                .enumerate()
                .map(|(i, f)| {
                    let ty = f.get_type().instantiate(inst);
                    let default = ModelValue::error();
                    let v = values.get(i).unwrap_or(&default);
                    let vp = v.pretty_or_raw(wrapper, model, &ty);
                    PrettyDoc::text(format!(
                        "{}",
                        f.get_name().display(struct_env.symbol_pool())
                    ))
                    .append(PrettyDoc::text(" ="))
                    .append(PrettyDoc::line().append(vp).nest(2).group())
                })
                .collect_vec()
        };
        Some(
            PrettyDoc::text(format!(
                "{}.{}",
                struct_env
                    .module_env
                    .get_name()
                    .name()
                    .display(struct_env.symbol_pool()),
                struct_env.get_name().display(struct_env.symbol_pool())
            ))
            .append(Self::pretty_vec_or_struct_body(entries)),
        )
    }

    /// Pretty prints an enum.
    pub fn pretty_enum(
        &self,
        wrapper: &BoogieWrapper,
        model: &Model,
        enum_env: &EnumEnv,
        inst: &[Type],
    ) -> Option<PrettyDoc> {
        let enum_name = &boogie_enum_name(enum_env, inst);
        let enum_name_prefix = boogie_enum_name_prefix(enum_env);
        let values = self
            .extract_list(enum_name)
            // It appears sometimes keys are represented witout, sometimes with enclosing
            // bars?
            .or_else(|| self.extract_list(&format!("|{}|", enum_name)))
            // if the instantiated type constructor is not an exact match,
            // check if the type constructor without type parameters is a
            // prefix. This can happen in a function with type parameters
            // that are instantiated. The type instances are not recovered,
            // so the fields of the struct with parametric types are displayed
            // in debug format.
            .or_else(|| self.extract_list_ctor_prefix(&enum_name_prefix))
            // like before, check with '|' as well
            .or_else(|| self.extract_list_ctor_prefix(&format!("|{}", enum_name_prefix)))?;
        let variant_index = values.last()?.extract_number()?;
        let variants = enum_env.get_variants().collect_vec();
        let variant_env = variants.get(variant_index)?;
        let entries = variant_env
            .get_fields()
            .enumerate()
            .map(|(i, f)| {
                let ty = f.get_type().instantiate(inst);
                let default = ModelValue::error();
                let v = values.get(i).unwrap_or(&default);
                let vp = v.pretty_or_raw(wrapper, model, &ty);
                PrettyDoc::text(format!("{}", f.get_name().display(enum_env.symbol_pool())))
                    .append(PrettyDoc::text(" ="))
                    .append(PrettyDoc::line().append(vp).nest(2).group())
            })
            .collect_vec();
        Some(
            PrettyDoc::text(variant_env.get_full_name_str())
                .append(Self::pretty_vec_or_struct_body(entries)),
        )
    }

    /// Pretty prints a table.
    pub fn pretty_table(
        &self,
        wrapper: &BoogieWrapper,
        model: &Model,
        key_ty: &Type,
        val_ty: &Type,
    ) -> Option<PrettyDoc> {
        // Compute the encoding map. Table keys are encoded as ints, and this finds the
        // function table of $EncodeKey and turns into a map from int to encoded ModelValue.
        let encoding_key = format!(
            "$EncodeKey{}",
            boogie_inst_suffix(wrapper.env, &[key_ty.clone()])
        );
        let encoding_map = model
            .vars
            .get(&ModelValue::literal(&encoding_key))?
            .extract_encoding_map()?;
        // Build the entries to display
        let ModelValueTable { keys, values, open } = self.extract_table(model, key_ty, val_ty)?;
        let mut entries = vec![];
        for key in keys {
            let key_rep = if let Some(k) = encoding_map.get(&key) {
                k.pretty_or_raw(wrapper, model, key_ty)
            } else {
                PrettyDoc::text("?")
            };
            let val_rep = if let Some(val) = values.get(&key) {
                val.pretty_or_raw(wrapper, model, val_ty)
            } else {
                PrettyDoc::text("?")
            };
            entries.push(key_rep.append(PrettyDoc::text(": ")).append(val_rep))
        }
        if open {
            // Append a marker to indicate this table is open ended.
            entries.push(PrettyDoc::text(".."));
        }
        Some(PrettyDoc::text("Table").append(Self::pretty_vec_or_struct_body(entries)))
    }

    /// Pretty prints the global memory
    pub fn pretty_mem(
        &self,
        wrapper: &BoogieWrapper,
        domain: &ModelValue,
        domain_info_opt: &Option<(
            BTreeMap<ModelValue, BTreeMap<usize, bool>>,
            Option<ModelValue>,
            bool,
        )>,
        model: &Model,
        param: &Type,
    ) -> Option<PrettyDoc> {
        let values = self.extract_mem_vector(model, domain, domain_info_opt)?;
        let mut entries = vec![];
        for idx in values.values.keys().sorted() {
            let mut p = values.values.get(idx)?.pretty_or_raw(wrapper, model, param);
            p = PrettyDoc::text(format!("Address({}): ", idx)).append(p);
            entries.push(p);
        }
        let default = if values.default == ModelValue::error() {
            PrettyDoc::text("empty")
        } else {
            values
                .default
                .pretty(wrapper, model, param)
                .unwrap_or_else(|| PrettyDoc::text("undef"))
        };
        entries.push(PrettyDoc::text("Default: ").append(default));
        Some(Self::pretty_vec_or_struct_body(entries))
    }
}

/// Represents parser for a boogie model.
struct ModelParser<'s> {
    input: &'s str,
    at: usize,
}

/// Represents error resulting from model parsing.
struct ModelParseError(String);

impl ModelParseError {
    fn new(s: &str) -> Self {
        ModelParseError(s.to_string())
    }
}

impl From<ParseIntError> for ModelParseError {
    fn from(_: ParseIntError) -> Self {
        Self::new("invalid integer")
    }
}

const MODEL_END_MARKER: &str = "*** END_MODEL";

impl<'s> ModelParser<'s> {
    fn skip_space(&mut self) {
        while self.input[self.at..].starts_with(|ch| [' ', '\r', '\n', '\t'].contains(&ch)) {
            self.at = usize::saturating_add(self.at, 1);
        }
    }

    fn looking_at(&mut self, s: &str) -> bool {
        self.skip_space();
        self.input[self.at..].starts_with(s)
    }

    fn looking_at_eol(&mut self) -> bool {
        while self.input[self.at..].starts_with(|ch| [' ', '\r', '\t'].contains(&ch)) {
            self.at = usize::saturating_add(self.at, 1);
        }
        self.input[self.at..].starts_with('\n')
    }

    fn looking_at_then_consume(&mut self, s: &str) -> bool {
        if self.looking_at(s) {
            self.at = usize::saturating_add(self.at, s.len());
            true
        } else {
            false
        }
    }

    fn expect(&mut self, s: &str) -> Result<(), ModelParseError> {
        self.skip_space();
        if self.input[self.at..].starts_with(s) {
            self.at = usize::saturating_add(self.at, s.len());
            Ok(())
        } else {
            let end = std::cmp::min(usize::saturating_add(self.at, 80), self.input.len());
            Err(ModelParseError(format!(
                "expected `{}` (at `{}...`)",
                s,
                &self.input[self.at..end]
            )))
        }
    }

    fn parse_map(&mut self) -> Result<ModelValue, ModelParseError> {
        let mut map = BTreeMap::new();
        while !self.looking_at("}") && !self.looking_at(MODEL_END_MARKER) {
            let key = self.parse_key()?;
            self.expect("->")?;
            if self.looking_at_eol() {
                // Entry without a value, skip
                continue;
            }
            let value = if self.looking_at_then_consume("{") {
                let value = self.parse_map()?;
                self.expect("}")?;
                value
            } else {
                self.parse_value()?
            };
            map.insert(key, value);
        }
        Ok(ModelValue::Map(map))
    }

    fn parse_key(&mut self) -> Result<ModelValue, ModelParseError> {
        let mut comps = vec![];
        while !self.looking_at("->") && self.at < self.input.len() {
            let value = self.parse_value()?;
            comps.push(value);
        }
        if comps.is_empty() {
            Err(ModelParseError(
                "expected at least one component of a key".to_string(),
            ))
        } else if comps.len() == 1 {
            Ok(comps.pop().unwrap())
        } else {
            Ok(ModelValue::List(comps))
        }
    }

    fn parse_value(&mut self) -> Result<ModelValue, ModelParseError> {
        if self.looking_at_then_consume("(") {
            let mut comps = vec![];
            while !self.looking_at_then_consume(")") {
                let value = self.parse_value()?;
                comps.push(value);
            }
            Ok(ModelValue::List(comps))
        } else {
            // We do not know the exact lexis, so take everything until next space or ).
            self.skip_space();
            let start = self.at;
            while self.at < self.input.len()
                && !self.input[self.at..]
                    .starts_with(|ch| [')', ' ', '\r', '\n', '\t'].contains(&ch))
            {
                self.at = usize::saturating_add(self.at, 1);
            }
            Ok(ModelValue::Literal(self.input[start..self.at].to_string()))
        }
    }
}

fn index_range_check(max: usize) -> impl FnOnce(usize) -> Result<usize, ModelParseError> {
    move |idx: usize| -> Result<usize, ModelParseError> {
        if idx < max {
            Ok(idx)
        } else {
            Err(ModelParseError::new(&format!(
                "invalid debug track info: index out of range (upper bound {}, got {})",
                max, idx
            )))
        }
    }
}
