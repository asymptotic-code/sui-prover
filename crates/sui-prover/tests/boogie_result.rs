//! What the prover makes of the way a Boogie process ends. A shell script stands in for
//! Boogie and z3, so these tests start no solver.
#![cfg(unix)]

use codespan_reporting::{diagnostic::Severity, term::termcolor::Buffer};
use move_compiler::{editions::Flavor, shared::known_attributes::ModeAttribute};
use move_model::{code_writer::CodeWriter, model::GlobalEnv};
use move_package::BuildConfig as MoveBuildConfig;
use move_prover_boogie_backend::generator::{run_move_prover_with_model, verify_boogie};
use move_prover_boogie_backend::generator_options::Options;
use move_stackless_bytecode::attr_query::SPEC_MODE;
use move_stackless_bytecode::function_target_pipeline::{
    FunctionHolderTarget, FunctionTargetsHolder,
};
use move_stackless_bytecode::package_targets::PackageTargets;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use sui_prover::build_model::move_model_for_package_legacy_unlocked;
use tempfile::TempDir;

const SOURCE: &str = r#"module boogie_result::m;

public fun target(x: u64): u64 {
    x
}

#[mode(spec), ext(spec(prove, target = boogie_result::m::target))]
fun target_spec(x: u64): u64 {
    target(x)
}
"#;

const CLEAN: &str = r"printf '\nBoogie program verifier finished with 0 errors\n'";
const TIMEOUT_SECONDS: usize = 3;

fn install_stub(dir: &Path, on_check: &str, on_assume: &str) -> String {
    let path = dir.join("stub");
    fs::write(
        &path,
        format!(
            r#"#!/bin/sh
for arg in "$@"; do
    case "$arg" in
    *version) echo "version 99.0.0"; exit 0 ;;
    *.bpl) unit=$arg ;;
    esac
done
case "$unit" in
*_Check.bpl) {on_check} ;;
*_Assume.bpl) {on_assume} ;;
*) {CLEAN} ;;
esac
"#
        ),
    )
    .unwrap();
    fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).unwrap();
    path.display().to_string()
}

/// A package with one spec, whose `_Check` and `_Assume` runs of Boogie end as given.
fn package(on_check: &str, on_assume: &str) -> (TempDir, GlobalEnv, Options) {
    let temp = tempfile::tempdir().unwrap();
    let prover_package = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../packages/sui-prover")
        .canonicalize()
        .unwrap();
    fs::write(
        temp.path().join("Move.toml"),
        format!(
            r#"[package]
name = "boogie-result-test"
edition = "2024.beta"

[dependencies]
SuiProver = {{ local = "{}", override = true }}

[addresses]
boogie_result = "0x42"
"#,
            prover_package.display()
        ),
    )
    .unwrap();
    fs::create_dir(temp.path().join("sources")).unwrap();
    fs::write(temp.path().join("sources/m.move"), SOURCE).unwrap();

    let mut config = MoveBuildConfig::default();
    config.default_flavor = Some(Flavor::Sui);
    config.modes = vec![ModeAttribute::VERIFY_ONLY.into(), SPEC_MODE.into()];
    config.skip_fetch_latest_git_deps = true;
    let model = move_model_for_package_legacy_unlocked(config, temp.path()).unwrap();

    let stub = install_stub(temp.path(), on_check, on_assume);
    let mut options = Options::default();
    options.backend.boogie_exe = stub.clone();
    options.backend.z3_exe = stub;
    options.backend.cvc5_exe = String::new();
    options.backend.sequential_task = true;
    options.backend.force_timeout = true;
    options.backend.vc_timeout = TIMEOUT_SECONDS;
    options.output_path = temp.path().join("output").display().to_string();
    (temp, model, options)
}

fn verify(on_check: &str, on_assume: &str) -> Result<String, String> {
    let (_temp, model, options) = package(on_check, on_assume);
    let mut errors = Buffer::no_color();
    let result = tokio::runtime::Runtime::new()
        .unwrap()
        .block_on(run_move_prover_with_model(
            &model,
            &mut errors,
            options,
            None,
        ));
    let diagnostics = String::from_utf8_lossy(errors.as_slice()).to_string();
    result.map_err(|err| format!("{err}\n{diagnostics}"))
}

fn assert_fails_with(result: Result<String, String>, expected: &[&str]) {
    let error = result.expect_err("the run must not be a pass");
    for text in expected {
        assert!(error.contains(text), "missing `{text}` in:\n{error}");
    }
}

#[test]
fn clean_summaries_verify() {
    assert_eq!(verify(CLEAN, CLEAN).unwrap(), "Verification successful");
    let counted = r"printf '\nBoogie program verifier finished with 2 verified, 0 errors\n'";
    assert_eq!(verify(counted, counted).unwrap(), "Verification successful");
}

#[test]
fn a_killed_assume_check_fails_a_run_whose_check_passed() {
    assert_fails_with(
        verify(CLEAN, "sleep 60"),
        &[
            "exiting with verification errors",
            "m::target_spec_Assume: Boogie execution exceeded hard timeout of 3s",
        ],
    );
}

#[test]
fn every_killed_check_is_reported() {
    assert_fails_with(
        verify("sleep 60", "sleep 60"),
        &[
            "m::target_spec_Check: Boogie execution exceeded hard timeout of 3s",
            "m::target_spec_Assume: Boogie execution exceeded hard timeout of 3s",
        ],
    );
}

#[test]
fn the_second_of_two_checks_that_fail_alike_is_a_failure_too() {
    let timed_out = r"printf 'm.bpl(1,1): Error: Verification of f timed out after 3 seconds\n\nBoogie program verifier finished with 0 errors, 1 time out\n'";
    let (_temp, model, options) = package(timed_out, timed_out);
    fs::create_dir(&options.output_path).unwrap();
    let package_targets = PackageTargets::new(&model, Default::default(), true, None);
    let targets = FunctionTargetsHolder::new(
        options.prover.clone(),
        &package_targets,
        FunctionHolderTarget::All,
    );
    let mut diagnostics = 0;
    for name in ["m::f_Check", "m::f_Assume"] {
        let failed = tokio::runtime::Runtime::new()
            .unwrap()
            .block_on(verify_boogie(
                &model,
                &options,
                &targets,
                CodeWriter::new(model.internal_loc()),
                Default::default(),
                name.to_string(),
                None,
                None,
                None,
                model.internal_loc(),
            ))
            .unwrap();
        assert!(failed, "{name} timed out");
        diagnostics += model.error_count();
        model.report_diag(&mut Buffer::no_color(), Severity::Error);
    }
    assert_eq!(diagnostics, 1, "the two timeouts are one diagnostic");
}

#[test]
fn a_boogie_that_dies_is_not_a_pass() {
    assert_fails_with(
        verify(CLEAN, "kill -9 $$"),
        &["target_spec_Assume: Boogie error (-1)"],
    );
}

#[test]
fn a_run_without_a_summary_is_not_a_pass() {
    for output in [
        ":",
        "echo 'Coalescing blocks...'",
        "echo 'm.bpl(1,1): Error: Call cycle detected among functions: f, g'",
        "echo 'Error opening file \"m.bpl\": denied'",
    ] {
        assert_fails_with(
            verify(CLEAN, output),
            &["target_spec_Assume: Boogie did not report a clean result"],
        );
    }
}

#[test]
fn a_summary_that_counts_an_unreadable_failure_is_not_a_pass() {
    assert_fails_with(
        verify(
            CLEAN,
            r"printf 'm.bpl(1,1): Error: a precondition could not be proved\n\nBoogie program verifier finished with 1 error\n'",
        ),
        &[
            "target_spec_Assume: Boogie did not report a clean result",
            "a precondition could not be proved",
        ],
    );
}

#[test]
fn a_solver_that_dies_is_not_a_pass() {
    for (message, count) in [
        ("encountered solver exception", "solver exceptions"),
        ("out of memory", "out of memory"),
    ] {
        assert_fails_with(
            verify(
                CLEAN,
                &format!(
                    r"printf 'm.bpl(1,1): Error: Verification {message} (f)\n\nBoogie program verifier finished with 0 errors, 1 {count}\n'"
                ),
            ),
            &["the solver died or ran out of memory before it finished"],
        );
    }
}
