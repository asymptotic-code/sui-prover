//! A spec that a package writes in an `extend module` of a dependency's module is that
//! package's spec, and is verified with it.

use codespan_reporting::term::termcolor::Buffer;
use move_compiler::{editions::Flavor, shared::known_attributes::ModeAttribute};
use move_package::BuildConfig as MoveBuildConfig;
use move_prover_boogie_backend::generator::run_move_prover_with_model;
use move_prover_boogie_backend::generator_options::Options;
use move_stackless_bytecode::attr_query::SPEC_MODE;
use std::fs;
use std::path::Path;
use sui_prover::build_model::move_model_for_package_legacy_unlocked;

const DEPENDENCY: &str = r#"module base::counter {
    public fun bump(x: u64): u64 {
        x
    }

    public fun keep(x: u64): u64 {
        x
    }
}

module base::counter_specs {
    #[mode(spec)]
    use base::counter;

    #[mode(spec), ext(spec(prove, target = base::counter::keep))]
    fun dependency_spec(x: u64): u64 {
        counter::keep(x)
    }
}
"#;

const EXTENSION: &str = r#"#[test_only]
extend module base::counter_specs {
    use prover::prover::ensures;

    #[mode(spec), ext(spec(prove, target = base::counter::bump))]
    fun extension_spec(x: u64): u64 {
        let result = counter::bump(x);
        ensures(result != x);
        result
    }

    #[ext(pure)]
    fun extension_helper(x: u64): u64 {
        x + 1
    }
}
"#;

fn write_package(dir: &Path, manifest: String, source: &str) {
    fs::create_dir_all(dir.join("sources")).unwrap();
    fs::write(dir.join("Move.toml"), manifest).unwrap();
    fs::write(dir.join("sources/m.move"), source).unwrap();
}

/// Runs the prover on a package that holds nothing but the extension. Returns its verdict with
/// the diagnostics, and the procedures Boogie is asked to verify, one line each.
fn run_on_extension(configure: impl FnOnce(&mut Options)) -> (Result<String, String>, String) {
    let temp = tempfile::tempdir().unwrap();
    let prover_package = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../packages/sui-prover")
        .canonicalize()
        .unwrap()
        .display()
        .to_string()
        .replace('\\', "/");
    write_package(
        &temp.path().join("base"),
        format!(
            r#"[package]
name = "Base"
edition = "2024.beta"

[dependencies]
SuiProver = {{ local = "{prover_package}", override = true }}

[addresses]
base = "0x42"
"#
        ),
        DEPENDENCY,
    );
    let root = temp.path().join("root");
    write_package(
        &root,
        format!(
            r#"[package]
name = "Root"
edition = "2024.alpha"

[dependencies]
Base = {{ local = "../base" }}
SuiProver = {{ local = "{prover_package}", override = true }}
"#
        ),
        EXTENSION,
    );

    let mut config = MoveBuildConfig::default();
    config.default_flavor = Some(Flavor::Sui);
    config.modes = vec![ModeAttribute::VERIFY_ONLY.into(), SPEC_MODE.into()];
    config.skip_fetch_latest_git_deps = true;
    let model = move_model_for_package_legacy_unlocked(config, &root).unwrap();

    let mut options = Options::default();
    options.backend.sequential_task = true;
    let output = temp.path().join("output");
    fs::create_dir(&output).unwrap();
    options.output_path = output.display().to_string();
    configure(&mut options);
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

    let mut verified = String::new();
    for entry in fs::read_dir(&output).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_some_and(|extension| extension == "bpl") {
            let content = fs::read_to_string(&path).unwrap();
            for line in content.lines().filter(|line| line.contains("$verify(")) {
                let file = path.file_name().unwrap().to_string_lossy();
                verified.push_str(&format!("{file}: {line}\n"));
            }
        }
    }
    (
        result.map_err(|err| format!("{err}\n{diagnostics}")),
        verified,
    )
}

/// Writes the Boogie files and starts nothing.
#[test]
fn an_extension_is_verified_with_the_package_that_wrote_it() {
    let (result, verified) = run_on_extension(|options| {
        options.prover.generate_only = true;
        options.backend.boogie_exe = String::new();
        options.backend.z3_exe = String::new();
    });
    assert_eq!(result.unwrap(), "Verification successful");
    for expected in [
        "counter_specs__extension_spec_Check.bpl: procedure {:timeLimit 40} $42_counter_bump$verify(",
        "funs_abort_check.bpl: procedure {:timeLimit 40} $42_counter_specs_extension_helper$no_abort_check$verify(",
    ] {
        assert!(verified.contains(expected), "missing `{expected}` in:\n{verified}");
    }
    assert!(
        !verified.contains("counter_keep"),
        "the dependency's own spec is not this package's to verify:\n{verified}"
    );
}

#[test]
fn a_false_ensures_in_an_extension_fails_with_boogie() {
    let (result, _) = run_on_extension(|_| {});
    let error = result.expect_err("the extension's ensures is false");
    assert!(error.contains("ensures does not hold"), "{error}");
}
