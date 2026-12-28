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

const COUNTER: &str = r#"module base::counter {
    public fun bump(x: u64): u64 {
        x
    }

    public fun keep(x: u64): u64 {
        x
    }
}
"#;

const COUNTER_SPECS: &str = r#"module base::counter_specs {
    #[mode(spec)]
    use base::counter;

    #[mode(spec), ext(spec(prove, target = base::counter::keep))]
    fun dependency_spec(x: u64): u64 {
        counter::keep(x)
    }
}
"#;

/// The spec is false. The helper never aborts, which takes Boogie to see: a helper with nothing
/// in it that can abort gets no check, and one that does abort ends the run before the spec.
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
        if (x > 1) {
            x - 1
        } else {
            0
        }
    }
}
"#;

fn write_package(dir: &Path, manifest: String, sources: &[&str]) {
    fs::create_dir_all(dir.join("sources")).unwrap();
    fs::write(dir.join("Move.toml"), manifest).unwrap();
    for (i, source) in sources.iter().enumerate() {
        fs::write(dir.join(format!("sources/m{i}.move")), source).unwrap();
    }
}

fn run_on_extension(
    dependency: &str,
    extension: &str,
    configure: impl FnOnce(&mut Options),
) -> (Result<String, String>, String) {
    run_in("root", &[dependency], extension, configure)
}

/// Runs the prover on a package that holds nothing but `extension`, in the directory
/// `root_dir` beside the dependency's `base`. Returns its verdict with the diagnostics, and
/// the procedures Boogie is asked to verify, one line each.
fn run_in(
    root_dir: &str,
    dependency: &[&str],
    extension: &str,
    configure: impl FnOnce(&mut Options),
) -> (Result<String, String>, String) {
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
edition = "2024.alpha"

[dependencies]
SuiProver = {{ local = "{prover_package}", override = true }}

[addresses]
base = "0x42"
"#
        ),
        dependency,
    );
    let root = temp.path().join(root_dir);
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
        &[extension],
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
fn generate_only(options: &mut Options) {
    options.prover.generate_only = true;
    options.backend.boogie_exe = String::new();
    options.backend.z3_exe = String::new();
}

#[test]
fn an_extension_is_verified_with_the_package_that_wrote_it() {
    let (result, verified) = run_on_extension(
        &format!("{COUNTER}\n{COUNTER_SPECS}"),
        EXTENSION,
        generate_only,
    );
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
fn an_extension_is_verified_when_the_dependency_holds_the_same_file() {
    let dependency = format!("{COUNTER}\n{COUNTER_SPECS}");
    // The compiler reads files in path order: one directory sorts before `base`, one after.
    for root_dir in ["app", "root"] {
        let (result, verified) = run_in(
            root_dir,
            &[dependency.as_str(), EXTENSION],
            EXTENSION,
            generate_only,
        );
        assert_eq!(result.unwrap(), "Verification successful");
        assert!(
            verified.contains("counter_specs__extension_spec_Check.bpl"),
            "not verified from `{root_dir}`:\n{verified}"
        );
        assert!(!verified.contains("counter_keep"), "{verified}");
    }
}

/// An extension of one of the prover's own spec modules, with specs for `bump`.
fn extend_prover_module(specs: &[&str]) -> String {
    let specs: String = specs
        .iter()
        .map(|name| {
            format!(
                r#"
    #[mode(spec), ext(spec(prove, target = 0x42::counter::bump))]
    fun {name}(x: u64): u64 {{
        0x42::counter::bump(x)
    }}
"#
            )
        })
        .collect();
    format!("#[test_only]\nextend module specs::object_spec {{{specs}}}\n")
}

#[test]
fn the_only_spec_is_in_an_extension_of_a_prover_module() {
    let extension = extend_prover_module(&["only_spec"]);
    let (result, verified) = run_on_extension(COUNTER, &extension, generate_only);
    assert_eq!(result.unwrap(), "Verification successful");
    assert!(
        verified.contains("object_spec__only_spec_Check.bpl"),
        "{verified}"
    );
}

#[test]
fn two_specs_for_one_function_in_an_extension_of_a_prover_module() {
    let extension = extend_prover_module(&["first_spec", "second_spec"]);
    let (result, _) = run_on_extension(COUNTER, &extension, generate_only);
    let error = result.expect_err("one of the two would be dropped");
    assert!(error.contains("Duplicate target function: bump"), "{error}");
}

#[test]
fn a_false_ensures_in_an_extension_fails_with_boogie() {
    let (result, _) = run_on_extension(&format!("{COUNTER}\n{COUNTER_SPECS}"), EXTENSION, |_| {});
    let error = result.expect_err("the extension's ensures is false");
    assert!(error.contains("ensures does not hold"), "{error}");
}
