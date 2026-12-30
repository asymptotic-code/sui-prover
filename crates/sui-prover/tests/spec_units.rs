use codespan_reporting::term::termcolor::Buffer;
use move_compiler::{editions::Flavor, shared::known_attributes::ModeAttribute};
use move_model::model::GlobalEnv;
use move_package::BuildConfig as MoveBuildConfig;
use move_prover_boogie_backend::boogie_backend::bytecode_translator::AssertsMode;
use move_prover_boogie_backend::generator::{baseline_bytecode, generate_function_bpls};
use move_prover_boogie_backend::generator_options::Options;
use move_stackless_bytecode::attr_query::SPEC_MODE;
use move_stackless_bytecode::package_targets::{PackageTargets, SpecBackend};
use std::fs;
use sui_prover::build_model::move_model_for_package_legacy_unlocked;

const SOURCE: &str = r#"module spec_units::example;

use prover::prover::{asserts, ensures, invariant, requires};

public fun scaled(x: u8, n: u64): u64 {
    let wide = (x as u64);
    let mut total = 0;
    let mut i = 0;
    invariant!(|| {
        ensures(i <= n);
        ensures(total == i * wide);
    });
    while (i < n) {
        total = total + wide;
        i = i + 1;
    };
    total
}

public fun checked(x: u64): u8 {
    assert!(x < 200, 7);
    (scaled((x as u8), 1) as u8)
}

#[mode(spec), ext(spec(prove, target = spec_units::example::scaled))]
fun scaled_spec(x: u8, n: u64): u64 {
    requires(n < 1000);
    let result = scaled(x, n);
    ensures(result == (x as u64) * n);
    result
}

#[mode(spec), ext(spec(prove, target = spec_units::example::checked))]
fun checked_spec(x: u64): u8 {
    asserts(x < 200);
    let result = checked(x);
    ensures((result as u64) == x);
    result
}
"#;

fn model(temp: &tempfile::TempDir) -> GlobalEnv {
    let prover_package = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("packages/sui-prover")
        .display()
        .to_string()
        .replace('\\', "/");
    fs::write(
        temp.path().join("Move.toml"),
        format!(
            r#"[package]
name = "spec-units-test"
edition = "2024.beta"

[dependencies]
SuiProver = {{ local = "{prover_package}", override = true }}

[addresses]
spec_units = "0x42"
"#,
        ),
    )
    .unwrap();
    fs::create_dir(temp.path().join("sources")).unwrap();
    fs::write(temp.path().join("sources/example.move"), SOURCE).unwrap();

    let mut config = MoveBuildConfig::default();
    config.default_flavor = Some(Flavor::Sui);
    config.modes = vec![ModeAttribute::VERIFY_ONLY.into(), SPEC_MODE.into()];
    config.skip_fetch_latest_git_deps = true;
    let model = move_model_for_package_legacy_unlocked(config, temp.path()).unwrap();
    assert!(!model.has_errors());
    model
}

/// A spec's units are written one after another from one transformation. Each must be the text
/// it would be if it were written alone, from a transformation nothing has read before it.
#[test]
fn a_specs_units_do_not_depend_on_the_ones_written_before_them() {
    let temp = tempfile::tempdir().unwrap();
    let env = model(&temp);
    let mut options = Options::default();
    let output = temp.path().join("output");
    fs::create_dir(&output).unwrap();
    options.output_path = output.display().to_string();
    options.prover.skip_spec_no_abort = true;
    options.backend.no_verify = true;

    let targets = PackageTargets::new(&env, options.filter.clone(), true, None)
        .select_backend(SpecBackend::Boogie);
    let baseline = baseline_bytecode(&env);
    let units = |qid, modes: &[AssertsMode]| -> Vec<(String, String)> {
        let mut errors = Buffer::no_color();
        generate_function_bpls(&env, &options, &mut errors, &targets, &baseline, qid, modes)
            .unwrap_or_else(|err| panic!("{err}\n{}", String::from_utf8_lossy(errors.as_slice())))
            .into_iter()
            .map(|unit| {
                let text = unit.code_writer.process_result(|text| text.to_string());
                (unit.file_name, text)
            })
            .collect()
    };

    let modes = [
        AssertsMode::Check,
        AssertsMode::Assume,
        AssertsMode::SpecNoAbortCheck,
    ];
    assert_eq!(targets.target_specs().len(), 2);
    for qid in targets.target_specs() {
        let together = units(qid, &modes);
        let alone: Vec<_> = modes.iter().flat_map(|mode| units(qid, &[*mode])).collect();
        assert_eq!(together.len(), 3);
        assert!(together == alone, "{} differs", together[0].0);
    }
}
