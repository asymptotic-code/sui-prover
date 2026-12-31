use move_stackless_bytecode::target_filter::TargetFilterOptions;
use std::panic;
use std::path::{Path, PathBuf};
use sui_prover::lean::{execute, LeanConfig, LeanGenerationMode};
use sui_prover::prove::{BuildConfig, TestConfig};
use tempfile::TempDir;

static PROCESS_CWD_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

fn test_build_config() -> BuildConfig {
    BuildConfig {
        skip_fetch_latest_git_deps: true,
        ..BuildConfig::default()
    }
}

fn lock_process_cwd() -> std::sync::MutexGuard<'static, ()> {
    PROCESS_CWD_LOCK
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
}

/// The Move packages the tests below generate from: `tests/lean_packages/`.
fn get_local_packages_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("lean_packages")
}

// ---------------------------------------------------------------------------
// End-to-end tests
// ---------------------------------------------------------------------------

#[test]
fn include_all_analysis_preserves_declared_ghost_globals() {
    let result = std::thread::Builder::new()
        .name("include-all-ghost-global".to_string())
        .stack_size(64 * 1024 * 1024)
        .spawn(run_include_all_analysis_preserves_declared_ghost_globals)
        .expect("spawn ghost-global regression thread")
        .join();
    if let Err(error) = result {
        panic::resume_unwind(error);
    }
}

fn run_include_all_analysis_preserves_declared_ghost_globals() {
    let _cwd = lock_process_cwd();
    let source_pkg = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("lean_packages")
        .join("playground");
    let temp = TempDir::new().expect("tempdir");
    let pkg = temp.path().join("playground-ghost-global");
    copy_move_package_fixture(&source_pkg, &pkg);
    std::fs::write(
        pkg.join("sources/ghost_global.move"),
        r#"module playground::ghost_global;

use prover::ghost;
use prover::prover::ensures;

public struct GhostKey {}

public fun observed(): u64 { 7 }

#[spec(prove, target = playground::ghost_global::observed)]
fun observed_spec(): u64 {
    ghost::declare_global<GhostKey, bool>();
    let flag = *ghost::global<GhostKey, bool>();
    let result = observed();
    ensures(result == 7 && (flag || !flag));
    result
}
"#,
    )
    .expect("write ghost-global fixture");

    let general_config = LeanConfig {
        keep_temp: false,
        generate_only: true,
        verbose: false,
        dump_bytecode: false,
        stats: false,
        ci: true,
        build_olean_seed: None,
        generation_mode: LeanGenerationMode::All,
        include_all: true,
        strict: true,
        audit_proofs: false,
        audit_existing: false,
        audit_strict_statements: false,
        audit_clean_room: false,
        clean_room_generation: false,
        generation_cache_only: false,
        dump_ir: None,
        dump_ir_stages: None,
        dump_ir_function: None,
    };
    let out = temp.path().join("ghost-global-output");

    let result = tokio::runtime::Runtime::new().unwrap().block_on(execute(
        Some(&pkg),
        general_config,
        test_build_config(),
        TargetFilterOptions::default(),
        TestConfig::default(),
        Some(&out),
    ));
    if let Err(error) = result {
        // The fixture deliberately copies only authored Move inputs, not the
        // Sui dependency's handwritten Lean native overlays. Reaching this
        // render-time boundary proves the include-all analysis and every IR
        // invariant completed; any earlier analysis failure remains fatal.
        let message = format!("{error:#}");
        assert!(
            message.contains("MissingNativesFile"),
            "declared spec ghost global must survive analysis initialization: {message}"
        );
    }
}

/// Copy only authored Move inputs so proof generation cannot mutate the fixture.
fn copy_move_package_fixture(source: &Path, destination: &Path) {
    let sources = destination.join("sources");
    std::fs::create_dir_all(&sources).expect("create package sources");
    std::fs::copy(source.join("Move.toml"), destination.join("Move.toml")).expect("copy Move.toml");
    for entry in std::fs::read_dir(source.join("sources")).expect("read package sources") {
        let entry = entry.expect("source entry");
        if entry.path().is_file() {
            std::fs::copy(entry.path(), sources.join(entry.file_name())).expect("copy Move source");
        }
    }
}

fn collect_generated_lake_roots(directory: &Path, roots: &mut Vec<PathBuf>) {
    if directory.join("lakefile.lean").is_file() {
        roots.push(directory.to_path_buf());
        return;
    }
    for entry in std::fs::read_dir(directory).expect("read generated output directory") {
        let path = entry.expect("read generated output entry").path();
        if path.is_dir() {
            collect_generated_lake_roots(&path, roots);
        }
    }
}

fn assert_generated_lake_roots_are_pinned(output: &Path, mode: &LeanGenerationMode) {
    let mut roots = Vec::new();
    collect_generated_lake_roots(output, &mut roots);
    assert!(
        !roots.is_empty(),
        "{mode:?} generation produced no Lake project roots"
    );
    match mode {
        LeanGenerationMode::All => assert_eq!(roots, [output.to_path_buf()]),
        LeanGenerationMode::Module | LeanGenerationMode::Function => {
            assert!(
                !output.join("lakefile.lean").exists(),
                "{mode:?} generation unexpectedly wrote a combined Lake root"
            );
        }
    }
    for root in roots {
        assert_eq!(
            std::fs::read_to_string(root.join("lean-toolchain")).unwrap(),
            "leanprover/lean4:v4.32.2\n",
            "wrong Lean toolchain pin in {}",
            root.display()
        );
        let manifest: serde_json::Value = serde_json::from_str(
            &std::fs::read_to_string(root.join("lake-manifest.json")).unwrap(),
        )
        .unwrap();
        assert_eq!(
            manifest["fixedToolchain"],
            true,
            "Lake manifest does not record a fixed toolchain in {}",
            root.display()
        );
        let ownership =
            std::fs::read_to_string(root.join(".sui-lean-generated-files.toml")).unwrap();
        assert!(
            ownership.contains("\"lean-toolchain\""),
            "renderer ownership manifest does not own lean-toolchain in {}",
            root.display()
        );
    }
}

#[test]
fn generation_modes_pin_the_toolchain() {
    let _cwd = lock_process_cwd();
    let source_pkg = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("lean_packages")
        .join("playground");
    let temp = TempDir::new().expect("tempdir");

    for mode in [
        LeanGenerationMode::All,
        LeanGenerationMode::Module,
        LeanGenerationMode::Function,
    ] {
        let mode_name = format!("{mode:?}").to_lowercase();
        let pkg = temp.path().join(format!("playground-{mode_name}"));
        copy_move_package_fixture(&source_pkg, &pkg);
        let out = temp.path().join(format!("output-{mode_name}"));
        let general_config = LeanConfig {
            keep_temp: false,
            generate_only: true,
            verbose: false,
            dump_bytecode: false,
            stats: false,
            ci: true,
            build_olean_seed: None,
            generation_mode: mode.clone(),
            include_all: false,
            strict: true,
            audit_proofs: false,
            audit_existing: false,
            audit_strict_statements: false,
            audit_clean_room: false,
            clean_room_generation: false,
            generation_cache_only: false,
            dump_ir: None,
            dump_ir_stages: None,
            dump_ir_function: None,
        };

        tokio::runtime::Runtime::new()
            .unwrap()
            .block_on(execute(
                Some(&pkg),
                general_config,
                test_build_config(),
                TargetFilterOptions::default(),
                TestConfig::default(),
                Some(&out),
            ))
            .unwrap_or_else(|error| panic!("{mode:?} generation failed: {error:#}"));
        assert_generated_lake_roots_are_pinned(&out, &mode);
    }
}

fn generate_playground_source(
    test_name: &str,
    file_name: &str,
    source: &str,
    natives: &[(&str, &str)],
) {
    let source_pkg = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("lean_packages")
        .join("playground");
    let temp = TempDir::new().expect("tempdir");
    let pkg = temp.path().join(format!("{test_name}-package"));
    copy_move_package_fixture(&source_pkg, &pkg);
    std::fs::write(pkg.join("sources").join(file_name), source).expect("write Move test source");
    let natives_dir = pkg.join("lean").join("natives");
    for (natives_file, contents) in natives {
        std::fs::create_dir_all(&natives_dir).expect("create natives dir");
        std::fs::write(natives_dir.join(natives_file), contents).expect("write natives file");
    }

    let out = temp.path().join(format!("{test_name}-output"));
    tokio::runtime::Runtime::new()
        .unwrap()
        .block_on(execute(
            Some(&pkg),
            LeanConfig {
                keep_temp: false,
                generate_only: true,
                verbose: false,
                dump_bytecode: false,
                stats: false,
                ci: true,
                build_olean_seed: None,
                generation_mode: LeanGenerationMode::All,
                include_all: false,
                strict: false,
                audit_proofs: false,
                audit_existing: false,
                audit_strict_statements: false,
                audit_clean_room: false,
                clean_room_generation: false,
                generation_cache_only: false,
                dump_ir: None,
                dump_ir_stages: None,
                dump_ir_function: None,
            },
            test_build_config(),
            TargetFilterOptions::default(),
            TestConfig::default(),
            Some(&out),
        ))
        .unwrap_or_else(|error| panic!("{test_name} generation failed: {error:#}"));
}

#[test]
fn ext_world_native_is_deterministic_for_quantifier_analysis() {
    let _cwd = lock_process_cwd();
    generate_playground_source(
        "ext-world-quantifier",
        "ext_world_quantifier.move",
        r#"module playground::ext_world_quantifier;

#[spec_only]
use prover::prover::{ensures, forall};

#[spec_only, ext(world)]
native fun world_predicate(x: &u64): bool;

#[spec_only, ext(pure)]
fun all_world_predicates(): bool {
    forall!<u64>(|x| world_predicate(x))
}

#[spec(prove)]
fun verify_world_predicates(): bool {
    let result = all_world_predicates();
    ensures(result);
    result
}
"#,
        &[(
            "Ext_world_quantifierNatives.lean",
            "import Generated.World\n\n\
             namespace playground.Ext_world_quantifier\n\n\
             noncomputable def world_predicate (_x : BoundedU64) (world : World) : (Bool × World) :=\n  \
             (true, world)\n\n\
             end playground.Ext_world_quantifier\n",
        )],
    );
}

/// Locks in the full pipeline: stages 1+2+3+7+6 -> render to disk ->
/// lake builds the Lean. Catches regressions in stage ordering,
/// rendering, prelude/natives copying, lake project layout, and
/// reserved keyword escaping.
#[test]
fn playground_lake_builds() {
    let _cwd = lock_process_cwd();
    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() {
        eprintln!("FOXY_SKIP_LAKE_TEST set; skipping");
        return;
    }
    if which("lake").is_none() {
        eprintln!("lake not on PATH; skipping Lean lake test");
        return;
    }
    let source_pkg = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("lean_packages")
        .join("playground");
    if !source_pkg.join("Move.toml").exists() {
        panic!("playground package missing at {}", source_pkg.display());
    }
    let temp = TempDir::new().expect("tempdir");
    let pkg = temp.path().join("playground-package");
    copy_move_package_fixture(&source_pkg, &pkg);
    let out = temp.path().join("playground-lean");
    std::fs::create_dir_all(&out).expect("create output dir");

    let general_config = LeanConfig {
        keep_temp: false,
        generate_only: true,
        verbose: false,
        dump_bytecode: false,
        stats: false,
        ci: true,
        build_olean_seed: None,
        generation_mode: LeanGenerationMode::All,
        include_all: false,
        // The lake-build test gates on a fully clean render --
        // any per-function failure here is a regression, not a
        // gap to paper over with `sorry`. Use strict mode.
        strict: true,
        audit_proofs: false,
        audit_existing: false,
        audit_strict_statements: false,
        audit_clean_room: false,
        clean_room_generation: false,
        generation_cache_only: false,
        dump_ir: None,
        dump_ir_stages: None,
        dump_ir_function: None,
    };
    let build_config = test_build_config();
    let filter = TargetFilterOptions::default();
    let test_config = TestConfig::default();

    let rt = tokio::runtime::Runtime::new().unwrap();
    rt.block_on(execute(
        Some(&pkg),
        general_config,
        build_config,
        filter,
        test_config,
        Some(&out),
    ))
    .expect("render");

    // Per-module file emission: each Move module lives at
    // `<package_name>/<namespace>.lean`.
    let math_path = out.join("playground/Math.lean");
    assert!(math_path.exists(), "playground/Math.lean missing");
    assert!(out.join("lakefile.lean").exists(), "lakefile missing");
    assert!(
        out.join("Prelude/BoundedNat.lean").exists(),
        "Prelude not copied"
    );

    // Stage 7 + loop-rendering wiring assertion (defensive).
    //
    // The playground exercises two loop shapes:
    //   - `count_up`: single while, simple body. Stage 7 should
    //     produce a `LoopBody`/`LoopAfter` pair; the renderer should
    //     emit the recursive helper through Lean's `partial_fixpoint`.
    //   - `nested_first_match`: nested while + break + mut struct
    //     fields -- the upstream pipeline (stages 1-2) hasn't
    //     reached parity on these shapes yet.
    //
    // The assertion is defensive: it fires only when stage 7 actually
    // extracts loop helpers and verifies that recursive helpers use the
    // current denotational-fixpoint path. Stage 8 deliberately stopped
    // injecting a synthetic fuel argument once `partial_fixpoint` landed.
    let code = std::fs::read_to_string(&math_path).expect("read rendered Math.lean");
    let has_loop_helpers = code.contains(".while_0") || code.contains("_while_0");
    if has_loop_helpers {
        assert!(
            code.contains("partial_fixpoint"),
            "found recursive loop helpers without a `partial_fixpoint` \
             declaration. Rendered code:\n{}",
            code,
        );
    } else {
        eprintln!(
            "note: stage 7 produced no loop helpers from the playground; \
             the loop renderer had nothing to operate on."
        );
    }

    // Lake build, limited to the user-package target. Building the
    // whole transitive dep closure surfaces gaps in the Sui /
    // MoveStdlib translation that are out of scope for this test --
    // we just want to confirm the user's module type-checks.
    let status = std::process::Command::new("lake")
        .args(["build", "playground.Math"])
        .current_dir(&out)
        .status()
        .expect("invoke lake");
    assert!(
        status.success(),
        "lake build playground.Math failed in {}",
        out.display()
    );
}

/// Regression for the S2 soundness fix: a `while` nested inside an
/// EXTRACTED LABELED BLOCK (the `find_index!` macro shape, as in
/// SuiSystem `find_validator`) must have its callee-aborts propagated.
///
/// Before the fix, `loop_extract` typed the loop by its
/// `<f>.aborts.labeled_N` wrapper parent (accumulator-typed
/// `Option<u64>`), so `aborts_loop_propagate` skipped it and every
/// callee-abort inside the loop was dropped -- `f.aborts.labeled_0.while_0`
/// rendered accumulator-typed with NO abort guards, and `f.aborts`
/// discarded the wrapper and rendered as unconditionally NoAbort (a
/// falsifiable-¬aborts soundness hole). The fix (phase 3a.5b) retypes the
/// loop chain to `AbortResult` and splices the guards.
#[test]
fn labeled_block_loop_aborts_are_guarded() {
    let _cwd = lock_process_cwd();
    let source_pkg = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("lean_packages")
        .join("playground");
    if !source_pkg.join("Move.toml").exists() {
        panic!("playground package missing at {}", source_pkg.display());
    }
    let temp = TempDir::new().expect("tempdir");
    let pkg = temp.path().join("labeled-loop-package");
    copy_move_package_fixture(&source_pkg, &pkg);
    // `find_index!` expands to a labeled block (`'find_index: { ... }`)
    // whose `do!` while loop borrows `&v[i]` -- a callee-abort inside a
    // while nested in the extracted labeled block.
    std::fs::write(
        pkg.join("sources").join("labeled_loop.move"),
        r#"module playground::labeled_loop;

public fun find_validator(validators: &vector<u64>, validator_address: u64): std::option::Option<u64> {
    validators.find_index!(|v| *v == validator_address)
}

#[spec(prove, target = playground::labeled_loop::find_validator, ignore_abort)]
public fun find_validator_spec(
    validators: &vector<u64>,
    validator_address: u64,
): std::option::Option<u64> {
    find_validator(validators, validator_address)
}
"#,
    )
    .expect("write labeled_loop.move");

    let out = temp.path().join("labeled-loop-output");
    std::fs::create_dir_all(&out).expect("create output dir");

    let general_config = LeanConfig {
        keep_temp: false,
        generate_only: true,
        verbose: false,
        dump_bytecode: false,
        stats: false,
        ci: true,
        build_olean_seed: None,
        generation_mode: LeanGenerationMode::All,
        include_all: false,
        strict: false,
        audit_proofs: false,
        audit_existing: false,
        audit_strict_statements: false,
        audit_clean_room: false,
        clean_room_generation: false,
        generation_cache_only: false,
        dump_ir: None,
        dump_ir_stages: None,
        dump_ir_function: None,
    };

    let rt = tokio::runtime::Runtime::new().unwrap();
    rt.block_on(execute(
        Some(&pkg),
        general_config,
        test_build_config(),
        TargetFilterOptions::default(),
        TestConfig::default(),
        Some(&out),
    ))
    .expect("render");

    let rendered = std::fs::read_to_string(out.join("playground").join("Labeled_loop.lean"))
        .expect("playground/Labeled_loop.lean rendered");

    // The labeled-block loop chain must exist.
    assert!(
        rendered.contains("find_validator.aborts.labeled_0.while_0"),
        "expected the labeled-block loop helper in:\n{rendered}"
    );

    // Isolate the loop-body helper's signature line.
    let sig_line = rendered
        .lines()
        .find(|l| l.starts_with("def find_validator.aborts.labeled_0.while_0 "))
        .expect("loop-body def present");
    // FIXED: the loop body is AbortResult-typed, not accumulator-typed.
    assert!(
        sig_line.contains("Abort.AbortResult"),
        "labeled-block loop body must be AbortResult-typed (soundness fix), got:\n{sig_line}"
    );
    assert!(
        !sig_line.contains("MoveOption.MoveOption"),
        "labeled-block loop body must NOT keep its accumulator (MoveOption) type (the bug):\n{sig_line}"
    );

    // The dropped callee-aborts (`&v[i]` borrow and `i + 1` overflow) must
    // now be guarded inside the loop chain.
    let while_chain = rendered
        .split_once("find_validator.aborts.labeled_0.while_0_step")
        .expect("loop step def")
        .1;
    assert!(
        while_chain.contains(".aborts") || while_chain.contains("_aborts"),
        "labeled-block loop must splice its callee-aborts (borrow/add guards), got:\n{while_chain}"
    );

    // `f.aborts` must no longer discard the wrapper and return an
    // unconditional NoAbort -- it must propagate the wrapper's verdict.
    let f_aborts = rendered
        .split_once("\ndef find_validator.aborts (")
        .expect("find_validator.aborts def")
        .1;
    let f_aborts_body = f_aborts
        .split_once("\n\n")
        .map(|(b, _)| b)
        .unwrap_or(f_aborts);
    assert!(
        f_aborts_body.contains("find_validator.aborts.labeled_0"),
        "find_validator.aborts must propagate the labeled wrapper's abort verdict, got:\n{f_aborts_body}"
    );
}

/// Regression for the §55c soundness gap: `vector::borrow_mut(v, i)` is
/// lowered by stage 2 to `Expr::Borrow { step: VecIndex(i), .. }` and renders
/// as `Mutation.borrowVecIndex` + a TOTAL `List.set` writeback. Before the fix
/// the `.aborts` companion emitted NO out-of-bounds guard for this shape (only
/// the immutable `vector::borrow` native-call path got `MoveVector.borrow.aborts`),
/// so `¬aborts` never entailed `idx < v.length` for a mutable borrow anywhere in
/// the model. The fix extends the stage-7 callee-aborts splice walker to trigger
/// on `Borrow { VecIndex }` sites and synthesise the same `MoveVector.borrow.aborts`
/// guard the immutable borrow uses (vector, like Bag, has no `borrow_mut.aborts`
/// Lean def -- the mutation is a typed borrow + total writeback).
#[test]
fn vector_borrow_mut_aborts_are_guarded() {
    let _cwd = lock_process_cwd();
    let source_pkg = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("lean_packages")
        .join("playground");
    if !source_pkg.join("Move.toml").exists() {
        panic!("playground package missing at {}", source_pkg.display());
    }
    let temp = TempDir::new().expect("tempdir");
    let pkg = temp.path().join("vec-borrow-mut-package");
    copy_move_package_fixture(&source_pkg, &pkg);
    // `set_at` takes a `&mut vector<u64>` and writes through a
    // `vector::borrow_mut(v, i)` -- a straight-line mutable index borrow.
    // On-chain this aborts when `i >= v.length`; the writeback is total.
    std::fs::write(
        pkg.join("sources").join("vec_borrow_mut.move"),
        r#"module playground::vec_borrow_mut;

public fun set_at(v: &mut vector<u64>, i: u64, x: u64) {
    let e = v.borrow_mut(i);
    *e = x;
}

#[spec(prove, target = playground::vec_borrow_mut::set_at, ignore_abort)]
public fun set_at_spec(v: &mut vector<u64>, i: u64, x: u64) {
    set_at(v, i, x)
}
"#,
    )
    .expect("write vec_borrow_mut.move");

    let out = temp.path().join("vec-borrow-mut-output");
    std::fs::create_dir_all(&out).expect("create output dir");

    let general_config = LeanConfig {
        keep_temp: false,
        generate_only: true,
        verbose: false,
        dump_bytecode: false,
        stats: false,
        ci: true,
        build_olean_seed: None,
        generation_mode: LeanGenerationMode::All,
        include_all: false,
        strict: false,
        audit_proofs: false,
        audit_existing: false,
        audit_strict_statements: false,
        audit_clean_room: false,
        clean_room_generation: false,
        generation_cache_only: false,
        dump_ir: None,
        dump_ir_stages: None,
        dump_ir_function: None,
    };

    let rt = tokio::runtime::Runtime::new().unwrap();
    rt.block_on(execute(
        Some(&pkg),
        general_config,
        test_build_config(),
        TargetFilterOptions::default(),
        TestConfig::default(),
        Some(&out),
    ))
    .expect("render");

    let rendered = std::fs::read_to_string(out.join("playground").join("Vec_borrow_mut.lean"))
        .expect("playground/Vec_borrow_mut.lean rendered");

    // Sanity: the value companion really is a mutable index borrow
    // (`borrowVecIndex`), not the immutable `MoveVector.borrow` value read.
    assert!(
        rendered.contains("borrowVecIndex"),
        "expected a mutable vector index borrow (borrowVecIndex) in:\n{rendered}"
    );

    // Isolate the `set_at.aborts` companion body.
    let f_aborts = rendered
        .split_once("\ndef set_at.aborts ")
        .expect("set_at.aborts def present")
        .1;
    let f_aborts_body = f_aborts
        .split_once("\n\n")
        .map(|(b, _)| b)
        .unwrap_or(f_aborts);

    // FIXED: the mutable borrow now carries the idx-bounds guard, mirroring the
    // immutable `vector::borrow` (§55c). Before the fix this body was
    // unconditionally NoAbort with no `borrow.aborts` at all.
    assert!(
        f_aborts_body.contains("MoveVector.borrow.aborts"),
        "vector::borrow_mut must be guarded by MoveVector.borrow.aborts in the \
         .aborts companion (§55c soundness fix), got:\n{f_aborts_body}"
    );
}

// S5 (§22g): `sui::vec_map::insert` aborts on a duplicate key
// (`EKeyAlreadyExists`). An earlier vec_map native model rendered
// `insert.aborts := false` -- a silent, never-aborting upsert -- so `¬aborts`
// did NOT yield key freshness (unlike `sui::table`, whose `add.aborts` is a
// membership test). The native model must reflect the duplicate-key abort.
// This locks the emitted `Vec_mapNatives.lean` so the stub can't creep back.
#[test]
fn vec_map_insert_aborts_on_duplicate_key() {
    let _cwd = lock_process_cwd();
    let source_pkg = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("lean_packages")
        .join("playground");
    if !source_pkg.join("Move.toml").exists() {
        panic!("playground package missing at {}", source_pkg.display());
    }
    let temp = TempDir::new().expect("tempdir");
    let pkg = temp.path().join("vec-map-insert-package");
    copy_move_package_fixture(&source_pkg, &pkg);
    // `ins` inserts into a `VecMap` via `vec_map::insert(m, k, v)`, pulling the
    // vec_map native model into the rendered output.
    std::fs::write(
        pkg.join("sources").join("vec_map_insert.move"),
        r#"module playground::vec_map_insert;

use sui::vec_map::{Self, VecMap};

public fun ins(m: &mut VecMap<u64, u64>, k: u64, v: u64) {
    vec_map::insert(m, k, v);
}

#[spec(prove, target = playground::vec_map_insert::ins, ignore_abort)]
public fun ins_spec(m: &mut VecMap<u64, u64>, k: u64, v: u64) {
    ins(m, k, v)
}
"#,
    )
    .expect("write vec_map_insert.move");

    let out = temp.path().join("vec-map-insert-output");
    std::fs::create_dir_all(&out).expect("create output dir");

    let general_config = LeanConfig {
        keep_temp: false,
        generate_only: true,
        verbose: false,
        dump_bytecode: false,
        stats: false,
        ci: true,
        build_olean_seed: None,
        generation_mode: LeanGenerationMode::All,
        include_all: false,
        strict: false,
        audit_proofs: false,
        audit_existing: false,
        audit_strict_statements: false,
        audit_clean_room: false,
        clean_room_generation: false,
        generation_cache_only: false,
        dump_ir: None,
        dump_ir_stages: None,
        dump_ir_function: None,
    };

    let rt = tokio::runtime::Runtime::new().unwrap();
    rt.block_on(execute(
        Some(&pkg),
        general_config,
        test_build_config(),
        TargetFilterOptions::default(),
        TestConfig::default(),
        Some(&out),
    ))
    .expect("render");

    // The vec_map native model is copied verbatim into the rendered output's
    // `Sui/` lib whenever the natives dir is copied.
    let natives = std::fs::read_to_string(out.join("Sui").join("Vec_mapNatives.lean"))
        .expect("Sui/Vec_mapNatives.lean emitted");

    // Isolate the `insert.aborts` companion body.
    let f_aborts = natives
        .split_once("\ndef insert.aborts ")
        .expect("insert.aborts def present")
        .1;
    let f_aborts_body = f_aborts
        .split_once("\n\n")
        .map(|(b, _)| b)
        .unwrap_or(f_aborts);

    // FIXED (§22g): `vec_map::insert.aborts` must be a key-membership test
    // (aborts iff the key is already present), mirroring `Table.add.aborts`.
    // Before the fix this body was the never-aborting `:= false` stub.
    assert!(
        f_aborts_body.contains(".find?") && f_aborts_body.contains(".isSome"),
        "vec_map::insert.aborts must reflect the duplicate-key abort \
         (a key-membership test), got:\n{f_aborts_body}"
    );
    assert!(
        f_aborts_body.split_once(":=").map(|(_, rhs)| rhs.trim()) != Some("false"),
        "vec_map::insert.aborts must not be the never-aborting `false` stub, \
         got:\n{f_aborts_body}"
    );
}

/// A `&mut V` returned by a helper that `vec_map::get_mut`s under a key it
/// computes itself (current-lending xoracle `borrow_or_create_asset_update`).
/// The helper's only arg is the `&mut VecMap`, and the renderer used to take
/// that last arg as the map key, emitting
/// `Vec_map.set _ _ map.val <map mutation> child`: a Lean type error in the
/// native-model classification build, which fails generation. The write-back
/// must recover the key from the child's `.mapKey` path instead.
#[test]
fn vec_map_get_mut_helper_writeback_lake_builds() {
    let _cwd = lock_process_cwd();
    if which("lake").is_none() {
        eprintln!("lake not on PATH; skipping");
        return;
    }
    let source_pkg = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("lean_packages")
        .join("playground");
    let temp = TempDir::new().expect("tempdir");
    let pkg = temp.path().join("vec-map-get-mut-helper-package");
    copy_move_package_fixture(&source_pkg, &pkg);
    std::fs::write(
        pkg.join("sources").join("vec_map_get_mut_helper.move"),
        r#"module playground::vec_map_get_mut_helper;

use std::type_name::{Self, TypeName};
use sui::vec_map::VecMap;

public struct Entry has drop, store { a: Option<u64> }

public struct Batch { updates: VecMap<TypeName, Entry> }

fun borrow_or_create<T>(updates: &mut VecMap<TypeName, Entry>): &mut Entry {
    let key = type_name::with_defining_ids<T>();
    if (!updates.contains(&key)) { updates.insert(key, Entry { a: option::none() }); };
    updates.get_mut(&key)
}

public fun set_a<T>(mut batch: Batch, a: u64): Batch {
    let entry = borrow_or_create<T>(&mut batch.updates);
    entry.a.fill(a);
    batch
}

#[spec(prove, target = playground::vec_map_get_mut_helper::set_a, ignore_abort)]
public fun set_a_spec<T>(batch: Batch, a: u64): Batch {
    set_a<T>(batch, a)
}
"#,
    )
    .expect("write vec_map_get_mut_helper.move");

    let out = temp.path().join("vec-map-get-mut-helper-output");
    std::fs::create_dir_all(&out).expect("create output dir");
    let general_config = LeanConfig {
        keep_temp: false,
        generate_only: true,
        verbose: false,
        dump_bytecode: false,
        stats: false,
        ci: true,
        build_olean_seed: None,
        generation_mode: LeanGenerationMode::All,
        include_all: false,
        strict: true,
        audit_proofs: false,
        audit_existing: false,
        audit_strict_statements: false,
        audit_clean_room: false,
        clean_room_generation: false,
        generation_cache_only: false,
        dump_ir: None,
        dump_ir_stages: None,
        dump_ir_function: None,
    };
    tokio::runtime::Runtime::new()
        .unwrap()
        .block_on(execute(
            Some(&pkg),
            general_config,
            test_build_config(),
            TargetFilterOptions::default(),
            TestConfig::default(),
            Some(&out),
        ))
        .expect("render (the classification lake build type-checks the write-back)");

    let code = std::fs::read_to_string(out.join("playground/Vec_map_get_mut_helper.lean"))
        .expect("read rendered Vec_map_get_mut_helper.lean");
    let set_a = code
        .split_once("\ndef set_a ")
        .expect("set_a def present")
        .1;
    let set_a = set_a.split_once("\n\n").map(|(b, _)| b).unwrap_or(set_a);
    assert!(
        set_a.contains("writeBackMapKeyLast"),
        "the map write-back must recover the key from the child's path, got:\n{set_a}"
    );
}

// Soundness: a `#[spec(skip = ...)]` wrapper renders as trusted
// `axiom <obligation>_holds`, but no backend ever checked it against its
// target's body. Rendering that body transparently (an ABI port whose
// body is `abort 404`) beside an axiom saying the target does not abort
// let any proof derive `False` (blast-v2 boosts, 2026-10-09). The target
// and its `.aborts` companion must be opaque constants constrained only by
// the trusted spec, and a skip spec pinned `ext(backend = b"boogie")` is
// still a skip spec, not a Boogie-proven one.
#[test]
fn skip_spec_target_is_opaque_and_cannot_derive_false() {
    let _cwd = lock_process_cwd();
    let temp = TempDir::new().expect("tempdir");
    let pkg = temp.path().join("skip-port");
    std::fs::create_dir_all(pkg.join("sources")).expect("create package");
    std::fs::write(
        pkg.join("Move.toml"),
        "[package]\nname = \"skipport\"\nedition = \"2024.beta\"\n\n\
         [addresses]\nskipport = \"0x0\"\n\n[dependencies]\n",
    )
    .expect("write Move.toml");
    std::fs::write(
        pkg.join("sources").join("port.move"),
        r#"module skipport::port;

use prover::prover::{asserts, ensures};

public struct Pool has key, store {
    id: UID,
    fee: u64,
}

public fun fee_bps(_p: &Pool): u64 {
    abort 404
}

public fun share(p: Pool) {
    transfer::share_object(p);
    abort 404
}

public fun quoted_fee(p: &Pool, amount: u64): u64 {
    let bps = fee_bps(p);
    amount / 10000 * bps
}

#[spec(skip = b"ABI port: body is abort 404", target = skipport::port::fee_bps)]
public fun fee_bps_spec(p: &Pool): u64 {
    let r = fee_bps(p);
    ensures(r <= 10000);
    r
}

#[ext(backend = b"boogie")]
#[spec(skip = b"ABI port: body is abort 404", target = skipport::port::share)]
public fun share_spec(p: Pool) {
    share(p)
}

#[spec(prove, target = skipport::port::quoted_fee)]
public fun quoted_fee_spec(p: &Pool, amount: u64): u64 {
    asserts(amount <= 1000000);
    let r = quoted_fee(p, amount);
    ensures(r <= amount);
    r
}
"#,
    )
    .expect("write port.move");
    // A Boogie-only "probe" cut (blast-v2's `probe_specs` shape) on a target
    // that a checked spec also covers: the body must stay transparent for
    // `quoted_fee_spec`, so this unchecked claim (false: the body aborts)
    // must not become an axiom.
    std::fs::write(
        pkg.join("sources").join("probe.move"),
        r#"module skipport::probe;

use prover::prover::ensures;
use skipport::port::{Self, Pool};

#[ext(backend = b"boogie")]
#[spec(skip = b"probe: opaque quoted_fee", target = skipport::port::quoted_fee)]
public fun quoted_fee_probe_spec(p: &Pool, amount: u64): u64 {
    let r = port::quoted_fee(p, amount);
    ensures(r == 7);
    r
}
"#,
    )
    .expect("write probe.move");
    let out = temp.path().join("skip-port-output");
    std::fs::create_dir_all(&out).expect("create output dir");

    let general_config = LeanConfig {
        keep_temp: false,
        generate_only: true,
        verbose: false,
        dump_bytecode: false,
        stats: false,
        ci: true,
        build_olean_seed: None,
        generation_mode: LeanGenerationMode::All,
        include_all: false,
        strict: true,
        audit_proofs: false,
        audit_existing: false,
        audit_strict_statements: false,
        audit_clean_room: false,
        clean_room_generation: false,
        generation_cache_only: false,
        dump_ir: None,
        dump_ir_stages: None,
        dump_ir_function: None,
    };
    let rt = tokio::runtime::Runtime::new().unwrap();
    rt.block_on(execute(
        Some(&pkg),
        general_config,
        test_build_config(),
        TargetFilterOptions::default(),
        TestConfig::default(),
        Some(&out),
    ))
    .expect("render");

    let code = std::fs::read_to_string(out.join("skipport/Port.lean")).expect("skipport/Port.lean");
    for opaque in [
        "\nnoncomputable opaque fee_bps ",
        "\nnoncomputable opaque fee_bps.aborts ",
        "\nnoncomputable opaque share ",
        "\nnoncomputable opaque share.aborts ",
    ] {
        assert!(code.contains(opaque), "missing `{opaque}`:\n{code}");
    }
    for transparent in [
        "def fee_bps ",
        "def fee_bps.aborts ",
        "def share ",
        "def share.aborts ",
    ] {
        assert!(
            !code.contains(transparent),
            "skip-spec target rendered transparently (`{transparent}`):\n{code}"
        );
    }
    assert!(
        code.contains("axiom fee_bps_asserts_correct_holds")
            && code.contains("axiom share_asserts_correct_holds"),
        "trusted skip-spec axioms must still be emitted:\n{code}"
    );
    // Ordinary code calling the port stays transparent, and so does a
    // target a checked spec covers, even when a skip spec also names it.
    assert!(code.contains("def quoted_fee "), "{code}");
    assert!(code.contains("def quoted_fee.aborts "), "{code}");

    let manifest: toml::Value = toml::from_str(
        &std::fs::read_to_string(out.join("obligations.toml")).expect("obligations.toml"),
    )
    .expect("obligations.toml parses");
    for row in manifest["obligation"].as_array().expect("obligation rows") {
        assert_ne!(
            row["source"].as_str(),
            Some("skipport::probe::quoted_fee_probe_spec"),
            "a skip spec on a checked target must not be assumed: {row:?}"
        );
        if row["source"].as_str() == Some("skipport::port::share_spec") {
            assert_eq!(
                row["reason"].as_str(),
                Some("skip"),
                "a skip spec pinned to the Boogie backend is proven by nobody: {row:?}"
            );
        }
    }

    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() || which("lake").is_none() {
        eprintln!("lake unavailable or FOXY_SKIP_LAKE_TEST set; skipping the Lean half");
        return;
    }
    let status = std::process::Command::new("lake")
        .args(["build", "skipport.Port"])
        .current_dir(&out)
        .status()
        .expect("invoke lake");
    assert!(
        status.success(),
        "lake build skipport.Port failed in {}",
        out.display()
    );

    let lean = |name: &str, source: &str| {
        std::fs::write(out.join(name), source).expect("write scratch");
        std::process::Command::new("lake")
            .args(["env", "lean", name])
            .current_dir(&out)
            .output()
            .expect("invoke lake env lean")
    };
    // Positive control: the trusted fact is usable, so the negative checks
    // below fail for the opacity, not for a broken environment.
    let usable = lean(
        "SkipUsable.lean",
        r#"import skipport.Port
open _root_.Abort

theorem fee_bps_never_aborts (p : skipport.Port.Pool) :
    skipport.Port.fee_bps.aborts p = AbortResult.NoAbort := by
  have h := skipport.Port.fee_bps_asserts_correct_holds p
  unfold skipport.Port.fee_bps_asserts_correct at h
  cases hc : skipport.Port.fee_bps.aborts p with
  | NoAbort => rfl
  | Aborted c => rw [hc] at h; simp at h
"#,
    );
    assert!(
        usable.status.success(),
        "the trusted skip-spec axiom must stay usable:\n{}{}",
        String::from_utf8_lossy(&usable.stdout),
        String::from_utf8_lossy(&usable.stderr)
    );
    for (axiom, body) in [
        ("fee_bps_asserts_correct", "skipport.Port.fee_bps.aborts"),
        ("share_asserts_correct", "skipport.Port.share.aborts"),
    ] {
        let binders = if axiom.starts_with("share") {
            "(p : skipport.Port.Pool) (w : World)"
        } else {
            "(p : skipport.Port.Pool)"
        };
        let args = if axiom.starts_with("share") {
            "p w"
        } else {
            "p"
        };
        let attack = lean(
            "SkipFalse.lean",
            &format!(
                "import skipport.Port\nopen _root_.Abort\n\n\
                 theorem derives_false {binders} : False := by\n  \
                 have h := skipport.Port.{axiom}_holds {args}\n  \
                 unfold skipport.Port.{axiom} at h\n  \
                 simp [{body}] at h\n"
            ),
        );
        assert!(
            !attack.status.success(),
            "`False` is derivable from `{axiom}_holds`: the skip-spec target \
             body is visible beside its trusted axiom"
        );
    }
    // The kernel never unfolds an opaque, but a plain `opaque` is compiled
    // from its witness body (`abort 404` here), so `native_decide` read the
    // witness and derived `False` with the trusted axiom (launchpad
    // `tick_range_spec`, 2026-11-17). It must refuse to compile the target.
    let native = lean(
        "SkipNative.lean",
        r#"import skipport.Port
open _root_.Abort

theorem witness_aborts :
    (match skipport.Port.fee_bps.aborts (default : skipport.Port.Pool) with
      | .NoAbort => false
      | .Aborted _ => true) = true := by
  native_decide

theorem derives_false : False := by
  have h := skipport.Port.fee_bps_asserts_correct_holds (default : skipport.Port.Pool)
  unfold skipport.Port.fee_bps_asserts_correct at h
  exact Bool.false_ne_true (h.mp witness_aborts)
"#,
    );
    let transcript = lean_transcript(&native);
    assert!(
        !native.status.success() && transcript.contains("noncomputable"),
        "`native_decide` evaluated a skip-spec target's witness body:\n{transcript}"
    );
}

// A function stage 1 rejects (`resolve`: a second loop exit whose pad writes
// back through a live local `&mut`, `UnsupportedGoto`) is an unmodelled stub. Rendered as its `abort 0` placeholder it made every
// caller abort there, so an `ignore_abort` obligation over a caller held
// vacuously and audited clean. The proof render emits it and its `.aborts`
// as `sorry`, so even a proof that never touches it audits as `sorry`,
// while an obligation over a real source `abort` still proves.
#[test]
fn unmodelled_function_renders_sorry_and_audits_as_sorry() {
    let _cwd = lock_process_cwd();
    let temp = TempDir::new().expect("tempdir");
    let pkg = temp.path().join("unmodelled");
    std::fs::create_dir_all(pkg.join("sources")).expect("create package");
    std::fs::write(
        pkg.join("Move.toml"),
        "[package]\nname = \"unmod\"\nedition = \"2024.beta\"\n\n\
         [addresses]\nunmod = \"0x0\"\n\n[dependencies]\n",
    )
    .expect("write Move.toml");
    std::fs::write(
        pkg.join("sources").join("m.move"),
        r#"module unmod::m;

use prover::prover::ensures;

public struct S has drop, copy { a: u64, b: u64 }

fun resolve(x: u64, lim: u64): u64 {
    let mut s = S { a: x, b: 0 };
    let r = &mut s;
    loop {
        if (r.a > lim) break;
        r.a = r.a + 1;
        if (r.b == 0) { r.b = 1 } else break;
    };
    s.a
}

public fun reaches(a: u64, lim: u64): u64 {
    resolve(a, lim)
}

public fun always_aborts(_a: u64): u64 {
    abort 7
}

#[spec(prove, ignore_abort, target = unmod::m::reaches)]
public fun reaches_spec(a: u64, lim: u64): u64 {
    let r = reaches(a, lim);
    ensures(r == r);
    r
}

#[spec(prove, ignore_abort, target = unmod::m::always_aborts)]
public fun always_aborts_spec(a: u64): u64 {
    let r = always_aborts(a);
    ensures(r == 12345);
    r
}
"#,
    )
    .expect("write m.move");
    let out = temp.path().join("unmodelled-output");
    std::fs::create_dir_all(&out).expect("create output dir");
    let config = |audit_proofs: bool| LeanConfig {
        keep_temp: false,
        generate_only: true,
        verbose: false,
        dump_bytecode: false,
        stats: false,
        ci: true,
        build_olean_seed: None,
        generation_mode: LeanGenerationMode::All,
        include_all: false,
        strict: false,
        audit_proofs,
        audit_existing: false,
        audit_strict_statements: false,
        audit_clean_room: false,
        clean_room_generation: false,
        generation_cache_only: false,
        dump_ir: None,
        dump_ir_stages: None,
        dump_ir_function: None,
    };
    let run = |audit_proofs: bool| {
        tokio::runtime::Runtime::new().unwrap().block_on(execute(
            Some(&pkg),
            config(audit_proofs),
            test_build_config(),
            TargetFilterOptions::default(),
            TestConfig::default(),
            Some(&out),
        ))
    };
    run(false).expect("render");

    let code = std::fs::read_to_string(out.join("unmod/M.lean")).expect("unmod/M.lean");
    let sorry = "sorry  -- unmodelled: the pipeline could not translate this function";
    for stub in [
        "def resolve (x : BoundedNat (2^64)) (lim : BoundedNat (2^64)) (world : World) : (BoundedNat (2^64) × World) :=",
        "def resolve.aborts (x : BoundedNat (2^64)) (lim : BoundedNat (2^64)) (world : World) : (_root_.Abort.AbortResult _root_.Abort.AbortCode) :=",
    ] {
        assert!(
            code.contains(&format!("{stub}\n  {sorry}\n")),
            "unmodelled stub `{stub}` is not `sorry`:\n{code}"
        );
    }
    assert!(
        code.contains(
            "def always_aborts (_a : BoundedNat (2^64)) : BoundedNat (2^64) :=\n  default\n"
        ),
        "a source `abort` must keep its rendering:\n{code}"
    );
    assert!(
        code.contains(
            "(Abort.AbortResult.Aborted ({ code := (7 : BoundedNat (2^64)) : Abort.AbortCode }))"
        ),
        "a source `abort` must keep its abort code:\n{code}"
    );

    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() || which("lake").is_none() {
        eprintln!("lake unavailable or FOXY_SKIP_LAKE_TEST set; skipping the audit half");
        return;
    }
    // Neither proof reads the stub: one closes `r == r`, the other uses the
    // real abort. Only the obligation whose statement reaches the stub may
    // carry `sorryAx`.
    for (name, proof) in [
        (
            "reaches_correct",
            "by\n    unfold unmod.M.reaches_correct\n    intro _\n    \
             simp [unmod.M.reaches_spec.ensures, BoundedNat.eq]",
        ),
        (
            "always_aborts_correct",
            "by\n    unfold unmod.M.always_aborts_correct\n    intro h\n    \
             simp [unmod.M.always_aborts.aborts] at h",
        ),
    ] {
        let shard = pkg.join(format!("lean/unmod/M_Proofs/{name}.lean"));
        let seeded = std::fs::read_to_string(&shard).expect("seeded proof shard");
        assert_eq!(seeded.matches("by sorry").count(), 1, "{seeded}");
        std::fs::write(&shard, seeded.replace("by sorry", proof)).expect("write proof");
    }
    let error =
        run(true).expect_err("an obligation reaching an unmodelled stub must not audit clean");
    assert!(
        error.to_string().contains("unproven"),
        "unexpected audit failure: {error:#}"
    );
    let status: toml::Value = toml::from_str(
        &std::fs::read_to_string(out.join("proof_status.toml")).expect("proof_status.toml"),
    )
    .expect("proof_status.toml parses");
    let statuses: std::collections::BTreeMap<&str, &str> = status["obligation"]
        .as_array()
        .expect("obligation rows")
        .iter()
        .map(|row| {
            (
                row["name"].as_str().unwrap(),
                row["status"].as_str().unwrap(),
            )
        })
        .collect();
    assert_eq!(
        statuses.get("reaches_correct"),
        Some(&"sorry"),
        "{statuses:?}"
    );
    assert_eq!(
        statuses.get("always_aborts_correct"),
        Some(&"proven"),
        "{statuses:?}"
    );
}

// A spec WRAPPER stage 1 rejects (the same write-back break pad as above) is
// an unmodelled stub with no `.requires` / `.asserts` / `.ensures`. As a
// trusted spec it used to become `inc_asserts_correct_holds : inc aborts <->
// false`, from which `False` follows at `inc (2^64 - 1)`, so a false prove
// spec audited `proven`. As a prove spec it lost `_correct` and kept only a
// "never aborts" claim that `unfold; simp` closes, so a false postcondition
// audited clean. Now the trusted one assumes nothing, and the prove one owns
// both obligations, stated over its own `sorry` abort face.
#[test]
fn unmodelled_spec_wrapper_assumes_nothing_and_stays_open() {
    let _cwd = lock_process_cwd();
    let temp = TempDir::new().expect("tempdir");
    let pkg = temp.path().join("unmodelled-wrapper");
    std::fs::create_dir_all(pkg.join("sources")).expect("create package");
    std::fs::write(
        pkg.join("Move.toml"),
        "[package]\nname = \"unw\"\nedition = \"2024.beta\"\n\n\
         [addresses]\nunw = \"0x0\"\n\n[dependencies]\n",
    )
    .expect("write Move.toml");
    std::fs::write(
        pkg.join("sources").join("m.move"),
        r#"module unw::m;

use prover::prover::{ensures, asserts};

public struct S has drop, copy { a: u64, b: u64 }

public fun inc(x: u64): u64 { x + 1 }

public fun twice(x: u64): u64 { inc(inc(x)) }

public fun ident(x: u64): u64 { x }

#[spec(target = unw::m::inc)]
public fun inc_spec(x: u64): u64 {
    let mut s = S { a: x, b: 0 };
    let r = &mut s;
    loop {
        if (r.a > 10) break;
        r.a = r.a + 1;
        if (r.b == 0) { r.b = 1 } else break;
    };
    asserts(x < 18446744073709551615);
    let res = inc(x);
    ensures(res == x + 1);
    res
}

#[spec(prove, target = unw::m::twice)]
public fun twice_spec(x: u64): u64 {
    let res = twice(x);
    ensures(res == 12345);
    res
}

#[spec(prove, target = unw::m::ident)]
public fun ident_spec(x: u64): u64 {
    let mut s = S { a: x, b: 0 };
    let r = &mut s;
    loop {
        if (r.a > 10) break;
        r.a = r.a + 1;
        if (r.b == 0) { r.b = 1 } else break;
    };
    let res = ident(x);
    ensures(res == 12345);
    res
}
"#,
    )
    .expect("write m.move");
    let out = temp.path().join("unmodelled-wrapper-output");
    std::fs::create_dir_all(&out).expect("create output dir");
    let config = |audit_proofs: bool| LeanConfig {
        keep_temp: false,
        generate_only: true,
        verbose: false,
        dump_bytecode: false,
        stats: false,
        ci: true,
        build_olean_seed: None,
        generation_mode: LeanGenerationMode::All,
        include_all: false,
        strict: false,
        audit_proofs,
        audit_existing: false,
        audit_strict_statements: false,
        audit_clean_room: false,
        clean_room_generation: false,
        generation_cache_only: false,
        dump_ir: None,
        dump_ir_stages: None,
        dump_ir_function: None,
    };
    let run = |audit_proofs: bool| {
        tokio::runtime::Runtime::new().unwrap().block_on(execute(
            Some(&pkg),
            config(audit_proofs),
            test_build_config(),
            TargetFilterOptions::default(),
            TestConfig::default(),
            Some(&out),
        ))
    };
    run(false).expect("render");

    let code = std::fs::read_to_string(out.join("unw/M.lean")).expect("unw/M.lean");
    let sorry = "sorry  -- unmodelled: the pipeline could not translate this function";
    for stub in [
        "def inc_spec (x : BoundedNat (2^64)) (world : World) : (BoundedNat (2^64) × World) :=",
        "def ident_spec.aborts (x : BoundedNat (2^64)) (world : World) : (_root_.Abort.AbortResult _root_.Abort.AbortCode) :=",
    ] {
        assert!(
            code.contains(&format!("{stub}\n  {sorry}\n")),
            "the wrapper must still be an unmodelled stub (`{stub}`):\n{code}"
        );
    }
    assert!(
        !code.contains("inc_asserts_correct"),
        "an unmodelled trusted wrapper must assume nothing:\n{code}"
    );
    for name in ["ident_asserts_correct", "ident_correct"] {
        assert!(
            code.contains(&format!(
                "def {name} (x : BoundedNat (2^64)) (world : World) : Prop :=\n  \
                 ¬ (((match (unw.M.ident_spec.aborts x world) with"
            )),
            "`{name}` must be stated over the unmodelled wrapper:\n{code}"
        );
    }
    let manifest: toml::Value = toml::from_str(
        &std::fs::read_to_string(out.join("obligations.toml")).expect("obligations.toml"),
    )
    .expect("obligations.toml parses");
    let by_source = |source: &str| -> Vec<String> {
        let mut names: Vec<String> = manifest["obligation"]
            .as_array()
            .expect("obligation rows")
            .iter()
            .filter(|row| row["source"].as_str() == Some(source))
            .map(|row| row["name"].as_str().unwrap().to_string())
            .collect();
        names.sort();
        names
    };
    assert!(by_source("unw::m::inc_spec").is_empty());
    assert_eq!(
        by_source("unw::m::ident_spec"),
        ["ident_asserts_correct", "ident_correct"]
    );

    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() || which("lake").is_none() {
        eprintln!("lake unavailable or FOXY_SKIP_LAKE_TEST set; skipping the audit half");
        return;
    }
    // The open statements build, the roster agrees with them, and both
    // audit as `sorry`: nothing but `sorry` can close them.
    let error = run(true).expect_err("an unmodelled prove wrapper must not audit clean");
    assert!(
        error.to_string().contains("unproven"),
        "unexpected audit failure: {error:#}"
    );
    let status: toml::Value = toml::from_str(
        &std::fs::read_to_string(out.join("proof_status.toml")).expect("proof_status.toml"),
    )
    .expect("proof_status.toml parses");
    let statuses: std::collections::BTreeMap<&str, &str> = status["obligation"]
        .as_array()
        .expect("obligation rows")
        .iter()
        .map(|row| {
            (
                row["name"].as_str().unwrap(),
                row["status"].as_str().unwrap(),
            )
        })
        .collect();
    assert_eq!(statuses.get("inc_asserts_correct"), None, "{statuses:?}");
    for name in ["ident_asserts_correct", "ident_correct"] {
        assert_eq!(statuses.get(name), Some(&"sorry"), "{statuses:?}");
    }
}

// A Boogie-only trusted spec on `sui::transfer::public_transfer` that declares
// a THIRD ghost and writes it itself after the call (yetiswap
// `transfer_ghost_specs`, 2026-11-01) used to give the framework function an
// opaque ghost output: `public_transfer` grew a third ghost slot and the
// bundled `Sui/TransferLemmas.lean`, written against the two transfer ghosts,
// failed to elaborate -- which failed the whole package's Lean render. The
// spec realises the ghost itself, so the target's model must not change.
#[test]
fn spec_written_ghost_keeps_public_transfer_model() {
    let _cwd = lock_process_cwd();
    let temp = TempDir::new().expect("tempdir");
    let pkg = temp.path().join("xghost");
    std::fs::create_dir_all(pkg.join("sources")).expect("create package");
    std::fs::write(
        pkg.join("Move.toml"),
        "[package]\nname = \"xghost\"\nedition = \"2024.beta\"\n\n\
         [addresses]\nxghost = \"0x0\"\n\n[dependencies]\n",
    )
    .expect("write Move.toml");
    std::fs::write(
        pkg.join("sources").join("transfer_ghost_specs.move"),
        r#"module xghost::transfer_ghost_specs;

#[spec_only]
use prover::prover::{ensures, clone};
#[spec_only]
use prover::ghost;
#[spec_only]
use specs::transfer_spec::{SpecTransferAddress, SpecTransferAddressExists};

public struct SpecTransferredObject {}

#[ext(backend = b"boogie")]
#[spec(prove, target = sui::transfer::public_transfer)]
fun public_transfer_spec<T: key + store>(obj: T, recipient: address) {
    ghost::declare_global_mut<SpecTransferAddress, address>();
    ghost::declare_global_mut<SpecTransferAddressExists, bool>();
    ghost::declare_global_mut<SpecTransferredObject, T>();
    let sent = clone!(&obj);
    sui::transfer::public_transfer(obj, recipient);
    ghost::set<SpecTransferredObject, T>(sent);
    ensures(*ghost::global<SpecTransferAddressExists, bool>());
    ensures(*ghost::global<SpecTransferAddress, address>() == recipient);
    ensures(ghost::global<SpecTransferredObject, T>() == sent);
}
"#,
    )
    .expect("write transfer_ghost_specs.move");
    let out = temp.path().join("xghost-output");
    std::fs::create_dir_all(&out).expect("create output dir");

    let general_config = LeanConfig {
        keep_temp: false,
        generate_only: true,
        verbose: false,
        dump_bytecode: false,
        stats: false,
        ci: true,
        build_olean_seed: None,
        generation_mode: LeanGenerationMode::All,
        include_all: false,
        strict: true,
        audit_proofs: false,
        audit_existing: false,
        audit_strict_statements: false,
        audit_clean_room: false,
        clean_room_generation: false,
        generation_cache_only: false,
        dump_ir: None,
        dump_ir_stages: None,
        dump_ir_function: None,
    };
    let rt = tokio::runtime::Runtime::new().unwrap();
    rt.block_on(execute(
        Some(&pkg),
        general_config,
        test_build_config(),
        TargetFilterOptions::default(),
        TestConfig::default(),
        Some(&out),
    ))
    .expect("render (Sui.TransferLemmas must elaborate)");

    let transfer =
        std::fs::read_to_string(out.join("Sui/Transfer.lean")).expect("Sui/Transfer.lean");
    let head = transfer
        .lines()
        .find(|l| l.starts_with("def public_transfer "))
        .unwrap_or_else(|| panic!("no `def public_transfer`:\n{transfer}"));
    assert!(
        !head.contains("SpecTransferredObject"),
        "a spec-written ghost leaked into the target's signature:\n{head}"
    );
    assert!(
        !transfer.contains("public_transfer__ghost_out"),
        "the target got an opaque ghost output for a spec-written ghost:\n{transfer}"
    );
    let spec = std::fs::read_to_string(out.join("xghost/Transfer_ghost_specs.lean"))
        .expect("xghost/Transfer_ghost_specs.lean");
    assert!(
        spec.contains("axiom public_transfer_correct_holds"),
        "the Boogie-only spec is still a trusted Lean axiom:\n{spec}"
    );

    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() || which("lake").is_none() {
        eprintln!("lake unavailable or FOXY_SKIP_LAKE_TEST set; skipping the Lean half");
        return;
    }
    let status = std::process::Command::new("lake")
        .args(["build", "xghost.Transfer_ghost_specs", "Sui.TransferLemmas"])
        .current_dir(&out)
        .status()
        .expect("invoke lake");
    assert!(status.success(), "lake build failed in {}", out.display());
}

// A client's read-pattern spec on `sui::object::new` may name the minted
// object by its inner `ID` rather than the `UID` itself (Yetiswap's
// `fresh_uid_specs::new_spec`). Every framework caller of `object::new` (the
// spec wrapper, `coin::*`, `display::*`, a user `mint`) is then routed to
// `Object.new__ghost` with an ID-typed ghost, which the model used to type as
// `UID` only: `Sui/Coin.lean` failed to elaborate and the whole package's Lean
// generation with it. The minted uid must be `UID { id: ghost }`.
#[test]
fn object_new_id_ghost_lake_builds() {
    let _cwd = lock_process_cwd();
    let temp = TempDir::new().expect("tempdir");
    let pkg = temp.path().join("xfresh");
    std::fs::create_dir_all(pkg.join("sources")).expect("create package");
    std::fs::write(
        pkg.join("Move.toml"),
        "[package]\nname = \"xfresh\"\nedition = \"2024.beta\"\n\n\
         [addresses]\nxfresh = \"0x0\"\n\n[dependencies]\n",
    )
    .expect("write Move.toml");
    std::fs::write(
        pkg.join("sources").join("fresh.move"),
        r#"module xfresh::fresh;

use sui::object::{ID, UID};
use sui::tx_context::TxContext;

#[spec_only]
use prover::prover::ensures;
#[spec_only]
use prover::ghost;

public struct SpecFreshUid {}

public struct Thing has key, store { id: UID, v: u64 }

public fun mint(v: u64, ctx: &mut TxContext): Thing {
    Thing { id: sui::object::new(ctx), v }
}

#[ext(backend = b"boogie")]
#[spec(target = sui::object::new)]
public fun new_spec(ctx: &mut TxContext): UID {
    ghost::declare_global_mut<SpecFreshUid, ID>();
    let fresh = *ghost::global<SpecFreshUid, ID>();
    let result = sui::object::new(ctx);
    ensures(sui::object::uid_to_inner(&result) == fresh);
    result
}
"#,
    )
    .expect("write fresh.move");
    let out = temp.path().join("xfresh-output");
    std::fs::create_dir_all(&out).expect("create output dir");

    let general_config = LeanConfig {
        keep_temp: false,
        generate_only: true,
        verbose: false,
        dump_bytecode: false,
        stats: false,
        ci: true,
        build_olean_seed: None,
        generation_mode: LeanGenerationMode::All,
        include_all: false,
        strict: true,
        audit_proofs: false,
        audit_existing: false,
        audit_strict_statements: false,
        audit_clean_room: false,
        clean_room_generation: false,
        generation_cache_only: false,
        dump_ir: None,
        dump_ir_stages: None,
        dump_ir_function: None,
    };
    let rt = tokio::runtime::Runtime::new().unwrap();
    rt.block_on(execute(
        Some(&pkg),
        general_config,
        test_build_config(),
        TargetFilterOptions::default(),
        TestConfig::default(),
        Some(&out),
    ))
    .expect("render with an ID-typed object::new ghost");

    let code = std::fs::read_to_string(out.join("xfresh/Fresh.lean")).expect("xfresh/Fresh.lean");
    assert!(
        code.contains("Object.new__ghost"),
        "the ghost-threaded object::new call must route to the ghost model:\n{code}"
    );

    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() || which("lake").is_none() {
        eprintln!("lake unavailable or FOXY_SKIP_LAKE_TEST set; skipping the Lean half");
        return;
    }
    lake_build(&out, "xfresh.Fresh");
    let check = lean_check(
        &out,
        "FreshUidCheck.lean",
        "import xfresh.Fresh\n\
         example {Ev Ob Df Bg : Type} (ctx : Tx_context.TxContext)\n    \
           (w : Prover.World.World Ev Ob Df Bg) (g : Object.ID) :\n    \
           (Object.new__ghost ctx w g).1 = { id := g } ∧ (Object.new__ghost ctx w g).2.2.2 = g ∧\n    \
           (Object.new__ghost ctx w g).2.2.1 =\n      \
             Prover.World.World.allocate_id w g.bytes.bytes.val := by\n  \
           simp [Object.new__ghost, Object.uidKey]\n\
         example {Ev Ob Df Bg : Type} (ctx : Tx_context.TxContext)\n    \
           (w : Prover.World.World Ev Ob Df Bg) (g : Object.UID) :\n    \
           (Object.new__ghost ctx w g).1 = g ∧\n    \
           (Object.new__ghost ctx w g).2.2.1 =\n      \
             Prover.World.World.allocate_id w (Object.uidKey g) := by\n  \
           simp [Object.new__ghost]\n",
    );
    assert!(
        check.status.success(),
        "the ID and UID ghost forms of Object.new__ghost must mint the named uid:\n{}",
        lean_transcript(&check)
    );
}

// Ghost cells are keyed on the whole `(K, V)` instantiation, as Boogie's
// `$global_var__'<K>_<V>'` is. These fixtures generate a package with two kinds
// of marker: `Sent` differs only in V (a shared binder is a type error) and
// `Tag<T>` differs only in K (a shared binder type-checks and silently merges
// the cells).
fn generate_ghost_slot_package(
    temp: &TempDir,
    source: &str,
) -> (PathBuf, Result<(), anyhow::Error>) {
    generate_one_module_package(temp, "xslots", "cells", source)
}

/// Write a package holding the single module `<package>::<module>` and
/// generate it with the new pipeline, strict.
fn generate_one_module_package(
    temp: &TempDir,
    package: &str,
    module: &str,
    source: &str,
) -> (PathBuf, Result<(), anyhow::Error>) {
    let pkg = temp.path().join(package);
    std::fs::create_dir_all(pkg.join("sources")).expect("create package");
    std::fs::write(
        pkg.join("Move.toml"),
        format!(
            "[package]\nname = \"{package}\"\nedition = \"2024.beta\"\n\n\
             [addresses]\n{package} = \"0x0\"\n\n[dependencies]\n"
        ),
    )
    .expect("write Move.toml");
    std::fs::write(pkg.join("sources").join(format!("{module}.move")), source)
        .expect("write module source");
    let out = temp.path().join(format!("{package}-output"));
    std::fs::create_dir_all(&out).expect("create output dir");
    let general_config = LeanConfig {
        keep_temp: false,
        generate_only: true,
        verbose: false,
        dump_bytecode: false,
        stats: false,
        ci: true,
        build_olean_seed: None,
        generation_mode: LeanGenerationMode::All,
        include_all: false,
        strict: true,
        audit_proofs: false,
        audit_existing: false,
        audit_strict_statements: false,
        audit_clean_room: false,
        clean_room_generation: false,
        generation_cache_only: false,
        dump_ir: None,
        dump_ir_stages: None,
        dump_ir_function: None,
    };
    let rt = tokio::runtime::Runtime::new().unwrap();
    let result = rt.block_on(execute(
        Some(&pkg),
        general_config,
        test_build_config(),
        TargetFilterOptions::default(),
        TestConfig::default(),
        Some(&out),
    ));
    (out, result.map(|_| ()))
}

const GHOST_SLOT_PRELUDE: &str = r#"module xslots::cells;

#[spec_only]
use prover::prover::ensures;
#[spec_only]
use prover::ghost;

public struct Tag<phantom T> {}
public struct Sent {}
public struct Box<phantom T> has copy, drop, store { v: u64 }

public fun id<A, B>(x: u64): u64 { x }
public fun id2<A, B>(x: u64): u64 { x }
public fun id3<A, B>(x: u64): u64 { x }
public fun id_concrete(x: u64): u64 { x }
public fun id_one<A>(x: u64): u64 { x }

#[spec_only]
fun put<T>(v: u64) {
    ghost::set<Tag<T>, u64>(&v);
}

#[spec_only]
fun put_both<A, B>(a: u64, b: u64) {
    put<A>(a);
    put<B>(b);
}
"#;

fn lake_build(out: &Path, target: &str) {
    let status = std::process::Command::new("lake")
        .args(["build", target])
        .current_dir(out)
        .status()
        .expect("invoke lake");
    assert!(
        status.success(),
        "lake build {target} failed in {}",
        out.display()
    );
}

fn lean_check(out: &Path, name: &str, source: &str) -> std::process::Output {
    std::fs::write(out.join(name), source).expect("write scratch");
    std::process::Command::new("lake")
        .args(["env", "lean", name])
        .current_dir(out)
        .output()
        .expect("invoke lake env lean")
}

fn lean_transcript(output: &std::process::Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

const TWO_TYPE_BINDERS: &str = "(A B : Type) [DecidableEq A] [Inhabited A] \
     [HasCode _root_.TyCode A] [DecidableEq B] [Inhabited B] [HasCode _root_.TyCode B]";

// Two instantiations with the same V: nothing but the key separates them. This
// spec is FALSE (`Tag<A>` holds 1). When the two shared a binder the write to
// `Tag<B>` landed in it, the claim became `2 == 2`, and the clean-room audit
// reported it `proven`. It must stay expressible and be refutable.
#[test]
fn ghost_cells_of_one_marker_do_not_alias() {
    let _cwd = lock_process_cwd();
    let temp = TempDir::new().expect("tempdir");
    let source = format!(
        r#"{GHOST_SLOT_PRELUDE}
#[spec(prove, target = xslots::cells::id)]
fun false_claim_spec<A, B>(x: u64): u64 {{
    ghost::declare_global_mut<Tag<A>, u64>();
    ghost::declare_global_mut<Tag<B>, u64>();
    ghost::set<Tag<A>, u64>(&1);
    ghost::set<Tag<B>, u64>(&2);
    let r = id<A, B>(x);
    ensures(*ghost::global<Tag<A>, u64>() == 2);
    r
}}

#[spec(prove, target = xslots::cells::id2)]
fun true_claim_spec<A, B>(x: u64): u64 {{
    ghost::declare_global_mut<Tag<A>, u64>();
    ghost::declare_global_mut<Tag<B>, u64>();
    ghost::set<Tag<A>, u64>(&1);
    ghost::set<Tag<B>, u64>(&2);
    let r = id2<A, B>(x);
    ensures(*ghost::global<Tag<A>, u64>() == 1);
    ensures(*ghost::global<Tag<B>, u64>() == 2);
    r
}}

// A generic callee at swapped arguments writes the cells the caller means.
#[spec(prove, target = xslots::cells::id3)]
fun swapped_spec<A, B>(x: u64): u64 {{
    ghost::declare_global_mut<Tag<A>, u64>();
    ghost::declare_global_mut<Tag<B>, u64>();
    put_both<B, A>(1, 2);
    let r = id3<A, B>(x);
    ensures(*ghost::global<Tag<B>, u64>() == 1);
    ensures(*ghost::global<Tag<A>, u64>() == 2);
    r
}}

// A generic callee at concrete arguments.
#[spec(prove, target = xslots::cells::id_concrete)]
fun concrete_spec(x: u64): u64 {{
    ghost::declare_global_mut<Tag<u64>, u64>();
    ghost::declare_global_mut<Tag<bool>, u64>();
    put_both<u64, bool>(1, 2);
    let r = id_concrete(x);
    ensures(*ghost::global<Tag<u64>, u64>() == 1);
    ensures(*ghost::global<Tag<bool>, u64>() == 2);
    r
}}

// One instantiation reached by two calls is one cell, so the later write wins.
#[spec(prove, target = xslots::cells::id_one)]
fun one_cell_spec<A>(x: u64): u64 {{
    ghost::declare_global_mut<Tag<A>, u64>();
    put<A>(1);
    put<A>(2);
    let r = id_one<A>(x);
    ensures(*ghost::global<Tag<A>, u64>() == 2);
    r
}}
"#
    );
    let (out, generated) = generate_ghost_slot_package(&temp, &source);
    generated.expect("the false spec is still expressible: generation must succeed");

    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() || which("lake").is_none() {
        eprintln!("lake unavailable or FOXY_SKIP_LAKE_TEST set; skipping the Lean half");
        return;
    }
    lake_build(&out, "xslots.Cells");
    let check = |name: &str, statement: &str, closing: &str| {
        lean_check(
            &out,
            name,
            &format!(
                "import xslots.Cells\nopen xslots.Cells in\n{statement} := by\n  \
                 simp [id_correct, id2_correct, id3_correct, id_concrete_correct, \
                 id_one_correct, false_claim_spec.ensures, true_claim_spec.ensures, \
                 swapped_spec.ensures, concrete_spec.ensures, one_cell_spec.ensures, \
                 swapped_spec, concrete_spec, one_cell_spec, put, put_both, BoundedNat.eq]\n{closing}"
            ),
        )
    };
    for (name, statement) in [
        (
            "TrueClaim.lean",
            format!(
                "theorem t {TWO_TYPE_BINDERS} (x a b : BoundedNat (2^64)) : \
                 id2_correct A B x a b"
            ),
        ),
        (
            "Swapped.lean",
            format!(
                "theorem t {TWO_TYPE_BINDERS} (x a b : BoundedNat (2^64)) : \
                 id3_correct A B x a b"
            ),
        ),
        (
            "Concrete.lean",
            "theorem t (x a b : BoundedNat (2^64)) : id_concrete_correct x a b".to_string(),
        ),
        (
            "OneCell.lean",
            "theorem t (A : Type) [DecidableEq A] [Inhabited A] [HasCode _root_.TyCode A] \
             (x a : BoundedNat (2^64)) : id_one_correct A x a"
                .to_string(),
        ),
    ] {
        let control = check(name, &statement, "");
        assert!(
            control.status.success(),
            "{name}: a true spec must prove:\n{}",
            lean_transcript(&control)
        );
    }
    let attack = check(
        "Attack.lean",
        &format!("theorem t {TWO_TYPE_BINDERS} (x a b : BoundedNat (2^64)) : id_correct A B x a b"),
        "",
    );
    assert!(
        !attack.status.success(),
        "a false spec proved: the two instantiations share one ghost cell"
    );
    // Stronger than a tactic failing: the negation is a theorem, so no proof
    // of the obligation exists unless Lean itself is inconsistent.
    let refuted = check(
        "Refuted.lean",
        &format!(
            "theorem t {TWO_TYPE_BINDERS} (x a b : BoundedNat (2^64)) : ¬ id_correct A B x a b"
        ),
        "  decide\n",
    );
    assert!(
        refuted.status.success(),
        "the false spec must be refutable in the model:\n{}",
        lean_transcript(&refuted)
    );
}

const DYNAMIC_FIELD_VALUE_TYPE_SOURCE: &str = r#"module xdf::locker;

use sui::dynamic_field as df;
use sui::dynamic_object_field as dof;
use sui::linked_table::LinkedTable;

#[spec_only]
use prover::prover::{requires, ensures};

public struct Locker has key { id: UID }
public struct Node<V: store> has store { v: V }
public struct Item has key, store { id: UID }

// The typed questions at a generic key and value, on an object field, and
// through a framework module that asks one.
public fun take_node<K: copy + drop + store, V: store>(l: &mut Locker, k: K): Option<Node<V>> {
    df::remove_opt<K, Node<V>>(&mut l.id, k)
}

public fun holds_item(l: &Locker, k: u64): bool {
    dof::exists_with_type<u64, Item>(&l.id, k)
}

public fun in_table(t: &LinkedTable<u64, u64>, k: u64): bool {
    t.contains(k)
}

public fun put_then_has_bool(l: &mut Locker, slot: u64, v: u64): bool {
    df::add<u64, u64>(&mut l.id, slot, v);
    df::exists_with_type<u64, bool>(&l.id, slot)
}

public fun put_then_has_u64(l: &mut Locker, slot: u64, v: u64): bool {
    df::add<u64, u64>(&mut l.id, slot, v);
    df::exists_with_type<u64, u64>(&l.id, slot)
}

public fun put_then_has_any(l: &mut Locker, slot: u64, v: u64): bool {
    df::add<u64, u64>(&mut l.id, slot, v);
    df::exists<u64>(&l.id, slot)
}

public fun put_then_read_bool(l: &mut Locker, slot: u64, v: u64): bool {
    df::add<u64, u64>(&mut l.id, slot, v);
    *df::borrow<u64, bool>(&l.id, slot)
}

public fun put_then_take_bool(l: &mut Locker, slot: u64, v: u64): Option<bool> {
    df::add<u64, u64>(&mut l.id, slot, v);
    df::remove_opt<u64, bool>(&mut l.id, slot)
}

public fun put_then_take_u64(l: &mut Locker, slot: u64, v: u64): Option<u64> {
    df::add<u64, u64>(&mut l.id, slot, v);
    df::remove_opt<u64, u64>(&mut l.id, slot)
}

public fun put_then_swap_bool(l: &mut Locker, slot: u64, v: u64): Option<bool> {
    df::add<u64, u64>(&mut l.id, slot, v);
    df::replace<u64, u64, bool>(&mut l.id, slot, v)
}

public fun put_then_swap_u64(l: &mut Locker, slot: u64, v: u64, w: bool): bool {
    df::add<u64, u64>(&mut l.id, slot, v);
    let old = df::replace<u64, bool, u64>(&mut l.id, slot, w);
    old.is_some() && df::exists_with_type<u64, bool>(&l.id, slot)
        && !df::exists_with_type<u64, u64>(&l.id, slot)
}

// Nothing under the key, or a Node<V>: exactly when the removal does not abort.
#[spec(prove)]
fun take_node_spec<K: copy + drop + store, V: store>(l: &mut Locker, k: K): Option<Node<V>> {
    requires(!df::exists<K>(&l.id, k) || df::exists_with_type<K, Node<V>>(&l.id, k));
    take_node<K, V>(l, k)
}

#[spec(prove)]
fun holds_item_spec(l: &Locker, k: u64): bool {
    let r = holds_item(l, k);
    ensures(r == dof::exists_with_type<u64, Item>(&l.id, k));
    r
}

#[spec(prove)]
fun in_table_spec(t: &LinkedTable<u64, u64>, k: u64): bool {
    in_table(t, k)
}

// The slot holds a u64, so it does not hold a bool.
#[spec(prove)]
fun put_then_has_bool_spec(l: &mut Locker, slot: u64, v: u64): bool {
    requires(!df::exists<u64>(&l.id, slot));
    let r = put_then_has_bool(l, slot, v);
    ensures(!r);
    r
}

#[spec(prove)]
fun put_then_has_u64_spec(l: &mut Locker, slot: u64, v: u64): bool {
    requires(!df::exists<u64>(&l.id, slot));
    let r = put_then_has_u64(l, slot, v);
    ensures(r);
    r
}

#[spec(prove)]
fun put_then_has_any_spec(l: &mut Locker, slot: u64, v: u64): bool {
    requires(!df::exists<u64>(&l.id, slot));
    let r = put_then_has_any(l, slot, v);
    ensures(r);
    r
}

// FALSE: these three claim no abort, and each reads a u64 as a bool.
#[spec(prove)]
fun put_then_read_bool_spec(l: &mut Locker, slot: u64, v: u64): bool {
    requires(!df::exists<u64>(&l.id, slot));
    put_then_read_bool(l, slot, v)
}

#[spec(prove)]
fun put_then_take_bool_spec(l: &mut Locker, slot: u64, v: u64): Option<bool> {
    requires(!df::exists<u64>(&l.id, slot));
    put_then_take_bool(l, slot, v)
}

#[spec(prove)]
fun put_then_swap_bool_spec(l: &mut Locker, slot: u64, v: u64): Option<bool> {
    requires(!df::exists<u64>(&l.id, slot));
    put_then_swap_bool(l, slot, v)
}

// At the stored type the removal neither aborts nor comes back empty.
#[spec(prove)]
fun put_then_take_u64_spec(l: &mut Locker, slot: u64, v: u64): Option<u64> {
    requires(!df::exists<u64>(&l.id, slot));
    let r = put_then_take_u64(l, slot, v);
    ensures(r.is_some());
    r
}

// `replace` hands back the old u64 and leaves a bool, not a u64.
#[spec(prove)]
fun put_then_swap_u64_spec(l: &mut Locker, slot: u64, v: u64, w: bool): bool {
    requires(!df::exists<u64>(&l.id, slot));
    let r = put_then_swap_u64(l, slot, v, w);
    ensures(r);
    r
}
"#;

// A dynamic field holds a value of one type, and the framework asks about it
// in three places: `exists_with_type<K, V>` is true only for a field holding
// a V, and `borrow` / `remove` -- hence `remove_opt` and `replace`, whose
// bodies call `remove` -- abort with `EFieldTypeMismatch` on a field holding
// anything else. `exists<K>` asks about the key alone. Each spec below turns
// on one of those answers, so the model has to give the framework's.
#[test]
fn dynamic_field_value_type_is_modelled() {
    let _cwd = lock_process_cwd();
    let temp = TempDir::new().expect("tempdir");
    let (out, generated) =
        generate_one_module_package(&temp, "xdf", "locker", DYNAMIC_FIELD_VALUE_TYPE_SOURCE);
    generated.expect("the false specs are still expressible: generation must succeed");

    // `replace<K, VNew, VOld>` removes at VOld and writes at VNew.
    let lean =
        std::fs::read_to_string(out.join("xdf").join("Locker.lean")).expect("xdf/Locker.lean");
    let swap = lean
        .split_once("\ndef put_then_swap_u64 ")
        .and_then(|(_, rest)| rest.split_once("\n\n"))
        .expect("put_then_swap_u64 rendered")
        .0;
    for call in [
        "Dynamic_field.has (BoundedNat (2^64)) ",
        "Dynamic_field.remove (BoundedNat (2^64)) (BoundedNat (2^64)) ",
        "Dynamic_field.set (BoundedNat (2^64)) Bool ",
        "Dynamic_field.has_with_type (BoundedNat (2^64)) Bool ",
        "Dynamic_field.has_with_type (BoundedNat (2^64)) (BoundedNat (2^64)) ",
    ] {
        assert!(
            swap.contains(call),
            "replace lowering lost `{call}`:\n{swap}"
        );
    }

    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() || which("lake").is_none() {
        eprintln!("lake unavailable or FOXY_SKIP_LAKE_TEST set; skipping the Lean half");
        return;
    }
    lake_build(&out, "xdf.Locker");

    const ARGS: &str = "(l : Mutation Locker) (slot v : BoundedNat (2^64)) (world : World)";
    const ABSENT: &str = "(h : (_root_.Dynamic_field.has (BoundedNat (2^64)) l.val.id slot \
                          world).1 = false)";
    const MISMATCH: &str = "DynamicFieldEffects.has_with_type_set_same_of_code_ne";
    let no_abort = |target: &str, extra_args: &str, extra_simp: &str| {
        format!(
            "theorem {target}_no_abort {ARGS} {extra_args} : \
             {target}_asserts_correct l slot v {call_extra} world := by\n  \
             simp [{target}_asserts_correct, {target}_spec.requires, {target}.aborts, \
             move_effect{extra_simp}]\n  intro h\n  simp [h]\n",
            call_extra = if extra_args.is_empty() { "" } else { "w" },
        )
    };
    let holds = |target: &str, extra_args: &str, extra_simp: &str| {
        format!(
            "theorem {target}_holds {ARGS} {extra_args} : \
             {target}_correct l slot v {call_extra} world := by\n  intro _\n  \
             simp [{target}_spec.ensures, {target}, MoveOption.is_some, MoveOption.some, \
             MoveVector.singleton{extra_simp}]\n",
            call_extra = if extra_args.is_empty() { "" } else { "w" },
        )
    };
    let refuted = |target: &str| {
        format!(
            "theorem {target}_refuted {ARGS} {ABSENT} : \
             ¬ {target}_asserts_correct l slot v world := by\n  \
             simp [{target}_asserts_correct, {target}_spec.requires, {target}.aborts, \
             move_effect, h, {MISMATCH}]\n"
        )
    };
    let check = |name: &str, theorems: &[String]| {
        lean_check(
            &out,
            name,
            &format!(
                "import xdf.Locker\nopen xdf.Locker\n\n{}",
                theorems.join("\n")
            ),
        )
    };

    let truths = check(
        "Truths.lean",
        &[
            holds("put_then_has_bool", "", &format!(", {MISMATCH}")),
            holds("put_then_has_u64", "", ""),
            holds("put_then_has_any", "", ""),
            no_abort("put_then_take_u64", "", ", put_then_take_u64.aborts.cont_0"),
            holds("put_then_take_u64", "", ""),
            no_abort(
                "put_then_swap_u64",
                "(w : Bool)",
                ", put_then_swap_u64.aborts.cont_0, MoveOption.is_some.aborts",
            ),
            holds("put_then_swap_u64", "(w : Bool)", &format!(", {MISMATCH}")),
            // Generic key and value: the precondition names the stored type,
            // which is all the removal needs.
            "theorem take_node_no_abort \
             (K : Type) [DecidableEq K] [Inhabited K] [HasCode _root_.TyCode K] \
             (V : Type) [DecidableEq V] [Inhabited V] [HasCode _root_.TyCode V] \
             (l : Mutation Locker) (k : K) (world : World) : \
             take_node_asserts_correct K V l k world := by\n  \
             simp [take_node_asserts_correct, take_node_spec.requires, take_node.aborts, \
             take_node.aborts.cont_0, move_effect]\n  \
             cases h : (_root_.Dynamic_field.has K l.val.id k world).1 <;> simp\n  \
             intro h_typed\n  simp [h_typed]\n"
                .to_string(),
        ],
    );
    assert!(
        truths.status.success(),
        "the true specs must prove:\n{}",
        lean_transcript(&truths)
    );

    // Each false no-abort claim is refuted wherever its precondition holds,
    // so no proof of it exists unless Lean itself is inconsistent.
    let refutations = check(
        "Refutations.lean",
        &[
            refuted("put_then_read_bool"),
            refuted("put_then_take_bool"),
            refuted("put_then_swap_bool"),
        ],
    );
    assert!(
        refutations.status.success(),
        "a read at the wrong value type must abort in the model:\n{}",
        lean_transcript(&refutations)
    );

    // And the script that proves the honest no-abort claims does not prove
    // the false ones.
    for target in [
        "put_then_read_bool",
        "put_then_take_bool",
        "put_then_swap_bool",
    ] {
        let attack = check(
            "Attack.lean",
            &[no_abort(
                target,
                "",
                &format!(", {target}.aborts.cont_0, {MISMATCH}"),
            )],
        );
        assert!(
            !attack.status.success(),
            "{target}: a read at the wrong value type proved not to abort"
        );
    }
}

// A plain marker whose value type carries the instantiation. Sharing one binder
// between `(Sent, Box<A>)` and `(Sent, Box<B>)` failed the render contract and
// took the whole package with it. The threaded path, the trusted path (two
// opaque outputs on one impl) and a hand-written native's `__ghost` variant
// must all build.
#[test]
fn ghost_marker_with_two_value_types_lake_builds() {
    let _cwd = lock_process_cwd();
    let temp = TempDir::new().expect("tempdir");
    let source = format!(
        r#"{GHOST_SLOT_PRELUDE}
#[spec_only]
fun send<T>(b: Box<T>): u64 {{
    ghost::set<Sent, Box<T>>(&b);
    b.v
}}

public fun pay<A, B>(x: u64): u64 {{ x }}

public fun carry<A, B>(x: u64, _a: Box<A>, _b: Box<B>): u64 {{ x }}

#[spec(prove, target = xslots::cells::carry)]
fun threaded_spec<A, B>(x: u64, a: Box<A>, b: Box<B>): u64 {{
    ghost::declare_global_mut<Sent, Box<A>>();
    ghost::declare_global_mut<Sent, Box<B>>();
    let sent_a = send<A>(a);
    let sent_b = send<B>(b);
    let r = carry<A, B>(x, a, b);
    ensures(ghost::global<Sent, Box<A>>().v == sent_a);
    ensures(ghost::global<Sent, Box<B>>().v == sent_b);
    r
}}

#[ext(backend = b"boogie")]
#[spec(prove, target = xslots::cells::pay)]
fun pay_spec<A, B>(x: u64): u64 {{
    ghost::declare_global_mut<Sent, Box<A>>();
    ghost::declare_global_mut<Sent, Box<B>>();
    let r = pay<A, B>(x);
    ensures(ghost::global<Sent, Box<A>>().v == 1);
    ensures(ghost::global<Sent, Box<B>>().v == 2);
    r
}}

public struct Received {{}}

#[spec(target = sui::transfer::public_receive)]
fun public_receive_spec<T: key + store>(parent: &mut UID, r: sui::transfer::Receiving<T>): T {{
    ghost::declare_global_mut<Received, T>();
    let v = sui::transfer::public_receive(parent, r);
    ensures(ghost::global<Received, T>() == &v);
    v
}}

public fun both<A: key + store, B: key + store>(
    p: &mut UID,
    ra: sui::transfer::Receiving<A>,
    rb: sui::transfer::Receiving<B>,
): (A, B) {{
    let a = sui::transfer::public_receive(p, ra);
    let b = sui::transfer::public_receive(p, rb);
    (a, b)
}}

#[spec(prove, target = xslots::cells::both)]
fun both_spec<A: key + store, B: key + store>(
    p: &mut UID,
    ra: sui::transfer::Receiving<A>,
    rb: sui::transfer::Receiving<B>,
): (A, B) {{
    ghost::declare_global_mut<Received, A>();
    ghost::declare_global_mut<Received, B>();
    let (a, b) = both<A, B>(p, ra, rb);
    ensures(ghost::global<Received, A>() == &a);
    ensures(ghost::global<Received, B>() == &b);
    (a, b)
}}
"#
    );
    let (out, generated) = generate_ghost_slot_package(&temp, &source);
    generated.expect("two value types of one marker must render");
    let code = std::fs::read_to_string(out.join("xslots/Cells.lean")).expect("Cells.lean");
    let opaques = code
        .lines()
        .filter(|l| l.starts_with("noncomputable opaque pay__ghost_out_"))
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(
        opaques.len(),
        2,
        "each published (K, V) needs its own opaque output:\n{code}"
    );

    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() || which("lake").is_none() {
        eprintln!("lake unavailable or FOXY_SKIP_LAKE_TEST set; skipping the Lean half");
        return;
    }
    lake_build(&out, "xslots.Cells");
}

// A trusted spec that publishes a ghost its target never writes gets an
// opaque ghost output, constrained only by the spec's axiom. A plain `opaque`
// is compiled from its `Inhabited` default, so `native_decide` proved the
// output equal to that default (0) while the axiom says 1: `False`.
#[test]
fn opaque_ghost_output_cannot_be_natively_evaluated() {
    let _cwd = lock_process_cwd();
    let temp = TempDir::new().expect("tempdir");
    let source = r#"module xslots::cells;

#[spec_only]
use prover::prover::ensures;
#[spec_only]
use prover::ghost;

public struct Sent {}

public fun pay(x: u64): u64 { x }

#[ext(backend = b"boogie")]
#[spec(prove, target = xslots::cells::pay)]
fun pay_spec(x: u64): u64 {
    ghost::declare_global_mut<Sent, u64>();
    let r = pay(x);
    ensures(*ghost::global<Sent, u64>() == 1);
    r
}
"#;
    let (out, generated) = generate_ghost_slot_package(&temp, source);
    generated.expect("a trusted spec publishing an unwritten ghost must render");
    let code = std::fs::read_to_string(out.join("xslots/Cells.lean")).expect("Cells.lean");
    assert!(
        code.contains("\nnoncomputable opaque pay__ghost_out_xslots__cells__Sent :"),
        "the ghost output must be a noncomputable opaque:\n{code}"
    );

    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() || which("lake").is_none() {
        eprintln!("lake unavailable or FOXY_SKIP_LAKE_TEST set; skipping the Lean half");
        return;
    }
    lake_build(&out, "xslots.Cells");
    let attack = lean_check(
        &out,
        "GhostNative.lean",
        r#"import xslots.Cells

theorem ghost_output_is_default :
    xslots.Cells.pay__ghost_out_xslots__cells__Sent 5 0 = 0 := by
  native_decide

theorem derives_false : False := by
  have h := xslots.Cells.pay_correct_holds 5 0
  simp only [xslots.Cells.pay_correct, xslots.Cells.pay_spec.ensures,
    xslots.Cells.pay, ghost_output_is_default] at h
  revert h
  native_decide
"#,
    );
    let transcript = lean_transcript(&attack);
    assert!(
        !attack.status.success() && transcript.contains("noncomputable"),
        "`native_decide` evaluated an opaque ghost output's default:\n{transcript}"
    );
}

// Two type parameters at one type: the callee's two slots would land on one
// caller slot, and a generic two-slot callee has no correct one-cell merge.
// Upstream's E0015 only sees a written collapse when the callee's analysis set
// survives. Here the callee is spec-shadowed, so its set is zeroed and the
// collapse reaches stage 4. Generation must refuse it rather than emit a model
// that keeps one of the two outputs.
#[test]
fn written_ghost_collapse_upstream_cannot_see_is_refused() {
    let _cwd = lock_process_cwd();
    let temp = TempDir::new().expect("tempdir");
    let source = r#"module xslots::cells;

use sui::transfer::{Self, Receiving};

#[spec_only]
use prover::prover::ensures;
#[spec_only]
use prover::ghost;

public struct Received {}

#[spec(target = sui::transfer::public_receive)]
fun public_receive_spec<T: key + store>(parent: &mut UID, r: Receiving<T>): T {
    ghost::declare_global_mut<Received, T>();
    let v = transfer::public_receive(parent, r);
    ensures(ghost::global<Received, T>() == &v);
    v
}

public fun both<A: key + store, B: key + store>(
    p: &mut UID,
    ra: Receiving<A>,
    rb: Receiving<B>,
): (A, B) {
    let a = transfer::public_receive(p, ra);
    let b = transfer::public_receive(p, rb);
    (a, b)
}

#[spec(target = xslots::cells::both)]
fun both_spec<A: key + store, B: key + store>(
    p: &mut UID,
    ra: Receiving<A>,
    rb: Receiving<B>,
): (A, B) {
    both<A, B>(p, ra, rb)
}

public fun same<T: key + store>(p: &mut UID, ra: Receiving<T>, rb: Receiving<T>): (T, T) {
    both<T, T>(p, ra, rb)
}

#[spec(prove, target = xslots::cells::same)]
fun same_spec<T: key + store>(p: &mut UID, ra: Receiving<T>, rb: Receiving<T>): (T, T) {
    ghost::declare_global_mut<Received, T>();
    let (a, b) = same<T>(p, ra, rb);
    ensures(ghost::global<Received, T>() == &b);
    (a, b)
}
"#;
    let (_out, generated) = generate_ghost_slot_package(&temp, source);
    let error = generated.expect_err("a collapsed call must not generate");
    let chain = format!("{error:#}");
    assert!(
        chain.contains("ghost slot collapse") && chain.contains("same calls both"),
        "the refusal must name the call: {chain}"
    );
}

// Upstream allows a read-only collapse, and sharing a cell is correct for one.
// It is refused anyway, because stage 4 has no write analysis to tell it apart.
#[test]
fn read_only_ghost_collapse_is_refused() {
    let _cwd = lock_process_cwd();
    let temp = TempDir::new().expect("tempdir");
    let source = format!(
        r#"{GHOST_SLOT_PRELUDE}
#[spec_only]
fun read_both<A, B>(): bool {{
    *ghost::global<Tag<A>, u64>() == *ghost::global<Tag<B>, u64>()
}}

#[spec(prove, target = xslots::cells::id_one)]
fun collapsed_spec<A>(x: u64): u64 {{
    ghost::declare_global<Tag<A>, u64>();
    let same = read_both<A, A>();
    let r = id_one<A>(x);
    ensures(same);
    r
}}
"#
    );
    let (_out, generated) = generate_ghost_slot_package(&temp, &source);
    let error = generated.expect_err("a collapsed call must not generate");
    let chain = format!("{error:#}");
    assert!(
        chain.contains("ghost slot collapse"),
        "the refusal must name the cause: {chain}"
    );
}

fn undeclared_ghost_source(outer_declares: bool) -> String {
    let declarations = if outer_declares {
        "    ghost::declare_global_mut<Sent, Box<A>>();\n    ghost::declare_global_mut<Sent, Box<B>>();\n"
    } else {
        ""
    };
    format!(
        r#"module xslots::cells;

#[spec_only]
use prover::prover::ensures;
#[spec_only]
use prover::ghost;

public struct Sent {{}}
public struct Box<phantom T> has copy, drop, store {{ v: u64 }}

public fun inner<A, B>(x: u64): u64 {{ x }}
public fun outer<A, B>(x: u64): u64 {{ inner<A, B>(x) }}

#[spec_only]
fun send<T>(b: Box<T>) {{
    ghost::set<Sent, Box<T>>(&b);
}}

#[ext(backend = b"boogie")]
#[spec(prove, target = xslots::cells::inner)]
fun inner_spec<A, B>(x: u64): u64 {{
    ghost::declare_global_mut<Sent, Box<A>>();
    ghost::declare_global_mut<Sent, Box<B>>();
    let r = inner<A, B>(x);
    send<A>(Box {{ v: 1 }});
    send<B>(Box {{ v: 2 }});
    ensures(ghost::global<Sent, Box<A>>().v == 1);
    r
}}

#[ext(backend = b"lean")]
#[spec(prove, target = xslots::cells::outer)]
fun outer_spec<A, B>(x: u64): u64 {{
{declarations}    let r = outer<A, B>(x);
    ensures(r == x);
    r
}}
"#
    )
}

fn run_lean_generate(temp: &TempDir, name: &str, source: &str) -> std::process::Output {
    let pkg = temp.path().join(name);
    std::fs::create_dir_all(pkg.join("sources")).expect("create package");
    std::fs::write(
        pkg.join("Move.toml"),
        "[package]\nname = \"xslots\"\nedition = \"2024.beta\"\n\n\
         [addresses]\nxslots = \"0x0\"\n\n[dependencies]\n",
    )
    .expect("write Move.toml");
    std::fs::write(pkg.join("sources").join("cells.move"), source).expect("write cells.move");
    let out = temp.path().join(format!("{name}-output"));
    std::process::Command::new(env!("CARGO_BIN_EXE_sui-prover"))
        .arg("--path")
        .arg(&pkg)
        .args([
            "--backend",
            "lean",
            "--strict",
            "--generate-only",
            "--skip-fetch-latest-git-deps",
            "--output-dir",
        ])
        .arg(&out)
        .current_dir(temp.path())
        .output()
        .expect("run sui-prover")
}

// A spec declares every ghost cell its target reaches, as Boogie requires: here
// a Lean-owned spec whose target calls into a Boogie-owned spec that writes
// (Sent, Box<A>) and (Sent, Box<B>). Upstream reports the omission as E0011
// with its primary labels on the callee spec's declarations, but the error is
// the caller's, and dropping the callee's trusted axiom cannot clear it.
// Generation refuses, names the caller, and leaves the callee's axiom alone.
// Declaring both cells makes it generate.
#[test]
fn undeclared_ghost_names_the_spec_that_must_declare_it() {
    let temp = TempDir::new().expect("tempdir");

    let refused = run_lean_generate(&temp, "undeclared", &undeclared_ghost_source(false));
    let stderr = String::from_utf8_lossy(&refused.stderr);
    assert!(
        !refused.status.success(),
        "an undeclared ghost cell must not generate:\n{stderr}"
    );
    assert!(stderr.contains("E0011"), "upstream's diagnostic: {stderr}");
    assert!(
        stderr.contains("spec `cells::outer_spec` does not declare every ghost variable"),
        "the refusal must name the spec that has to declare the cell:\n{stderr}"
    );
    assert!(
        !stderr.contains("rejected trusted spec wrapper"),
        "the callee spec is not at fault and keeps its axiom:\n{stderr}"
    );

    let declared = run_lean_generate(&temp, "declared", &undeclared_ghost_source(true));
    assert!(
        declared.status.success(),
        "declaring both cells generates:\n{}",
        String::from_utf8_lossy(&declared.stderr)
    );
}

/// Move's `Option<T>` holds at most one element; the Lean model's
/// `MoveOption { vec : List T }` does not, and at a junk two-element value
/// `option::borrow` (element 0) and `option::swap` / `destroy_some`
/// (`pop_back`, the LAST element) disagree. A TRUE Move spec was then FALSE
/// in Lean -- launchpad `finalize_asserts_correct`, where
/// `currency.supply.vec = [Unknown, Fixed x]` satisfies every assert while
/// `make_supply_fixed`'s `swap` pops `Fixed x` and aborts. With the package
/// opt-in (`[datatype_invariants] option = true`), stage 12 prepends
/// `MoveOption.Inv` for every Option reachable from the obligation's params
/// (through struct fields and a `&mut Option` param alike); the Lean half
/// shows the counterexample satisfies the asserts and aborts, is excluded by
/// the hypothesis, and that the obligation is then provable on core axioms.
#[test]
fn option_invariant_excludes_junk_options() {
    let _cwd = lock_process_cwd();
    let temp = TempDir::new().expect("tempdir");
    let pkg = temp.path().join("optinv");
    std::fs::create_dir_all(pkg.join("sources")).expect("create package");
    std::fs::create_dir_all(pkg.join("lean")).expect("create overlay");
    std::fs::write(
        pkg.join("Move.toml"),
        "[package]\nname = \"optinv\"\nedition = \"2024.beta\"\n\n\
         [addresses]\noptinv = \"0x0\"\n\n[dependencies]\n",
    )
    .expect("write Move.toml");
    std::fs::write(
        pkg.join("lean").join("native_model_policy.toml"),
        "version = 1\n\n[datatype_invariants]\noption = true\n",
    )
    .expect("write policy");
    std::fs::write(
        pkg.join("sources").join("reg.move"),
        r#"module optinv::reg;

use prover::prover::{asserts, ensures};

public struct Holder has drop {
    slot: Option<u64>,
    note: u64,
}

public struct Outer has drop {
    inner: Holder,
    flag: Option<bool>,
}

// The spec-side accessor reads element 0 (`option::borrow`).
public fun is_unset(h: &Holder): bool {
    *h.slot.borrow() == 0
}

// `option::swap` pops the LAST element: on a junk two-element `vec` it
// disagrees with `borrow` (the launchpad `finalize` / `make_supply_*` shape).
public fun set(h: &mut Holder, v: u64) {
    let old = h.slot.swap(v);
    assert!(old == 0, 7);
}

#[spec(prove, target = optinv::reg::set)]
public fun set_spec(h: &mut Holder, v: u64) {
    asserts(h.slot.is_some());
    asserts(is_unset(h));
    set(h, v);
}

public fun take(o: Outer): u64 {
    let Outer { inner, flag: _ } = o;
    let Holder { slot, note: _ } = inner;
    slot.destroy_some()
}

#[spec(prove, target = optinv::reg::take)]
public fun take_spec(o: Outer): u64 {
    asserts(o.inner.slot.is_some());
    let expected = *o.inner.slot.borrow();
    let r = take(o);
    ensures(r == expected);
    r
}

public fun keep_or_fill(o: &mut Option<u64>, v: u64) {
    if (o.is_none()) o.fill(v);
}

#[spec(prove, target = optinv::reg::keep_or_fill)]
public fun keep_or_fill_spec(o: &mut Option<u64>, v: u64) {
    keep_or_fill(o, v);
    ensures(o.is_some());
}
"#,
    )
    .expect("write reg.move");
    let out = temp.path().join("optinv-output");
    std::fs::create_dir_all(&out).expect("create output dir");

    let general_config = LeanConfig {
        keep_temp: false,
        generate_only: true,
        verbose: false,
        dump_bytecode: false,
        stats: false,
        ci: true,
        build_olean_seed: None,
        generation_mode: LeanGenerationMode::All,
        include_all: false,
        strict: true,
        audit_proofs: false,
        audit_existing: false,
        audit_strict_statements: false,
        audit_clean_room: false,
        clean_room_generation: false,
        generation_cache_only: false,
        dump_ir: None,
        dump_ir_stages: None,
        dump_ir_function: None,
    };
    let rt = tokio::runtime::Runtime::new().unwrap();
    rt.block_on(execute(
        Some(&pkg),
        general_config,
        test_build_config(),
        TargetFilterOptions::default(),
        TestConfig::default(),
        Some(&out),
    ))
    .expect("render");

    let code = std::fs::read_to_string(out.join("optinv/Reg.lean")).expect("optinv/Reg.lean");
    for hyp in [
        // A `&mut` struct param: reached through its field.
        "(_root_.MoveOption.Inv (BoundedNat (2^64)) h.val.slot)",
        // A by-value struct param: reached through two struct fields.
        "(_root_.MoveOption.Inv (BoundedNat (2^64)) o.inner.slot)",
        "(_root_.MoveOption.Inv Bool o.flag)",
        // A `&mut Option` param: the Option itself.
        "(_root_.MoveOption.Inv (BoundedNat (2^64)) o.val)",
    ] {
        assert!(code.contains(hyp), "missing hypothesis `{hyp}`:\n{code}");
    }
    let option_module =
        std::fs::read_to_string(out.join("MoveStdlib/MoveOption.lean")).expect("MoveOption.lean");
    assert!(
        option_module.contains("@[simp] def Inv (t_tv0 : Type) (o : MoveOption t_tv0) : Prop"),
        "MoveOption.Inv must be defined beside the structure:\n{option_module}"
    );
    assert!(
        !option_module
            .lines()
            .any(|line| line.trim_start().starts_with("axiom ")),
        "the Option invariant must never be an axiom:\n{option_module}"
    );

    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() || which("lake").is_none() {
        eprintln!("lake unavailable or FOXY_SKIP_LAKE_TEST set; skipping the Lean half");
        return;
    }
    let status = std::process::Command::new("lake")
        .args(["build", "optinv.Reg"])
        .current_dir(&out)
        .status()
        .expect("invoke lake");
    assert!(
        status.success(),
        "lake build optinv.Reg failed in {}",
        out.display()
    );
    std::fs::write(
        out.join("OptInvE2E.lean"),
        r#"import optinv.Reg
open _root_.Abort

-- The finalize-shaped junk value: is_some holds, `borrow` (element 0)
-- reads 0, `swap` pops the LAST element (5) and the impl aborts.
def junk : optinv.Reg.Holder := { slot := ⟨[0, 5]⟩, note := 0 }

-- 1. The injected hypothesis excludes it.
example : ¬ MoveOption.Inv (BoundedNat (2^64)) junk.slot := by decide

-- 2. Without the hypothesis the statement is FALSE at it.
theorem junk_satisfies_asserts (i : Nat) (v : BoundedNat (2^64)) :
    optinv.Reg.set_spec.asserts (Prover.Mutation.Mutation.ofLocal i junk) v = true := by
  simp [optinv.Reg.set_spec.asserts, optinv.Reg.is_unset, MoveOption.is_some,
    MoveOption.borrow, MoveVector.borrow, BoundedNat.eq, junk]
  decide

theorem junk_aborts (i : Nat) (v : BoundedNat (2^64)) :
    optinv.Reg.set.aborts (Prover.Mutation.Mutation.ofLocal i junk) v ≠ AbortResult.NoAbort := by
  simp [optinv.Reg.set.aborts, MoveOption.swap.aborts, MoveOption.swap, MoveOption.is_some,
    MoveVector.pop_back, MoveVector.pop_back.aborts, BoundedNat.eq, junk]
  decide

-- 3. With the hypothesis the obligation is provable (core axioms only).
theorem set_asserts_correct_holds (h : Mutation optinv.Reg.Holder)
    (v : BoundedNat (2^64)) : optinv.Reg.set_asserts_correct h v := by
  unfold optinv.Reg.set_asserts_correct
  intro hinv
  simp only [MoveOption.Inv] at hinv
  simp only [optinv.Reg.set.aborts, optinv.Reg.set_spec.asserts, optinv.Reg.is_unset,
    MoveOption.swap.aborts, MoveOption.swap, Prover.Mutation.Mutation.val_borrowField]
  rcases hv : h.val.slot.vec with _ | ⟨x, _ | ⟨y, t⟩⟩
  · simp [hv, MoveOption.is_some, MoveOption.is_some.aborts]
  · simp [hv, MoveOption.is_some, MoveOption.is_some.aborts, MoveOption.borrow,
      MoveVector.borrow, MoveVector.pop_back, MoveVector.pop_back.aborts, BoundedNat.eq]
    have h0 : BoundedNat.val (0 : BoundedNat (2^64)) = 0 := rfl
    simp only [h0, List.getElem?_cons_zero, Option.getD_some]
    by_cases hx : x.val = 0 <;> simp [hx]
  · rw [hv] at hinv; simp at hinv

#print axioms set_asserts_correct_holds
"#,
    )
    .expect("write scratch");
    let check = std::process::Command::new("lake")
        .args(["env", "lean", "OptInvE2E.lean"])
        .current_dir(&out)
        .output()
        .expect("invoke lake env lean");
    let log = format!(
        "{}{}",
        String::from_utf8_lossy(&check.stdout),
        String::from_utf8_lossy(&check.stderr)
    );
    assert!(
        check.status.success(),
        "Option-invariant e2e failed:\n{log}"
    );
    assert!(
        log.contains("'set_asserts_correct_holds' depends on axioms: [propext, Quot.sound]"),
        "the obligation proof must rest on core axioms only:\n{log}"
    );
}

#[test]
fn proof_audit_rejects_seeded_sorries() {
    let _cwd = lock_process_cwd();
    if which("lake").is_none() {
        eprintln!("lake not on PATH; skipping Lean proof-audit test");
        return;
    }
    let source_pkg = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("lean_packages")
        .join("playground");
    let temp = TempDir::new().expect("tempdir");
    let pkg = temp.path().join("playground-audit");
    copy_move_package_fixture(&source_pkg, &pkg);
    let out = temp.path().join("audit-output");

    let general_config = LeanConfig {
        keep_temp: false,
        generate_only: true,
        verbose: false,
        dump_bytecode: false,
        stats: false,
        ci: true,
        build_olean_seed: None,
        generation_mode: LeanGenerationMode::All,
        include_all: false,
        strict: true,
        audit_proofs: true,
        audit_existing: false,
        audit_strict_statements: false,
        // Keep this end-to-end audit test on clean-room (its pre-flip
        // behavior); the cached default path is covered by audit.rs unit tests.
        audit_clean_room: true,
        clean_room_generation: false,
        generation_cache_only: false,
        dump_ir: None,
        dump_ir_stages: None,
        dump_ir_function: None,
    };
    let rt = tokio::runtime::Runtime::new().unwrap();
    let error = rt
        .block_on(execute(
            Some(&pkg),
            general_config,
            test_build_config(),
            TargetFilterOptions::default(),
            TestConfig::default(),
            Some(&out),
        ))
        .expect_err("automatically seeded `by sorry` proofs must fail proof audit");

    assert!(
        error.to_string().contains("unproven"),
        "unexpected audit failure: {error:#}"
    );
    for proof in [
        "Math_Proofs/add_correct.lean",
        "Math_Proofs/add_asserts_correct.lean",
        "Bag_test_Proofs/get_correct.lean",
        "Bag_test_Proofs/add_then_get_correct.lean",
    ] {
        assert!(
            pkg.join("lean/playground").join(proof).is_file(),
            "normal generation did not seed durable proof shard {proof}"
        );
    }
    let status = std::fs::read_to_string(out.join("proof_status.toml"))
        .expect("proof audit should write proof_status.toml before failing");
    assert!(
        !status.contains("sorry = 0"),
        "seeded sorries were not visible in proof status:\n{status}"
    );
}

/// `--functions` under `--audit-proofs` selects what is built and audited and
/// leaves generation whole: every spec's obligation is still a theorem in the
/// manifest, while the clean-room report holds the selected spec's theorems
/// alone and names the selection.
#[test]
fn proof_audit_of_selected_functions_keeps_generation_whole() {
    let _cwd = lock_process_cwd();
    if which("lake").is_none() {
        eprintln!("lake not on PATH; skipping selected proof-audit test");
        return;
    }
    let source_pkg = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("lean_packages")
        .join("playground");
    let temp = TempDir::new().expect("tempdir");
    let pkg = temp.path().join("playground-selected-audit");
    copy_move_package_fixture(&source_pkg, &pkg);
    let out = temp.path().join("audit-output");

    let general_config = LeanConfig {
        keep_temp: false,
        generate_only: true,
        verbose: false,
        dump_bytecode: false,
        stats: false,
        ci: true,
        build_olean_seed: None,
        generation_mode: LeanGenerationMode::All,
        include_all: false,
        strict: true,
        audit_proofs: true,
        audit_existing: false,
        audit_strict_statements: true,
        audit_clean_room: true,
        clean_room_generation: false,
        generation_cache_only: false,
        dump_ir: None,
        dump_ir_stages: None,
        dump_ir_function: None,
    };
    let rt = tokio::runtime::Runtime::new().unwrap();
    let error = rt
        .block_on(execute(
            Some(&pkg),
            general_config,
            test_build_config(),
            TargetFilterOptions {
                modules: None,
                functions: Some(vec!["math::add_spec".to_string()]),
            },
            TestConfig::default(),
            Some(&out),
        ))
        .expect_err("the selected spec's seeded `by sorry` proofs must fail its audit");
    assert!(
        error.to_string().contains("unproven"),
        "unexpected audit failure: {error:#}"
    );

    let rows = |file: &str| -> Vec<(String, String)> {
        let raw = std::fs::read_to_string(out.join(file)).expect("audit artifact");
        let parsed: toml::Value = toml::from_str(&raw).expect("parse audit artifact");
        parsed["obligation"]
            .as_array()
            .expect("obligation rows")
            .iter()
            .map(|row| {
                (
                    row["name"].as_str().unwrap().to_string(),
                    row["kind"].as_str().unwrap().to_string(),
                )
            })
            .collect()
    };
    let theorem = |name: &str| (name.to_string(), "theorem".to_string());
    let generated = rows("obligations.toml");
    for name in ["add_correct", "get_correct", "add_then_get_correct"] {
        assert!(
            generated.contains(&theorem(name)),
            "generation was narrowed: `{name}` is no theorem in {generated:?}"
        );
    }
    let mut audited: Vec<_> = rows("proof_status.toml")
        .into_iter()
        .filter(|(_, kind)| kind == "theorem")
        .collect();
    audited.sort();
    assert_eq!(
        audited,
        [theorem("add_asserts_correct"), theorem("add_correct")]
    );
    let status = std::fs::read_to_string(out.join("proof_status.toml")).unwrap();
    assert!(
        status.contains("audit_mode = \"clean-room\"")
            && status.contains("selected_functions = [\"math::add_spec\"]"),
        "{status}"
    );
}

#[test]
fn rosters_active_framework_trusted_specs() {
    let _cwd = lock_process_cwd();
    let source_pkg = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("lean_packages")
        .join("playground");
    let temp = TempDir::new().expect("tempdir");
    let pkg = temp.path().join("playground-framework-roster");
    copy_move_package_fixture(&source_pkg, &pkg);
    std::fs::write(
        pkg.join("sources/framework_roster.move"),
        r#"module playground::framework_roster;

use prover::prover::ensures;
use sui::tx_context::{Self, TxContext};

public fun allocate(ctx: &mut TxContext): address {
    tx_context::fresh_object_address(ctx)
}

#[spec(prove, target = playground::framework_roster::allocate, ignore_abort)]
public fun allocate_spec(ctx: &mut TxContext): address {
    let result = allocate(ctx);
    ensures(result == result);
    result
}
"#,
    )
    .expect("write framework roster fixture");
    let out = temp.path().join("framework-roster-output");
    let general_config = LeanConfig {
        keep_temp: false,
        generate_only: true,
        verbose: false,
        dump_bytecode: false,
        stats: false,
        ci: true,
        build_olean_seed: None,
        generation_mode: LeanGenerationMode::All,
        include_all: false,
        strict: true,
        audit_proofs: false,
        audit_existing: false,
        audit_strict_statements: false,
        audit_clean_room: false,
        clean_room_generation: false,
        generation_cache_only: false,
        dump_ir: None,
        dump_ir_stages: None,
        dump_ir_function: None,
    };

    tokio::runtime::Runtime::new()
        .unwrap()
        .block_on(execute(
            Some(&pkg),
            general_config,
            test_build_config(),
            TargetFilterOptions::default(),
            TestConfig::default(),
            Some(&out),
        ))
        .expect("framework-roster render");

    let source = "SuiSpecs::tx_context_spec::fresh_object_address_spec";
    let expected = std::fs::read_to_string(out.join("expected_obligations.toml"))
        .expect("read expected roster");
    let actual = std::fs::read_to_string(out.join("obligations.toml")).expect("read obligations");
    let expected: toml::Value = toml::from_str(&expected).expect("parse expected roster");
    let row = expected["expected"]
        .as_array()
        .and_then(|rows| {
            rows.iter()
                .find(|row| row["source"].as_str() == Some(source))
        })
        .expect("active framework source missing from expected roster");
    assert_eq!(
        row["target"].as_str(),
        Some("Sui::tx_context::fresh_object_address")
    );
    assert_eq!(row["kind"].as_str(), Some("trusted_axiom"));
    assert_eq!(row["reason"].as_str(), Some("non_prove"));
    assert_eq!(
        row["obligations"].as_array().unwrap(),
        &[toml::Value::String(
            "fresh_object_address_correct".to_string()
        )]
    );
    let actual: toml::Value = toml::from_str(&actual).expect("parse obligations");
    assert!(
        actual["obligation"].as_array().is_some_and(|rows| rows
            .iter()
            .any(|row| row["source"].as_str() == Some(source))),
        "active framework source missing from actual obligations"
    );
}

/// Two `fold!`s joined by `&&` inside one `assert!` (blast
/// `allocation::add_protocol`). The second fold's `.after` ends in
/// `vector::destroy_empty`, whose abort check sits beside the `Bool` result;
/// the loop-abort fold used to feed that abort verdict to the continuation as
/// if it were the result: "callee ... argument expects Bool, got Struct".
const FOLD_PAIR_SOURCE: &str = r#"module playground::fold_pair;

public struct Plan has copy, drop {
    weights: vector<u64>,
    base: u64,
}

public fun checked(plan: Plan, extra: u64): Plan {
    assert!(
        plan.weights.fold!(extra, |sum, w| sum + w) == 100
            && plan.weights.fold!(plan.base + extra, |sum, w| sum + w) == 100,
        7,
    );
    plan
}

#[spec(prove, target = playground::fold_pair::checked, ignore_abort)]
public fun checked_spec(plan: Plan, extra: u64): Plan {
    checked(plan, extra)
}
"#;

/// `dynamic_field::exists` is the framework's current name for `exists_`. It
/// was not routed to the World `has` model and rendered as a call to
/// `Dynamic_field.exists_`, which no native file defines (blast
/// `launch_config`, and the framework's own `derived_object` on deepbook).
const DF_EXISTS_SOURCE: &str = r#"module playground::df_exists;

use sui::dynamic_field;

public struct Holder has key {
    id: UID,
}

public fun has_entry(holder: &Holder, key: u64): bool {
    dynamic_field::exists(&holder.id, key)
}

#[spec(prove, target = playground::df_exists::has_entry, ignore_abort)]
public fun has_entry_spec(holder: &Holder, key: u64): bool {
    has_entry(holder, key)
}
"#;

/// Reaches `coin_registry::new_currency_with_otw`, whose abort loop helpers
/// call a continuation that binds `[HasCode __TyU T]` only by inheritance; the
/// helpers were rendered without it: "failed to synthesize HasCode ?m t_tv0".
const OTW_CURRENCY_SOURCE: &str = r#"module playground::otw_currency;

use sui::coin::TreasuryCap;
use sui::coin_registry::{Self, CurrencyInitializer};

public fun register<T: drop>(
    otw: T,
    ctx: &mut TxContext,
): (CurrencyInitializer<T>, TreasuryCap<T>) {
    coin_registry::new_currency_with_otw(
        otw,
        9,
        b"SYM".to_string(),
        b"Name".to_string(),
        b"Description".to_string(),
        b"".to_string(),
        ctx,
    )
}

#[spec(prove, target = playground::otw_currency::register, ignore_abort)]
public fun register_spec<T: drop>(
    otw: T,
    ctx: &mut TxContext,
): (CurrencyInitializer<T>, TreasuryCap<T>) {
    register(otw, ctx)
}
"#;

/// A source function that consumes its own result (deepbook
/// `fixed_math::math::ln`, `strike_payout_tree::take_min`). Neither face is
/// tail-recursive, so `partial_fixpoint` is rejected: "Could not prove ... to
/// be monotone in its recursive calls". Both must stay `partial def`.
const NON_TAIL_RECURSION_SOURCE: &str = r#"module playground::non_tail_recursion;

public fun depth(x: u64): u64 {
    if (x == 0) return 0;
    let below = depth(x / 2);
    below + 1
}

#[spec(prove, target = playground::non_tail_recursion::depth, ignore_abort)]
public fun depth_spec(x: u64): u64 {
    depth(x)
}
"#;

/// Implication-shaped ensures over a four-way guard (blast
/// `state_specs::max_order_base_spec`). Each `if (guard) { cmp } else { true }`
/// is let-bound in the companion; `Integer.lte` / `Integer.gt` are Prop-valued,
/// so Lean elaborates the bound ite at Prop and `decide`s it whole. The `.c<k>`
/// leaf defs used to fold that let into their `: Bool` tail, which pushed
/// `decide` into the branches instead: `ensures_conj` then closed by neither
/// `Iff.rfl` nor `simp` (the two sides normalized to differently associated
/// disjunctions) and the module failed to build.
const CONJ_GUARDED_SOURCE: &str = r#"module playground::conj_guarded;

#[spec_only]
use prover::prover::ensures;

public fun scaled(notional: u64, price: u64, unit: u64, lot: u64): u64 {
    if (price == 0 || unit == 0 || lot == 0) return 0;
    notional / lot * lot
}

#[spec(prove, target = playground::conj_guarded::scaled, ignore_abort)]
public fun scaled_spec(notional: u64, price: u64, unit: u64, lot: u64): u64 {
    let result = scaled(notional, price, unit, lot);
    ensures(if (notional > 0 && price > 0 && unit > 0 && lot > 0) {
        result.to_int() == notional.to_int().div(lot.to_int()).mul(lot.to_int())
    } else {
        true
    });
    ensures(if (notional > 0 && price > 0 && unit > 0 && lot > 0) {
        result.to_int().mul(price.to_int()).lte(notional.to_int().mul(price.to_int()))
    } else {
        true
    });
    ensures(if (notional > 0 && price > 0 && unit > 0 && lot > 0) {
        result.to_int().add(lot.to_int()).gt(notional.to_int())
    } else {
        true
    });
    result
}
"#;

/// A derived-object key with real fields (blast `vault::new`:
/// `VaultKey { package_witness: TypeName, origin: ID }`, plus a `String`
/// field). `derive_address` folds `(repr key).pretty` into the address, so the
/// key struct derives `Repr`, which needs `Repr` of every field type; the
/// native models of `TypeName`, `ID` and `String` had none and the `_Types`
/// module did not build.
const DERIVED_KEY_SOURCE: &str = r#"module playground::derived_key;

use std::string::String;
use std::type_name::{Self, TypeName};
use sui::derived_object;

public struct Registry has key {
    id: UID,
}

public struct VaultKey has copy, drop, store {
    kind: TypeName,
    owner: ID,
    label: String,
}

public struct Vault has key {
    id: UID,
}

public fun new<T>(registry: &mut Registry, owner: ID, label: String): Vault {
    let key = VaultKey { kind: type_name::with_defining_ids<T>(), owner, label };
    Vault { id: derived_object::claim(&mut registry.id, key) }
}

#[spec(prove, target = playground::derived_key::new, ignore_abort)]
public fun new_spec<T>(registry: &mut Registry, owner: ID, label: String): Vault {
    new<T>(registry, owner, label)
}
"#;

/// A type param that is both an object (`object::id(&position)`) and a
/// dynamic field's value (blast `vault::attach_auto_lp_position`). An
/// object-tainted param carries `[HasCode ObjType T]` and keeps
/// `[HasCode TyCode T]` only when something demands it; the store native does,
/// and nothing said so: "failed to synthesize HasCode TyCode t_tv1".
const DOF_PARAM_SOURCE: &str = r#"module playground::dof_param;

use sui::dynamic_object_field;

public struct Holder has key {
    id: UID,
}

public struct SlotKey<phantom Venue>() has copy, drop, store;

public fun attach<Venue, Position: key + store>(holder: &mut Holder, position: Position): ID {
    let position_id = object::id(&position);
    dynamic_object_field::add(&mut holder.id, SlotKey<Venue>(), position);
    position_id
}

#[spec(prove, target = playground::dof_param::attach, ignore_abort)]
public fun attach_spec<Venue, Position: key + store>(holder: &mut Holder, position: Position): ID {
    attach<Venue, Position>(holder, position)
}
"#;

/// blast_migrators `Bluefin` shape: `vector::take` / `vector::skip` are
/// framework `fun`s listed as natives, so their bodies are discarded and the
/// calls render against `MoveVector.take` / `MoveVector.skip`.
const TAKE_SKIP_SOURCE: &str = r#"module playground::take_skip;

use prover::prover::asserts;

public fun split_at(v: vector<u64>, n: u64): (vector<u64>, vector<u64>) {
    (vector::take(copy v, n), vector::skip(v, n))
}

#[spec(prove, target = playground::take_skip::split_at)]
public fun split_at_spec(v: vector<u64>, n: u64): (vector<u64>, vector<u64>) {
    asserts(n <= v.length());
    split_at(v, n)
}
"#;

/// End-to-end regressions for translation failures first seen on client
/// packages (blast-v2-contracts, deepbookv3). Each module reproduces one of
/// them from Move source; all must generate under strict mode and type-check.
#[test]
fn client_regression_shapes_lake_build() {
    let _cwd = lock_process_cwd();
    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() {
        eprintln!("FOXY_SKIP_LAKE_TEST set; skipping");
        return;
    }
    if which("lake").is_none() {
        eprintln!("lake not on PATH; skipping Lean lake test");
        return;
    }
    let temp = TempDir::new().expect("tempdir");
    let pkg = temp.path().join("client-regressions-package");
    let sources = pkg.join("sources");
    std::fs::create_dir_all(&sources).expect("create package sources");
    std::fs::copy(
        get_local_packages_dir()
            .join("playground")
            .join("Move.toml"),
        pkg.join("Move.toml"),
    )
    .expect("copy Move.toml");
    for (file_name, source) in [
        ("fold_pair.move", FOLD_PAIR_SOURCE),
        ("df_exists.move", DF_EXISTS_SOURCE),
        ("otw_currency.move", OTW_CURRENCY_SOURCE),
        ("non_tail_recursion.move", NON_TAIL_RECURSION_SOURCE),
        ("conj_guarded.move", CONJ_GUARDED_SOURCE),
        ("derived_key.move", DERIVED_KEY_SOURCE),
        ("dof_param.move", DOF_PARAM_SOURCE),
        ("take_skip.move", TAKE_SKIP_SOURCE),
    ] {
        std::fs::write(sources.join(file_name), source).expect("write Move test source");
    }
    let out = temp.path().join("client-regressions-output");
    std::fs::create_dir_all(&out).expect("create output dir");

    tokio::runtime::Runtime::new()
        .unwrap()
        .block_on(execute(
            Some(&pkg),
            LeanConfig {
                keep_temp: false,
                generate_only: true,
                verbose: false,
                dump_bytecode: false,
                stats: false,
                ci: true,
                build_olean_seed: None,
                generation_mode: LeanGenerationMode::All,
                include_all: false,
                strict: true,
                audit_proofs: false,
                audit_existing: false,
                audit_strict_statements: false,
                audit_clean_room: false,
                clean_room_generation: false,
                generation_cache_only: false,
                dump_ir: None,
                dump_ir_stages: None,
                dump_ir_function: None,
            },
            test_build_config(),
            TargetFilterOptions::default(),
            TestConfig::default(),
            Some(&out),
        ))
        .expect("strict render");

    let rendered = |relative: &str| {
        std::fs::read_to_string(out.join(relative))
            .unwrap_or_else(|error| panic!("read rendered {relative}: {error}"))
    };

    let fold_pair = rendered("playground/Fold_pair.lean");
    let second_after = fold_pair
        .split_once("\ndef checked.aborts.while_1.after ")
        .expect("second fold's abort continuation")
        .1
        .split_once("\n\n")
        .expect("end of the continuation body")
        .0;
    assert!(
        second_after.contains("MoveVector.destroy_empty.aborts")
            && second_after.contains("checked.aborts.while_0.after.cont_0 t_t4_0"),
        "the abort verdict must stay a verdict and only the Bool reach the continuation:\n{second_after}"
    );

    let df_exists = rendered("playground/Df_exists.lean");
    assert!(
        df_exists.contains("_root_.Dynamic_field.has ")
            && !df_exists.contains("Dynamic_field.exists"),
        "dynamic_field::exists must route to the World `has` model:\n{df_exists}"
    );

    let coin_registry = rendered("Sui/Coin_registry.lean");
    for helper in [
        "new_currency_with_otw.aborts.labeled_0.while_0 ",
        "new_currency_with_otw.aborts.labeled_0.while_0.after ",
    ] {
        let signature = coin_registry
            .lines()
            .find(|line| line.starts_with(&format!("def {helper}")))
            .unwrap_or_else(|| panic!("{helper}missing from Sui/Coin_registry.lean"));
        assert!(
            signature.contains("[HasCode __TyU t_tv0]"),
            "{helper}must bind the constraint its continuation requires:\n{signature}"
        );
    }

    let recursion = rendered("playground/Non_tail_recursion.lean");
    for face in ["partial def depth ", "partial def depth.aborts "] {
        assert!(
            recursion.contains(face),
            "non-tail recursion must stay opaque (`{face}`):\n{recursion}"
        );
    }
    assert!(
        !recursion.contains("partial_fixpoint"),
        "non-tail recursion must not be emitted as a fixpoint:\n{recursion}"
    );

    let conj = rendered("playground/Conj_guarded.lean");
    assert!(
        conj.contains("theorem scaled_spec.ensures_conj "),
        "the guarded ensures must get its characterization theorem:\n{conj}"
    );
    for leaf in ["c1", "c2", "c3"] {
        let body = conj
            .split_once(&format!("\ndef scaled_spec.ensures.{leaf} "))
            .unwrap_or_else(|| panic!("scaled_spec.ensures.{leaf} missing:\n{conj}"))
            .1
            .split_once("\n\n")
            .expect("end of the leaf body")
            .0;
        let last = body
            .lines()
            .last()
            .expect("leaf body has a tail line")
            .trim();
        assert!(
            last.starts_with("t_") && !last.contains(' '),
            "leaf {leaf} must end in its let-bound conjunct, as the companion binds it:\n{body}"
        );
    }

    let derived_key = rendered("playground/Derived_key_Types.lean");
    assert!(
        derived_key
            .split_once("structure VaultKey where")
            .is_some_and(|(_, rest)| rest
                .split_once("\ninstance")
                .is_some_and(|(decl, _)| decl.contains("deriving DecidableEq, Repr"))),
        "a concrete derived-object key must keep its value-dependent Repr:\n{derived_key}"
    );

    let dof_param = rendered("playground/Dof_param.lean");
    let attach = dof_param
        .lines()
        .find(|line| line.starts_with("def attach "))
        .unwrap_or_else(|| panic!("attach missing from playground/Dof_param.lean:\n{dof_param}"));
    assert!(
        attach.contains("[HasCode _root_.TyCode t_tv1]")
            && attach.contains("[HasCode _root_.ObjType t_tv1]"),
        "a stored object param must bind both universes:\n{attach}"
    );

    let take_skip = rendered("playground/Take_skip.lean");
    assert!(
        take_skip.contains("_root_.MoveVector.take.aborts")
            && !take_skip.contains("_root_.MoveVector.skip.aborts"),
        "`take` must splice its abort face and total `skip` must not:\n{take_skip}"
    );

    let status = std::process::Command::new("lake")
        .args([
            "build",
            "playground.Fold_pair",
            "playground.Df_exists",
            "playground.Otw_currency",
            "playground.Non_tail_recursion",
            "playground.Conj_guarded",
            "playground.Derived_key",
            "playground.Dof_param",
            "playground.Take_skip",
        ])
        .current_dir(&out)
        .status()
        .expect("invoke lake");
    assert!(
        status.success(),
        "lake build of the regression modules failed in {}",
        out.display()
    );
}

/// Upshift `vault::operator_withdraw` shape: reads of the coin deny list, for
/// the next epoch and for the current one.
const DENY_LIST_SOURCE: &str = r#"module denied::reads;

use sui::coin;
use sui::deny_list::DenyList;

public struct T has drop {}

public fun is_denied_next(list: &DenyList, addr: address): bool {
    coin::deny_list_v2_contains_next_epoch<T>(list, addr)
        || coin::deny_list_v2_is_global_pause_enabled_next_epoch<T>(list)
}

#[spec(prove, target = denied::reads::is_denied_next, ignore_abort)]
public fun is_denied_next_spec(list: &DenyList, addr: address): bool {
    is_denied_next(list, addr)
}

public fun is_denied_now(list: &DenyList, addr: address, ctx: &TxContext): bool {
    coin::deny_list_v2_contains_current_epoch<T>(list, addr, ctx)
        || coin::deny_list_v2_is_global_pause_enabled_current_epoch<T>(list, ctx)
}

#[spec(prove, target = denied::reads::is_denied_now, ignore_abort)]
public fun is_denied_now_spec(list: &DenyList, addr: address, ctx: &TxContext): bool {
    is_denied_now(list, addr, ctx)
}
"#;

/// The per-type `Config` and the next-epoch setting are the ones stored in the
/// World, and no tactic evaluates the current-epoch setting.
const DENY_LIST_PROOFS: &str = r#"import denied.Reads

theorem per_type_config_is_the_stored_one (list : Deny_list.DenyList)
    (index : BoundedNat (2^64)) (key : List (BoundedNat (2^8)))
    (config : Config.Config Deny_list.ConfigWriteCap) (w : World) :
    (Deny_list.borrow_per_type_config (__TyU := TyCode) list index key
      (Dynamic_field.set Deny_list.ConfigKey (Config.Config Deny_list.ConfigWriteCap)
        list.id { per_type_index := index, per_type_key := key } config w)).1 = config := by
  simp [Deny_list.borrow_per_type_config]

theorem stored_next_epoch_setting_is_read (config : Config.Config Deny_list.ConfigWriteCap)
    (name : Deny_list.AddressKey) (denied : Bool) (epoch : BoundedNat (2^64)) (w : World) :
    (Config.read_setting_for_next_epoch (__TyU := TyCode) Deny_list.ConfigWriteCap
      Deny_list.AddressKey Bool config name
      (Dynamic_field.set Deny_list.AddressKey (Config.Setting Bool) config.id name
        { data := { vec := [{ newer_value_epoch := epoch
                              newer_value := { vec := [denied] }
                              older_value_opt := { vec := [] } }] } } w)).1
      = { vec := [denied] } := by
  simp [Config.read_setting_for_next_epoch, MoveOption.borrow, MoveOption.is_some]
  rfl

example : True := by
  fail_if_success
    have : Config.setting_in_epoch Bool Bool default true 0 = default := by rfl
  fail_if_success
    have : Config.setting_in_epoch Bool Bool default true 0 = default := by decide
  fail_if_success
    have : Config.setting_in_epoch Bool Bool default true 0 = default := by native_decide
  trivial
"#;

/// Regression: `sui::config` was registered native with no Lean model, so a
/// package reading the coin deny list failed generation on `Unknown identifier
/// _root_.Config.Config` (Upshift vault, 2026-11-25). The module is translated
/// now, and `dynamic_object_field::internal_borrow` reads the World: its
/// `default` stub gave every coin type one shared `Config`.
#[test]
fn deny_list_reads_lake_build() {
    let _cwd = lock_process_cwd();
    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() {
        eprintln!("FOXY_SKIP_LAKE_TEST set; skipping");
        return;
    }
    if which("lake").is_none() {
        eprintln!("lake not on PATH; skipping Lean lake test");
        return;
    }
    let temp = TempDir::new().expect("tempdir");
    let (out, generated) = generate_one_module_package(&temp, "denied", "reads", DENY_LIST_SOURCE);
    generated.expect("strict render");

    let status = std::process::Command::new("lake")
        .args(["build", "denied.Reads"])
        .current_dir(&out)
        .status()
        .expect("invoke lake");
    assert!(
        status.success(),
        "lake build of denied.Reads failed in {}",
        out.display()
    );
    std::fs::write(out.join("DenyListProofs.lean"), DENY_LIST_PROOFS).expect("write proofs");
    let check = std::process::Command::new("lake")
        .args(["env", "lean", "DenyListProofs.lean"])
        .current_dir(&out)
        .output()
        .expect("invoke lake env lean");
    assert!(
        check.status.success(),
        "deny list proofs failed in {}:\n{}{}",
        out.display(),
        String::from_utf8_lossy(&check.stdout),
        String::from_utf8_lossy(&check.stderr),
    );
}

const TYPE_IDS_SOURCE: &str = r#"module typeids::m;

use std::type_name;
#[spec_only]
use prover::prover::asserts;

public struct Badge has drop {}
public struct Pair<phantom X, phantom Y> has drop {}

public fun check_same_package<A, B>(x: u64): u64 {
    assert!(type_name::original_id<A>() == type_name::original_id<B>(), 0);
    x
}

public fun check_same_definer<A, B>(x: u64): u64 {
    assert!(type_name::defining_id<A>() == type_name::defining_id<B>(), 0);
    x
}

public fun check_not_primitive<T>(x: u64): u64 {
    assert!(!type_name::with_defining_ids<T>().is_primitive(), 1);
    x
}

public fun names_a_primitive<T>(): bool {
    type_name::with_defining_ids<T>().is_primitive()
}

public fun answers(): vector<bool> {
    vector[
        names_a_primitive<bool>(),
        names_a_primitive<u64>(),
        names_a_primitive<u256>(),
        names_a_primitive<address>(),
        names_a_primitive<vector<u8>>(),
        names_a_primitive<vector<Badge>>(),
        names_a_primitive<Badge>(),
        names_a_primitive<Pair<u64, Badge>>(),
    ]
}

#[spec(prove, target = typeids::m::check_same_package)]
fun check_same_package_spec<A, B>(x: u64): u64 {
    asserts(type_name::original_id<A>() == type_name::original_id<B>());
    check_same_package<A, B>(x)
}

#[spec(prove, target = typeids::m::check_same_definer)]
fun check_same_definer_spec<A, B>(x: u64): u64 {
    asserts(type_name::defining_id<A>() == type_name::defining_id<B>());
    check_same_definer<A, B>(x)
}

#[spec(prove, target = typeids::m::check_not_primitive)]
fun check_not_primitive_spec<T>(x: u64): u64 {
    asserts(!type_name::with_defining_ids<T>().is_primitive());
    check_not_primitive<T>(x)
}

#[spec(prove, target = typeids::m::answers)]
fun answers_spec(): vector<bool> { answers() }
"#;

const TYPE_IDS_PROOFS: &str = r#"import typeids.M

open typeids.M

abbrev N := BoundedNat (2^64)

-- The first line fails on a claim that does not elaborate.
macro "no_tactic_proves " claim:term : tactic => `(tactic| (
  have : Prop := $claim
  fail_if_success (have : $claim := by rfl)
  fail_if_success (have : $claim := by decide)
  fail_if_success (have : $claim := by simp)
  fail_if_success (have : $claim := by native_decide)))

-- Neither that two types share a package, nor which package it is.
example : True := by
  no_tactic_proves (Type_name.original_id Badge = Type_name.original_id N)
  no_tactic_proves (Type_name.original_id Badge = default)
  no_tactic_proves (Type_name.defining_id Badge = Type_name.defining_id N)
  no_tactic_proves (Type_name.defining_id Badge = default)
  trivial

-- One type has one address, whichever instances a call site found.
example (A : Type) (i j : BEq A) (k : Inhabited A) :
    @Type_name.original_id A i k = @Type_name.original_id A j k := rfl
example (A : Type) (i j : BEq A) (k : Inhabited A) :
    @Type_name.defining_id A i k = @Type_name.defining_id A j k := rfl

section
variable (A B : Type) [DecidableEq A] [Inhabited A] [HasCode TyCode A]
  [DecidableEq B] [Inhabited B] [HasCode TyCode B] (x : N)

-- A guard on the two addresses passes exactly when they are equal.
example (h : Type_name.original_id A = Type_name.original_id B) :
    check_same_package.aborts A B x = .NoAbort := by
  fail_if_success rfl
  fail_if_success (simp [check_same_package.aborts]; done)
  simp [check_same_package.aborts, h]
example (h : Type_name.original_id A ≠ Type_name.original_id B) :
    check_same_package.aborts A B x ≠ .NoAbort := by
  simp [check_same_package.aborts, h]
example (h : Type_name.defining_id A = Type_name.defining_id B) :
    check_same_definer.aborts A B x = .NoAbort := by
  fail_if_success rfl
  fail_if_success (simp [check_same_definer.aborts]; done)
  simp [check_same_definer.aborts, h]
example (h : Type_name.defining_id A ≠ Type_name.defining_id B) :
    check_same_definer.aborts A B x ≠ .NoAbort := by
  simp [check_same_definer.aborts, h]
end

-- A type parameter may stand for a primitive.
example (A : Type) [DecidableEq A] [Inhabited A] [HasCode TyCode A] : True := by
  no_tactic_proves (names_a_primitive A = false)
  trivial

private def named (l : List Nat) : Type_name.TypeName :=
  { name := { bytes := l.map fun n => ⟨n % 2^8, Nat.mod_lt _ (by decide)⟩ } }

-- "u8", "vector<u8>", "vecto", "0a::m::T"
example : Type_name.is_primitive (named [117, 56]) = true := by decide
example : Type_name.is_primitive
    (named [118, 101, 99, 116, 111, 114, 60, 117, 56, 62]) = true := by decide
example : Type_name.is_primitive (named [118, 101, 99, 116, 111]) = false := by decide
example : Type_name.is_primitive
    (named [48, 97, 58, 58, 109, 58, 58, 84]) = false := by decide

-- The names the universe gives, in the order of `answers`.
#guard answers = [true, true, true, true, true, true, false, false]
#guard check_not_primitive.aborts N 0 matches .Aborted _
#guard check_not_primitive.aborts Badge 0 matches .NoAbort
"#;

/// `type_name::original_id` and `defining_id` were the constant `default` and
/// `is_primitive` the constant `false`. A guard on any of them passed by
/// definition, so its spec proved with the guard deleted, and two arbitrary
/// types provably came from one package. The addresses are uninterpreted now,
/// one per type, and `is_primitive` reads the name.
#[test]
fn type_ids_are_uninterpreted_and_primitive_names_are_read() {
    generate_and_evaluate(
        "typeids",
        "m",
        TYPE_IDS_SOURCE,
        "typeids.M",
        TYPE_IDS_PROOFS,
    );
}

/// 250 plain types and 150 generic ones. With the plain types first in
/// `TyCode`, every generic one is past Lean's last tag for a constructor that
/// carries fields; and one definition over 400 types needs more than Lean's
/// default heartbeats.
#[test]
fn more_plain_types_than_constructor_tags_lake_builds() {
    let _cwd = lock_process_cwd();
    let temp = TempDir::new().expect("tempdir");
    let plain: String = (0..250)
        .map(|i| format!("public struct S{i} {{}}\n"))
        .collect();
    let generic: String = (0..150)
        .map(|i| format!("public struct G{i}<phantom T> {{}}\n"))
        .collect();
    let types: Vec<String> = (0..250)
        .map(|i| format!("S{i}"))
        .chain((0..150).map(|i| format!("G{i}<S0>")))
        .collect();
    // A few calls per function: one function making all 400 overflows the
    // test thread's stack in a debug build.
    let keeps: String = types
        .chunks(25)
        .enumerate()
        .map(|(j, types)| {
            let calls: String = types
                .iter()
                .map(|ty| format!("    let x = keep<{ty}>(x);\n"))
                .collect();
            format!("public fun keep_{j}(x: u64): u64 {{\n{calls}    x\n}}\n")
        })
        .collect();
    let calls: String = (0..types.chunks(25).len())
        .map(|j| format!("    let x = keep_{j}(x);\n"))
        .collect();
    let source = format!(
        r#"module xmany::types;

{plain}
{generic}
public fun keep<T>(x: u64): u64 {{ x }}

{keeps}
public fun keep_all(x: u64): u64 {{
{calls}    x
}}

#[spec(prove, target = xmany::types::keep_all)]
fun keep_all_spec(x: u64): u64 {{
    keep_all(x)
}}
"#
    );
    let (out, result) = generate_one_module_package(&temp, "xmany", "types", &source);
    result.expect("generate a package with 400 types");

    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() || which("lake").is_none() {
        eprintln!("lake unavailable or FOXY_SKIP_LAKE_TEST set; skipping the Lean half");
        return;
    }
    lake_build(&out, "Generated.TyCodeInterp");
    let check = lean_check(
        &out,
        "ManyTypesCheck.lean",
        "import xmany.Types_Types\nimport Generated.TyCodeInterp\n\
         #eval TyCode.typeName (HasCode.code (U := TyCode) (T := xmany.Types.G149 xmany.Types.S249))\n",
    );
    let transcript = lean_transcript(&check);
    assert!(
        check.status.success()
            && transcript.contains("::types::G149<")
            && transcript.contains("::types::S249>"),
        "{transcript}"
    );
}

/// hashi `tob::EpochCertsV1` shape: a struct field named `seal`, next to
/// fields, functions, parameters and locals named after other Lean keyword
/// tokens.
const LEAN_KEYWORD_NAMES_SOURCE: &str = r#"module kwnames::certs;

use prover::prover::ensures;

public struct Certs has copy, drop {
    epoch: u64,
    seal: u64,
    unseal: u64,
    local: u64,
    prefix: u64,
    meta: u64,
}

public fun new(epoch: u64): Certs {
    Certs { epoch, seal: 0, unseal: 0, local: 0, prefix: 0, meta: 0 }
}

public fun is_sealed(self: &Certs): bool {
    self.seal != 0
}

public fun seal(self: &mut Certs, export: u64, repeat: u64) {
    let until = export;
    self.seal = until;
    self.local = export;
    self.prefix = repeat;
}

public fun unseal(self: &mut Certs): u64 {
    let scoped = self.seal;
    self.seal = 0;
    self.unseal = scoped;
    scoped
}

#[spec(prove, target = kwnames::certs::new)]
public fun new_spec(epoch: u64): Certs {
    let certs = new(epoch);
    ensures(!is_sealed(&certs));
    certs
}

#[spec(prove, target = kwnames::certs::seal)]
public fun seal_spec(self: &mut Certs, export: u64, repeat: u64) {
    seal(self, export, repeat);
    ensures(self.local == export);
    ensures(self.prefix == repeat);
}

#[spec(prove, target = kwnames::certs::unseal)]
public fun unseal_spec(self: &mut Certs): u64 {
    let sealed = self.seal;
    let result = unseal(self);
    ensures(result == sealed);
    ensures(!is_sealed(self));
    result
}
"#;

/// Regression: a Move field named `seal` rendered bare, and since `seal` is a
/// Lean 4.32 command keyword its module failed to parse ("unexpected token
/// ':'; expected identifier"), which stopped Lean generation of the whole
/// package. Every such name must reach Lean with the `_` suffix and build.
#[test]
fn lean_keyword_names_lake_build() {
    let _cwd = lock_process_cwd();
    let temp = TempDir::new().expect("tempdir");
    let (out, result) =
        generate_one_module_package(&temp, "kwnames", "certs", LEAN_KEYWORD_NAMES_SOURCE);
    result.expect("generate a package whose names are Lean keywords");

    let rendered: String = std::fs::read_dir(out.join("kwnames"))
        .expect("rendered package directory")
        .map(|entry| entry.expect("directory entry").path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "lean"))
        .map(|path| std::fs::read_to_string(path).expect("read rendered module"))
        .collect();
    for name in ["seal", "unseal", "local", "prefix", "meta"] {
        assert!(
            rendered.contains(&format!("{name}_ : ")),
            "field `{name}` is not escaped:\n{rendered}"
        );
        assert!(
            !rendered.contains(&format!(" {name} : ")),
            "field `{name}` is rendered bare:\n{rendered}"
        );
    }

    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() || which("lake").is_none() {
        eprintln!("lake unavailable or FOXY_SKIP_LAKE_TEST set; skipping the Lean half");
        return;
    }
    lake_build(&out, "kwnames.Certs");
}

/// blast `vault::treasury_cap_mut` shape: a `&mut` dynamic field keyed by a
/// phantom-generic key struct (`CounterKey<T>`), borrowed in one generic
/// function and mutated + written back in its caller.
const GENERIC_DF_KEY_SOURCE: &str = r#"module playground::generic_df_key;

use sui::dynamic_field;

public struct Holder<phantom T> has key {
    id: UID,
}

public struct CounterKey<phantom T>() has copy, drop, store;

public struct Counter<phantom T> has store {
    value: u64,
}

fun counter_mut<T>(holder: &mut Holder<T>): &mut Counter<T> {
    dynamic_field::borrow_mut(&mut holder.id, CounterKey<T>())
}

public fun bump<T>(holder: &mut Holder<T>) {
    let counter = counter_mut(holder);
    counter.value = counter.value + 1;
}

#[spec(prove, target = playground::generic_df_key::bump, ignore_abort)]
public fun bump_spec<T>(holder: &mut Holder<T>) {
    bump(holder)
}
"#;

/// Regression: the df writeback for a key struct over a type param matched on
/// `AnyKey.k_S_..._CounterKey_T0`, a constructor `Generated/AnyKey.lean` never
/// declared (it only collects concrete keys), and the borrow site wrapped the
/// key as the `AnyKey.unit` placeholder, so even a declared constructor could
/// not have recovered it. Both sides now use the TyCode-indexed `k_dyn`
/// encoding, and the mutation must still reach `Dynamic_field.set`.
#[test]
fn generic_struct_df_key_writeback_lake_builds() {
    let _cwd = lock_process_cwd();
    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() {
        eprintln!("FOXY_SKIP_LAKE_TEST set; skipping");
        return;
    }
    if which("lake").is_none() {
        eprintln!("lake not on PATH; skipping Lean lake test");
        return;
    }
    let temp = TempDir::new().expect("tempdir");
    let pkg = temp.path().join("generic-df-key-package");
    let sources = pkg.join("sources");
    std::fs::create_dir_all(&sources).expect("create package sources");
    std::fs::copy(
        get_local_packages_dir()
            .join("playground")
            .join("Move.toml"),
        pkg.join("Move.toml"),
    )
    .expect("copy Move.toml");
    std::fs::write(sources.join("generic_df_key.move"), GENERIC_DF_KEY_SOURCE)
        .expect("write Move test source");
    let out = temp.path().join("generic-df-key-output");
    std::fs::create_dir_all(&out).expect("create output dir");

    tokio::runtime::Runtime::new()
        .unwrap()
        .block_on(execute(
            Some(&pkg),
            LeanConfig {
                keep_temp: false,
                generate_only: true,
                verbose: false,
                dump_bytecode: false,
                stats: false,
                ci: true,
                build_olean_seed: None,
                generation_mode: LeanGenerationMode::All,
                include_all: false,
                strict: true,
                audit_proofs: false,
                audit_existing: false,
                audit_strict_statements: false,
                audit_clean_room: false,
                clean_room_generation: false,
                generation_cache_only: false,
                dump_ir: None,
                dump_ir_stages: None,
                dump_ir_function: None,
            },
            test_build_config(),
            TargetFilterOptions::default(),
            TestConfig::default(),
            Some(&out),
        ))
        .expect("strict render");

    let module = std::fs::read_to_string(out.join("playground/Generic_df_key.lean"))
        .expect("read rendered playground/Generic_df_key.lean");
    let any_key = std::fs::read_to_string(out.join("Generated/AnyKey.lean"))
        .expect("read rendered Generated/AnyKey.lean");
    assert!(
        any_key.contains("| k_dyn (v :"),
        "AnyKey must declare the TyCode-indexed constructor:\n{any_key}"
    );
    assert!(
        !module.contains("AnyKey.k_S_playground__generic_df_key__CounterKey"),
        "no per-type ctor exists for a key over a type param:\n{module}"
    );
    assert!(
        module.contains("(AnyKey.ofDyn (A := ((CounterKey t_tv0)))"),
        "the borrow must carry the real key, not the `AnyKey.unit` placeholder:\n{module}"
    );
    let bump = module
        .split_once("\ndef bump ")
        .expect("bump body")
        .1
        .split_once("\n\n")
        .expect("end of bump")
        .0;
    assert!(
        bump.contains("AnyKey.toDyn? (A := ((CounterKey t_tv0)))")
            && bump.contains("| some __k1v =>")
            && bump.contains("_root_.Dynamic_field.set ((CounterKey t_tv0))"),
        "the writeback must recover the key and store the mutated value:\n{bump}"
    );

    let status = std::process::Command::new("lake")
        .args(["build", "Generated.AnyKey", "playground.Generic_df_key"])
        .current_dir(&out)
        .status()
        .expect("invoke lake");
    assert!(
        status.success(),
        "lake build of playground.Generic_df_key failed in {}",
        out.display()
    );
}

/// blast `vault::mint_fun_sui` shape: a MONOMORPHIC caller mutating through
/// the generic `counter_mut<T>` helper. The helper wraps the key with
/// `AnyKey.ofDyn`; the caller's writeback knows only the instantiated key
/// `CounterKey<Marker>`.
const MONO_DF_KEY_SOURCE: &str = r#"module playground::mono_df_key;

use sui::dynamic_field;

public struct Marker has drop {}

public struct Holder<phantom T> has key {
    id: UID,
}

public struct CounterKey<phantom T>() has copy, drop, store;

public struct Counter<phantom T> has store {
    value: u64,
}

fun counter_mut<T>(holder: &mut Holder<T>): &mut Counter<T> {
    dynamic_field::borrow_mut(&mut holder.id, CounterKey<T>())
}

public fun bump_marker(holder: &mut Holder<Marker>) {
    let counter = counter_mut<Marker>(holder);
    counter.value = counter.value + 1;
}

#[spec(prove, target = playground::mono_df_key::bump_marker, ignore_abort)]
public fun bump_marker_spec(holder: &mut Holder<Marker>) {
    bump_marker(holder)
}
"#;

/// Lemma: the key the generic helper wraps (`AnyKey.ofDyn`) is recovered by
/// the monomorphic writeback's key match, so the `Dynamic_field.set` arm (not
/// the `| _ =>` no-op) runs.
const MONO_DF_KEY_PROOFS: &str = r#"import playground.Mono_df_key

open playground.Mono_df_key

theorem mono_writeback_recovers_dyn_key (k : CounterKey Marker) :
    (match AnyKey.ofDyn (A := CounterKey Marker) k with
      | AnyKey.k_S_playground__mono_df_key__CounterKey_S_playground__mono_df_key__Marker c => some c
      | d => AnyKey.toDyn? (A := CounterKey Marker) d) = some k := by
  simp [AnyKey.ofDyn, AnyKey.toDyn?]
"#;

/// Regression: a monomorphic caller of a generic df borrow helper matched the
/// key on its instantiated constructor (`AnyKey.k_S_..._CounterKey_S_..._Marker`)
/// while the helper had wrapped it with `AnyKey.ofDyn`, so the writeback took
/// the `| _ =>` no-op arm and the mutation never reached the world (blast
/// `vault::mint_fun_sui` discarded the minted TreasuryCap). The writeback now
/// accepts both encodings.
#[test]
fn monomorphic_caller_of_generic_df_key_writeback_lake_builds() {
    let _cwd = lock_process_cwd();
    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() {
        eprintln!("FOXY_SKIP_LAKE_TEST set; skipping");
        return;
    }
    if which("lake").is_none() {
        eprintln!("lake not on PATH; skipping Lean lake test");
        return;
    }
    let temp = TempDir::new().expect("tempdir");
    let pkg = temp.path().join("mono-df-key-package");
    let sources = pkg.join("sources");
    std::fs::create_dir_all(&sources).expect("create package sources");
    std::fs::copy(
        get_local_packages_dir()
            .join("playground")
            .join("Move.toml"),
        pkg.join("Move.toml"),
    )
    .expect("copy Move.toml");
    std::fs::write(sources.join("mono_df_key.move"), MONO_DF_KEY_SOURCE)
        .expect("write Move test source");
    let out = temp.path().join("mono-df-key-output");
    std::fs::create_dir_all(&out).expect("create output dir");

    tokio::runtime::Runtime::new()
        .unwrap()
        .block_on(execute(
            Some(&pkg),
            LeanConfig {
                keep_temp: false,
                generate_only: true,
                verbose: false,
                dump_bytecode: false,
                stats: false,
                ci: true,
                build_olean_seed: None,
                generation_mode: LeanGenerationMode::All,
                include_all: false,
                strict: true,
                audit_proofs: false,
                audit_existing: false,
                audit_strict_statements: false,
                audit_clean_room: false,
                clean_room_generation: false,
                generation_cache_only: false,
                dump_ir: None,
                dump_ir_stages: None,
                dump_ir_function: None,
            },
            test_build_config(),
            TargetFilterOptions::default(),
            TestConfig::default(),
            Some(&out),
        ))
        .expect("strict render");

    let module = std::fs::read_to_string(out.join("playground/Mono_df_key.lean"))
        .expect("read rendered playground/Mono_df_key.lean");
    assert!(
        module.contains("(AnyKey.ofDyn (A := ((CounterKey t_tv0)))"),
        "the generic helper must wrap the key with ofDyn:\n{module}"
    );
    let bump = module
        .split_once("\ndef bump_marker ")
        .expect("bump_marker body")
        .1
        .split_once("\n\n")
        .expect("end of bump_marker")
        .0;
    assert!(
        bump.contains("| AnyKey.k_S_playground__mono_df_key__CounterKey_S_playground__mono_df_key__Marker __k1c => some __k1c")
            && bump.contains("AnyKey.toDyn? (A := ((CounterKey Marker))) __k1d")
            && bump.contains("| some __k1v =>")
            && bump.contains("_root_.Dynamic_field.set ((CounterKey Marker))"),
        "the monomorphic writeback must accept the k_dyn key and store the mutated value:\n{bump}"
    );

    let status = std::process::Command::new("lake")
        .args(["build", "Generated.AnyKey", "playground.Mono_df_key"])
        .current_dir(&out)
        .status()
        .expect("invoke lake");
    assert!(
        status.success(),
        "lake build of playground.Mono_df_key failed in {}",
        out.display()
    );
    std::fs::write(out.join("MonoDfKeyProofs.lean"), MONO_DF_KEY_PROOFS)
        .expect("write key-recovery lemma");
    let check = std::process::Command::new("lake")
        .args(["env", "lean", "MonoDfKeyProofs.lean"])
        .current_dir(&out)
        .output()
        .expect("invoke lake env lean");
    assert!(
        check.status.success(),
        "key-recovery lemma failed in {}:\n{}{}",
        out.display(),
        String::from_utf8_lossy(&check.stdout),
        String::from_utf8_lossy(&check.stderr),
    );
}

/// hashi `treasury::{mint_balance, burn}` shape: a map entry keyed by a struct
/// over a type param (`Key<TreasuryCap<T>>`), borrowed `&mut` in one function
/// and written back by another. `Shelf` is the same shape over a `Table` with
/// a value-form child (`push_back` returns the new list, not a reference).
const GENERIC_MAP_KEY_SOURCE: &str = r#"module playground::generic_map_key;

use sui::balance::Balance;
use sui::coin::TreasuryCap;
use sui::object_bag::ObjectBag;
use sui::table::Table;

public struct Marker has drop {}

public struct Key<phantom T> has copy, drop, store {}

public struct Treasury has store {
    objects: ObjectBag,
}

fun treasury_cap<T>(self: &mut Treasury): &mut TreasuryCap<T> {
    &mut self.objects[Key<TreasuryCap<T>> {}]
}

public fun mint_balance<T>(self: &mut Treasury, amount: u64): Balance<T> {
    self.treasury_cap<T>().mint_balance(amount)
}

public fun burn<T>(self: &mut Treasury, balance: Balance<T>) {
    self.treasury_cap<T>().supply_mut().decrease_supply(balance);
}

public fun burn_inline<T>(self: &mut Treasury, balance: Balance<T>) {
    let cap: &mut TreasuryCap<T> = &mut self.objects[Key<TreasuryCap<T>> {}];
    cap.supply_mut().decrease_supply(balance);
}

public fun burn_marker(self: &mut Treasury, balance: Balance<Marker>) {
    self.treasury_cap<Marker>().supply_mut().decrease_supply(balance);
}

public struct PageKey<phantom T> has copy, drop, store {}

public struct Shelf<phantom T> has store {
    pages: Table<PageKey<T>, vector<u64>>,
}

fun pages_mut<T>(self: &mut Shelf<T>): &mut vector<u64> {
    &mut self.pages[PageKey<T> {}]
}

public fun add_page<T>(self: &mut Shelf<T>, n: u64) {
    self.pages_mut().push_back(n);
}

#[spec(prove, target = playground::generic_map_key::mint_balance, ignore_abort)]
public fun mint_balance_spec<T>(self: &mut Treasury, amount: u64): Balance<T> {
    mint_balance(self, amount)
}

#[spec(prove, target = playground::generic_map_key::burn, ignore_abort)]
public fun burn_spec<T>(self: &mut Treasury, balance: Balance<T>) {
    burn(self, balance)
}

#[spec(prove, target = playground::generic_map_key::burn_inline, ignore_abort)]
public fun burn_inline_spec<T>(self: &mut Treasury, balance: Balance<T>) {
    burn_inline(self, balance)
}

#[spec(prove, target = playground::generic_map_key::burn_marker, ignore_abort)]
public fun burn_marker_spec(self: &mut Treasury, balance: Balance<Marker>) {
    burn_marker(self, balance)
}

#[spec(prove, target = playground::generic_map_key::add_page, ignore_abort)]
public fun add_page_spec<T>(self: &mut Shelf<T>, n: u64) {
    add_page(self, n)
}
"#;

/// Each function's result holds the entry stored back under the key the
/// borrow used. A writeback that fails to recover the key leaves the map as
/// it was, and none of these is provable.
const GENERIC_MAP_KEY_PROOFS: &str = r#"import playground.Generic_map_key

open playground.Generic_map_key

theorem mint_balance_stores_the_cap (T : Type) [DecidableEq T] [Inhabited T]
    [HasCode _root_.TyCode T] [HasCode _root_.BagU T] (self : Mutation Treasury)
    (amount : BoundedNat (2^64)) :
    ∃ cap, (mint_balance T self amount).2.val.objects =
      _root_.Object_bag.set (Key (_root_.Coin.TreasuryCap T)) (_root_.Coin.TreasuryCap T)
        self.val.objects { dummy_field := false } cap := by
  apply Exists.intro
  simp [mint_balance, treasury_cap, _root_.Coin.mint_balance,
    Prover.Mutation.Mutation.writeBackMapKeyLast, Prover.Mutation.Mutation.borrowMapKey,
    Prover.Mutation.Mutation.borrowField, Prover.Mutation.Mutation.set,
    Prover.Mutation.Mutation.updateValue, Prover.Mutation.Mutation.ofLocal]
  exact rfl

theorem burn_stores_the_cap (T : Type) [DecidableEq T] [Inhabited T]
    [HasCode _root_.TyCode T] [HasCode _root_.BagU T] (self : Mutation Treasury)
    (balance : _root_.Balance.Balance T) :
    ∃ cap, (burn T self balance).val.objects =
      _root_.Object_bag.set (Key (_root_.Coin.TreasuryCap T)) (_root_.Coin.TreasuryCap T)
        self.val.objects { dummy_field := false } cap := by
  apply Exists.intro
  simp [burn, treasury_cap, _root_.Coin.supply_mut,
    Prover.Mutation.Mutation.writeBackMapKeyLast, Prover.Mutation.Mutation.borrowMapKey,
    Prover.Mutation.Mutation.borrowField, Prover.Mutation.Mutation.set,
    Prover.Mutation.Mutation.updateValue, Prover.Mutation.Mutation.ofLocal]
  exact rfl

theorem burn_inline_stores_the_cap (T : Type) [DecidableEq T] [Inhabited T]
    [HasCode _root_.TyCode T] [HasCode _root_.BagU T] (self : Mutation Treasury)
    (balance : _root_.Balance.Balance T) :
    ∃ cap, (burn_inline T self balance).val.objects =
      _root_.Object_bag.set (Key (_root_.Coin.TreasuryCap T)) (_root_.Coin.TreasuryCap T)
        self.val.objects { dummy_field := false } cap := by
  apply Exists.intro
  simp [burn_inline, _root_.Coin.supply_mut,
    Prover.Mutation.Mutation.writeBackMapKeyLast, Prover.Mutation.Mutation.borrowMapKey,
    Prover.Mutation.Mutation.borrowField, Prover.Mutation.Mutation.set,
    Prover.Mutation.Mutation.updateValue, Prover.Mutation.Mutation.ofLocal]
  exact rfl

theorem burn_marker_stores_the_cap (self : Mutation Treasury)
    (balance : _root_.Balance.Balance Marker) :
    ∃ cap, (burn_marker self balance).val.objects =
      _root_.Object_bag.set (Key (_root_.Coin.TreasuryCap Marker)) (_root_.Coin.TreasuryCap Marker)
        self.val.objects { dummy_field := false } cap := by
  apply Exists.intro
  simp [burn_marker, treasury_cap, _root_.Coin.supply_mut,
    Prover.Mutation.Mutation.writeBackMapKeyLast, Prover.Mutation.Mutation.borrowMapKey,
    Prover.Mutation.Mutation.borrowField, Prover.Mutation.Mutation.set,
    Prover.Mutation.Mutation.updateValue, Prover.Mutation.Mutation.ofLocal]
  exact rfl

theorem add_page_stores_the_pages (T : Type) [DecidableEq T] [Inhabited T]
    [HasCode _root_.TyCode T] (self : Mutation (Shelf T)) (n : BoundedNat (2^64)) :
    (add_page T self n).val.pages =
      _root_.Table.set (PageKey T) (List (BoundedNat (2^64))) self.val.pages
        { dummy_field := false }
        (_root_.MoveVector.push_back _
          (_root_.Table.borrow (PageKey T) (List (BoundedNat (2^64))) self.val.pages
            { dummy_field := false }) n) := by
  simp [add_page, pages_mut,
    Prover.Mutation.Mutation.writeBackMapKeyLast, Prover.Mutation.Mutation.borrowMapKey,
    Prover.Mutation.Mutation.borrowField, Prover.Mutation.Mutation.set,
    Prover.Mutation.Mutation.updateValue, Prover.Mutation.Mutation.ofLocal]
"#;

/// Regression: a `&mut` map entry whose key is a struct over a type param,
/// written back where the key was not captured at a local borrow site.
/// `mint_balance` / `burn` borrow in the callee `treasury_cap<T>()`;
/// `burn_inline` borrows locally but mutates through `supply_mut()`, a second
/// `&mut`-returning call; `add_page` writes back a value-form child. Each
/// rendered `sorry` ("MapKey writeback into a non-native-map parent (no
/// recoverable key)"), because the writeback matched only a per-type `AnyKey`
/// constructor and such a key has none. `burn_marker`, the monomorphic caller,
/// rendered, matched its own constructor against the `AnyKey.ofDyn` key the
/// generic helper had wrapped, and took the no-op arm: the burn never reached
/// the bag. The writeback now recovers the key in the encoding the borrow
/// used, and the proofs below check the entry is stored.
#[test]
fn generic_struct_map_key_writeback_lake_builds() {
    let _cwd = lock_process_cwd();
    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() {
        eprintln!("FOXY_SKIP_LAKE_TEST set; skipping");
        return;
    }
    if which("lake").is_none() {
        eprintln!("lake not on PATH; skipping Lean lake test");
        return;
    }
    let temp = TempDir::new().expect("tempdir");
    let pkg = temp.path().join("generic-map-key-package");
    let sources = pkg.join("sources");
    std::fs::create_dir_all(&sources).expect("create package sources");
    std::fs::copy(
        get_local_packages_dir()
            .join("playground")
            .join("Move.toml"),
        pkg.join("Move.toml"),
    )
    .expect("copy Move.toml");
    std::fs::write(sources.join("generic_map_key.move"), GENERIC_MAP_KEY_SOURCE)
        .expect("write Move test source");
    let out = temp.path().join("generic-map-key-output");
    std::fs::create_dir_all(&out).expect("create output dir");

    tokio::runtime::Runtime::new()
        .unwrap()
        .block_on(execute(
            Some(&pkg),
            LeanConfig {
                keep_temp: false,
                generate_only: true,
                verbose: false,
                dump_bytecode: false,
                stats: false,
                ci: true,
                build_olean_seed: None,
                generation_mode: LeanGenerationMode::All,
                include_all: false,
                strict: true,
                audit_proofs: false,
                audit_existing: false,
                audit_strict_statements: false,
                audit_clean_room: false,
                clean_room_generation: false,
                generation_cache_only: false,
                dump_ir: None,
                dump_ir_stages: None,
                dump_ir_function: None,
            },
            test_build_config(),
            TargetFilterOptions::default(),
            TestConfig::default(),
            Some(&out),
        ))
        .expect("strict render");

    let module = std::fs::read_to_string(out.join("playground/Generic_map_key.lean"))
        .expect("read rendered playground/Generic_map_key.lean");
    assert!(
        !module.contains("sorry"),
        "no function may fall back to sorry:\n{module}"
    );
    let body = |name: &str| -> String {
        module
            .split_once(&format!("\ndef {name} "))
            .unwrap_or_else(|| panic!("{name} body"))
            .1
            .split_once("\n\n")
            .unwrap_or_else(|| panic!("end of {name}"))
            .0
            .to_string()
    };
    let cap_key = "AnyKey.toDyn? (A := ((Key ((_root_.Coin.TreasuryCap t_tv0)))))";
    for name in ["mint_balance", "burn", "burn_inline"] {
        let rendered = body(name);
        assert!(
            rendered.contains(cap_key)
                && rendered.contains("| some k_v => _root_.Object_bag.set _ _ p k_v v | none => p"),
            "{name} must recover the ofDyn key and store the cap:\n{rendered}"
        );
    }
    let marker = body("burn_marker");
    assert!(
        marker.contains("| AnyKey.k_S_playground__generic_map_key__Key_S_coin__TreasuryCap_S_playground__generic_map_key__Marker k_c => some k_c")
            && marker.contains("| k_d => AnyKey.toDyn? (A := ((Key ((_root_.Coin.TreasuryCap Marker))))) k_d")
            && marker.contains("| some k_v => _root_.Object_bag.set _ _ p k_v v | none => p"),
        "the monomorphic writeback must accept the key in either encoding:\n{marker}"
    );
    let add_page = body("add_page");
    assert!(
        add_page.contains("AnyKey.toDyn? (A := ((PageKey t_tv0)))")
            && add_page.contains("| some k_v => _root_.Table.set _ _ p k_v v | none => p")
            && add_page.contains("(@Prover.Mutation.Mutation.set AnyKey _ t_t2_0 "),
        "add_page must thread the borrow path into the value-form child:\n{add_page}"
    );

    let status = std::process::Command::new("lake")
        .args(["build", "Generated.AnyKey", "playground.Generic_map_key"])
        .current_dir(&out)
        .status()
        .expect("invoke lake");
    assert!(
        status.success(),
        "lake build of playground.Generic_map_key failed in {}",
        out.display()
    );
    std::fs::write(out.join("GenericMapKeyProofs.lean"), GENERIC_MAP_KEY_PROOFS)
        .expect("write store-back lemmas");
    let check = std::process::Command::new("lake")
        .args(["env", "lean", "GenericMapKeyProofs.lean"])
        .current_dir(&out)
        .output()
        .expect("invoke lake env lean");
    assert!(
        check.status.success(),
        "store-back lemmas failed in {}:\n{}{}",
        out.display(),
        String::from_utf8_lossy(&check.stdout),
        String::from_utf8_lossy(&check.stderr),
    );
}

/// A map-entry borrow helper in a LEMMA package (`Pyth` is one by name):
/// it has no encoding for `Key<T>` and leaves the `AnyKey.unit` placeholder
/// on the path it returns.
const LEMMA_PACKAGE_MAP_KEY_HELPER: &str = r#"module pyth::store;

use sui::table::Table;

public struct Key<phantom T> has copy, drop, store {}

public struct Slot has store { due: u64 }

public struct Store<phantom T> has store {
    entries: Table<Key<T>, u64>,
    slots: Table<Key<T>, Slot>,
}

public fun entry_mut<T>(self: &mut Store<T>): &mut u64 {
    &mut self.entries[Key<T> {}]
}

public fun due_mut<T>(self: &mut Store<T>): &mut u64 {
    &mut self.slots[Key<T> {}].due
}
"#;

const LEMMA_PACKAGE_MAP_KEY_CALLER: &str = r#"module playground::uses_store;

use pyth::store::Store;

public fun bump<T>(s: &mut Store<T>) {
    let e = s.entry_mut();
    *e = *e + 1;
}

public fun bump_part<T>(s: &mut Store<T>) {
    let due = s.due_mut();
    *due = *due + 1;
}

#[spec(prove, target = playground::uses_store::bump, ignore_abort)]
public fun bump_spec<T>(s: &mut Store<T>) {
    bump(s)
}

#[spec(prove, target = playground::uses_store::bump_part, ignore_abort)]
public fun bump_part_spec<T>(s: &mut Store<T>) {
    bump_part(s)
}
"#;

/// The `AnyKey.toDyn?` recovery of `generic_struct_map_key_writeback_lake_builds`
/// must not be taken for a `&mut` a lemma-package helper returned: the key on
/// that path is the `AnyKey.unit` placeholder, `toDyn?` answers `none`, and the
/// write would be dropped without a trace (a spec saying the table is unchanged
/// would prove). The caller keeps its render error instead.
#[test]
fn generic_struct_map_key_from_lemma_package_stays_unrendered() {
    let _cwd = lock_process_cwd();
    if which("lake").is_none() {
        eprintln!("lake not on PATH; skipping Lean generation test");
        return;
    }
    let temp = TempDir::new().expect("tempdir");
    let helper = temp.path().join("Pyth");
    std::fs::create_dir_all(helper.join("sources")).expect("create helper package");
    std::fs::write(
        helper.join("Move.toml"),
        "[package]\nname = \"Pyth\"\nedition = \"2024.beta\"\n\n\
         [addresses]\npyth = \"0x0\"\n\n[dependencies]\n",
    )
    .expect("write helper Move.toml");
    std::fs::write(
        helper.join("sources").join("store.move"),
        LEMMA_PACKAGE_MAP_KEY_HELPER,
    )
    .expect("write helper source");
    let pkg = temp.path().join("caller");
    std::fs::create_dir_all(pkg.join("sources")).expect("create caller package");
    std::fs::write(
        pkg.join("Move.toml"),
        "[package]\nname = \"playground\"\nedition = \"2024.beta\"\n\n\
         [addresses]\nplayground = \"0x0\"\n\n\
         [dependencies]\nPyth = { local = \"../Pyth\" }\n",
    )
    .expect("write caller Move.toml");
    std::fs::write(
        pkg.join("sources").join("uses_store.move"),
        LEMMA_PACKAGE_MAP_KEY_CALLER,
    )
    .expect("write caller source");
    let out = temp.path().join("caller-output");
    std::fs::create_dir_all(&out).expect("create output dir");

    tokio::runtime::Runtime::new()
        .unwrap()
        .block_on(execute(
            Some(&pkg),
            LeanConfig {
                keep_temp: false,
                generate_only: true,
                verbose: false,
                dump_bytecode: false,
                stats: false,
                ci: true,
                build_olean_seed: None,
                generation_mode: LeanGenerationMode::All,
                include_all: false,
                strict: false,
                audit_proofs: false,
                audit_existing: false,
                audit_strict_statements: false,
                audit_clean_room: false,
                clean_room_generation: false,
                generation_cache_only: false,
                dump_ir: None,
                dump_ir_stages: None,
                dump_ir_function: None,
            },
            test_build_config(),
            TargetFilterOptions::default(),
            TestConfig::default(),
            Some(&out),
        ))
        .expect("render");

    let helper_module = std::fs::read_to_string(out.join("Pyth/Store.lean"))
        .expect("read rendered Pyth/Store.lean");
    assert!(
        helper_module.contains("AnyKey.unit (fun p _ => _root_.Table.borrow"),
        "the lemma-package helper is expected to leave the placeholder key:\n{helper_module}"
    );
    let module = std::fs::read_to_string(out.join("playground/Uses_store.lean"))
        .expect("read rendered playground/Uses_store.lean");
    for (name, reason) in [
        ("bump", "MapKey writeback into a non-native-map parent"),
        ("bump_part", "cannot be traced back to it"),
    ] {
        let body = module
            .split_once(&format!("\ndef {name} "))
            .unwrap_or_else(|| panic!("{name} body"))
            .1
            .split_once("\n\n")
            .unwrap_or_else(|| panic!("end of {name}"))
            .0;
        assert!(
            body.contains(reason) && !body.contains("toDyn?"),
            "a key the helper never wrapped with ofDyn must not be recovered with toDyn?:\n{body}"
        );
    }
}

const ENTRY_AFTER_REMOVAL_SOURCE: &str = r#"module ledger::m;

use sui::bag::Bag;
use sui::table::Table;

public enum Side has copy, drop { Front, Back }
public struct Book has store {
    rows: Table<u64, vector<u64>>,
    grids: Table<u64, vector<vector<u64>>>,
    notes: Bag,
}

fun set_head(v: &mut vector<u64>, n: u64) {
    let head = &mut v[0];
    *head = n;
}

public fun remove_then_write(b: &mut Book, k: u64, n: u64): u64 {
    let v = b.rows.borrow_mut(k);
    let gone = v.remove(0);
    let head = &mut v[0];
    *head = n;
    gone
}

public fun swap_remove_then_call(b: &mut Book, k: u64, n: u64) {
    let v = b.rows.borrow_mut(k);
    v.swap_remove(0);
    set_head(v, n);
}

public fun write_between_pops(b: &mut Book, k: u64, n: u64) {
    let v = b.rows.borrow_mut(k);
    v.pop_back();
    let head = &mut v[0];
    *head = n;
    v.pop_back();
}

public fun inner_vector(b: &mut Book, k: u64, n: u64) {
    let row = &mut b.grids.borrow_mut(k)[1];
    row.remove(0);
    let head = &mut row[0];
    *head = n;
}

public fun bag_entry(b: &mut Book, k: u64, n: u64) {
    let v: &mut vector<u64> = b.notes.borrow_mut(k);
    v.remove(0);
    set_head(v, n);
}

public fun branches(b: &mut Book, k: u64, front: bool, n: u64) {
    let v = b.rows.borrow_mut(k);
    if (front) { v.remove(0); } else { set_head(v, 0); v.pop_back(); };
    let last = v.length() - 1;
    let tail = &mut v[last];
    *tail = n;
}

public fun match_arms(b: &mut Book, k: u64, side: Side, n: u64) {
    let v = b.rows.borrow_mut(k);
    match (side) {
        Side::Front => { v.remove(0); },
        Side::Back => { v.pop_back(); },
    };
    set_head(v, n);
}

/// Take `amount` off the front, splitting the entry it runs out in.
public fun take(b: &mut Book, k: u64, amount: u64): u64 {
    let v = b.rows.borrow_mut(k);
    let mut left = amount;
    while (left > 0 && v.length() > 0) {
        let head = &mut v[0];
        if (*head <= left) {
            left = left - *head;
            v.remove(0);
        } else {
            *head = *head - left;
            left = 0;
        };
    };
    left
}

#[spec(prove, target = ledger::m::remove_then_write, ignore_abort)]
fun remove_then_write_spec(b: &mut Book, k: u64, n: u64): u64 { remove_then_write(b, k, n) }

#[spec(prove, target = ledger::m::swap_remove_then_call, ignore_abort)]
fun swap_remove_then_call_spec(b: &mut Book, k: u64, n: u64) { swap_remove_then_call(b, k, n) }

#[spec(prove, target = ledger::m::write_between_pops, ignore_abort)]
fun write_between_pops_spec(b: &mut Book, k: u64, n: u64) { write_between_pops(b, k, n) }

#[spec(prove, target = ledger::m::inner_vector, ignore_abort)]
fun inner_vector_spec(b: &mut Book, k: u64, n: u64) { inner_vector(b, k, n) }

#[spec(prove, target = ledger::m::bag_entry, ignore_abort)]
fun bag_entry_spec(b: &mut Book, k: u64, n: u64) { bag_entry(b, k, n) }

#[spec(prove, target = ledger::m::branches, ignore_abort)]
fun branches_spec(b: &mut Book, k: u64, front: bool, n: u64) { branches(b, k, front, n) }

#[spec(prove, target = ledger::m::match_arms, ignore_abort)]
fun match_arms_spec(b: &mut Book, k: u64, side: Side, n: u64) { match_arms(b, k, side, n) }

#[spec(prove, target = ledger::m::take, ignore_abort)]
fun take_spec(b: &mut Book, k: u64, amount: u64): u64 { take(b, k, amount) }
"#;

const ENTRY_AFTER_REMOVAL_EVAL: &str = r#"import ledger.M

open ledger.M

abbrev N := BoundedNat (2^64)

def entry (T : Type) [Inhabited T] (v : T) : Table.Table N T :=
  { (default : Table.Table N T) with dynamic_fields := [(3, default), (7, v)] }

def book : Mutation Book := Prover.Mutation.Mutation.ofParam 0
  { rows := entry (List N) [10, 20, 30]
    grids := entry (List (List N)) [[1], [2, 3, 4]]
    notes := Bag.add N (List N) default 7 [10, 20, 30] }

def row (b : Mutation Book) : List N := Table.borrow N (List N) b.val.rows 7

#guard row book = [10, 20, 30]
#guard (remove_then_write book 7 5).1 = 10
#guard row (remove_then_write book 7 5).2 = [5, 30]
#guard row (swap_remove_then_call book 7 5) = [5, 20]
#guard row (write_between_pops book 7 5) = [5]
#guard Table.borrow N (List (List N)) (inner_vector book 7 5).val.grids 7 = [[1], [5, 4]]
#guard Bag.borrow N (List N) (bag_entry book 7 5).val.notes 7 = [5, 30]
#guard row (branches book 7 true 5) = [20, 5]
#guard row (branches book 7 false 5) = [0, 5]
#guard row (match_arms book 7 .Front 5) = [5, 30]
#guard row (match_arms book 7 .Back 5) = [5, 20]
#guard row (take book 7 15).2 = [15, 30]
#guard row (take book 7 30).2 = [30]
#guard (take book 7 70).1 = 10
#guard row (take book 7 70).2 = []
"#;

/// Regression: a `&mut` into a container entry, passed to a native (`remove`)
/// and then written through again. The native hands back the bare new value, and
/// the next use wrapped it as a new root (`Mutation.ofLocal`) with no borrow
/// path. The writeback into the container reads its key from that path, so it
/// returned the container unchanged: `remove_then_write` left `[10, 20, 30]`
/// where Move leaves `[5, 30]`, and dropped the removal along with the write.
#[test]
fn container_entry_writes_after_a_removal_reach_the_container() {
    generate_and_evaluate(
        "ledger",
        "m",
        ENTRY_AFTER_REMOVAL_SOURCE,
        "ledger.M",
        ENTRY_AFTER_REMOVAL_EVAL,
    );
}

const CHOSEN_REFERENCE_SOURCE: &str = r#"module ledger::m;

public struct Slot has copy, drop, store { due: u64, paid: u64 }
public struct Page has copy, drop, store { slot: Slot, spare: Slot }

fun slot(n: u64): Slot { Slot { due: n, paid: 0 } }

fun pick(x: &mut Slot, y: &mut Slot, c: bool): &mut Slot { if (c) x else y }
fun pick_slot(x: &mut Page, y: &mut Page, c: bool): &mut Slot {
    if (c) &mut x.slot else &mut y.slot
}

public fun in_place(c: bool): vector<u64> {
    let mut x = slot(1);
    let mut y = slot(2);
    let r = if (c) &mut x else &mut y;
    r.due = 7;
    vector[x.due, y.due]
}

public fun by_helper(c: bool): vector<u64> {
    let mut x = slot(1);
    let mut y = slot(2);
    pick(&mut x, &mut y, c).due = 7;
    vector[x.due, y.due]
}

public fun fields_of_one(c: bool): vector<u64> {
    let mut p = Page { slot: slot(1), spare: slot(2) };
    pick(&mut p.slot, &mut p.spare, c).due = 7;
    vector[p.slot.due, p.spare.due]
}

public fun fields_of_two(c: bool): vector<u64> {
    let mut p = Page { slot: slot(1), spare: slot(3) };
    let mut q = Page { slot: slot(2), spare: slot(4) };
    pick_slot(&mut p, &mut q, c).due = 7;
    vector[p.slot.due, q.slot.due]
}

#[spec(prove, target = ledger::m::in_place, ignore_abort)]
fun in_place_spec(c: bool): vector<u64> { in_place(c) }

#[spec(prove, target = ledger::m::by_helper, ignore_abort)]
fun by_helper_spec(c: bool): vector<u64> { by_helper(c) }

#[spec(prove, target = ledger::m::fields_of_one, ignore_abort)]
fun fields_of_one_spec(c: bool): vector<u64> { fields_of_one(c) }

#[spec(prove, target = ledger::m::fields_of_two, ignore_abort)]
fun fields_of_two_spec(c: bool): vector<u64> { fields_of_two(c) }
"#;

const CHOSEN_REFERENCE_EVAL: &str = r#"import ledger.M

open ledger.M

-- What the Move VM returns for each.
#guard in_place true = [7, 2]
#guard in_place false = [1, 7]
#guard by_helper true = [7, 2]
#guard by_helper false = [1, 7]
#guard fields_of_one true = [7, 2]
#guard fields_of_one false = [1, 7]
#guard fields_of_two true = [7, 2]
#guard fields_of_two false = [1, 7]
"#;

/// Regression: a write through a reference chosen between two places. The
/// check that says which place was chosen was dropped when the liveness rerun
/// put a `Destroy` block between it and the write-backs it guards, so the first
/// place never got the write: `in_place true` read back `[1, 2]`.
#[test]
fn chosen_reference_writes_reach_the_chosen_place() {
    generate_and_evaluate(
        "ledger",
        "m",
        CHOSEN_REFERENCE_SOURCE,
        "ledger.M",
        CHOSEN_REFERENCE_EVAL,
    );
}

const REASSIGNED_REFERENCE_SOURCE: &str = r#"module ledger::m;

public struct Slot has copy, drop, store { due: u64, paid: u64 }

fun slot(n: u64): Slot { Slot { due: n, paid: 0 } }

public fun in_one_branch(c: bool): vector<u64> {
    let mut x = slot(1);
    let mut y = slot(2);
    let mut r = &mut x;
    r.due = 7;
    if (c) { r = &mut y };
    r.paid = 8;
    vector[x.due, x.paid, y.due, y.paid]
}

public fun borrowed_before(c: bool): vector<u64> {
    let mut x = slot(1);
    let mut y = slot(2);
    let mut z = slot(3);
    let mut r = &mut x;
    r.paid = 1;
    let p = &mut r.due;
    if (c) { r = &mut y } else { r = &mut z };
    *p = 7;
    r.paid = 8;
    vector[x.due, x.paid, y.due, y.paid, z.due, z.paid]
}

fun swap(x: &mut Slot, y: &mut Slot) {
    let mut lo = x;
    let mut hi = y;
    if (lo.due > hi.due) { let t = lo; lo = hi; hi = t; };
    lo.paid = 1;
    hi.paid = 2;
}

public fun swapped(a: u64, b: u64): vector<u64> {
    let mut x = slot(a);
    let mut y = slot(b);
    swap(&mut x, &mut y);
    vector[x.due, x.paid, y.due, y.paid]
}

fun take(a: &mut Slot, b: &mut Slot, w: &mut Slot, n: &mut u64, c: bool, d: bool) {
    let cur;
    let mut best = w;
    if (c) {
        if (d) { cur = a; cur.due = 7; best = cur } else { cur = b; cur.due = 9; best = cur };
        *n = 1;
    };
    best.paid = 8;
}

public fun taken_from_another(c: bool, d: bool): vector<u64> {
    let mut a = slot(1);
    let mut b = slot(2);
    let mut w = slot(3);
    let mut n = 0;
    take(&mut a, &mut b, &mut w, &mut n, c, d);
    vector[a.due, a.paid, b.due, b.paid, w.due, w.paid]
}

#[spec(prove, target = ledger::m::in_one_branch, ignore_abort)]
fun in_one_branch_spec(c: bool): vector<u64> { in_one_branch(c) }

#[spec(prove, target = ledger::m::borrowed_before, ignore_abort)]
fun borrowed_before_spec(c: bool): vector<u64> { borrowed_before(c) }

#[spec(prove, target = ledger::m::swapped, ignore_abort)]
fun swapped_spec(a: u64, b: u64): vector<u64> { swapped(a, b) }

#[spec(prove, target = ledger::m::taken_from_another, ignore_abort)]
fun taken_from_another_spec(c: bool, d: bool): vector<u64> { taken_from_another(c, d) }
"#;

const REASSIGNED_REFERENCE_EVAL: &str = r#"import ledger.M

open ledger.M

-- What Move returns for each.
#guard in_one_branch true = [7, 0, 2, 8]
#guard in_one_branch false = [7, 8, 2, 0]
#guard borrowed_before true = [7, 1, 2, 8, 3, 0]
#guard borrowed_before false = [7, 1, 2, 0, 3, 8]
#guard swapped 5 3 = [5, 2, 3, 1]
#guard swapped 3 5 = [3, 1, 5, 2]
#guard taken_from_another true true = [7, 8, 2, 0, 3, 0]
#guard taken_from_another true false = [1, 0, 9, 8, 3, 0]
#guard taken_from_another false true = [1, 0, 2, 0, 3, 8]
"#;

/// Regression: a reference assigned again in one branch. The write made
/// through it before the branch was lost.
#[test]
fn chosen_reference_assigned_again_keeps_earlier_writes() {
    generate_and_evaluate(
        "ledger",
        "m",
        REASSIGNED_REFERENCE_SOURCE,
        "ledger.M",
        REASSIGNED_REFERENCE_EVAL,
    );
}

const REASSIGNED_IN_LOOP_SOURCE: &str = r#"module ledger::m;

public struct Slot has copy, drop, store { due: u64, paid: u64 }

fun steps(x: &mut Slot, y: &mut Slot, n: u64) {
    let mut r = x;
    r.due = 7;
    let mut i = 0;
    while (i < n) {
        r.paid = i;
        if (i == 1) { r = y };
        i = i + 1;
    };
    r.paid = 8;
}

public fun in_a_loop(n: u64): vector<u64> {
    let mut x = Slot { due: 1, paid: 0 };
    let mut y = Slot { due: 2, paid: 0 };
    steps(&mut x, &mut y, n);
    vector[x.due, x.paid, y.due, y.paid]
}

#[spec(prove, target = ledger::m::in_a_loop, ignore_abort)]
fun in_a_loop_spec(n: u64): vector<u64> { in_a_loop(n) }
"#;

const REASSIGNED_IN_LOOP_EVAL: &str = r#"import ledger.M

open ledger.M

-- What Move returns for each.
#guard in_a_loop 0 = [7, 8, 2, 0]
#guard in_a_loop 1 = [7, 8, 2, 0]
#guard in_a_loop 2 = [7, 1, 2, 8]
#guard in_a_loop 3 = [7, 1, 2, 8]
"#;

/// Regression: the same in a loop, where the reference has another source in the next step.
#[test]
fn chosen_reference_assigned_again_in_a_loop() {
    generate_and_evaluate(
        "ledger",
        "m",
        REASSIGNED_IN_LOOP_SOURCE,
        "ledger.M",
        REASSIGNED_IN_LOOP_EVAL,
    );
}

const ENTRY_AFTER_UNIT_CALL_SOURCE: &str = r#"module ledger::m;

use sui::object_table::ObjectTable;
use sui::table::Table;
use sui::vec_set::VecSet;

public struct Entry has key, store { id: UID, n: u64 }
public struct Book has store {
    rows: Table<u64, vector<u64>>,
    sets: Table<u64, VecSet<u64>>,
    counts: Table<u64, Table<u64, u64>>,
    entries: Table<u64, ObjectTable<u64, Entry>>,
}

fun insert_twice(s: &mut VecSet<u64>, n: u64) {
    s.insert(n);
    s.insert(n + 1);
}

public fun push_back_then_write(b: &mut Book, k: u64, n: u64) {
    let v = b.rows.borrow_mut(k);
    v.push_back(n);
    let head = &mut v[0];
    *head = n;
}

public fun reorder_then_write(b: &mut Book, k: u64, n: u64) {
    let v = b.rows.borrow_mut(k);
    v.append(vector[n]);
    v.insert(n, 0);
    v.reverse();
    v.swap(0, 1);
    let head = &mut v[0];
    *head = 0;
}

public fun merge(b: &mut Book, k: u64, n: u64) {
    let v = b.rows.borrow_mut(k);
    v.push_back(n);
    if (v.length() > 3) {
        let gone = v.remove(0);
        let head = &mut v[0];
        *head = *head + gone;
    };
}

public fun set_entry(b: &mut Book, k: u64, n: u64) {
    let s = b.sets.borrow_mut(k);
    s.remove(&1);
    insert_twice(s, n);
}

public fun table_entry(b: &mut Book, k: u64, n: u64) {
    let t = b.counts.borrow_mut(k);
    t.add(3, 0);
    let count = t.borrow_mut(2);
    *count = n;
}

public fun object_table_entry(b: &mut Book, k: u64, e: Entry, n: u64) {
    let t = b.entries.borrow_mut(k);
    t.add(3, e);
    let entry = t.borrow_mut(3);
    entry.n = n;
}

#[spec(prove, target = ledger::m::push_back_then_write, ignore_abort)]
fun push_back_then_write_spec(b: &mut Book, k: u64, n: u64) { push_back_then_write(b, k, n) }

#[spec(prove, target = ledger::m::reorder_then_write, ignore_abort)]
fun reorder_then_write_spec(b: &mut Book, k: u64, n: u64) { reorder_then_write(b, k, n) }

#[spec(prove, target = ledger::m::merge, ignore_abort)]
fun merge_spec(b: &mut Book, k: u64, n: u64) { merge(b, k, n) }

#[spec(prove, target = ledger::m::set_entry, ignore_abort)]
fun set_entry_spec(b: &mut Book, k: u64, n: u64) { set_entry(b, k, n) }

#[spec(prove, target = ledger::m::table_entry, ignore_abort)]
fun table_entry_spec(b: &mut Book, k: u64, n: u64) { table_entry(b, k, n) }

#[spec(prove, target = ledger::m::object_table_entry, ignore_abort)]
fun object_table_entry_spec(
    b: &mut Book,
    k: u64,
    e: Entry,
    n: u64,
) { object_table_entry(b, k, e, n) }
"#;

const ENTRY_AFTER_UNIT_CALL_EVAL: &str = r#"import ledger.M

open ledger.M

abbrev N := BoundedNat (2^64)

def entry (T : Type) [Inhabited T] (v : T) : Table.Table N T :=
  { (default : Table.Table N T) with dynamic_fields := [(3, default), (7, v)] }

def book : Mutation Book := Prover.Mutation.Mutation.ofParam 0
  { rows := entry (List N) [10, 20, 30]
    sets := entry (Vec_set.VecSet N) { contents := [1, 2] }
    counts := entry (Table.Table N N) { (default : Table.Table N N) with dynamic_fields := [(1, 11), (2, 22)] }
    entries := entry (Object_table.ObjectTable N Entry) default }

def row (b : Mutation Book) : List N := Table.borrow N (List N) b.val.rows 7

#guard row (push_back_then_write book 7 5) = [5, 20, 30, 5]
#guard row (reorder_then_write book 7 5) = [0, 5, 20, 10, 5]
#guard row (merge book 7 5) = [30, 30, 5]
#guard (Table.borrow N (Vec_set.VecSet N) (set_entry book 7 5).val.sets 7).contents = [2, 5, 6]
#guard (Table.borrow N (Table.Table N N) (table_entry book 7 5).val.counts 7).dynamic_fields
  = [(1, 11), (2, 5), (3, 0)]
#guard (Object_table.borrow N Entry
  (Table.borrow N (Object_table.ObjectTable N Entry)
    (object_table_entry book 7 default 5).val.entries 7) 3).n = 5
"#;

/// The same for natives that return nothing in Move (`push_back`, `insert`).
/// Borrowing from what they hand back did not even generate: stage 7 panicked on
/// "Borrow VecIndex of non-vector type Tuple([MutableRef ..])".
#[test]
fn container_entry_writes_after_a_unit_call_reach_the_container() {
    generate_and_evaluate(
        "ledger",
        "m",
        ENTRY_AFTER_UNIT_CALL_SOURCE,
        "ledger.M",
        ENTRY_AFTER_UNIT_CALL_EVAL,
    );
}

const ENTRY_RENDER_SOURCE: &str = r#"module ledger::m;

use sui::table::Table;

public fun write_only(t: &mut Table<u64, vector<u64>>, k: u64, n: u64) {
    let v = t.borrow_mut(k);
    let head = &mut v[0];
    *head = n;
}

public fun remove_only(t: &mut Table<u64, vector<u64>>, k: u64): u64 {
    t.borrow_mut(k).remove(0)
}

public fun local_only(n: u64): vector<u64> {
    let mut v = vector[n, n];
    v.push_back(n);
    set_head(&mut v, 0);
    v
}

fun set_head(v: &mut vector<u64>, n: u64) {
    let head = &mut v[0];
    *head = n;
}

/// Which table `v` was borrowed from is only known when it runs.
public fun either(
    t: &mut Table<u64, vector<u64>>,
    u: &mut Table<u64, vector<u64>>,
    k: u64,
    first: bool,
    n: u64,
) {
    let v = if (first) {
        let v = t.borrow_mut(k);
        v.remove(0);
        v
    } else {
        let v = u.borrow_mut(k);
        v.pop_back();
        v
    };
    set_head(v, n);
}

#[spec(prove, target = ledger::m::write_only, ignore_abort)]
fun write_only_spec(t: &mut Table<u64, vector<u64>>, k: u64, n: u64) { write_only(t, k, n) }

#[spec(prove, target = ledger::m::remove_only, ignore_abort)]
fun remove_only_spec(t: &mut Table<u64, vector<u64>>, k: u64): u64 { remove_only(t, k) }

#[spec(prove, target = ledger::m::local_only, ignore_abort)]
fun local_only_spec(n: u64): vector<u64> { local_only(n) }

#[spec(prove, target = ledger::m::either, ignore_abort)]
fun either_spec(
    t: &mut Table<u64, vector<u64>>,
    u: &mut Table<u64, vector<u64>>,
    k: u64,
    first: bool,
    n: u64,
) { either(t, u, k, first, n) }
"#;

/// What the render gave for these before the tests above were fixed, to the
/// character: a native's result that goes straight back into its container, a
/// write with no native before it, and a local, which has no borrow path.
const ENTRY_RENDER_UNCHANGED: [&str; 3] = [
    r#"def write_only (t : (Mutation ((_root_.Table.Table (BoundedNat (2^64)) (List (BoundedNat (2^64))))))) (k : BoundedNat (2^64)) (n : BoundedNat (2^64)) : (Mutation ((_root_.Table.Table (BoundedNat (2^64)) (List (BoundedNat (2^64)))))) :=
  let t_t4_0 := (@Prover.Mutation.Mutation.borrowMapKey AnyKey _ (List (BoundedNat (2^64))) t (AnyKey.k_u64 k) (fun p k => match k with | AnyKey.k_u64 k_v => _root_.Table.borrow _ _ p k_v | _ => default))
  let t_t6_0 := (@Prover.Mutation.Mutation.borrowVecIndex AnyKey _ t_t4_0 ((0 : BoundedNat (2^64))).val _)
  let t_t6_1 := (@Prover.Mutation.Mutation.set AnyKey _ t_t6_0 n)
  let t_t4_1 := (@Prover.Mutation.Mutation.set AnyKey _ t_t4_0 ((List.set (t_t4_0.val) ((0 : BoundedNat (2^64))).val (t_t6_1.val))))
  let t_t0_1 := (@Prover.Mutation.Mutation.set AnyKey _ t ((_root_.Table.set (BoundedNat (2^64)) (List (BoundedNat (2^64))) (t.val) k (t_t4_1.val))))
  (t_t0_1)"#,
    r#"def remove_only (t : (Mutation ((_root_.Table.Table (BoundedNat (2^64)) (List (BoundedNat (2^64))))))) (k : BoundedNat (2^64)) : (BoundedNat (2^64) × (Mutation ((_root_.Table.Table (BoundedNat (2^64)) (List (BoundedNat (2^64))))))) :=
  let t_t2_0 := (@Prover.Mutation.Mutation.borrowMapKey AnyKey _ (List (BoundedNat (2^64))) t (AnyKey.k_u64 k) (fun p k => match k with | AnyKey.k_u64 k_v => _root_.Table.borrow _ _ p k_v | _ => default))
  let (t_t4_0, t_t2_1) := (_root_.MoveVector.remove (BoundedNat (2^64)) t_t2_0.val (0 : BoundedNat (2^64)))
  let t_t0_1 := (@Prover.Mutation.Mutation.set AnyKey _ t (@Prover.Mutation.Mutation.writeBackMapKeyLast AnyKey _ _ (fun p k v => match k with | AnyKey.k_u64 k_v => _root_.Table.set _ _ p k_v v | _ => p) t (@Prover.Mutation.Mutation.set AnyKey _ t_t2_0 t_t2_1)).val)
  (t_t4_0, t_t0_1)"#,
    r#"def local_only (n : BoundedNat (2^64)) : (List (BoundedNat (2^64))) :=
  let t_t2_0 := (_root_.MoveVector.empty (BoundedNat (2^64)))
  let t_t3_0 := (@Prover.Mutation.Mutation.ofLocal AnyKey _ 181071710 t_t2_0)
  let t_t3_1 := (_root_.MoveVector.push_back (BoundedNat (2^64)) t_t3_0.val n)
  let t_t3_2 := (_root_.MoveVector.push_back (BoundedNat (2^64)) t_t3_1 n)
  let t_t2_1 := (t_t3_2)
  let t_t4_0 := (@Prover.Mutation.Mutation.ofLocal AnyKey _ 181071711 t_t2_1)
  let t_t4_1 := (_root_.MoveVector.push_back (BoundedNat (2^64)) t_t4_0.val n)
  let t_t1_1 := (t_t4_1)
  let t_t5_0 := (@Prover.Mutation.Mutation.ofLocal AnyKey _ 181070622 t_t1_1)
  let t_t5_1 := (ledger.M.set_head t_t5_0 (0 : BoundedNat (2^64)))
  (t_t5_1.val)"#,
];

/// A value that may be the new state of either of two borrows is refused rather
/// than written back to neither, and the shapes that were right do not change.
#[test]
fn container_entry_of_an_unknown_container_is_refused() {
    let _cwd = lock_process_cwd();
    let temp = TempDir::new().expect("tempdir");
    let (out, generated) = generate_one_module_package(&temp, "ledger", "m", ENTRY_RENDER_SOURCE);
    generated.expect("generate");
    let module = std::fs::read_to_string(out.join("ledger/M.lean")).expect("read ledger/M.lean");
    let either = module
        .split_once("\ndef either ")
        .expect("either")
        .1
        .split_once("\n\n")
        .expect("end of either")
        .0;
    assert!(
        either.contains("sorry  -- render fallback") && either.contains("borrow path is not known"),
        "a write to one of two containers must not be rendered as a write to neither:\n{either}"
    );
    for expected in ENTRY_RENDER_UNCHANGED {
        assert!(
            module.contains(&format!("\n{expected}\n")),
            "expected, unchanged:\n{expected}\ngot:\n{module}"
        );
    }
}

const FIELD_ENTRY_SOURCE: &str = r#"module ledger::m;

use sui::bag::Bag;
use sui::dynamic_field as df;
use sui::vec_map::{Self, VecMap};

public struct Slot has copy, drop, store { due: u64, paid: u64 }
public enum Kind has copy, drop, store { Open { n: u64 }, Closed }
public struct Page has copy, drop, store {
    slot: Slot,
    slots: vector<Slot>,
    named: VecMap<u64, Slot>,
    kind: Kind,
}
public struct Book has key { id: UID, bag: Bag }

fun page(n: u64): Page {
    let mut named = vec_map::empty();
    named.insert(4, Slot { due: n + 3, paid: 0 });
    Page {
        slot: Slot { due: n, paid: 0 },
        slots: vector[Slot { due: n + 1, paid: 0 }, Slot { due: n + 2, paid: 0 }],
        named,
        kind: Kind::Open { n: n + 4 },
    }
}

fun page_mut(id: &mut UID, k: u64): &mut Page { df::borrow_mut(id, k) }
fun slot_mut(id: &mut UID, k: u64): &mut Slot { &mut df::borrow_mut<u64, Page>(id, k).slot }
fun slot_mut_2(id: &mut UID, k: u64): &mut Slot { slot_mut(id, k) }
fun due_mut(id: &mut UID, k: u64, i: u64): &mut u64 { &mut page_mut(id, k).slots[i].due }
fun named_mut(id: &mut UID, k: u64, i: u64): &mut u64 { &mut page_mut(id, k).named.get_mut(&i).due }
fun open_mut(id: &mut UID, k: u64): &mut u64 {
    match (&mut page_mut(id, k).kind) {
        Kind::Open { n } => n,
        Kind::Closed => abort 1,
    }
}
fun book_due_mut(b: &mut Book, k: u64, i: u64): &mut u64 {
    &mut df::borrow_mut<u64, Page>(&mut b.id, k).slots[i].due
}
fun bag_due_mut(b: &mut Book, k: u64): &mut u64 { &mut b.bag.borrow_mut<u64, Slot>(k).due }

fun row(id: &UID, k: u64): vector<u64> {
    let p = df::borrow<u64, Page>(id, k);
    let open = match (&p.kind) { Kind::Open { n } => *n, Kind::Closed => 0 };
    vector[p.slot.due, p.slots[0].due, p.slots[1].due, p.named.get(&4).due, open]
}

public fun part(id: &mut UID): vector<u64> {
    df::add(id, 1u64, page(10));
    slot_mut(id, 1).due = 7;
    row(id, 1)
}

public fun through_two_helpers(id: &mut UID): vector<u64> {
    df::add(id, 1u64, page(10));
    slot_mut_2(id, 1).due = 7;
    row(id, 1)
}

public fun in_a_branch(id: &mut UID, go: bool): vector<u64> {
    df::add(id, 1u64, page(10));
    if (go) {
        slot_mut(id, 1).due = 7;
    };
    row(id, 1)
}

public fun whole(id: &mut UID): vector<u64> {
    df::add(id, 1u64, page(10));
    *page_mut(id, 1) = page(20);
    row(id, 1)
}

public fun elements(id: &mut UID): vector<u64> {
    df::add(id, 1u64, page(10));
    *due_mut(id, 1, 1) = 7;
    *named_mut(id, 1, 4) = 8;
    *open_mut(id, 1) = 9;
    row(id, 1)
}

/// Each write goes to the entry its own reference was borrowed from.
public fun two_keys(id: &mut UID, a: u64, b: u64): vector<u64> {
    df::add(id, a, page(10));
    df::add(id, b, page(20));
    let first = df::borrow_mut<u64, Page>(id, a);
    first.slot.due = 7;
    let second = page_mut(id, b);
    second.slot.due = 8;
    let third = df::borrow_mut<u64, Page>(id, b);
    third.slots[0].due = 9;
    let mut seen = row(id, a);
    seen.append(row(id, b));
    seen
}

public fun of_an_object(b: &mut Book): vector<u64> {
    df::add(&mut b.id, 1u64, page(10));
    *book_due_mut(b, 1, 1) = 7;
    row(&b.id, 1)
}

public fun bag_entry(b: &mut Book): u64 {
    b.bag.add(1u64, Slot { due: 10, paid: 0 });
    *bag_due_mut(b, 1) = 7;
    b.bag.borrow<u64, Slot>(1).due
}

#[spec(prove, target = ledger::m::part, ignore_abort)]
fun part_spec(id: &mut UID): vector<u64> { part(id) }

#[spec(prove, target = ledger::m::through_two_helpers, ignore_abort)]
fun through_two_helpers_spec(id: &mut UID): vector<u64> { through_two_helpers(id) }

#[spec(prove, target = ledger::m::in_a_branch, ignore_abort)]
fun in_a_branch_spec(id: &mut UID, go: bool): vector<u64> { in_a_branch(id, go) }

#[spec(prove, target = ledger::m::whole, ignore_abort)]
fun whole_spec(id: &mut UID): vector<u64> { whole(id) }

#[spec(prove, target = ledger::m::elements, ignore_abort)]
fun elements_spec(id: &mut UID): vector<u64> { elements(id) }

#[spec(prove, target = ledger::m::two_keys, ignore_abort)]
fun two_keys_spec(id: &mut UID, a: u64, b: u64): vector<u64> { two_keys(id, a, b) }

#[spec(prove, target = ledger::m::of_an_object, ignore_abort)]
fun of_an_object_spec(b: &mut Book): vector<u64> { of_an_object(b) }

#[spec(prove, target = ledger::m::bag_entry, ignore_abort)]
fun bag_entry_spec(b: &mut Book): u64 { bag_entry(b) }
"#;

const FIELD_ENTRY_EVAL: &str = r#"import ledger.M

open ledger.M

def id0 : Mutation _root_.Object.UID := Prover.Mutation.Mutation.ofParam 0 default
def b0 : Mutation Book := Prover.Mutation.Mutation.ofParam 0 default

-- What the Move VM returns for each.
#guard (part id0 default).1 = [7, 11, 12, 13, 14]
#guard (through_two_helpers id0 default).1 = [7, 11, 12, 13, 14]
#guard (in_a_branch id0 true default).1 = [7, 11, 12, 13, 14]
#guard (in_a_branch id0 false default).1 = [10, 11, 12, 13, 14]
#guard (whole id0 default).1 = [20, 21, 22, 23, 24]
#guard (elements id0 default).1 = [10, 11, 7, 8, 9]
#guard (two_keys id0 1 2 default).1 = [7, 11, 12, 13, 14, 8, 9, 22, 23, 24]
#guard (of_an_object b0 default).1 = [10, 11, 7, 13, 14]
#guard (bag_entry b0).1.val = 7
"#;

/// Regression: a helper borrows a dynamic field and returns a `&mut` to a part
/// of its value. The caller's write through that reference never reached the
/// stored field when the helper was given the `UID` itself, when the part sat
/// under a vector element or an enum payload, or when it was a bag entry:
/// `part` read back `due = 10` after writing 7.
#[test]
fn returned_field_entry_writes_reach_the_field() {
    generate_and_evaluate(
        "ledger",
        "m",
        FIELD_ENTRY_SOURCE,
        "ledger.M",
        FIELD_ENTRY_EVAL,
    );
}

const ONE_OF_TWO_PLACES_SOURCE: &str = r#"module ledger::m;

use sui::dynamic_field as df;

public struct Page has copy, drop, store {
    left: vector<u64>,
    right: vector<u64>,
    spare: Option<u64>,
}

fun head_mut(id: &mut UID, c: bool): &mut u64 {
    let p = df::borrow_mut<u64, Page>(id, 1);
    if (c) &mut p.left[0] else &mut p.right[0]
}

fun spare_mut(id: &mut UID, c: bool): &mut u64 {
    let p = df::borrow_mut<u64, Page>(id, 1);
    if (c) &mut p.left[1] else p.spare.borrow_mut()
}

fun last_mut(id: &mut UID): &mut u64 { &mut df::borrow_mut<u64, vector<u64>>(id, 2)[1] }

fun add_page(id: &mut UID) {
    df::add(id, 1u64, Page { left: vector[1, 2], right: vector[3], spare: option::some(4) });
}

fun row(id: &UID): vector<u64> {
    let p = df::borrow<u64, Page>(id, 1);
    vector[p.left[0], p.left[1], p.right[0], *p.spare.borrow()]
}

public fun elements(id: &mut UID, c: bool): vector<u64> {
    add_page(id);
    *head_mut(id, c) = 7;
    row(id)
}

public fun element_or_option(id: &mut UID, c: bool): vector<u64> {
    add_page(id);
    *spare_mut(id, c) = 7;
    row(id)
}

public fun of_a_vector(id: &mut UID): vector<u64> {
    df::add(id, 2u64, vector[1u64, 2]);
    *last_mut(id) = 7;
    *df::borrow<u64, vector<u64>>(id, 2)
}

#[spec(prove, target = ledger::m::elements, ignore_abort)]
fun elements_spec(id: &mut UID, c: bool): vector<u64> { elements(id, c) }

#[spec(prove, target = ledger::m::element_or_option, ignore_abort)]
fun element_or_option_spec(id: &mut UID, c: bool): vector<u64> { element_or_option(id, c) }

#[spec(prove, target = ledger::m::of_a_vector, ignore_abort)]
fun of_a_vector_spec(id: &mut UID): vector<u64> { of_a_vector(id) }
"#;

const ONE_OF_TWO_PLACES_EVAL: &str = r#"import ledger.M

open ledger.M

def id0 : Mutation _root_.Object.UID := Prover.Mutation.Mutation.ofParam 0 default

-- What the Move VM returns for each.
#guard (elements id0 true default).1 = [7, 2, 3, 4]
#guard (elements id0 false default).1 = [1, 2, 7, 4]
#guard (element_or_option id0 true default).1 = [1, 7, 3, 4]
#guard (element_or_option id0 false default).1 = [1, 2, 3, 7]
#guard (of_a_vector id0 default).1 = [1, 7]
"#;

/// Regression: a helper returns one of two places inside a dynamic field, and
/// the place is a vector element or an `Option`'s content. The check for which
/// place was chosen looked for a map key where the path has a vector index, so
/// the write was lost and `elements` read back `[1, 2, 3, 4]`. The same
/// happened when the field's value is itself a vector.
#[test]
fn returned_field_entry_of_two_places_is_written() {
    generate_and_evaluate(
        "ledger",
        "m",
        ONE_OF_TWO_PLACES_SOURCE,
        "ledger.M",
        ONE_OF_TWO_PLACES_EVAL,
    );
}

const ONE_OF_TWO_FIELDS_SOURCE: &str = r#"module ledger::m;

use sui::dynamic_field as df;

public struct Slot has copy, drop, store { due: u64, paid: u64 }

fun slot_mut(id: &mut UID, k: u64): &mut Slot { df::borrow_mut(id, k) }

fun add_slots(id: &mut UID) {
    df::add(id, 1u64, Slot { due: 1, paid: 0 });
    df::add(id, 2u64, Slot { due: 2, paid: 0 });
}

fun row(id: &UID): vector<u64> {
    let x = df::borrow<u64, Slot>(id, 1);
    let y = df::borrow<u64, Slot>(id, 2);
    vector[x.due, x.paid, y.due, y.paid]
}

public fun chosen(id: &mut UID, c: bool): vector<u64> {
    add_slots(id);
    let r = if (c) df::borrow_mut<u64, Slot>(id, 1) else slot_mut(id, 2);
    r.due = 7;
    row(id)
}

public fun chosen_in_place(id: &mut UID, c: bool): vector<u64> {
    add_slots(id);
    let r = if (c) df::borrow_mut<u64, Slot>(id, 1) else df::borrow_mut<u64, Slot>(id, 2);
    r.due = 7;
    row(id)
}

public fun chosen_the_other_way(id: &mut UID, c: bool): vector<u64> {
    add_slots(id);
    let r = if (c) slot_mut(id, 1) else df::borrow_mut<u64, Slot>(id, 2);
    r.due = 7;
    row(id)
}

public fun key_changed(id: &mut UID, mut k: u64, c: bool): vector<u64> {
    add_slots(id);
    let r = df::borrow_mut<u64, Slot>(id, k);
    if (c) { k = k + 1; };
    r.due = k + 6;
    row(id)
}

public fun key_changed_in_a_loop(id: &mut UID): vector<u64> {
    add_slots(id);
    let mut k = 1;
    while (k < 3) {
        let r = df::borrow_mut<u64, Slot>(id, k);
        k = k + 1;
        r.due = k + 6;
    };
    row(id)
}

fun slot_of(x: &mut UID, y: &mut UID, c: bool): &mut Slot {
    if (c) slot_mut(x, 1) else slot_mut(y, 1)
}

fun pick(x: &mut UID, y: &mut UID, c: bool): &mut UID { if (c) x else y }

fun slot_or(id: &mut UID, s: &mut Slot, c: bool): &mut Slot { if (c) slot_mut(id, 1) else s }

public fun of_two_objects(x: &mut UID, y: &mut UID, c: bool): vector<u64> {
    add_slots(x);
    add_slots(y);
    slot_of(x, y, c).due = 7;
    vector[row(x)[0], row(y)[0]]
}

public fun of_a_picked_object(x: &mut UID, y: &mut UID, c: bool): vector<u64> {
    add_slots(x);
    add_slots(y);
    slot_mut(pick(x, y, c), 1).due = 7;
    vector[row(x)[0], row(y)[0]]
}

public fun or_a_parameter(id: &mut UID, c: bool): vector<u64> {
    add_slots(id);
    let mut s = Slot { due: 3, paid: 0 };
    slot_or(id, &mut s, c).due = 7;
    vector[row(id)[0], s.due]
}

#[spec(prove, target = ledger::m::chosen, ignore_abort)]
fun chosen_spec(id: &mut UID, c: bool): vector<u64> { chosen(id, c) }

#[spec(prove, target = ledger::m::chosen_in_place, ignore_abort)]
fun chosen_in_place_spec(id: &mut UID, c: bool): vector<u64> { chosen_in_place(id, c) }

#[spec(prove, target = ledger::m::chosen_the_other_way, ignore_abort)]
fun chosen_the_other_way_spec(id: &mut UID, c: bool): vector<u64> { chosen_the_other_way(id, c) }

#[spec(prove, target = ledger::m::key_changed, ignore_abort)]
fun key_changed_spec(id: &mut UID, k: u64, c: bool): vector<u64> { key_changed(id, k, c) }

#[spec(prove, target = ledger::m::key_changed_in_a_loop, ignore_abort)]
fun key_changed_in_a_loop_spec(id: &mut UID): vector<u64> { key_changed_in_a_loop(id) }

#[spec(prove, target = ledger::m::of_two_objects, ignore_abort)]
fun of_two_objects_spec(x: &mut UID, y: &mut UID, c: bool): vector<u64> { of_two_objects(x, y, c) }

#[spec(prove, target = ledger::m::of_a_picked_object, ignore_abort)]
fun of_a_picked_object_spec(x: &mut UID, y: &mut UID, c: bool): vector<u64> {
    of_a_picked_object(x, y, c)
}

#[spec(prove, target = ledger::m::or_a_parameter, ignore_abort)]
fun or_a_parameter_spec(id: &mut UID, c: bool): vector<u64> { or_a_parameter(id, c) }
"#;

const ONE_OF_TWO_FIELDS_EVAL: &str = r#"import ledger.M

open ledger.M

def id0 : Mutation _root_.Object.UID := Prover.Mutation.Mutation.ofParam 0 default

def id1 : Mutation _root_.Object.UID :=
  Prover.Mutation.Mutation.ofParam 0 { id := ⟨⟨1001, by decide⟩⟩, key := 1001 }
def id2 : Mutation _root_.Object.UID :=
  Prover.Mutation.Mutation.ofParam 1 { id := ⟨⟨1002, by decide⟩⟩, key := 1002 }

-- What the Move VM returns for each.
#guard (chosen id0 true default).1 = [7, 0, 2, 0]
#guard (chosen id0 false default).1 = [1, 0, 7, 0]
#guard (chosen_in_place id0 true default).1 = [7, 0, 2, 0]
#guard (chosen_in_place id0 false default).1 = [1, 0, 7, 0]
#guard (chosen_the_other_way id0 true default).1 = [7, 0, 2, 0]
#guard (chosen_the_other_way id0 false default).1 = [1, 0, 7, 0]
#guard (key_changed id0 1 true default).1 = [8, 0, 2, 0]
#guard (key_changed id0 1 false default).1 = [7, 0, 2, 0]
#guard (key_changed_in_a_loop id0 default).1 = [8, 0, 9, 0]
#guard (of_two_objects id1 id2 true default).1 = [7, 1]
#guard (of_two_objects id1 id2 false default).1 = [1, 7]
#guard (of_a_picked_object id1 id2 true default).1 = [7, 1]
#guard (of_a_picked_object id1 id2 false default).1 = [1, 7]
#guard (or_a_parameter id0 true default).1 = [7, 3]
#guard (or_a_parameter id0 false default).1 = [1, 7]
"#;

/// Regression: a reference to one of two dynamic fields, of one object or of
/// two, chosen in a branch. The write went to the field borrowed last in the
/// text, and to the key's new value where the key changed before the write.
#[test]
fn returned_field_entry_of_two_fields_is_written() {
    generate_and_evaluate(
        "ledger",
        "m",
        ONE_OF_TWO_FIELDS_SOURCE,
        "ledger.M",
        ONE_OF_TWO_FIELDS_EVAL,
    );
}

const ENTRY_IN_A_CONTAINER_SOURCE: &str = r#"module ledger::m;

use sui::dynamic_field as df;
use sui::vec_map::{Self, VecMap};

public enum Kind has copy, drop, store { Open { n: u64 }, Closed }
public struct Tag<phantom T> has copy, drop, store {}
public struct Tagged<phantom T> has copy, drop, store { m: VecMap<Tag<T>, u64> }
public struct Named<K: copy + drop + store> has copy, drop, store { m: VecMap<K, u64> }

fun open_mut(id: &mut UID, i: u64): &mut u64 {
    match (&mut df::borrow_mut<u64, vector<Kind>>(id, 1)[i]) {
        Kind::Open { n } => n,
        Kind::Closed => abort 1,
    }
}

fun open(k: &Kind): u64 { match (k) { Kind::Open { n } => *n, Kind::Closed => 0 } }

fun tagged_mut<T>(id: &mut UID): &mut u64 {
    df::borrow_mut<u64, Tagged<T>>(id, 1).m.get_mut(&Tag<T> {})
}

fun named_mut<K: copy + drop + store>(id: &mut UID, k: K): &mut u64 {
    df::borrow_mut<u64, Named<K>>(id, 1).m.get_mut(&k)
}

fun inner_mut(id: &mut UID, i: u64): &mut vector<u64> {
    &mut df::borrow_mut<u64, vector<vector<u64>>>(id, 1)[i]
}

public fun enum_in_a_vector(id: &mut UID): vector<u64> {
    df::add(id, 1u64, vector[Kind::Open { n: 1 }, Kind::Open { n: 2 }]);
    *open_mut(id, 1) = 7;
    let v = df::borrow<u64, vector<Kind>>(id, 1);
    vector[open(&v[0]), open(&v[1])]
}

public fun map_by_generic_struct(id: &mut UID): vector<u64> {
    let mut m = vec_map::empty();
    m.insert(Tag<u64> {}, 1);
    df::add(id, 1u64, Tagged<u64> { m });
    *tagged_mut<u64>(id) = 7;
    vector[*df::borrow<u64, Tagged<u64>>(id, 1).m.get(&Tag<u64> {})]
}

public fun map_by_type_parameter(id: &mut UID): vector<u64> {
    let mut m = vec_map::empty();
    m.insert(@0x3, 1);
    m.insert(@0x4, 2);
    df::add(id, 1u64, Named<address> { m });
    *named_mut(id, @0x4) = 7;
    let m = &df::borrow<u64, Named<address>>(id, 1).m;
    vector[*m.get(&@0x3), *m.get(&@0x4)]
}

public fun push_to_an_inner_vector(id: &mut UID): vector<u64> {
    df::add(id, 1u64, vector[vector[1u64], vector[2]]);
    inner_mut(id, 1).push_back(7);
    let v = df::borrow<u64, vector<vector<u64>>>(id, 1);
    vector[v[0].length(), v[1].length(), v[1][1]]
}

#[spec(prove, target = ledger::m::enum_in_a_vector, ignore_abort)]
fun enum_in_a_vector_spec(id: &mut UID): vector<u64> { enum_in_a_vector(id) }

#[spec(prove, target = ledger::m::map_by_generic_struct, ignore_abort)]
fun map_by_generic_struct_spec(id: &mut UID): vector<u64> { map_by_generic_struct(id) }

#[spec(prove, target = ledger::m::map_by_type_parameter, ignore_abort)]
fun map_by_type_parameter_spec(id: &mut UID): vector<u64> { map_by_type_parameter(id) }

#[spec(prove, target = ledger::m::push_to_an_inner_vector, ignore_abort)]
fun push_to_an_inner_vector_spec(id: &mut UID): vector<u64> { push_to_an_inner_vector(id) }
"#;

const ENTRY_IN_A_CONTAINER_EVAL: &str = r#"import ledger.M

open ledger.M

def id0 : Mutation _root_.Object.UID := Prover.Mutation.Mutation.ofParam 0 default

-- What the Move VM returns for each.
#guard (enum_in_a_vector id0 default).1 = [1, 7]
#guard (map_by_generic_struct id0 default).1 = [7]
#guard (map_by_type_parameter id0 default).1 = [1, 7]
#guard (push_to_an_inner_vector id0 default).1 = [1, 2, 7]
"#;

/// Regression: each of these four writes stopped the whole package from
/// generating: an enum below a vector, a map keyed by a generic struct or by a
/// type parameter, and a native call on an inner vector.
#[test]
fn returned_field_entry_in_a_container_generates() {
    generate_and_evaluate(
        "ledger",
        "m",
        ENTRY_IN_A_CONTAINER_SOURCE,
        "ledger.M",
        ENTRY_IN_A_CONTAINER_EVAL,
    );
}

const ENTRY_BY_KEY_SOURCE: &str = r#"module ledger::m;

use sui::bag::Bag;
use sui::dynamic_field as df;
use sui::table::Table;

public struct Id has copy, drop, store { n: u64 }
public struct Tag<phantom T> has copy, drop, store {}
public struct Slot has copy, drop, store { due: u64, paid: u64 }
public struct Book has store { slots: Table<Tag<u64>, Slot> }

fun slot(n: u64): Slot { Slot { due: n, paid: 0 } }

fun due_mut<T>(t: &mut Table<Tag<T>, Slot>): &mut u64 { &mut t.borrow_mut(Tag<T> {}).due }
fun first_mut(t: &mut Table<Id, Slot>, key: Id, _other: Id): &mut Slot { t.borrow_mut(key) }
fun slot_mut(t: &mut Table<Id, Slot>, key: Id): &mut Slot { t.borrow_mut(key) }
fun next_mut(t: &mut Table<Id, Slot>, key: Id): &mut Slot { t.borrow_mut(Id { n: key.n + 1 }) }

fun set_due(n: u64, s: &mut Slot) { s.due = n; }

fun add_slots(t: &mut Table<Id, Slot>) {
    t.add(Id { n: 1 }, slot(1));
    t.add(Id { n: 2 }, slot(2));
}

fun row(t: &Table<Id, Slot>): vector<u64> {
    vector[t.borrow(Id { n: 1 }).due, t.borrow(Id { n: 2 }).due]
}

public fun generic_key(t: &mut Table<Tag<u64>, Slot>): u64 {
    t.add(Tag<u64> {}, slot(1));
    *due_mut(t) = 7;
    t.borrow(Tag<u64> {}).due
}

public fun generic_key_in_a_struct(b: &mut Book): u64 {
    b.slots.add(Tag<u64> {}, slot(1));
    *due_mut(&mut b.slots) = 7;
    b.slots.borrow(Tag<u64> {}).due
}

public fun key_before_another(t: &mut Table<Id, Slot>): vector<u64> {
    add_slots(t);
    first_mut(t, Id { n: 1 }, Id { n: 2 }).due = 7;
    row(t)
}

public fun computed_key(t: &mut Table<Id, Slot>): vector<u64> {
    add_slots(t);
    next_mut(t, Id { n: 1 }).due = 7;
    row(t)
}

public fun after_a_removal(t: &mut Table<Id, Slot>): vector<u64> {
    add_slots(t);
    t.add(Id { n: 3 }, slot(3));
    let gone = t.remove(Id { n: 3 });
    set_due(gone.due + 4, t.borrow_mut(Id { n: 1 }));
    row(t)
}

public fun chosen_after_a_removal(t: &mut Table<Id, Slot>, c: bool): vector<u64> {
    add_slots(t);
    t.add(Id { n: 3 }, slot(3));
    let gone = t.remove(Id { n: 3 });
    let r = if (c) t.borrow_mut(Id { n: 1 }) else t.borrow_mut(Id { n: 2 });
    r.due = gone.due + 4;
    row(t)
}

public fun after_a_look(t: &mut Table<Id, Slot>): vector<u64> {
    add_slots(t);
    let seen = slot_mut(t, Id { n: 1 }).due;
    set_due(seen + 6, t.borrow_mut(Id { n: 2 }));
    row(t)
}

public fun bag_in_a_field(id: &mut UID, bag: Bag): vector<u64> {
    df::add(id, 1u64, bag);
    df::borrow_mut<u64, Bag>(id, 1).add(5u64, 7u64);
    df::borrow_mut<u64, Bag>(id, 1).add(6u64, 8u64);
    let gone = df::borrow_mut<u64, Bag>(id, 1).remove<u64, u64>(6);
    let bag = df::borrow<u64, Bag>(id, 1);
    vector[bag.length(), *bag.borrow<u64, u64>(5), gone]
}

#[spec(prove, target = ledger::m::generic_key, ignore_abort)]
fun generic_key_spec(t: &mut Table<Tag<u64>, Slot>): u64 { generic_key(t) }

#[spec(prove, target = ledger::m::generic_key_in_a_struct, ignore_abort)]
fun generic_key_in_a_struct_spec(b: &mut Book): u64 { generic_key_in_a_struct(b) }

#[spec(prove, target = ledger::m::key_before_another, ignore_abort)]
fun key_before_another_spec(t: &mut Table<Id, Slot>): vector<u64> { key_before_another(t) }

#[spec(prove, target = ledger::m::computed_key, ignore_abort)]
fun computed_key_spec(t: &mut Table<Id, Slot>): vector<u64> { computed_key(t) }

#[spec(prove, target = ledger::m::after_a_removal, ignore_abort)]
fun after_a_removal_spec(t: &mut Table<Id, Slot>): vector<u64> { after_a_removal(t) }

#[spec(prove, target = ledger::m::chosen_after_a_removal, ignore_abort)]
fun chosen_after_a_removal_spec(t: &mut Table<Id, Slot>, c: bool): vector<u64> {
    chosen_after_a_removal(t, c)
}

#[spec(prove, target = ledger::m::after_a_look, ignore_abort)]
fun after_a_look_spec(t: &mut Table<Id, Slot>): vector<u64> { after_a_look(t) }

#[spec(prove, target = ledger::m::bag_in_a_field, ignore_abort)]
fun bag_in_a_field_spec(id: &mut UID, bag: Bag): vector<u64> { bag_in_a_field(id, bag) }
"#;

const ENTRY_BY_KEY_EVAL: &str = r#"import ledger.M

open ledger.M

def id0 : Mutation _root_.Object.UID := Prover.Mutation.Mutation.ofParam 0 default
def b0 : Mutation Book := Prover.Mutation.Mutation.ofParam 0 default
def t0 : Mutation (_root_.Table.Table Id Slot) := Prover.Mutation.Mutation.ofParam 0 default

-- What the Move VM returns for each.
#guard (generic_key (Prover.Mutation.Mutation.ofParam 0 default)).1.val = 7
#guard (generic_key_in_a_struct b0).1.val = 7
#guard (key_before_another t0).1 = [7, 2]
#guard (computed_key t0).1 = [1, 7]
#guard (after_a_removal t0).1 = [7, 2]
#guard (chosen_after_a_removal t0 true).1 = [7, 2]
#guard (chosen_after_a_removal t0 false).1 = [1, 7]
#guard (after_a_look t0).1 = [1, 7]
#guard (bag_in_a_field id0 default default).1 = [1, 7, 8]
"#;

/// Regression: a write through a helper went to no entry when the key was a
/// generic struct, and to the entry of the helper's last argument when that was
/// not the key. After `remove(t, a)` a write to another entry could go to `a`,
/// when the reference was handed to a helper or chosen in a branch. Three
/// borrows of one bag in a dynamic field did not generate.
#[test]
fn returned_field_entry_is_written_at_the_key_it_was_borrowed_with() {
    generate_and_evaluate(
        "ledger",
        "m",
        ENTRY_BY_KEY_SOURCE,
        "ledger.M",
        ENTRY_BY_KEY_EVAL,
    );
}

const FIELD_ENTRY_RENDER_SOURCE: &str = r#"module ledger::m;

use sui::dynamic_field as df;
use sui::dynamic_object_field as dof;

public struct Slot has copy, drop, store { due: u64, paid: u64 }
public struct Page has copy, drop, store { slot: Slot }
public struct Shelf has key, store { id: UID }
public struct Book has key { id: UID }

fun nested_slot_mut(b: &mut Book, k: u64): &mut Slot {
    &mut df::borrow_mut<u64, Page>(&mut dof::borrow_mut<u64, Shelf>(&mut b.id, 1).id, k).slot
}

fun slot_mut(b: &mut Book, k: u64): &mut Slot { &mut df::borrow_mut<u64, Page>(&mut b.id, k).slot }

public fun nested_write(b: &mut Book, k: u64) {
    nested_slot_mut(b, k).due = 7;
}

public fun nested_read(b: &mut Book, k: u64): u64 {
    nested_slot_mut(b, k).due
}

public fun object_write(b: &mut Book, k: u64) {
    slot_mut(b, k).due = 7;
}

public fun inline_write(b: &mut Book, k: u64) {
    let p = df::borrow_mut<u64, Page>(&mut b.id, k);
    p.slot.due = 7;
}

#[spec(prove, target = ledger::m::nested_write, ignore_abort)]
fun nested_write_spec(b: &mut Book, k: u64) { nested_write(b, k) }

#[spec(prove, target = ledger::m::nested_read, ignore_abort)]
fun nested_read_spec(b: &mut Book, k: u64): u64 { nested_read(b, k) }

#[spec(prove, target = ledger::m::object_write, ignore_abort)]
fun object_write_spec(b: &mut Book, k: u64) { object_write(b, k) }

#[spec(prove, target = ledger::m::inline_write, ignore_abort)]
fun inline_write_spec(b: &mut Book, k: u64) { inline_write(b, k) }
"#;

const FIELD_ENTRY_RENDER_UNCHANGED: [&str; 3] = [
    r#"def nested_read (b : (Mutation Book)) (k : BoundedNat (2^64)) (world : World) : (BoundedNat (2^64) × (Mutation Book) × World) :=
  let (t_t2_0, t_t0_1, world_1) := (ledger.M.nested_slot_mut b k world)
  (t_t2_0.val.due, t_t0_1, world_1)"#,
    r#"def object_write (b : (Mutation Book)) (k : BoundedNat (2^64)) (world : World) : ((Mutation Book) × World) :=
  let (t_t3_0, t_t0_1, world_1) := (ledger.M.slot_mut b k world)
  let t_t4_0 := (@Prover.Mutation.Mutation.borrowField AnyKey _ _ t_t3_0 StructIdx.ledger__m__Slot 0 (fun s : Slot => s.due))
  let t_t4_1 := (@Prover.Mutation.Mutation.set AnyKey _ t_t4_0 (7 : BoundedNat (2^64)))
  let t_t3_1 := (@Prover.Mutation.Mutation.set AnyKey _ t_t3_0 ({ t_t3_0.val with due := t_t4_1.val }))
  let (t_t0_2, world_2) := (match (t_t3_1.path.drop t_t0_1.path.length) with
    | .structField _ _ :: .mapKey __k1 :: _ =>
      (match __k1 with
        | AnyKey.k_u64 __k1v =>
          let __dfnode := (_root_.Dynamic_field.borrow (BoundedNat (2^64)) Page (t_t0_1.val).id __k1v world_1).1
          (t_t0_1, _root_.Dynamic_field.set (BoundedNat (2^64)) Page (t_t0_1.val).id __k1v { __dfnode with slot := t_t3_1.val } world_1)
        | _ => (t_t0_1, world_1))
    | _ => (t_t0_1, world_1))
  (t_t0_2, world_2)"#,
    r#"def inline_write (b : (Mutation Book)) (k : BoundedNat (2^64)) (world : World) : ((Mutation Book) × World) :=
  let t_t3_0 := (@Prover.Mutation.Mutation.borrowField AnyKey _ _ b StructIdx.ledger__m__Book 0 (fun s : Book => s.id))
  let (t_t4__dfv_0, world_1) := (_root_.Dynamic_field.borrow (BoundedNat (2^64)) Page t_t3_0.val k world)
  let t_t4_0 := (@Prover.Mutation.Mutation.borrowMapKey AnyKey _ Page t_t3_0 (AnyKey.k_u64 k) (fun _ _ => t_t4__dfv_0))
  let t_t6_0 := (@Prover.Mutation.Mutation.borrowField AnyKey _ _ t_t4_0 StructIdx.ledger__m__Page 0 (fun s : Page => s.slot))
  let t_t7_0 := (@Prover.Mutation.Mutation.borrowField AnyKey _ _ t_t6_0 StructIdx.ledger__m__Slot 0 (fun s : Slot => s.due))
  let t_t7_1 := (@Prover.Mutation.Mutation.set AnyKey _ t_t7_0 (7 : BoundedNat (2^64)))
  let t_t6_1 := (@Prover.Mutation.Mutation.set AnyKey _ t_t6_0 ({ t_t6_0.val with due := t_t7_1.val }))
  let t_t4_1 := (@Prover.Mutation.Mutation.set AnyKey _ t_t4_0 ({ t_t4_0.val with slot := t_t6_1.val }))
  let world_2 := (_root_.Dynamic_field.set (BoundedNat (2^64)) Page t_t3_0.val k t_t4_1.val world_1)
  let t_t0_1 := (@Prover.Mutation.Mutation.set AnyKey _ b ({ b.val with id := t_t3_0.val }))
  (t_t0_1, world_2)"#,
];

/// A write through a reference two dynamic fields deep is refused rather than
/// dropped. Reading through that reference, and the writes that already reached
/// their field, do not change.
#[test]
fn returned_field_entry_write_that_cannot_be_traced_is_refused() {
    let _cwd = lock_process_cwd();
    let temp = TempDir::new().expect("tempdir");
    let (out, generated) =
        generate_one_module_package(&temp, "ledger", "m", FIELD_ENTRY_RENDER_SOURCE);
    generated.expect("generate");
    let module = std::fs::read_to_string(out.join("ledger/M.lean")).expect("read ledger/M.lean");
    let nested_write = module
        .split_once("\ndef nested_write ")
        .expect("nested_write")
        .1
        .split_once("\n\n")
        .expect("end of nested_write")
        .0;
    assert!(
        nested_write.contains("sorry  -- render fallback")
            && nested_write.contains("cannot be traced back to it"),
        "a dropped write must not be rendered as a clean model:\n{nested_write}"
    );
    for expected in FIELD_ENTRY_RENDER_UNCHANGED {
        assert!(
            module.contains(&format!("\n{expected}\n")),
            "expected, unchanged:\n{expected}\ngot:\n{module}"
        );
    }
}

/// hashi `withdraw::*` / `cert_submission::*` shape: 32 bytes drawn from a new
/// generator, and a contract on `random::generate_bytes` itself that reads the
/// generator through the framework's test-only accessors.
const RANDOM_BYTES_SOURCE: &str = r#"module playground::random_bytes;

use sui::random::{Self, Random, RandomGenerator};

#[spec_only]
use prover::prover::{asserts, ensures};

public fun draw(g: &mut RandomGenerator, n: u16): vector<u8> {
    g.generate_bytes(n)
}

public fun fresh_32(r: &Random, ctx: &mut TxContext): vector<u8> {
    let mut g = random::new_generator(r, ctx);
    g.generate_bytes(32)
}

// Blocks `generate_bytes` derives, one `u16` counter increment each.
#[spec_only]
fun draw_blocks_needed(g: &RandomGenerator, n: u16): u64 {
    let n = n as u64;
    if (g.generator_buffer().length() < n % 32) n / 32 + 1 else n / 32
}

#[spec(prove, target = playground::random_bytes::draw)]
public fun draw_spec(g: &mut RandomGenerator, n: u16): vector<u8> {
    asserts((g.generator_counter() as u64) + draw_blocks_needed(g, n) <= 65535);
    let result = draw(g, n);
    ensures(result.length() == (n as u64));
    result
}

#[spec(prove, target = playground::random_bytes::fresh_32)]
public fun fresh_32_spec(r: &Random, ctx: &mut TxContext): vector<u8> {
    let result = fresh_32(r, ctx);
    ensures(result.length() == 32);
    result
}
"#;

/// The model's length, counter and abort facts, and the rendered obligations
/// of the two functions above: `draw_asserts_correct` is the abort contract
/// stated through the accessors (it aborts exactly when deriving the blocks it
/// needs would overflow the counter).
const RANDOM_BYTES_PROOFS: &str = r#"import playground.Random_bytes

set_option linter.unusedSimpArgs false

open playground.Random_bytes

/-- `generate_bytes` returns as many bytes as were asked for. -/
theorem generate_bytes_returns_the_requested_length (g : _root_.Random.RandomGenerator)
    (n : BoundedNat (2^16)) : (_root_.Random.generate_bytes g n).1.length = n.val :=
  _root_.Random.generate_bytes_length g n

/-- It aborts when a counter increment would overflow `u16`. -/
theorem generate_bytes_aborts_on_counter_overflow :
    _root_.Random.generate_bytes.aborts
      { seed := [], counter := ⟨65535, by decide⟩, buffer := [] } ⟨32, by decide⟩ = true := by
  decide

/-- The counter after a draw that does not abort: one step per derived block. -/
theorem generate_bytes_moves_the_counter_by_the_blocks_derived
    (g : _root_.Random.RandomGenerator) (n : BoundedNat (2^16))
    (h : _root_.Random.generate_bytes.aborts g n = false) :
    (_root_.Random.generate_bytes g n).2.counter.val
      = g.counter.val + _root_.Random.blocks_needed g n :=
  _root_.Random.generate_bytes_counter g n h

/-- The stand-in `generate_u8` value of a new generator is what it was when the
sender rode in the counter. -/
theorem first_u8_of_a_new_generator_is_unchanged (rnd : _root_.Random.Random)
    (ctx : _root_.Tx_context.TxContext) :
    (_root_.Random.generate_u8 (_root_.Random.new_generator rnd ctx).1).1.val
      = ctx.sender.bytes.val % 2^8 := by
  simp [_root_.Random.generate_u8, _root_.Random.new_generator, _root_.Random.counter_bytes]

/-- `draw`'s length contract, on the rendered obligation. -/
theorem draw_correct_holds (g : Mutation _root_.Random.RandomGenerator) (n : BoundedNat (2^16)) :
    draw_correct g n := by
  intro _
  have hlen := _root_.Random.generate_bytes_length g.val n
  have hn : n.val < 18446744073709551616 := Nat.lt_trans n.property (by decide)
  simp [draw_spec.ensures, draw, _root_.MoveVector.length, BoundedNat.eq, BoundedNat.convert, hlen, hn]

/-- A first 32-byte draw of a new generator returns 32 bytes. -/
theorem fresh_32_correct_holds (r : _root_.Random.Random)
    (ctx : Mutation _root_.Tx_context.TxContext) : fresh_32_correct r ctx := by
  have hlen := _root_.Random.generate_bytes_length (_root_.Random.new_generator r ctx.val).1
    (32 : BoundedNat (2^16))
  simp [fresh_32_correct, fresh_32_spec.ensures, fresh_32, _root_.MoveVector.length, BoundedNat.eq,
    Prover.Mutation.Mutation.ofLocal, hlen]
  rfl

/-- The library's fact for callers of `new_generator` + `generate_bytes`, as
`simp` uses it on a rendered abort face. -/
theorem fresh_32_asserts_correct_by_the_library_lemma (r : _root_.Random.Random)
    (ctx : Mutation _root_.Tx_context.TxContext) : fresh_32_asserts_correct r ctx := by
  simp [fresh_32_asserts_correct, fresh_32.aborts, Prover.Mutation.Mutation.ofLocal,
    _root_.Random.generate_bytes_aborts_new_generator]

/-- `fresh_32` never aborts: a new generator starts at counter 0 with an empty
buffer, so its first block cannot overflow the counter. -/
theorem fresh_32_asserts_correct_holds (r : _root_.Random.Random)
    (ctx : Mutation _root_.Tx_context.TxContext) : fresh_32_asserts_correct r ctx := by
  simp [fresh_32_asserts_correct, fresh_32.aborts, Prover.Mutation.Mutation.ofLocal,
    _root_.Random.generate_bytes.aborts, _root_.Random.blocks_needed, _root_.Random.new_generator]
  rfl

/-- The spec helper computes the model's block count. -/
theorem draw_blocks_needed_val (g : _root_.Random.RandomGenerator) (n : BoundedNat (2^16)) :
    (draw_blocks_needed g n).val = _root_.Random.blocks_needed g n := by
  have hn : n.val < 65536 := n.property
  have hc : (BoundedNat.convert n : BoundedU64).val = n.val :=
    BoundedNat.convert_val_of_lt n (by omega)
  have hdiv : (BoundedNat.div (BoundedNat.convert n : BoundedU64) (32 : BoundedNat (2^64))).val
      = n.val / 32 := by
    show (BoundedNat.convert n : BoundedU64).val / (32 : BoundedNat (2^64)).val = _
    rw [hc]; rfl
  have hmod : (BoundedNat.mod (BoundedNat.convert n : BoundedU64) (32 : BoundedNat (2^64))).val
      = n.val % 32 := by
    show (BoundedNat.convert n : BoundedU64).val % (32 : BoundedNat (2^64)).val = _
    rw [hc]; rfl
  have hlen : (_root_.MoveVector.length (BoundedNat (2^8)) g.buffer).val = g.buffer.length := rfl
  have hadd : (BoundedNat.add (BoundedNat.div (BoundedNat.convert n : BoundedU64)
      (32 : BoundedNat (2^64))) (1 : BoundedNat (2^64))).val = n.val / 32 + 1 := by
    have h1 : (1 : BoundedNat (2^64)).val = 1 := rfl
    have := BoundedNat.add_val_of_no_overflow (BoundedNat.div (BoundedNat.convert n : BoundedU64)
      (32 : BoundedNat (2^64))) (1 : BoundedNat (2^64)) (by rw [hdiv, h1]; omega)
    rw [hdiv, h1] at this
    exact this
  unfold draw_blocks_needed _root_.Random.blocks_needed
  simp only [_root_.Random.generator_buffer, BoundedNat.lt, Nat.blt_eq, hlen, hmod]
  by_cases hlt : g.buffer.length < n.val % 32
  · simp only [hlt, decide_true, if_true, hadd]
  · simp only [hlt, decide_false, if_false, hdiv, Nat.add_zero]

/-- `draw` aborts exactly when the spec's assert fails: when deriving the blocks
it needs would overflow the generator's `u16` counter. -/
theorem draw_asserts_correct_holds (g : Mutation _root_.Random.RandomGenerator)
    (n : BoundedNat (2^16)) : draw_asserts_correct g n := by
  have hn : n.val < 65536 := n.property
  have hcounter : g.val.counter.val < 65536 := g.val.counter.property
  have hblocks := draw_blocks_needed_val g.val n
  have hsmall : _root_.Random.blocks_needed g.val n ≤ 2048 := by
    unfold _root_.Random.blocks_needed; split <;> omega
  have hc : (BoundedNat.convert (_root_.Random.generator_counter g.val) : BoundedU64).val
      = g.val.counter.val :=
    BoundedNat.convert_val_of_lt _ (by simp only [_root_.Random.generator_counter]; omega)
  have hsum : (BoundedNat.add (BoundedNat.convert (_root_.Random.generator_counter g.val) : BoundedU64)
      (draw_blocks_needed g.val n)).val = g.val.counter.val + _root_.Random.blocks_needed g.val n := by
    have := BoundedNat.add_val_of_no_overflow
      (BoundedNat.convert (_root_.Random.generator_counter g.val) : BoundedU64)
      (draw_blocks_needed g.val n) (by rw [hc, hblocks]; omega)
    rw [hc, hblocks] at this
    exact this
  unfold draw_asserts_correct
  simp only [draw.aborts, draw_spec.asserts, _root_.Random.generate_bytes.aborts, BoundedNat.le,
    Nat.ble_eq, hsum, large_uint_u64_65535_val]
  by_cases h : 2^16 ≤ g.val.counter.val + _root_.Random.blocks_needed g.val n
  · simp [h]; omega
  · simp [h]; omega
"#;

/// Regression: the Lean model of `sui::random::generate_bytes` was the stub
/// `([], gen)` with `generate_bytes.aborts := false`, and the bundle declared
/// no `generator_seed` / `generator_counter` / `generator_buffer`.
///
/// * A spec reading the generator through the accessors failed every Lean
///   generation of its package with `Unknown identifier
///   _root_.Random.generator_counter`.
/// * `result.length() == num_of_bytes` reduced to `0 = n`: unprovable as an
///   obligation, and an inconsistent axiom when a Boogie-proved spec of the
///   function was trusted over the stub.
/// * The abort the source has (a `derive_next_block` whose `u16` counter
///   increment overflows) was in no caller's `.aborts` face.
///
/// The model now follows the source, `new_generator` starts at counter 0 with
/// an empty buffer as the source does, and the abort reaches the callers.
#[test]
fn random_generate_bytes_model_lake_builds() {
    let _cwd = lock_process_cwd();
    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() {
        eprintln!("FOXY_SKIP_LAKE_TEST set; skipping");
        return;
    }
    if which("lake").is_none() {
        eprintln!("lake not on PATH; skipping Lean lake test");
        return;
    }
    let temp = TempDir::new().expect("tempdir");
    let pkg = temp.path().join("random-bytes-package");
    let sources = pkg.join("sources");
    std::fs::create_dir_all(&sources).expect("create package sources");
    std::fs::copy(
        get_local_packages_dir()
            .join("playground")
            .join("Move.toml"),
        pkg.join("Move.toml"),
    )
    .expect("copy Move.toml");
    std::fs::write(sources.join("random_bytes.move"), RANDOM_BYTES_SOURCE)
        .expect("write Move test source");
    let out = temp.path().join("random-bytes-output");
    std::fs::create_dir_all(&out).expect("create output dir");

    tokio::runtime::Runtime::new()
        .unwrap()
        .block_on(execute(
            Some(&pkg),
            LeanConfig {
                keep_temp: false,
                generate_only: true,
                verbose: false,
                dump_bytecode: false,
                stats: false,
                ci: true,
                build_olean_seed: None,
                generation_mode: LeanGenerationMode::All,
                include_all: false,
                strict: true,
                audit_proofs: false,
                audit_existing: false,
                audit_strict_statements: false,
                audit_clean_room: false,
                clean_room_generation: false,
                generation_cache_only: false,
                dump_ir: None,
                dump_ir_stages: None,
                dump_ir_function: None,
            },
            test_build_config(),
            TargetFilterOptions::default(),
            TestConfig::default(),
            Some(&out),
        ))
        .expect("strict render");

    let module = std::fs::read_to_string(out.join("playground/Random_bytes.lean"))
        .expect("read rendered playground/Random_bytes.lean");
    assert!(
        module.contains("_root_.Random.generator_counter")
            && module.contains("_root_.Random.generator_buffer"),
        "the spec must read the generator through the accessors:\n{module}"
    );
    let body = |name: &str| -> String {
        module
            .split_once(&format!("\ndef {name} "))
            .unwrap_or_else(|| panic!("{name} body"))
            .1
            .split_once("\n\n")
            .unwrap_or_else(|| panic!("end of {name}"))
            .0
            .to_string()
    };
    for name in ["draw.aborts", "fresh_32.aborts"] {
        let rendered = body(name);
        assert!(
            rendered.contains("_root_.Random.generate_bytes.aborts"),
            "{name} must carry the counter-overflow abort of generate_bytes:\n{rendered}"
        );
    }

    let status = std::process::Command::new("lake")
        .args(["build", "playground.Random_bytes"])
        .current_dir(&out)
        .status()
        .expect("invoke lake");
    assert!(
        status.success(),
        "lake build of playground.Random_bytes failed in {}",
        out.display()
    );
    std::fs::write(out.join("RandomBytesProofs.lean"), RANDOM_BYTES_PROOFS)
        .expect("write model and obligation proofs");
    let check = std::process::Command::new("lake")
        .args(["env", "lean", "RandomBytesProofs.lean"])
        .current_dir(&out)
        .output()
        .expect("invoke lake env lean");
    assert!(
        check.status.success(),
        "model and obligation proofs failed in {}:\n{}{}",
        out.display(),
        String::from_utf8_lossy(&check.stdout),
        String::from_utf8_lossy(&check.stderr),
    );
}

const PEEL_VEC_LENGTH_SOURCE: &str = r#"module playground::peel_vec_length;

use sui::bcs;

public fun peel_length(bytes: vector<u8>): u64 {
    let mut b = bcs::new(bytes);
    b.peel_vec_length()
}

#[spec(prove, target = playground::peel_vec_length::peel_length)]
public fun peel_length_spec(bytes: vector<u8>): u64 {
    peel_length(bytes)
}
"#;

/// Concrete evaluation of the rendered model: ULEB128 `5` is `[5]`,
/// `300` is `[0xAC, 0x02]`.
const PEEL_VEC_LENGTH_PROOFS: &str = r#"import playground.Peel_vec_length

open playground.Peel_vec_length

theorem peel_one_byte : peel_length [5] = 5 := by
  simp only [peel_length, Bcs.peel_vec_length]
  rw [Bcs.peel_vec_length.while_0.eq_def]
  rfl

theorem peel_two_bytes : peel_length [172, 2] = 300 := by
  simp only [peel_length, Bcs.peel_vec_length]
  rw [Bcs.peel_vec_length.while_0.eq_def]
  simp only [Bcs.new, MoveVector.reverse, MoveVector.pop_back]
  rw [Bcs.peel_vec_length.while_0.eq_def]
  rfl

theorem peel_one_byte_noabort :
    peel_length.aborts [5] = Abort.AbortResult.NoAbort := by
  simp only [peel_length.aborts, Bcs.peel_vec_length.aborts]
  rw [Bcs.peel_vec_length.aborts.while_0.eq_def]
  rw [Bcs.peel_vec_length.aborts.while_0.cont_0.eq_def]
  rfl

theorem peel_two_bytes_noabort :
    peel_length.aborts [172, 2] = Abort.AbortResult.NoAbort := by
  simp only [peel_length.aborts, Bcs.peel_vec_length.aborts]
  rw [Bcs.peel_vec_length.aborts.while_0.eq_def]
  rw [Bcs.peel_vec_length.aborts.while_0.cont_0.eq_def]
  simp only [Bcs.new, MoveVector.reverse, MoveVector.pop_back]
  rw [Bcs.peel_vec_length.aborts.while_0.eq_def]
  rw [Bcs.peel_vec_length.aborts.while_0.cont_0.eq_def]
  rfl
"#;

/// Regression: `sui::bcs::peel_vec_length` is
/// `loop { assert!(len <= 4, E); ...; if ((byte & 0x80) == 0) break; ... }; total`.
/// Stage 1 took the `assert!` as the loop's exit decision, so the real
/// `break` had no exit to go to: the break arm became the implicit
/// continue, `return total` disappeared, `while_0.after` rendered as
/// `default`, and the model looped until the `len <= 4` guard aborted
/// with code 2 -- for EVERY input. The proofs below evaluate the rendered
/// value and abort faces on concrete encodings; each failed before the fix.
#[test]
fn bcs_peel_vec_length_evaluates_concretely() {
    let _cwd = lock_process_cwd();
    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() {
        eprintln!("FOXY_SKIP_LAKE_TEST set; skipping");
        return;
    }
    if which("lake").is_none() {
        eprintln!("lake not on PATH; skipping Lean lake test");
        return;
    }
    let temp = TempDir::new().expect("tempdir");
    let pkg = temp.path().join("peel-vec-length-package");
    let sources = pkg.join("sources");
    std::fs::create_dir_all(&sources).expect("create package sources");
    std::fs::copy(
        get_local_packages_dir()
            .join("playground")
            .join("Move.toml"),
        pkg.join("Move.toml"),
    )
    .expect("copy Move.toml");
    std::fs::write(sources.join("peel_vec_length.move"), PEEL_VEC_LENGTH_SOURCE)
        .expect("write Move test source");
    let out = temp.path().join("peel-vec-length-output");
    std::fs::create_dir_all(&out).expect("create output dir");

    tokio::runtime::Runtime::new()
        .unwrap()
        .block_on(execute(
            Some(&pkg),
            LeanConfig {
                keep_temp: false,
                generate_only: true,
                verbose: false,
                dump_bytecode: false,
                stats: false,
                ci: true,
                build_olean_seed: None,
                generation_mode: LeanGenerationMode::All,
                include_all: false,
                strict: true,
                audit_proofs: false,
                audit_existing: false,
                audit_strict_statements: false,
                audit_clean_room: false,
                clean_room_generation: false,
                generation_cache_only: false,
                dump_ir: None,
                dump_ir_stages: None,
                dump_ir_function: None,
            },
            test_build_config(),
            TargetFilterOptions::default(),
            TestConfig::default(),
            Some(&out),
        ))
        .expect("strict render");

    let bcs =
        std::fs::read_to_string(out.join("Sui/Bcs.lean")).expect("read rendered Sui/Bcs.lean");
    let after = bcs
        .split_once("\ndef peel_vec_length.while_0.after ")
        .expect("peel_vec_length.while_0.after rendered")
        .1
        .split_once("\n\n")
        .expect("end of while_0.after")
        .0;
    assert!(
        !after.trim_end().ends_with("default"),
        "the post-loop continuation must return `total`, not `default`:\n{after}"
    );

    let status = std::process::Command::new("lake")
        .args(["build", "playground.Peel_vec_length"])
        .current_dir(&out)
        .status()
        .expect("invoke lake");
    assert!(
        status.success(),
        "lake build of playground.Peel_vec_length failed in {}",
        out.display()
    );
    std::fs::write(out.join("PeelVecLengthEval.lean"), PEEL_VEC_LENGTH_PROOFS)
        .expect("write evaluation proofs");
    let check = std::process::Command::new("lake")
        .args(["env", "lean", "PeelVecLengthEval.lean"])
        .current_dir(&out)
        .output()
        .expect("invoke lake env lean");
    assert!(
        check.status.success(),
        "concrete evaluation of the rendered peel_vec_length failed in {}:\n{}{}",
        out.display(),
        String::from_utf8_lossy(&check.stdout),
        String::from_utf8_lossy(&check.stderr),
    );
}

const LOOP_EXITS_SOURCE: &str = r#"module playground::loop_exits;

use sui::bcs;

public fun peel_length(bytes: vector<u8>): u64 {
    let mut b = bcs::new(bytes);
    b.peel_vec_length()
}

#[spec(prove, target = playground::loop_exits::peel_length)]
public fun peel_length_spec(bytes: vector<u8>): u64 {
    peel_length(bytes)
}

/// Nested loops: the inner `loop` is guarded by an `assert!` and left by a
/// `break`; the outer `while` exits on its condition.
public fun nested(n: u64, m: u64): u64 {
    let mut i = 0;
    let mut acc = 0;
    while (i < n) {
        let mut j = 0;
        loop {
            assert!(j <= 3, 7);
            if (j == m) break;
            acc = acc + 1;
            j = j + 1;
        };
        i = i + 1;
    };
    acc
}

#[spec(prove, target = playground::loop_exits::nested)]
public fun nested_spec(n: u64, m: u64): u64 {
    nested(n, m)
}

public enum Step has copy, drop {
    Go,
    Stop,
    Fail,
}

public fun go(): Step { Step::Go }
public fun stop(): Step { Step::Stop }
public fun fail(): Step { Step::Fail }

/// A `match` inside a loop whose arms continue, break and abort, behind an
/// early-return guard.
public fun run(steps: vector<Step>): u64 {
    let mut i = 0;
    let mut count = 0;
    loop {
        if (i >= steps.length()) return count;
        match (steps[i]) {
            Step::Go => { count = count + 1; },
            Step::Stop => break,
            Step::Fail => abort 9,
        };
        i = i + 1;
    };
    count + 100
}

#[spec(prove, target = playground::loop_exits::run)]
public fun run_spec(steps: vector<Step>): u64 {
    run(steps)
}
"#;

/// Concrete evaluation of the rendered models of `LOOP_EXITS_SOURCE`.
/// Every theorem here is a value or abort the Move code produces; the
/// break-path ones (`run_go_go_stop`, `run_stop_noabort`, the `nested_*`
/// theorems) fail on the origin/main renderer, which lowered the `Stop`
/// break and the inner `break` as continues and the inner `assert!` as the
/// loop exit.
const LOOP_EXITS_PROOFS: &str = r#"import playground.Loop_exits

open playground.Loop_exits

-- run: Go, Go, Stop -> the Stop `break` reaches `count + 100`.
theorem run_go_go_stop : run [Step.Go, Step.Go, Step.Stop] = 102 := by
  unfold run
  rw [run.while_0.eq_def]
  rw [run.while_0.eq_def]
  rw [run.while_0.eq_def]
  rfl

theorem run_early_return : run [Step.Go] = 1 := by
  unfold run
  rw [run.while_0.eq_def]
  rw [run.while_0.eq_def]
  rfl

theorem run_fail_aborts :
    run.aborts [Step.Go, Step.Fail] = Abort.AbortResult.Aborted { code := 9 } := by
  unfold run.aborts
  rw [run.aborts.while_0.eq_def]
  dsimp only
  rw [run.aborts.while_0.eq_def]
  rfl

theorem run_stop_noabort : run.aborts [Step.Stop] = Abort.AbortResult.NoAbort := by
  unfold run.aborts
  rw [run.aborts.while_0.eq_def]
  rfl

-- nested: one outer iteration, the inner `break` fires at j = m = 1.
theorem nested_one_one : nested 1 1 = 1 := by
  unfold nested
  rw [nested.while_0.eq_def]; dsimp only
  rw [nested.while_1.eq_def]; dsimp only
  rw [nested.while_1.eq_def]; dsimp only
  rw [nested.while_1.after.eq_def]; dsimp only
  rw [nested.while_0.eq_def]
  rfl

-- nested: m = 5 is never reached, so the inner guard `assert!(j <= 3, 7)`
-- aborts on the fifth pass (j = 4).
theorem nested_guard_aborts :
    nested.aborts 1 5 = Abort.AbortResult.Aborted { code := 7 } := by
  unfold nested.aborts
  rw [nested.aborts.while_0.eq_def]; dsimp only
  rw [nested.aborts.while_1.eq_def]; dsimp only
  rw [nested.aborts.while_1.eq_def]; dsimp only
  rw [nested.aborts.while_1.eq_def]; dsimp only
  rw [nested.aborts.while_1.eq_def]; dsimp only
  rw [nested.aborts.while_1.eq_def]
  rfl

theorem nested_one_one_noabort : nested.aborts 1 1 = Abort.AbortResult.NoAbort := by
  unfold nested.aborts
  rw [nested.aborts.while_0.eq_def]; dsimp only
  rw [nested.aborts.while_1.eq_def]; dsimp only
  rw [nested.aborts.while_1.eq_def]; dsimp only
  rw [nested.aborts.while_1.after.eq_def]; dsimp only
  rw [nested.aborts.while_0.eq_def]
  rfl

-- Malformed ULEB128: five continuation bytes. The `len <= 4` guard must
-- still abort with ELenOutOfRange (2) on the fifth pass -- the guard stays
-- an in-header abort, it is not the loop's exit.
theorem peel_five_continuation_bytes_aborts :
    peel_length.aborts [128, 128, 128, 128, 128] = Abort.AbortResult.Aborted { code := 2 } := by
  simp only [peel_length.aborts, Bcs.peel_vec_length.aborts]
  rw [Bcs.peel_vec_length.aborts.while_0.eq_def]
  rw [Bcs.peel_vec_length.aborts.while_0.cont_0.eq_def]
  simp only [Bcs.new, MoveVector.reverse, MoveVector.pop_back]
  rw [Bcs.peel_vec_length.aborts.while_0.eq_def]
  rw [Bcs.peel_vec_length.aborts.while_0.cont_0.eq_def]
  simp only [MoveVector.pop_back]
  rw [Bcs.peel_vec_length.aborts.while_0.eq_def]
  rw [Bcs.peel_vec_length.aborts.while_0.cont_0.eq_def]
  simp only [MoveVector.pop_back]
  rw [Bcs.peel_vec_length.aborts.while_0.eq_def]
  rw [Bcs.peel_vec_length.aborts.while_0.cont_0.eq_def]
  simp only [MoveVector.pop_back]
  rw [Bcs.peel_vec_length.aborts.while_0.eq_def]
  rw [Bcs.peel_vec_length.aborts.while_0.cont_0.eq_def]
  simp only [MoveVector.pop_back]
  rw [Bcs.peel_vec_length.aborts.while_0.eq_def]
  rfl

-- Truncated input: the continuation bit promises a byte that is not there,
-- so `pop_back` on the empty vector aborts.
theorem peel_truncated_aborts :
    peel_length.aborts [128] = Abort.AbortResult.Aborted { code := 0 } := by
  simp only [peel_length.aborts, Bcs.peel_vec_length.aborts]
  rw [Bcs.peel_vec_length.aborts.while_0.eq_def]
  rw [Bcs.peel_vec_length.aborts.while_0.cont_0.eq_def]
  simp only [Bcs.new, MoveVector.reverse, MoveVector.pop_back]
  rw [Bcs.peel_vec_length.aborts.while_0.eq_def]
  rw [Bcs.peel_vec_length.aborts.while_0.cont_0.eq_def]
  rfl

theorem peel_empty_aborts :
    peel_length.aborts [] = Abort.AbortResult.Aborted { code := 0 } := by
  simp only [peel_length.aborts, Bcs.peel_vec_length.aborts]
  rw [Bcs.peel_vec_length.aborts.while_0.eq_def]
  rw [Bcs.peel_vec_length.aborts.while_0.cont_0.eq_def]
  rfl
"#;

/// Loop shapes beyond `peel_vec_length`, on real compiled Move: malformed
/// and truncated ULEB128 (the guard still aborts, `pop_back` on an empty
/// vector still aborts), nested loops (an `assert!`-guarded inner `loop`
/// left by `break` inside a `while`), and a `match` in a loop whose arms
/// continue / break / abort behind an early-return guard. The `run` shape
/// is the one `structurer::leave_loop_by_jump` exists for: its loop exit is
/// the early return, so the `Stop` break is a jump out of the loop that is
/// NOT the exit and must be inlined (`count + 100`), not lowered as a
/// `Break` to the early return.
#[test]
fn loop_exit_shapes_evaluate_concretely() {
    let _cwd = lock_process_cwd();
    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() {
        eprintln!("FOXY_SKIP_LAKE_TEST set; skipping");
        return;
    }
    if which("lake").is_none() {
        eprintln!("lake not on PATH; skipping Lean lake test");
        return;
    }
    let temp = TempDir::new().expect("tempdir");
    let pkg = temp.path().join("loop-exits-package");
    let sources = pkg.join("sources");
    std::fs::create_dir_all(&sources).expect("create package sources");
    std::fs::copy(
        get_local_packages_dir()
            .join("playground")
            .join("Move.toml"),
        pkg.join("Move.toml"),
    )
    .expect("copy Move.toml");
    std::fs::write(sources.join("loop_exits.move"), LOOP_EXITS_SOURCE)
        .expect("write Move test source");
    let out = temp.path().join("loop-exits-output");
    std::fs::create_dir_all(&out).expect("create output dir");

    tokio::runtime::Runtime::new()
        .unwrap()
        .block_on(execute(
            Some(&pkg),
            LeanConfig {
                keep_temp: false,
                generate_only: true,
                verbose: false,
                dump_bytecode: false,
                stats: false,
                ci: true,
                build_olean_seed: None,
                generation_mode: LeanGenerationMode::All,
                include_all: false,
                strict: true,
                audit_proofs: false,
                audit_existing: false,
                audit_strict_statements: false,
                audit_clean_room: false,
                clean_room_generation: false,
                generation_cache_only: false,
                dump_ir: None,
                dump_ir_stages: None,
                dump_ir_function: None,
            },
            test_build_config(),
            TargetFilterOptions::default(),
            TestConfig::default(),
            Some(&out),
        ))
        .expect("strict render");

    let status = std::process::Command::new("lake")
        .args(["build", "playground.Loop_exits"])
        .current_dir(&out)
        .status()
        .expect("invoke lake");
    assert!(
        status.success(),
        "lake build of playground.Loop_exits failed in {}",
        out.display()
    );
    std::fs::write(out.join("LoopExitsEval.lean"), LOOP_EXITS_PROOFS)
        .expect("write evaluation proofs");
    let check = std::process::Command::new("lake")
        .args(["env", "lean", "LoopExitsEval.lean"])
        .current_dir(&out)
        .output()
        .expect("invoke lake env lean");
    assert!(
        check.status.success(),
        "concrete evaluation of the rendered loop shapes failed in {}:\n{}{}",
        out.display(),
        String::from_utf8_lossy(&check.stdout),
        String::from_utf8_lossy(&check.stderr),
    );
}

const LOOP_DEREF_COPY_SOURCE: &str = r#"module loopcopy::m;

public struct Pos has copy, drop { equity: u64, base: u64 }

fun order(p: &Pos): u64 {
    if (p.base > 10) { p.base / 2 } else { 0 }
}

public fun project(before: &Pos): bool {
    let mut projected = *before;
    let mut steps = 0;
    while (steps < 16) {
        let base = order(&projected);
        if (base == 0) break;
        if (base >= projected.equity) return false;
        projected.equity = projected.equity - base;
        projected.base = projected.base - base;
        assert!(projected.equity > 75, 9);
        steps = steps + 1;
    };
    projected.equity > before.equity / 2
}

#[spec(prove, target = loopcopy::m::project, ignore_abort)]
fun project_spec(before: &Pos): bool {
    project(before)
}
"#;

const LOOP_DEREF_COPY_EVAL: &str = r#"import loopcopy.M

open loopcopy.M

theorem project_first_step :
    project.aborts.while_0_step ⟨100, 40⟩ 0 ⟨100, 40⟩ =
      project_aborts_while_0_Step.cont ⟨80, 20⟩ 1 ⟨100, 40⟩ := by
  rfl

theorem project_aborts_on_second_step :
    project.aborts ⟨100, 40⟩ = Abort.AbortResult.Aborted { code := 9 } := by
  unfold project.aborts
  rw [project.aborts.while_0.eq_def, project_first_step]
  dsimp only
  rw [project.aborts.while_0.eq_def]
  rfl

theorem project_one_step_noabort :
    project.aborts ⟨100, 20⟩ = Abort.AbortResult.NoAbort := by
  unfold project.aborts
  rw [project.aborts.while_0.eq_def]
  have h : project.aborts.while_0_step ⟨100, 20⟩ 0 ⟨100, 20⟩ =
      project_aborts_while_0_Step.cont ⟨90, 10⟩ 1 ⟨100, 20⟩ := rfl
  rw [h]
  dsimp only
  rw [project.aborts.while_0.eq_def]
  rfl
"#;

/// Regression (blast-v2 `state::reduction_matches_capacity`): upstream's
/// `EliminateImmRefsProcessor` turns `let mut projected = *before` into a
/// plain copy of the `&Pos` parameter, so the loop-carried `projected` is
/// typed `&Pos` from its entry value while every back edge carries the
/// updated `Pos`. Stage 7's abort-loop defunctionalization copied the loop
/// parameter types into the `cont` fields of the `_Step` inductive, and the
/// render contract rejected packing the updated value into the `&Pos` field
/// (`pack-field-types-match-struct-definition`), failing generation for the
/// whole package. The evaluation pins that `cont` carries the updated copy:
/// the in-loop assert fires only on the second step.
#[test]
fn abort_loop_carrying_a_dereferenced_copy_lake_builds() {
    let _cwd = lock_process_cwd();
    let temp = TempDir::new().expect("tempdir");
    let (out, generated) =
        generate_one_module_package(&temp, "loopcopy", "m", LOOP_DEREF_COPY_SOURCE);
    generated.expect("strict render of a loop over a dereferenced copy");

    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() || which("lake").is_none() {
        eprintln!("lake unavailable or FOXY_SKIP_LAKE_TEST set; skipping the Lean half");
        return;
    }
    lake_build(&out, "loopcopy.M");
    let check = lean_check(&out, "LoopCopyEval.lean", LOOP_DEREF_COPY_EVAL);
    assert!(
        check.status.success(),
        "concrete evaluation of the defunctionalized abort loop failed in {}:\n{}",
        out.display(),
        lean_transcript(&check),
    );
}

const GATE_SOURCE: &str = r#"module shelf::gate;

use sui::dynamic_field as df;

public struct Shelf has key { id: UID, version: u64 }
public struct Cell has copy, drop, store { hits: u64, open: vector<u64> }

/// Upgrades the inner record on first use, then lends it out.
fun cell_mut(self: &mut Shelf): &mut Cell {
    if (self.version == 0) {
        self.version = 1;
        df::add(&mut self.id, 1u64, Cell { hits: 0, open: vector[] });
    };
    df::borrow_mut(&mut self.id, self.version)
}

/// Counts the visit and answers whether `key` is open.
fun probe(self: &mut Shelf, key: u64): Option<u64> {
    let cell = self.cell_mut();
    cell.hits = cell.hits + 1;
    if (cell.open.contains(&key)) option::some(key) else option::none()
}

public fun hits(self: &mut Shelf): u64 { self.cell_mut().hits }

public fun close(self: &mut Shelf, gone: bool, keys: vector<u64>, key: u64): u64 {
    assert!(
        gone
            || !keys.contains(&key)
            || (self.probe(key).is_none()
                && keys.any!(|other| self.probe(*other).is_some())),
        7,
    );
    self.hits()
}

/// Writes in a loop that stands in a branch.
public fun sweep(self: &mut Shelf, n: u64, go: bool): u64 {
    let mut i = 0;
    if (go) {
        while (i < n) { self.probe(i); i = i + 1; };
    };
    self.hits() + i
}

#[spec(prove, target = shelf::gate::close, ignore_abort)]
fun close_spec(self: &mut Shelf, gone: bool, keys: vector<u64>, key: u64): u64 {
    close(self, gone, keys, key)
}

#[spec(prove, target = shelf::gate::sweep, ignore_abort)]
fun sweep_spec(self: &mut Shelf, n: u64, go: bool): u64 { sweep(self, n, go) }
"#;

const GATE_EVAL: &str = r#"import shelf.Gate

open shelf.Gate

abbrev N := BoundedNat (2^64)

/-- A shelf already upgraded, whose cell has only key 3 open. -/
abbrev shelf : Mutation Shelf :=
  Prover.Mutation.Mutation.ofLocal 0 { id := default, version := 1 }
abbrev world : World := Dynamic_field.add N Cell default 1 { hits := 0, open_ := [3] } default

-- The expected values and verdicts are the Move VM's for the same calls.

-- `gone` holds, or the key is not listed: nothing is probed.
example : (close shelf true [7, 3, 9] 7 world).1 = 0 := rfl
example : (close shelf false [7, 3, 9] 4 world).1 = 0 := rfl
-- 7 is closed, so the scan starts: 7, then 3, which is open, and never 9.
example : (close shelf false [7, 3, 9] 7 world).1 = 3 := by
  simp (decide := true) only [close, close.labeled_0, close.labeled_0.while_0.eq_def, ↓reduceIte]

example : (sweep shelf 2 false world).1 = 0 := rfl
example : (sweep shelf 2 true world).1 = 4 := by
  simp (decide := true) only [sweep, sweep.while_0.eq_def, ↓reduceIte]

-- The shelf and World after probing 7, 7 again, and then 3 or 9.
def one := probe shelf 7 world
def two := probe one.2.1 7 one.2.2
def hit := probe two.2.1 3 two.2.2
def miss := probe two.2.1 9 two.2.2

theorem one_ok : probe.aborts shelf 7 world = .NoAbort := rfl
theorem one_eq : probe shelf 7 world = (MoveOption.none N, one.2.1, one.2.2) := rfl
theorem two_ok : probe.aborts one.2.1 7 one.2.2 = .NoAbort := rfl
theorem two_eq : probe one.2.1 7 one.2.2 = (MoveOption.none N, two.2.1, two.2.2) := rfl
theorem hit_ok : probe.aborts two.2.1 3 two.2.2 = .NoAbort := rfl
theorem hit_eq : probe two.2.1 3 two.2.2 = (MoveOption.some N 3, hit.2.1, hit.2.2) := rfl
theorem miss_ok : probe.aborts two.2.1 9 two.2.2 = .NoAbort := rfl
theorem miss_eq : probe two.2.1 9 two.2.2 = (MoveOption.none N, miss.2.1, miss.2.2) := rfl

theorem is_none_ok (o : MoveOption.MoveOption N) : MoveOption.is_none.aborts N o = .NoAbort := rfl
theorem is_some_ok (o : MoveOption.MoveOption N) : MoveOption.is_some.aborts N o = .NoAbort := rfl

-- 3 is open: the scan stops there with `true`.
example : close.aborts shelf false [7, 3, 9] 7 world = .NoAbort := by
  have length : MoveVector.length N [7, 3, 9] = 3 := rfl
  have zero : MoveVector.borrow N [7, 3, 9] 0 = 7 := rfl
  have one : MoveVector.borrow N [7, 3, 9] (BoundedNat.add 0 1) = 3 := rfl
  have hits : hits.aborts hit.2.1 hit.2.2 = .NoAbort := rfl
  simp (decide := true) only [close.aborts, close.aborts.cont_0, close.aborts.cont_1,
    close.aborts.cont_2, close.aborts.labeled_0.verdict,
    close.aborts.labeled_0.verdict.while_0.eq_def, close.aborts.labeled_0.verdict.while_0_step,
    close.aborts.labeled_0, close.aborts.labeled_0.while_0.eq_def,
    close.aborts.labeled_0.while_0_step, length, zero, one, hits,
    one_ok, one_eq, two_ok, two_eq, hit_ok, hit_eq, is_none_ok, is_some_ok, ↓reduceIte]

-- Nothing is open: the scan ends with `false`, and the assert fails.
example : close.aborts shelf false [7, 9] 7 world = .Aborted { code := 7 } := by
  have length : MoveVector.length N [7, 9] = 2 := rfl
  have zero : MoveVector.borrow N [7, 9] 0 = 7 := rfl
  have one : MoveVector.borrow N [7, 9] (BoundedNat.add 0 1) = 9 := rfl
  simp (decide := true) only [close.aborts, close.aborts.cont_0, close.aborts.cont_1,
    close.aborts.cont_2, close.aborts.labeled_0.verdict,
    close.aborts.labeled_0.verdict.while_0.eq_def, close.aborts.labeled_0.verdict.while_0_step,
    close.aborts.labeled_0.verdict.while_0.after, close.aborts.labeled_0.while_0.after,
    close.aborts.labeled_0, close.aborts.labeled_0.while_0.eq_def,
    close.aborts.labeled_0.while_0_step, length, zero, one,
    one_ok, one_eq, two_ok, two_eq, miss_ok, miss_eq, is_none_ok, is_some_ok, ↓reduceIte]

-- 3 itself is open.
example : close.aborts shelf false [3, 9] 3 world = .Aborted { code := 7 } := rfl

example : sweep.aborts shelf 2 true world = .NoAbort := by
  repeat (first
    | rfl
    | ((try conv => lhs; whnf)
       (first | unfold sweep.aborts.while_1 | unfold sweep.aborts.while_0)))
"#;

/// A block whose exits leave different Worlds: `close` calls a World-writing
/// `probe` from inside a short-circuiting `any!`, which stands in the right
/// operand of `&&`. The block handed on no World, so the code after it read
/// one that only exists inside (`StaleWorldToken`), and one such function
/// stopped the generation of its whole package. `sweep` writes World in a loop
/// in a branch, whose `.aborts` loop failed the same check. The evaluation
/// pins which operands ran: every probe counts itself.
#[test]
fn labeled_block_hands_on_the_world_of_the_taken_exit() {
    generate_and_evaluate("shelf", "gate", GATE_SOURCE, "shelf.Gate", GATE_EVAL);
}

const RATES_SOURCE: &str = r#"module rates::m;

use sui::dynamic_field as df;

public struct Book has key { id: UID }

fun rate(book: &Book, key: u64): Option<u64> {
    if (df::exists_(&book.id, key)) option::some(*df::borrow<u64, u64>(&book.id, key))
    else option::none()
}

fun store(book: &mut Book, key: u64, value: u64) {
    if (df::exists_(&book.id, key)) { *df::borrow_mut<u64, u64>(&mut book.id, key) = value }
    else { df::add(&mut book.id, key, value) }
}

/// Reads every rate, scans them with `any!`, then writes each key: 1 when it
/// has no rate and another key has one, else 0.
public fun restamp(book: &mut Book, keys: vector<u64>) {
    let mut rates = keys.map_ref!(|key| rate(book, *key));
    let any_rate = rates.any!(|rate| rate.is_some());
    keys.do!(|key| {
        let rate = rates.remove(0);
        store(book, key, if (rate.is_none() && any_rate) 1 else 0);
    });
}

/// The number of reads `probe` counted, under key 0.
fun reads(book: &Book): u64 {
    if (df::exists_(&book.id, 0u64)) *df::borrow<u64, u64>(&book.id, 0u64) else 0
}

/// `rate`, counting the read.
fun probe(book: &mut Book, key: u64): Option<u64> {
    let n = reads(book);
    store(book, 0, n + 1);
    rate(book, key)
}

/// `restamp` whose reads write: the loop after the scan must see every read
/// counted.
public fun recount(book: &mut Book, keys: vector<u64>) {
    let n = keys.length();
    let mut rates = keys.map_ref!(|key| probe(book, *key));
    let any_rate = rates.any!(|rate| rate.is_some());
    keys.do!(|key| {
        let rate = rates.remove(0);
        assert!(reads(book) >= n, 4);
        store(book, key, if (rate.is_none() && any_rate) 1 else 0);
    });
}

#[spec(prove, target = rates::m::restamp, ignore_abort)]
fun restamp_spec(book: &mut Book, keys: vector<u64>) { restamp(book, keys) }

#[spec(prove, target = rates::m::recount, ignore_abort)]
fun recount_spec(book: &mut Book, keys: vector<u64>) { recount(book, keys) }
"#;

const RATES_EVAL: &str = r#"import rates.M

open rates.M

set_option linter.unusedSimpArgs false

abbrev N := BoundedNat (2^64)
abbrev book : Mutation Book := Prover.Mutation.Mutation.ofLocal 0 { id := default }
/-- Key 1 has a rate, key 2 has none, and nothing has been read. -/
abbrev world : World := Dynamic_field.add N N default 1 10 default

syntax "run" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| run [$loops,*]) =>
    `(tactic| (simp (decide := true) only [$loops,*, ↓reduceIte] <;> rfl))

-- The expected values and verdicts are the Move VM's for the same calls.

def after := restamp book [1, 2] world
def unrated := restamp book [1, 2] default

-- 1 has a rate, so it is written 0; 2 has none while 1 has one, so 1.
example : (rate after.1.val 1 after.2).1 = MoveOption.some N 0 := by
  run [after, restamp, restamp.while_0.eq_def, restamp.while_0.after, restamp.labeled_0,
    restamp.labeled_0.while_0.eq_def, restamp.while_1.eq_def, restamp.while_1.after]
example : (rate after.1.val 2 after.2).1 = MoveOption.some N 1 := by
  run [after, restamp, restamp.while_0.eq_def, restamp.while_0.after, restamp.labeled_0,
    restamp.labeled_0.while_0.eq_def, restamp.while_1.eq_def, restamp.while_1.after]
-- No key has a rate: each is written 0.
example : (rate unrated.1.val 2 unrated.2).1 = MoveOption.some N 0 := by
  run [unrated, restamp, restamp.while_0.eq_def, restamp.while_0.after, restamp.labeled_0,
    restamp.labeled_0.while_0.eq_def, restamp.labeled_0.while_0.after, restamp.while_1.eq_def,
    restamp.while_1.after]

def counted := recount book [1, 2] world

-- Both reads are counted, and the writes after the scan are those of `restamp`.
example : (reads counted.1.val counted.2).1 = 2 := by
  run [counted, recount, recount.while_0.eq_def, recount.while_0.after, recount.labeled_0,
    recount.labeled_0.while_0.eq_def, recount.while_1.eq_def, recount.while_1.after]
example : (rate counted.1.val 2 counted.2).1 = MoveOption.some N 1 := by
  run [counted, recount, recount.while_0.eq_def, recount.while_0.after, recount.labeled_0,
    recount.labeled_0.while_0.eq_def, recount.while_1.eq_def, recount.while_1.after]

-- The `assert!` after the scan sees both reads counted, so nothing aborts. With
-- the World from before the reads it would see none and abort with 4.
example : recount.aborts book [1, 2] world = .NoAbort := by
  repeat (first
    | rfl
    | ((try conv => lhs; whnf)
       (first
         | unfold recount.aborts.while_0
         | unfold recount.aborts.labeled_0.while_0
         | unfold recount.aborts.while_1)))

example : restamp.aborts book [1, 2] world = .NoAbort := by
  repeat (first
    | rfl
    | ((try conv => lhs; whnf)
       (first
         | unfold restamp.aborts.while_0
         | unfold restamp.aborts.labeled_0.while_0
         | unfold restamp.aborts.while_1)))
"#;

/// In an `.aborts` companion, the `any!` loop carries the World the code after
/// it reads beside the one it goes on with. The World check took the first of
/// them for the loop's own, found it older than the current one and stopped
/// the generation of the whole package, which generated before. `recount`'s
/// reads write World, so its two Worlds differ: the evaluation pins that the
/// `assert!` after the scan reads the one the reads left.
#[test]
fn labeled_block_hands_on_the_world_its_reads_left() {
    generate_and_evaluate("rates", "m", RATES_SOURCE, "rates.M", RATES_EVAL);
}

const BLOCK_EXITS_SOURCE: &str = r#"module exits::m;

/// A hit leaves before `other` is written, after `seen`, which nothing after
/// the block reads.
public fun tail_only(v: &vector<u64>, x: u64): u64 {
    let mut seen = 0;
    let mut other = 1;
    'a: {
        let mut i = 0;
        while (i < v.length()) {
            if (v[i] == x) { seen = 5; return 'a };
            i = i + seen + 1;
        };
        other = 7;
    };
    other
}

/// Each exit writes another name.
public fun two(v: &vector<u64>, x: u64): (u64, u64) {
    let mut found = 0;
    let mut other = 0;
    'a: {
        let mut i = 0;
        while (i < v.length()) {
            if (v[i] == x) { found = 5; return 'a };
            i = i + 1;
        };
        other = 7;
    };
    (found, other)
}

/// The block's own value and a local leave together.
public fun pair(v: &vector<u64>, x: u64): (u64, bool) {
    let mut n = 0;
    let (a, b) = 'a: {
        let mut i = 0;
        while (i < v.length()) {
            n = n + 10;
            if (v[i] == x) return 'a (i, true);
            i = i + 1;
        };
        (99, false)
    };
    (a + n, b)
}

/// Counts the elements looked at through a reference.
public fun all_count(n: &mut u64, v: &vector<u64>, x: u64): bool {
    v.all!(|e| { *n = *n + 1; *e < x })
}

/// The right operand runs only when the left one is false.
public fun either(n: &mut u64, v: &vector<u64>, w: &vector<u64>, x: u64): bool {
    all_count(n, v, x) || w.any!(|e| { *n = *n + 100; *e == x })
}

/// A block inside a loop: `sum` goes around.
public fun rows(v: &vector<u64>, x: u64, k: u64): u64 {
    let mut sum = 0;
    let mut j = 0;
    while (j < k) {
        if (v.any!(|e| { sum = sum + 1; *e == x + j })) { sum = sum + 100 };
        j = j + 1;
    };
    sum
}

/// A block inside a block's loop.
public fun nested(n: &mut u64, v: &vector<u64>, w: &vector<u64>): bool {
    v.any!(|a| w.all!(|b| { *n = *n + 1; *a > *b }))
}

/// The block stands in a branch and its value is a callee's.
public fun find_in_branch(v: &vector<u64>, x: u64, go: bool): u64 {
    let mut at = 50;
    if (go) {
        let found = v.find_index!(|e| *e == x);
        at = if (found.is_some()) found.destroy_some() else 9;
    };
    at + 1
}

public fun borrowed(v: &vector<u64>, x: u64): &u64 {
    let mut r = &v[0];
    let mut i = 0;
    'a: {
        while (i < v.length()) {
            if (v[i] > x) { r = &v[i]; return 'a };
            i = i + 1;
        };
        i = 50;
    };
    assert!(i > 0, 3);
    r
}

#[spec(prove, target = exits::m::tail_only, ignore_abort)]
fun tail_only_spec(v: &vector<u64>, x: u64): u64 { tail_only(v, x) }

#[spec(prove, target = exits::m::two, ignore_abort)]
fun two_spec(v: &vector<u64>, x: u64): (u64, u64) { two(v, x) }

#[spec(prove, target = exits::m::pair, ignore_abort)]
fun pair_spec(v: &vector<u64>, x: u64): (u64, bool) { pair(v, x) }

#[spec(prove, target = exits::m::either, ignore_abort)]
fun either_spec(n: &mut u64, v: &vector<u64>, w: &vector<u64>, x: u64): bool { either(n, v, w, x) }

#[spec(prove, target = exits::m::rows, ignore_abort)]
fun rows_spec(v: &vector<u64>, x: u64, k: u64): u64 { rows(v, x, k) }

#[spec(prove, target = exits::m::nested, ignore_abort)]
fun nested_spec(n: &mut u64, v: &vector<u64>, w: &vector<u64>): bool { nested(n, v, w) }

#[spec(prove, target = exits::m::find_in_branch, ignore_abort)]
fun find_in_branch_spec(v: &vector<u64>, x: u64, go: bool): u64 { find_in_branch(v, x, go) }

#[spec(prove, target = exits::m::borrowed, ignore_abort)]
fun borrowed_spec(v: &vector<u64>, x: u64): &u64 { borrowed(v, x) }
"#;

const BLOCK_EXITS_EVAL: &str = r#"import exits.M

open exits.M

set_option linter.unusedSimpArgs false

abbrev N := BoundedNat (2^64)
abbrev v : List N := [4, 6, 8]
abbrev n : Mutation N := Prover.Mutation.Mutation.ofLocal 0 0

/-- Unrolls the loops, deciding each guard, and compares what is left. -/
syntax "run" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| run [$loops,*]) =>
    `(tactic| (simp (decide := true) only [$loops,*, ↓reduceIte] <;> rfl))

-- The expected values are what the Move VM returns for the same calls.

-- A hit leaves `other` at 1, whatever was assigned last before it.
example : tail_only v 4 = 1 := by
  run [tail_only, tail_only.labeled_0, tail_only.labeled_0.while_0.eq_def]
example : tail_only v 6 = 1 := by
  run [tail_only, tail_only.labeled_0, tail_only.labeled_0.while_0.eq_def]
example : tail_only v 9 = 7 := by
  run [tail_only, tail_only.labeled_0, tail_only.labeled_0.while_0.eq_def]

example : two v 6 = (5, 0) := by
  run [two, two.labeled_0, two.labeled_0.while_0.eq_def]
example : two v 9 = (0, 7) := by
  run [two, two.labeled_0, two.labeled_0.while_0.eq_def, two.labeled_0.while_0.after]

example : pair v 8 = (32, true) := by
  run [pair, pair.labeled_0, pair.labeled_0.while_0.eq_def]
example : pair v 9 = (129, false) := by
  run [pair, pair.labeled_0, pair.labeled_0.while_0.eq_def]

-- The left operand looks at 3 and holds: the right one does not run.
example : ((either n v v 9).1, (either n v v 9).2.val) = (true, 3) := by
  run [either, either.labeled_0, either.labeled_0.while_0.eq_def,
    all_count, all_count.labeled_0, all_count.labeled_0.while_0.eq_def]
example : ((either n v v 6).1, (either n v v 6).2.val) = (true, 202) := by
  run [either, either.labeled_0, either.labeled_0.while_0.eq_def,
    all_count, all_count.labeled_0, all_count.labeled_0.while_0.eq_def]
example : ((either n v v 5).1, (either n v v 5).2.val) = (false, 302) := by
  run [either, either.labeled_0, either.labeled_0.while_0.eq_def,
    all_count, all_count.labeled_0, all_count.labeled_0.while_0.eq_def]

example : rows v 4 3 = 206 := by
  run [rows, rows.while_0.eq_def, rows.labeled_0, rows.labeled_0.while_0.eq_def]
example : rows v 9 2 = 6 := by
  run [rows, rows.while_0.eq_def, rows.labeled_0, rows.labeled_0.while_0.eq_def]

example : ((nested n v [3, 5]).1, (nested n v [3, 5]).2.val) = (true, 4) := by
  run [nested, nested.labeled_0, nested.labeled_0.while_0.eq_def,
    nested.labeled_1, nested.labeled_1.while_0.eq_def]
example : ((nested n v [3, 9]).1, (nested n v [3, 9]).2.val) = (false, 6) := by
  run [nested, nested.labeled_0, nested.labeled_0.while_0.eq_def,
    nested.labeled_1, nested.labeled_1.while_0.eq_def]

example : find_in_branch v 8 true = 3 := by
  run [find_in_branch, find_in_branch.labeled_0, find_in_branch.labeled_0.while_0.eq_def]
example : find_in_branch v 9 true = 10 := by
  run [find_in_branch, find_in_branch.labeled_0, find_in_branch.labeled_0.while_0.eq_def]
example : find_in_branch v 8 false = 51 := by run [find_in_branch]

example : borrowed v 5 = 6 := by
  run [borrowed, borrowed.labeled_0, borrowed.labeled_0.while_0.eq_def]
example : borrowed v 9 = 4 := by
  run [borrowed, borrowed.labeled_0, borrowed.labeled_0.while_0.eq_def]

-- `assert!` after the block reads the version the taken exit handed on.
example : borrowed.aborts [4, 6] 1 = .Aborted { code := 3 } := by
  run [borrowed.aborts, borrowed.aborts.labeled_0, borrowed.aborts.labeled_0.while_0.eq_def,
    borrowed.aborts.labeled_0.while_0_step, borrowed.aborts.labeled_0.verdict,
    borrowed.aborts.labeled_0.verdict.while_0.eq_def,
    borrowed.aborts.labeled_0.verdict.while_0_step]
example : borrowed.aborts v 5 = .NoAbort := by
  run [borrowed.aborts, borrowed.aborts.labeled_0, borrowed.aborts.labeled_0.while_0.eq_def,
    borrowed.aborts.labeled_0.while_0_step, borrowed.aborts.labeled_0.verdict,
    borrowed.aborts.labeled_0.verdict.while_0.eq_def,
    borrowed.aborts.labeled_0.verdict.while_0_step]
example : find_in_branch.aborts v 9 true = .NoAbort := by
  run [find_in_branch.aborts, find_in_branch.aborts.labeled_0,
    find_in_branch.aborts.labeled_0.while_0.eq_def, find_in_branch.aborts.labeled_0.while_0_step,
    find_in_branch.aborts.labeled_0.verdict, find_in_branch.aborts.labeled_0.verdict.while_0.eq_def,
    find_in_branch.aborts.labeled_0.verdict.while_0_step]
"#;

/// What the exits of a labeled block assign. `tail_only` is the silent half:
/// it generated, and the Lean returned the last local written before the exit
/// (5) where Move returns `other` (1).
#[test]
fn labeled_block_hands_on_what_the_taken_exit_assigned() {
    generate_and_evaluate(
        "exits",
        "m",
        BLOCK_EXITS_SOURCE,
        "exits.M",
        BLOCK_EXITS_EVAL,
    );
}

const TAIL_ONLY_SOURCE: &str = r#"module tailonly::m;

/// A hit leaves before `other` is written, after `seen`, which nothing after
/// the block reads.
public fun tail_only(v: &vector<u64>, x: u64): u64 {
    let mut seen = 0;
    let mut other = 1;
    'a: {
        let mut i = 0;
        while (i < v.length()) {
            if (v[i] == x) { seen = 5; return 'a };
            i = i + seen + 1;
        };
        other = 7;
    };
    other
}

#[spec(prove, target = tailonly::m::tail_only, ignore_abort)]
fun tail_only_spec(v: &vector<u64>, x: u64): u64 { tail_only(v, x) }
"#;

const TAIL_ONLY_EVAL: &str = r#"import tailonly.M

open tailonly.M

set_option linter.unusedSimpArgs false

abbrev N := BoundedNat (2^64)
abbrev v : List N := [4, 6, 8]

syntax "run" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| run [$loops,*]) =>
    `(tactic| (simp (decide := true) only [$loops,*, ↓reduceIte] <;> rfl))

-- What the Move VM returns. A hit leaves `other` at 1.
example : tail_only v 4 = 1 := by
  run [tail_only, tail_only.labeled_0, tail_only.labeled_0.while_0.eq_def]
example : tail_only v 9 = 7 := by
  run [tail_only, tail_only.labeled_0, tail_only.labeled_0.while_0.eq_def]
"#;

/// The one shape of `labeled_block_hands_on_what_the_taken_exit_assigned`
/// that generated before, wrongly: its Lean returned the local written last
/// before the exit (5), where Move returns `other` (1).
#[test]
fn labeled_block_hands_on_the_local_its_exit_assigned() {
    generate_and_evaluate(
        "tailonly",
        "m",
        TAIL_ONLY_SOURCE,
        "tailonly.M",
        TAIL_ONLY_EVAL,
    );
}

/// Generate the one module, build it as `target` and check `proofs` over it.
fn generate_and_evaluate(package: &str, module: &str, source: &str, target: &str, proofs: &str) {
    let _cwd = lock_process_cwd();
    let temp = TempDir::new().expect("tempdir");
    let (out, generated) = generate_one_module_package(&temp, package, module, source);
    generated.unwrap_or_else(|error| panic!("strict render of {package}::{module}: {error:?}"));

    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() || which("lake").is_none() {
        eprintln!("lake unavailable or FOXY_SKIP_LAKE_TEST set; skipping the Lean half");
        return;
    }
    lake_build(&out, target);
    let check = lean_check(&out, "Evaluation.lean", proofs);
    assert!(
        check.status.success(),
        "concrete evaluation of {target} failed in {}:\n{}",
        out.display(),
        lean_transcript(&check),
    );
}

const EARLY_RETURN_SOURCE: &str = r#"module early::m;

/// The block's value is the function's: `return` and `return 'a` agree.
public fun tailret(v: &vector<u64>, x: u64): u64 {
    'a: {
        let mut i = 0;
        while (i < v.length()) {
            if (v[i] == x) return 5;
            if (v[i] > x) return 'a 7;
            i = i + 1;
        };
        9
    }
}

/// Code runs after the block, which a `return` inside it skips.
public fun first(x: u64, y: u64): bool {
    let mut i = 0;
    let r = 'l: {
        while (i < 10) {
            if (i == x) return true;
            if (i == y) return 'l false;
            i = i + 1;
        };
        true
    };
    !r
}

#[spec(prove, target = early::m::tailret, ignore_abort)]
fun tailret_spec(v: &vector<u64>, x: u64): u64 { tailret(v, x) }

#[spec(prove, target = early::m::first, ignore_abort)]
fun first_spec(x: u64, y: u64): bool { first(x, y) }
"#;

const EARLY_RETURN_EVAL: &str = r#"import early.M

open early.M

set_option linter.unusedSimpArgs false

abbrev N := BoundedNat (2^64)
abbrev v : List N := [4, 6, 8]

syntax "run" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| run [$loops,*]) =>
    `(tactic| (simp (decide := true) only [$loops,*, ↓reduceIte] <;> rfl))

-- What the Move VM returns: `return 5`, `return 'a 7`, the block's own 9.
example : tailret v 6 = 5 := by
  run [tailret, tailret.labeled_0, tailret.labeled_0.while_0.eq_def]
example : tailret v 5 = 7 := by
  run [tailret, tailret.labeled_0, tailret.labeled_0.while_0.eq_def]
example : tailret v 9 = 9 := by
  run [tailret, tailret.labeled_0, tailret.labeled_0.while_0.eq_def,
    tailret.labeled_0.while_0.after]
"#;

/// A `return` inside a labeled block leaves the block's helper, not the
/// function. That is the same when the block is the function's result
/// (`tailret`); `first` would carry on with the returned value and return
/// `!true` where Move returns `true`, so it is rendered as unmodelled and
/// the rest of the package still generates.
#[test]
fn return_inside_a_labeled_block_leaves_the_function() {
    let _cwd = lock_process_cwd();
    let temp = TempDir::new().expect("tempdir");
    let (out, generated) = generate_one_module_package(&temp, "early", "m", EARLY_RETURN_SOURCE);
    generated.unwrap_or_else(|error| panic!("strict render of early::m: {error:?}"));
    let lean = std::fs::read_to_string(out.join("early/M.lean")).expect("early/M.lean");
    let definition = |name: &str| {
        let start = lean
            .find(&format!("def {name} "))
            .unwrap_or_else(|| panic!("`{name}` is rendered"));
        lean[start..].split("\n\n").next().unwrap().to_string()
    };
    assert!(definition("first").contains("unmodelled"), "{lean}");
    assert!(!definition("tailret").contains("unmodelled"), "{lean}");
    assert!(!lean.contains("first.labeled_"), "{lean}");

    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() || which("lake").is_none() {
        eprintln!("lake unavailable or FOXY_SKIP_LAKE_TEST set; skipping the Lean half");
        return;
    }
    lake_build(&out, "early.M");
    let check = lean_check(&out, "Evaluation.lean", EARLY_RETURN_EVAL);
    assert!(
        check.status.success(),
        "concrete evaluation of early.M failed in {}:\n{}",
        out.display(),
        lean_transcript(&check),
    );
}

const TWO_BREAKS_SOURCE: &str = r#"module twobreaks::m;

public fun two_breaks(n: u64, lim: u64): u64 {
    let mut i = n;
    loop {
        if (i > lim) break;
        if (i % 2 == 0) {
            i = i + 3;
        } else if (i % 3 == 0) {
            i = i + 5;
        } else break;
    };
    i
}

fun drain(v: &mut vector<u64>, lim: u64): u64 {
    let mut n = 0;
    loop {
        if (v.is_empty()) break;
        let x = v.pop_back();
        if (x < lim) {
            n = n + x;
        } else if (x == lim) {
            n = n + 100;
        } else break;
    };
    n
}

fun drain_until(v: &mut vector<u64>, lim: u64): u64 {
    let mut n = 0;
    loop {
        if (v.is_empty()) break;
        let x = v.pop_back();
        if (x > lim) break;
        n = n + x;
    };
    n
}

public fun drained(mut v: vector<u64>, lim: u64): (u64, u64) {
    let n = drain(&mut v, lim);
    (n, v.length())
}

public fun drained_until(mut v: vector<u64>, lim: u64): (u64, u64) {
    let n = drain_until(&mut v, lim);
    (n, v.length())
}

#[spec(prove, target = twobreaks::m::two_breaks, ignore_abort)]
fun two_breaks_spec(n: u64, lim: u64): u64 {
    two_breaks(n, lim)
}

#[spec(prove, target = twobreaks::m::drained, ignore_abort)]
fun drained_spec(v: vector<u64>, lim: u64): (u64, u64) {
    drained(v, lim)
}

#[spec(prove, target = twobreaks::m::drained_until, ignore_abort)]
fun drained_until_spec(v: vector<u64>, lim: u64): (u64, u64) {
    drained_until(v, lim)
}
"#;

const TWO_BREAKS_EVAL: &str = r#"import twobreaks.M

open twobreaks.M

-- The first `break` (`i > lim`) at once.
theorem two_breaks_first_exit : two_breaks 13 10 = 13 := by
  unfold two_breaks
  rw [two_breaks.while_0.eq_def]
  rfl

-- The second `break` (odd, not a multiple of 3) at once: the loop's value
-- leaves with it.
theorem two_breaks_second_exit : two_breaks 7 100 = 7 := by
  unfold two_breaks
  rw [two_breaks.while_0.eq_def]
  rfl

theorem two_breaks_step_3 : two_breaks.while_0 3 100 = two_breaks.while_0 8 100 := by
  rw [two_breaks.while_0.eq_def]
  rfl

theorem two_breaks_step_8 : two_breaks.while_0 8 100 = two_breaks.while_0 11 100 := by
  rw [two_breaks.while_0.eq_def]
  rfl

-- 3 -> 8 (multiple of 3) -> 11 (even) -> second break.
theorem two_breaks_iterates_to_the_second_exit : two_breaks 3 100 = 11 := by
  unfold two_breaks
  rw [two_breaks_step_3, two_breaks_step_8, two_breaks.while_0.eq_def]
  rfl

theorem two_breaks_step_10 : two_breaks.while_0 10 12 = two_breaks.while_0 13 12 := by
  rw [two_breaks.while_0.eq_def]
  rfl

-- 10 -> 13 (even) -> first break.
theorem two_breaks_iterates_to_the_first_exit : two_breaks 10 12 = 13 := by
  unfold two_breaks
  rw [two_breaks_step_10, two_breaks.while_0.eq_def]
  rfl

theorem two_breaks_second_exit_noabort : two_breaks.aborts 7 100 = Abort.AbortResult.NoAbort := by
  unfold two_breaks.aborts
  rw [two_breaks.aborts.while_0.eq_def]
  rfl

-- `i + 3` overflows on the first pass.
theorem two_breaks_overflow_aborts :
    two_breaks.aborts 18446744073709551614 18446744073709551615 =
      Abort.AbortResult.Aborted { code := 0 } := by
  unfold two_breaks.aborts
  rw [two_breaks.aborts.while_0.eq_def]
  rfl

-- drain: pop 1 (n = 1), pop 9 > lim: the second `break` (a `destroy`-only
-- pad falling through to the post-loop code) leaves one element behind.
theorem drained_second_exit : drained [1, 9, 1] 3 = (1, 1) := by
  unfold drained drain
  dsimp only
  rw [drain.while_0.eq_def]
  simp only [MoveVector.is_empty, MoveVector.pop_back]
  rw [drain.while_0.eq_def]
  simp only [MoveVector.is_empty, MoveVector.pop_back]
  rfl

-- drain: pop 1, pop 2, then the vector is empty: the first `break`.
theorem drained_first_exit : drained [2, 1] 3 = (3, 0) := by
  unfold drained drain
  dsimp only
  rw [drain.while_0.eq_def]
  simp only [MoveVector.is_empty, MoveVector.pop_back]
  rw [drain.while_0.eq_def]
  simp only [MoveVector.is_empty, MoveVector.pop_back]
  rw [drain.while_0.eq_def]
  rfl

-- drain_until: pop 1, then 9 > lim: the second `break` jumps over its own
-- `destroy` pad to the post-loop code.
theorem drained_until_second_exit : drained_until [1, 9, 1] 3 = (1, 1) := by
  unfold drained_until drain_until
  dsimp only
  rw [drain_until.while_0.eq_def]
  simp only [MoveVector.is_empty, MoveVector.pop_back]
  rw [drain_until.while_0.eq_def]
  simp only [MoveVector.is_empty, MoveVector.pop_back]
  rfl
"#;

/// Regression (blast-v2 `vault::resolve_fun_receipts`): a loop with two
/// `break`s. The loop's exit is the first break's landing pad; the second
/// break lands on its own pad, or straight on the post-loop code. Stage 1
/// took the second for a different program point: with an empty first pad
/// (`two_breaks`) the edge classifier wrapped the loop in a labeled block
/// and the break returned from it without the loop's value (render
/// failed); with `destroy`-only pads (`drain`, `drain_until`: a `&mut`
/// parameter is live at each break) the structurer rejected it
/// (`UnsupportedGoto`) and the function rendered as `sorry`. `Destroy` and
/// `Trace*` translate to no IR, so all of these are one exit
/// (`label_analysis::bridge_end`). The evaluation pins both exits and the
/// value each one carries out of the loop.
#[test]
fn loop_with_two_breaks_evaluates_concretely() {
    let _cwd = lock_process_cwd();
    let temp = TempDir::new().expect("tempdir");
    let (out, generated) = generate_one_module_package(&temp, "twobreaks", "m", TWO_BREAKS_SOURCE);
    generated.expect("strict render of loops with two breaks");

    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() || which("lake").is_none() {
        eprintln!("lake unavailable or FOXY_SKIP_LAKE_TEST set; skipping the Lean half");
        return;
    }
    lake_build(&out, "twobreaks.M");
    let check = lean_check(&out, "TwoBreaksEval.lean", TWO_BREAKS_EVAL);
    assert!(
        check.status.success(),
        "concrete evaluation of the two-break loops failed in {}:\n{}",
        out.display(),
        lean_transcript(&check),
    );
}

const NESTED_LOOP_ABORT_SOURCE: &str = r#"module nestedabort::m;

public fun drain_val(mut v: vector<u64>): u64 {
    let mut acc = 0;
    while (!v.is_empty()) {
        let mut i = 0;
        while (i < v.length()) {
            i = i + 1;
        };
        let x = v.pop_back();
        acc = acc + 100 / x;
    };
    acc
}

public fun drain_mut(v: &mut vector<u64>, acc: &mut u64) {
    while (!v.is_empty()) {
        let mut i = 0;
        let mut best = 0;
        while (i < v.length()) {
            if (v[i] > v[best]) best = i;
            i = i + 1;
        };
        let x = v.remove(best);
        *acc = *acc + 100 / x;
    }
}

#[spec(prove, target = nestedabort::m::drain_val, ignore_abort)]
fun drain_val_spec(v: vector<u64>): u64 {
    drain_val(v)
}

#[spec(prove, target = nestedabort::m::drain_mut, ignore_abort)]
fun drain_mut_spec(v: &mut vector<u64>, acc: &mut u64) {
    drain_mut(v, acc)
}
"#;

const NESTED_LOOP_ABORT_EVAL: &str = r#"import nestedabort.M

open nestedabort.M

-- `100 / 0` after the inner scan aborts in Move.
#guard (match drain_val.aborts [(0 : BoundedNat (2^64))] with
  | .Aborted _ => true
  | .NoAbort => false)

#guard (match drain_val.aborts [(4 : BoundedNat (2^64)), (0 : BoundedNat (2^64))] with
  | .Aborted _ => true
  | .NoAbort => false)

#guard (match drain_val.aborts [(4 : BoundedNat (2^64)), (5 : BoundedNat (2^64))] with
  | .Aborted _ => false
  | .NoAbort => true)

#guard drain_val [(4 : BoundedNat (2^64)), (5 : BoundedNat (2^64))] = (45 : BoundedNat (2^64))
"#;

/// Regression: the rest of an outer loop's body after an inner loop lives in
/// the inner loop's `.aborts.while_1.after` helper, and no abort splice reached
/// it, so every call or arithmetic abort there read as `NoAbort`
/// (`custody::redeem_active_largest_first` after its `take_largest!` scan:
/// `vector::remove`, both `vec_map::get`s, the margin add, `redeem_active`).
/// `drain_val.aborts [0]` was `NoAbort` although `100 / 0` aborts, so an
/// `asserts_correct` obligation over it held for code that aborts.
#[test]
fn nested_loop_after_keeps_its_aborts() {
    let _cwd = lock_process_cwd();
    let temp = TempDir::new().expect("tempdir");
    let (out, generated) =
        generate_one_module_package(&temp, "nestedabort", "m", NESTED_LOOP_ABORT_SOURCE);
    generated.expect("strict render of nested loops");

    let lean =
        std::fs::read_to_string(out.join("nestedabort").join("M.lean")).expect("read M.lean");
    for helper in [
        "drain_val.aborts.while_1.after ",
        "drain_mut.aborts.while_1.after ",
    ] {
        let def = lean
            .split("\ndef ")
            .find(|d| d.starts_with(helper))
            .unwrap_or_else(|| panic!("{helper} is rendered"));
        assert!(
            def.contains("BoundedNat.div_aborts"),
            "the division after the inner loop must be guarded in {helper}:\n{def}"
        );
    }

    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() || which("lake").is_none() {
        eprintln!("lake unavailable or FOXY_SKIP_LAKE_TEST set; skipping the Lean half");
        return;
    }
    lake_build(&out, "nestedabort.M");
    let check = lean_check(&out, "NestedLoopAbortEval.lean", NESTED_LOOP_ABORT_EVAL);
    assert!(
        check.status.success(),
        "concrete evaluation of the nested-loop aborts failed in {}:\n{}",
        out.display(),
        lean_transcript(&check),
    );
}

const LOOP_HEADER_WRITES_SOURCE: &str = r#"module loophdr::m;

public fun in_if(v: &vector<u64>, go: bool): u64 {
    let mut last = 0;
    let mut i = 0;
    if (go) {
        while ({ last = i * 2; i < v.length() }) {
            i = i + 1;
        };
    };
    last
}

public fun in_block(v: &vector<u64>, x: u64, go: bool): u64 {
    let mut last = 0;
    let mut i = 0;
    'a: {
        if (!go) return 'a;
        while ({ last = i * 2; i < v.length() }) {
            if (v[i] == x) return 'a;
            i = i + 1;
        };
    };
    last
}

public fun with_break(v: &vector<u64>, x: u64, go: bool): u64 {
    let mut last = 0;
    let mut i = 0;
    if (go) {
        while ({ last = i * 2; i < v.length() }) {
            if (v[i] == x) break;
            i = i + 1;
        };
    };
    last
}

public fun nested(n: u64, m: u64): u64 {
    let mut last = 0;
    let mut k = 0;
    while (k < n) {
        let mut j = 0;
        while ({ last = k * 10 + j; j < m }) {
            j = j + 1;
        };
        k = k + 1;
    };
    last
}

public fun nested_header(n: u64): u64 {
    let mut last = 0;
    let mut acc = 0;
    let mut k = 0;
    while ({ acc = acc + last; k < n }) {
        let mut j = 0;
        while ({ last = k + j; j < 2 }) {
            j = j + 1;
        };
        k = k + 1;
    };
    acc
}

public fun divides(v: &vector<u64>, go: bool): u64 {
    let mut last = 0;
    let mut i = 0;
    if (go) {
        while ({ last = i + 1; i < v.length() }) {
            i = i + 1;
        };
    };
    100 / last
}

#[spec(prove, target = loophdr::m::in_if, ignore_abort)]
fun in_if_spec(v: &vector<u64>, go: bool): u64 { in_if(v, go) }

#[spec(prove, target = loophdr::m::in_block, ignore_abort)]
fun in_block_spec(v: &vector<u64>, x: u64, go: bool): u64 { in_block(v, x, go) }

#[spec(prove, target = loophdr::m::with_break, ignore_abort)]
fun with_break_spec(v: &vector<u64>, x: u64, go: bool): u64 { with_break(v, x, go) }

#[spec(prove, target = loophdr::m::nested, ignore_abort)]
fun nested_spec(n: u64, m: u64): u64 { nested(n, m) }

#[spec(prove, target = loophdr::m::nested_header, ignore_abort)]
fun nested_header_spec(n: u64): u64 { nested_header(n) }

#[spec(prove, target = loophdr::m::divides, ignore_abort)]
fun divides_spec(v: &vector<u64>, go: bool): u64 { divides(v, go) }
"#;

/// Every value is what `sui move test` gives for the same call.
const LOOP_HEADER_WRITES_EVAL: &str = r#"import loophdr.M

open loophdr.M

def v3 : List (BoundedNat (2^64)) := [5, 7, 9]

#guard in_if v3 true = 6
#guard in_if v3 false = 0
#guard in_block v3 7 true = 2
#guard in_block v3 4 true = 6
#guard in_block v3 7 false = 0
#guard with_break v3 7 true = 2
#guard with_break v3 4 true = 6
#guard with_break v3 7 false = 0
#guard nested 2 3 = 13
#guard nested_header 2 = 5
#guard divides v3 true = 25
#guard (match divides.aborts v3 true with
  | .Aborted _ => false
  | .NoAbort => true)
#guard (match divides.aborts v3 false with
  | .Aborted _ => true
  | .NoAbort => false)
"#;

/// Regression: a `while` whose condition block writes a variable that code
/// outside the loop reads. Stage 5 carried the header's write out of the loop
/// only when the read sat in the loop's own block, so a read after an
/// enclosing `if` or labeled block, or after (or in the header of) an
/// enclosing loop, saw the value from before the loop: `in_if v3 true` was 0
/// where Move returns 6, and `divides.aborts` aborted where Move does not.
#[test]
fn loop_header_writes_read_outside_the_loop() {
    let _cwd = lock_process_cwd();
    let temp = TempDir::new().expect("tempdir");
    let (out, generated) =
        generate_one_module_package(&temp, "loophdr", "m", LOOP_HEADER_WRITES_SOURCE);
    generated.expect("strict render of loops with header writes");

    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() || which("lake").is_none() {
        eprintln!("lake unavailable or FOXY_SKIP_LAKE_TEST set; skipping the Lean half");
        return;
    }
    lake_build(&out, "loophdr.M");
    let check = lean_check(&out, "LoopHeaderWritesEval.lean", LOOP_HEADER_WRITES_EVAL);
    assert!(
        check.status.success(),
        "concrete evaluation of the loop header writes failed in {}:\n{}",
        out.display(),
        lean_transcript(&check),
    );
}

const BRANCH_LOOPS_SOURCE: &str = r#"module branchloops::m;

public fun and_guard(v: &vector<u64>): bool {
    v.length() <= 5 && v.all!(|x| 100 / *x < 1000)
}

#[spec(prove, target = branchloops::m::and_guard)]
fun and_guard_spec(v: &vector<u64>): bool {
    and_guard(v)
}

public fun or_guard(v: &vector<u64>): bool {
    v.length() > 100 || v.all!(|x| 100 / *x < 1000)
}

#[spec(prove, target = branchloops::m::or_guard)]
fun or_guard_spec(v: &vector<u64>): bool {
    or_guard(v)
}

public fun in_branch(v: &vector<u64>): bool {
    if (v.length() < 3) { v.all!(|x| 100 / *x < 1000) } else { false }
}

#[spec(prove, target = branchloops::m::in_branch)]
fun in_branch_spec(v: &vector<u64>): bool {
    in_branch(v)
}

public fun asserted_in_branch(v: &vector<u64>): bool {
    if (v.length() < 3) { assert!(v.all!(|x| 100 / *x < 1000), 7); true } else { false }
}

#[spec(prove, target = branchloops::m::asserted_in_branch)]
fun asserted_in_branch_spec(v: &vector<u64>): bool {
    asserted_in_branch(v)
}

public fun all_in_all(v: &vector<u64>): bool {
    v.length() < 9 && v.all!(|x| v.all!(|y| 100 / *y < 1000 + *x))
}

#[spec(prove, target = branchloops::m::all_in_all)]
fun all_in_all_spec(v: &vector<u64>): bool {
    all_in_all(v)
}

public fun count_in_all(v: &vector<u64>): bool {
    v.length() < 9 && v.all!(|x| v.count!(|y| 100 / *y == *x) < 9)
}

#[spec(prove, target = branchloops::m::count_in_all)]
fun count_in_all_spec(v: &vector<u64>): bool {
    count_in_all(v)
}

public fun count_in_branch_of_all(v: &vector<u64>): bool {
    v.length() < 9 && v.all!(|x| *x < 50 && v.count!(|y| 100 / *y == *x) < 9)
}

#[spec(prove, target = branchloops::m::count_in_branch_of_all)]
fun count_in_branch_of_all_spec(v: &vector<u64>): bool {
    count_in_branch_of_all(v)
}

public fun all_in_while(v: &vector<u64>): bool {
    let mut i = 0; while (i < v.length()) { assert!(v.all!(|x| 100 / *x < 1000), 7); i = i + 1; }; true
}

#[spec(prove, target = branchloops::m::all_in_while)]
fun all_in_while_spec(v: &vector<u64>): bool {
    all_in_while(v)
}

public fun loop_in_value_branch(v: &vector<u64>): bool {
    let mut i = 0; let mut ok = true; while (i < v.length()) { let x = v[i]; let k = if (x < 50) { let mut j = 0; while (j < v.length()) { j = j + 1; }; 100 / x + j } else { 1 }; ok = ok && k > 0; i = i + 1; }; ok
}

#[spec(prove, target = branchloops::m::loop_in_value_branch)]
fun loop_in_value_branch_spec(v: &vector<u64>): bool {
    loop_in_value_branch(v)
}

public fun sorted_in_branch(v: &vector<u64>): bool {
    if (v.length() > 9) { false } else { let mut w = *v; w.insertion_sort_by!(|a, b| 100 / (*a + 1) <= 100 / *b); w.length() < 9 && w.all!(|x| 100 / *x < 1000) }
}

#[spec(prove, target = branchloops::m::sorted_in_branch)]
fun sorted_in_branch_spec(v: &vector<u64>): bool {
    sorted_in_branch(v)
}

public fun map_in_branch(v: &vector<u64>): bool {
    let w = if (v.length() < 9) { v.map_ref!(|x| 100 / *x) } else { vector[1] }; w.length() < 99
}

#[spec(prove, target = branchloops::m::map_in_branch)]
fun map_in_branch_spec(v: &vector<u64>): bool {
    map_in_branch(v)
}

public fun nested_loops_in_branch(v: &vector<u64>): bool {
    let k = if (v.length() < 9) { let mut i = 0; let mut acc = 0; while (i < v.length()) { let mut j = 0; while (j < v.length()) { acc = acc + 100 / v[j]; j = j + 1; }; i = i + 1; }; acc } else { 1 }; k < 100000
}

#[spec(prove, target = branchloops::m::nested_loops_in_branch)]
fun nested_loops_in_branch_spec(v: &vector<u64>): bool {
    nested_loops_in_branch(v)
}

public fun abort_before_all(v: &vector<u64>): bool {
    v.length() > 0 && v[0] <= 100 && v.all!(|x| 100 / *x < 1000)
}

#[spec(prove, target = branchloops::m::abort_before_all)]
fun abort_before_all_spec(v: &vector<u64>): bool {
    abort_before_all(v)
}

public fun read_after_own_loop(v: &vector<u64>): bool {
    let mut j = 0; while (j < 3) { if ({ let r = 'a: { let mut i = 0; while (i < v.length()) { if (v[i] == 7) { return 'a true }; i = i + 1; }; v[9] > 5 }; r }) { j = j + 1; } else { j = j + 1; } }; j == 3
}

#[spec(prove, target = branchloops::m::read_after_own_loop)]
fun read_after_own_loop_spec(v: &vector<u64>): bool {
    read_after_own_loop(v)
}

public fun element_out_of_block(v: &vector<u64>): bool {
    let q = if (v.length() < 9) { let r = 'a: { let mut i = 0; while (i < v.length()) { if (v[i] > 3) { if (v[i] == 5) { return 'a v[i] } }; i = i + 1; }; 100 / v.length() }; r + 1 } else { v.length() }; q < 1000
}

#[spec(prove, target = branchloops::m::element_out_of_block)]
fun element_out_of_block_spec(v: &vector<u64>): bool {
    element_out_of_block(v)
}

public fun unused_branches(v: &vector<u64>): bool {
    if (v.length() < 9) { v.do_ref!(|x| assert!(*x != 0, 12)); } else { v.do_ref!(|x| assert!(*x != 7, 13)); }; v.length() < 99
}

#[spec(prove, target = branchloops::m::unused_branches)]
fun unused_branches_spec(v: &vector<u64>): bool {
    unused_branches(v)
}

public fun sort_aborts_in_second_pass(v: &vector<u64>): bool {
    let b = vector[10, 10];
    let mut o = vector::tabulate!(v.length(), |i| i);
    o.insertion_sort_by!(|x, y| b[*x] <= b[*y]);
    o.length() == v.length()
}

#[spec(prove, target = branchloops::m::sort_aborts_in_second_pass)]
fun sort_aborts_in_second_pass_spec(v: &vector<u64>): bool {
    sort_aborts_in_second_pass(v)
}

public fun nest_carrying_two_values(v: &vector<u64>): bool {
    let b = vector[10, 10];
    let mut t = 0; let mut u = 0; let len = v.length();
    if (len >= 2) {
        let mut i = 0;
        while (i < len) {
            let mut j = 0;
            while (j < i) { if (v[j] == 5) { j = j + 1; continue }; t = t + b[i]; u = u + 1; j = j + 1; };
            i = i + 1;
        };
    };
    t + u < 1000
}

#[spec(prove, target = branchloops::m::nest_carrying_two_values)]
fun nest_carrying_two_values_spec(v: &vector<u64>): bool {
    nest_carrying_two_values(v)
}
"#;

const BRANCH_LOOPS_EVAL: &str = r#"import branchloops.M
open branchloops.M

abbrev U := BoundedNat (2^64)

def noAbort (r : Abort.AbortResult Abort.AbortCode) : Bool := decide (r matches .NoAbort)

def abortCode : Abort.AbortResult Abort.AbortCode -> Nat
  | .Aborted c => c.code.val
  | .NoAbort => 0

#guard noAbort (and_guard.aborts ([0] : List U)) = false
#guard noAbort (and_guard.aborts ([5, 2] : List U)) = true
#guard and_guard ([5, 2] : List U) = true
#guard noAbort (or_guard.aborts ([0] : List U)) = false
#guard noAbort (or_guard.aborts ([5, 2] : List U)) = true
#guard or_guard ([5, 2] : List U) = true
#guard noAbort (in_branch.aborts ([0] : List U)) = false
#guard noAbort (in_branch.aborts ([5, 2] : List U)) = true
#guard in_branch ([5, 2] : List U) = true
#guard noAbort (asserted_in_branch.aborts ([0] : List U)) = false
#guard noAbort (asserted_in_branch.aborts ([5, 2] : List U)) = true
#guard asserted_in_branch ([5, 2] : List U) = true
#guard noAbort (all_in_all.aborts ([0] : List U)) = false
#guard noAbort (all_in_all.aborts ([5, 2] : List U)) = true
#guard all_in_all ([5, 2] : List U) = true
#guard noAbort (count_in_all.aborts ([0] : List U)) = false
#guard noAbort (count_in_all.aborts ([5, 2] : List U)) = true
#guard count_in_all ([5, 2] : List U) = true
#guard noAbort (count_in_branch_of_all.aborts ([0] : List U)) = false
#guard noAbort (count_in_branch_of_all.aborts ([5, 2] : List U)) = true
#guard count_in_branch_of_all ([5, 2] : List U) = true
#guard noAbort (all_in_while.aborts ([0] : List U)) = false
#guard noAbort (all_in_while.aborts ([5, 2] : List U)) = true
#guard all_in_while ([5, 2] : List U) = true
#guard noAbort (loop_in_value_branch.aborts ([0] : List U)) = false
#guard noAbort (loop_in_value_branch.aborts ([5, 2] : List U)) = true
#guard loop_in_value_branch ([5, 2] : List U) = true
#guard noAbort (sorted_in_branch.aborts ([0] : List U)) = false
#guard noAbort (sorted_in_branch.aborts ([5, 2] : List U)) = true
#guard sorted_in_branch ([5, 2] : List U) = true
#guard noAbort (map_in_branch.aborts ([0] : List U)) = false
#guard noAbort (map_in_branch.aborts ([5, 2] : List U)) = true
#guard map_in_branch ([5, 2] : List U) = true
#guard noAbort (nested_loops_in_branch.aborts ([0] : List U)) = false
#guard noAbort (nested_loops_in_branch.aborts ([5, 2] : List U)) = true
#guard nested_loops_in_branch ([5, 2] : List U) = true
#guard noAbort (and_guard.aborts ([1, 2, 3, 4, 5, 0] : List U)) = true
#guard and_guard ([1, 2, 3, 4, 5, 0] : List U) = false
#guard noAbort (abort_before_all.aborts ([] : List U)) = true
#guard abort_before_all ([] : List U) = false
#guard noAbort (abort_before_all.aborts ([0] : List U)) = false
#guard noAbort (abort_before_all.aborts ([101, 0] : List U)) = true
#guard noAbort (abort_before_all.aborts ([5, 2] : List U)) = true
#guard abort_before_all ([5, 2] : List U) = true
#guard noAbort (read_after_own_loop.aborts ([0] : List U)) = false
#guard noAbort (read_after_own_loop.aborts ([5, 7] : List U)) = true
#guard read_after_own_loop ([5, 7] : List U) = true
#guard noAbort (element_out_of_block.aborts ([] : List U)) = false
#guard noAbort (element_out_of_block.aborts ([0, 5] : List U)) = true
#guard element_out_of_block ([0, 5] : List U) = true
#guard noAbort (element_out_of_block.aborts ([4, 2] : List U)) = true
#guard abortCode (unused_branches.aborts ([5, 0] : List U)) = 12
#guard abortCode (unused_branches.aborts ([1, 2, 3, 4, 5, 6, 7, 8, 0] : List U)) = 13
#guard noAbort (unused_branches.aborts ([5, 7] : List U)) = true
#guard noAbort (unused_branches.aborts ([1, 2, 3, 4, 5, 6, 8, 8, 0] : List U)) = true
#guard unused_branches ([5, 7] : List U) = true
#guard noAbort (sort_aborts_in_second_pass.aborts ([1, 2] : List U)) = true
#guard sort_aborts_in_second_pass ([1, 2] : List U) = true
#guard noAbort (sort_aborts_in_second_pass.aborts ([1, 2, 3] : List U)) = false
#guard noAbort (nest_carrying_two_values.aborts ([1, 2] : List U)) = true
#guard nest_carrying_two_values ([1, 2] : List U) = true
#guard noAbort (nest_carrying_two_values.aborts ([1, 2, 3] : List U)) = false
#guard noAbort (nest_carrying_two_values.aborts ([5, 5, 5] : List U)) = true
"#;

/// Regression: a loop inside a branch. An early-exit block (`all!`) consumed
/// anywhere but at its function's own top level shipped its value alone, so
/// `and_guard.aborts [0]` was `NoAbort` although `100 / 0` aborts, and a spec
/// could prove it never aborts (launchpad `fee_split::new`, `merkle::verify`).
/// A loop inside a value branch of another loop's body was read as the outer
/// loop's next state and did not generate (launchpad
/// `blast_presale::valid_shares`).
#[test]
fn loops_in_branches_keep_their_aborts() {
    let _cwd = lock_process_cwd();
    let temp = TempDir::new().expect("tempdir");
    let (out, generated) =
        generate_one_module_package(&temp, "branchloops", "m", BRANCH_LOOPS_SOURCE);
    generated.expect("strict render of loops in branches");

    let lean =
        std::fs::read_to_string(out.join("branchloops").join("M.lean")).expect("read M.lean");
    assert!(
        !lean.contains("sorry"),
        "every shape here is translated, none is unmodelled"
    );
    for verdict in [
        "and_guard.aborts.labeled_0.verdict",
        "count_in_branch_of_all.aborts.labeled_0.verdict",
        "abort_before_all.aborts.labeled_0.verdict",
    ] {
        assert!(lean.contains(verdict), "{verdict} is rendered");
    }

    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() || which("lake").is_none() {
        eprintln!("lake unavailable or FOXY_SKIP_LAKE_TEST set; skipping the Lean half");
        return;
    }
    lake_build(&out, "branchloops.M");
    let check = lean_check(&out, "BranchLoopsEval.lean", BRANCH_LOOPS_EVAL);
    assert!(
        check.status.success(),
        "concrete evaluation of loops in branches failed in {}:\n{}",
        out.display(),
        lean_transcript(&check),
    );
}

const ABORTS_AFTER_BRANCH_LOOPS_SOURCE: &str = r##"module loopexit::m;

use sui::table::Table;

public struct Shelf has copy, drop, store { items: vector<u64>, cap: u64 }
public struct Shop has copy, drop, store { open: bool, shelf: Shelf, till: u64 }

public fun put(s: &mut Shelf, xs: vector<u64>) {
    assert!(s.items.length() + xs.length() <= s.cap, 7);
    s.items.append(xs);
}

public fun put_in_shop(p: &mut Shop, xs: vector<u64>) { put(&mut p.shelf, xs) }

public fun put_counted(s: &mut Shelf, xs: vector<u64>): u64 { put(s, xs); s.items.length() }

public fun check(x: u64) { assert!(x != 0, 9); }

public enum Mode has copy, drop { Fill, Rest }

fun mode(p: &Shop): Mode { if (p.open) Mode::Fill else Mode::Rest }

fun fits(s: &Shelf, n: u64): u64 { assert!(n <= s.cap, 8); s.cap - n }

/// Takes no `&mut`.
public fun room(p: &Shop, xs: &vector<u64>): u64 {
    let left = if (p.open) {
        let mut sum = 0;
        xs.do_ref!(|x| sum = sum + *x);
        fits(&p.shelf, sum)
    } else { 0 };
    left + 1
}

fun pay(p: &mut Shop, paid: u64) { assert!(paid <= p.till, 3); p.till = p.till - paid; }

public fun then_arm(p: &mut Shop, xs: &vector<u64>, paid: u64) {
    if (p.open) {
        let mut back = vector[];
        xs.do_ref!(|x| back.push_back(*x));
        put(&mut p.shelf, back);
    };
    pay(p, paid);
}

public fun else_arm(p: &mut Shop, xs: &vector<u64>, paid: u64) {
    if (!p.open) {
        p.till = p.till + 1;
    } else {
        let mut back = vector[];
        xs.do_ref!(|x| back.push_back(*x));
        put(&mut p.shelf, back);
    };
    pay(p, paid);
}

public fun both_arms(p: &mut Shop, xs: &vector<u64>, paid: u64) {
    if (p.open) {
        let mut back = vector[];
        xs.do_ref!(|x| back.push_back(*x));
        put(&mut p.shelf, back);
    } else {
        let mut twice = vector[];
        xs.do_ref!(|x| { twice.push_back(*x); twice.push_back(*x); });
        put(&mut p.shelf, twice);
    };
    pay(p, paid);
}

public fun nested_if(p: &mut Shop, xs: &vector<u64>, paid: u64) {
    if (p.open) {
        if (paid > 1) {
            let mut back = vector[];
            xs.do_ref!(|x| back.push_back(*x));
            put(&mut p.shelf, back);
        };
    };
    pay(p, paid);
}

public fun two_calls(p: &mut Shop, xs: &vector<u64>, paid: u64) {
    if (p.open) {
        let mut back = vector[];
        xs.do_ref!(|x| back.push_back(*x));
        put(&mut p.shelf, back);
        put(&mut p.shelf, vector[1]);
    };
    pay(p, paid);
}

public fun loop_aborts_too(p: &mut Shop, xs: &vector<u64>, paid: u64) {
    if (p.open) {
        let mut back = vector[];
        xs.do_ref!(|x| { check(*x); back.push_back(*x); });
        put(&mut p.shelf, back);
    };
    pay(p, paid);
}

public fun while_loop(p: &mut Shop, xs: &vector<u64>, paid: u64) {
    if (p.open) {
        let mut back = vector[];
        let mut i = 0;
        while (i < xs.length()) { back.push_back(xs[i]); i = i + 1; };
        put(&mut p.shelf, back);
    };
    pay(p, paid);
}

public fun whole_param(p: &mut Shop, xs: &vector<u64>, paid: u64) {
    if (p.open) {
        let mut back = vector[];
        xs.do_ref!(|x| back.push_back(*x));
        put_in_shop(p, back);
    };
    pay(p, paid);
}

public fun callee_returns(p: &mut Shop, xs: &vector<u64>, paid: u64) {
    let mut n = 0;
    if (p.open) {
        let mut back = vector[];
        xs.do_ref!(|x| back.push_back(*x));
        n = put_counted(&mut p.shelf, back);
    };
    pay(p, paid);
    p.till = p.till + n;
}

public fun assert_in_loop(p: &mut Shop, xs: &vector<u64>, paid: u64) {
    let n = if (p.open) {
        let mut sum = 0;
        xs.do_ref!(|x| { assert!(*x != 0, 5); sum = sum + *x; });
        sum
    } else { 0 };
    p.till = p.till + n;
    pay(p, paid);
}

public fun asserts_after_loop(p: &mut Shop, xs: &vector<u64>, paid: u64) {
    let n = if (p.open) {
        let mut sum = 0;
        xs.do_ref!(|x| sum = sum + *x);
        assert!(sum < 10, 5);
        assert!(sum > 2, 6);
        sum
    } else { 0 };
    p.till = p.till + n;
    pay(p, paid);
}

public fun nested_loops(p: &mut Shop, xs: &vector<u64>, paid: u64) {
    if (p.open) {
        let mut back = vector[];
        xs.do_ref!(|x| {
            xs.do_ref!(|y| { check(*y); back.push_back(*y); });
            back.push_back(*x);
        });
        put(&mut p.shelf, back);
    };
    pay(p, paid);
}

public fun loop_after_loop(p: &mut Shop, xs: &vector<u64>, paid: u64) {
    if (p.open) {
        let mut n = 0;
        xs.do_ref!(|x| n = n + *x);
        if (n > 3) {
            let mut back = vector[];
            xs.do_ref!(|x| back.push_back(*x));
            put(&mut p.shelf, back);
        };
        assert!(n != 20, 4);
    };
    pay(p, paid);
}

/// Each branch stands in what follows the loop of the one around it.
public fun three_deep(p: &mut Shop, xs: &vector<u64>, paid: u64) {
    if (p.open) {
        let mut n = 0;
        xs.do_ref!(|x| n = n + *x);
        if (n > 2) {
            let mut most = 0;
            xs.do_ref!(|x| most = if (*x > most) *x else most);
            if (most < 8) {
                let mut back = vector[];
                xs.do_ref!(|x| back.push_back(*x));
                put(&mut p.shelf, back);
            };
            p.till = p.till + most;
        };
        assert!(n != 20, 4);
    };
    pay(p, paid);
}

/// Aborts on both sides of a call in the loop, and a branch with its own loop
/// after it.
public fun assert_check_then_loop(p: &mut Shop, xs: &vector<u64>, paid: u64) {
    if (p.open) {
        let mut n = 0;
        xs.do_ref!(|x| { assert!(*x != 3, 5); check(*x); n = n + *x; });
        if (n > 3) {
            let mut back = vector[];
            xs.do_ref!(|x| back.push_back(*x));
            put(&mut p.shelf, back);
        };
        assert!(n != 20, 4);
    };
    pay(p, paid);
}

public fun assert_before_and_in_loop(p: &mut Shop, xs: &vector<u64>, paid: u64) {
    let n = if (p.open) {
        assert!(paid != 1, 8);
        let mut sum = 0;
        xs.do_ref!(|x| { assert!(*x != 0, 5); sum = sum + *x; });
        sum
    } else { 0 };
    p.till = p.till + n;
    pay(p, paid);
}

public fun two_loops_one_value(p: &mut Shop, xs: &vector<u64>, paid: u64) {
    let n = if (p.open) {
        let mut sum = 0;
        xs.do_ref!(|x| sum = sum + *x);
        xs.do_ref!(|x| { check(*x); sum = sum + *x; });
        assert!(sum < 10, 5);
        sum
    } else { 0 };
    p.till = p.till + n;
    pay(p, paid);
}

public fun two_loops_two_values(p: &mut Shop, xs: &vector<u64>, paid: u64) {
    let (n, most) = if (p.open) {
        let mut sum = 0;
        let mut most = 0;
        xs.do_ref!(|x| { sum = sum + *x; most = if (*x > most) *x else most; });
        xs.do_ref!(|x| { check(*x); sum = sum + most; most = most + 1; });
        assert!(sum < 30, 5);
        (sum, most)
    } else { (0, 1) };
    p.till = p.till + n + most;
    pay(p, paid);
}

public fun break_and_continue(p: &mut Shop, xs: &vector<u64>, paid: u64) {
    if (p.open) {
        let mut back = vector[];
        let mut i = 0;
        while (i < xs.length()) {
            let x = xs[i];
            i = i + 1;
            if (x == 0) continue;
            if (x == 20) break;
            check(x - 1);
            back.push_back(x);
        };
        put(&mut p.shelf, back);
    };
    pay(p, paid);
}

public fun match_arm(p: &mut Shop, xs: &vector<u64>, paid: u64) {
    match (mode(p)) {
        Mode::Fill => {
            let mut back = vector[];
            xs.do_ref!(|x| back.push_back(*x));
            put(&mut p.shelf, back);
        },
        Mode::Rest => {},
    };
    pay(p, paid);
}

public fun no_mut(p: &mut Shop, xs: &vector<u64>, paid: u64) {
    let left = room(p, xs);
    p.till = p.till + left;
    pay(p, paid);
}

/// The code after the inner loop is split at its `assert!` and still goes round
/// the outer one. The branch hands on two values.
public fun nested_then_loop(p: &mut Shop, xs: &vector<u64>, paid: u64) {
    let mut n = 0;
    if (p.open) {
        let mut m = 0;
        xs.do_ref!(|x| {
            xs.do_ref!(|y| { n = n + *y; m = m + 1; });
            if (n > 3) { assert!(*x != 3, 5); };
        });
        xs.do_ref!(|x| check(*x));
        p.till = p.till + m;
    };
    p.till = p.till + n;
    pay(p, paid);
}

/// The second loop delivers its result through the first one's, and the code
/// after the branch reads it.
public fun two_loops_then_call(p: &mut Shop, xs: &vector<u64>, paid: u64) {
    if (p.open) {
        xs.do_ref!(|x| p.till = p.till + *x);
        xs.do_ref!(|x| { assert!(*x != 4, 5); p.till = p.till + *x; });
    };
    pay(p, paid);
}

public fun three_loops_then_call(p: &mut Shop, xs: &vector<u64>, paid: u64) {
    if (p.open) {
        check(xs.length());
        xs.do_ref!(|x| p.till = p.till + *x);
        xs.do_ref!(|x| p.till = p.till + *x);
        xs.do_ref!(|x| { assert!(*x != 4, 5); p.till = p.till + *x; });
    };
    pay(p, paid);
}

public fun call_before_two_loops(p: &mut Shop, xs: &vector<u64>, paid: u64) {
    if (p.open) {
        check(xs.length());
        xs.do_ref!(|x| p.till = p.till + *x);
        xs.do_ref!(|x| p.till = p.till + *x);
    };
    pay(p, paid);
}

public fun two_loops_then_loop(p: &mut Shop, xs: &vector<u64>, paid: u64) {
    if (p.open) {
        xs.do_ref!(|x| p.till = p.till + *x);
        xs.do_ref!(|x| { assert!(*x != 4, 5); p.till = p.till + *x; });
    };
    xs.do_ref!(|x| check(*x));
    pay(p, paid);
}

/// `find_index!` is a labeled block, and its verdict needs the rest of the
/// outer loop's body as a continuation, `pay` included.
public fun find_in_nested_loops(p: &mut Shop, xs: &vector<u64>, paid: u64) {
    if (p.open) {
        check(p.till);
        xs.do_ref!(|x| {
            xs.do_ref!(|y| p.till = p.till + *y);
            let found = xs.find_index!(|y| *y == *x + 1);
            if (found.is_some()) { p.till = found.destroy_some(); } else { pay(p, *x); };
        });
    };
    pay(p, paid);
}

/// The labeled block stands in a loop, so the code after its own loop is still
/// unguarded when the block gets its verdict.
public fun labeled_in_loop(p: &mut Shop, xs: &vector<u64>, paid: u64) {
    if (p.open) {
        check(p.till);
        xs.do_ref!(|x| {
            xs.do_ref!(|y| p.till = p.till + *y);
            let extra = 'found: {
                let mut i = 0;
                while (i < xs.length()) { i = i + 1; if (i == paid) return 'found 1; };
                check(*x);
                2
            };
            p.till = p.till + extra;
        });
    };
    pay(p, paid);
}

public fun labeled_without_exit(p: &mut Shop, xs: &vector<u64>, paid: u64) {
    if (p.open) {
        check(p.till);
        xs.do_ref!(|x| {
            xs.do_ref!(|y| p.till = p.till + *y);
            let extra = 'block: {
                let mut i = 0;
                while (i < xs.length()) i = i + 1;
                check(*x);
                i
            };
            p.till = p.till + extra;
        });
    };
    pay(p, paid);
}

public fun labeled_outside_a_branch(p: &mut Shop, xs: &vector<u64>, paid: u64) {
    xs.do_ref!(|x| {
        xs.do_ref!(|y| p.till = p.till + *y);
        let extra = 'found: {
            let mut i = 0;
            while (i < xs.length()) { i = i + 1; if (i == paid) return 'found 1; };
            check(*x);
            2
        };
        assert!(extra != 1, 5);
    });
    pay(p, paid);
}

/// Nothing leaves the arm after its loop: the loop keeps its value.
public fun loop_only(p: &mut Shop, xs: &vector<u64>, paid: u64) {
    if (p.open) {
        let mut back = vector[];
        xs.do_ref!(|x| back.push_back(*x));
        p.shelf.items = back;
    };
    pay(p, paid);
}

public struct Book has key, store { id: UID, open: bool, marks: Table<u64, u64>, total: u64 }

/// The loop carries the table.
public fun mark_all(b: &mut Book, xs: &vector<u64>, limit: u64) {
    if (b.open) {
        let mut n = 0;
        xs.do_ref!(|x| { b.marks.add(*x, n); check(*x); n = n + 1; });
        assert!(b.marks.length() <= limit, 6);
        b.total = b.total + n;
    };
    assert!(b.total != 2, 2);
}

#[spec(prove, target = loopexit::m::then_arm)]
fun then_arm_spec(p: &mut Shop, xs: &vector<u64>, paid: u64) { then_arm(p, xs, paid) }

#[spec(prove, target = loopexit::m::else_arm)]
fun else_arm_spec(p: &mut Shop, xs: &vector<u64>, paid: u64) { else_arm(p, xs, paid) }

#[spec(prove, target = loopexit::m::both_arms)]
fun both_arms_spec(p: &mut Shop, xs: &vector<u64>, paid: u64) { both_arms(p, xs, paid) }

#[spec(prove, target = loopexit::m::nested_if)]
fun nested_if_spec(p: &mut Shop, xs: &vector<u64>, paid: u64) { nested_if(p, xs, paid) }

#[spec(prove, target = loopexit::m::two_calls)]
fun two_calls_spec(p: &mut Shop, xs: &vector<u64>, paid: u64) { two_calls(p, xs, paid) }

#[spec(prove, target = loopexit::m::loop_aborts_too)]
fun loop_aborts_too_spec(p: &mut Shop, xs: &vector<u64>, paid: u64) { loop_aborts_too(p, xs, paid) }

#[spec(prove, target = loopexit::m::while_loop)]
fun while_loop_spec(p: &mut Shop, xs: &vector<u64>, paid: u64) { while_loop(p, xs, paid) }

#[spec(prove, target = loopexit::m::whole_param)]
fun whole_param_spec(p: &mut Shop, xs: &vector<u64>, paid: u64) { whole_param(p, xs, paid) }

#[spec(prove, target = loopexit::m::callee_returns)]
fun callee_returns_spec(p: &mut Shop, xs: &vector<u64>, paid: u64) { callee_returns(p, xs, paid) }

#[spec(prove, target = loopexit::m::assert_in_loop)]
fun assert_in_loop_spec(p: &mut Shop, xs: &vector<u64>, paid: u64) { assert_in_loop(p, xs, paid) }

#[spec(prove, target = loopexit::m::asserts_after_loop)]
fun asserts_after_loop_spec(p: &mut Shop, xs: &vector<u64>, paid: u64) { asserts_after_loop(p, xs, paid) }

#[spec(prove, target = loopexit::m::nested_loops)]
fun nested_loops_spec(p: &mut Shop, xs: &vector<u64>, paid: u64) { nested_loops(p, xs, paid) }

#[spec(prove, target = loopexit::m::loop_after_loop)]
fun loop_after_loop_spec(p: &mut Shop, xs: &vector<u64>, paid: u64) { loop_after_loop(p, xs, paid) }

#[spec(prove, target = loopexit::m::three_deep)]
fun three_deep_spec(p: &mut Shop, xs: &vector<u64>, paid: u64) { three_deep(p, xs, paid) }

#[spec(prove, target = loopexit::m::assert_check_then_loop)]
fun assert_check_then_loop_spec(p: &mut Shop, xs: &vector<u64>, paid: u64) { assert_check_then_loop(p, xs, paid) }

#[spec(prove, target = loopexit::m::assert_before_and_in_loop)]
fun assert_before_and_in_loop_spec(p: &mut Shop, xs: &vector<u64>, paid: u64) { assert_before_and_in_loop(p, xs, paid) }

#[spec(prove, target = loopexit::m::two_loops_one_value)]
fun two_loops_one_value_spec(p: &mut Shop, xs: &vector<u64>, paid: u64) { two_loops_one_value(p, xs, paid) }

#[spec(prove, target = loopexit::m::two_loops_two_values)]
fun two_loops_two_values_spec(p: &mut Shop, xs: &vector<u64>, paid: u64) { two_loops_two_values(p, xs, paid) }

#[spec(prove, target = loopexit::m::break_and_continue)]
fun break_and_continue_spec(p: &mut Shop, xs: &vector<u64>, paid: u64) { break_and_continue(p, xs, paid) }

#[spec(prove, target = loopexit::m::match_arm)]
fun match_arm_spec(p: &mut Shop, xs: &vector<u64>, paid: u64) { match_arm(p, xs, paid) }

#[spec(prove, target = loopexit::m::no_mut)]
fun no_mut_spec(p: &mut Shop, xs: &vector<u64>, paid: u64) { no_mut(p, xs, paid) }

#[spec(prove, target = loopexit::m::nested_then_loop)]
fun nested_then_loop_spec(p: &mut Shop, xs: &vector<u64>, paid: u64) { nested_then_loop(p, xs, paid) }

#[spec(prove, target = loopexit::m::two_loops_then_call)]
fun two_loops_then_call_spec(p: &mut Shop, xs: &vector<u64>, paid: u64) { two_loops_then_call(p, xs, paid) }

#[spec(prove, target = loopexit::m::three_loops_then_call)]
fun three_loops_then_call_spec(p: &mut Shop, xs: &vector<u64>, paid: u64) { three_loops_then_call(p, xs, paid) }

#[spec(prove, target = loopexit::m::call_before_two_loops)]
fun call_before_two_loops_spec(p: &mut Shop, xs: &vector<u64>, paid: u64) { call_before_two_loops(p, xs, paid) }

#[spec(prove, target = loopexit::m::two_loops_then_loop)]
fun two_loops_then_loop_spec(p: &mut Shop, xs: &vector<u64>, paid: u64) { two_loops_then_loop(p, xs, paid) }

#[spec(prove, target = loopexit::m::find_in_nested_loops)]
fun find_in_nested_loops_spec(p: &mut Shop, xs: &vector<u64>, paid: u64) { find_in_nested_loops(p, xs, paid) }

#[spec(prove, target = loopexit::m::labeled_in_loop)]
fun labeled_in_loop_spec(p: &mut Shop, xs: &vector<u64>, paid: u64) { labeled_in_loop(p, xs, paid) }

#[spec(prove, target = loopexit::m::labeled_without_exit)]
fun labeled_without_exit_spec(p: &mut Shop, xs: &vector<u64>, paid: u64) { labeled_without_exit(p, xs, paid) }

#[spec(prove, target = loopexit::m::labeled_outside_a_branch)]
fun labeled_outside_a_branch_spec(p: &mut Shop, xs: &vector<u64>, paid: u64) { labeled_outside_a_branch(p, xs, paid) }

#[spec(prove, target = loopexit::m::loop_only)]
fun loop_only_spec(p: &mut Shop, xs: &vector<u64>, paid: u64) { loop_only(p, xs, paid) }

#[spec(prove, target = loopexit::m::mark_all)]
fun mark_all_spec(b: &mut Book, xs: &vector<u64>, limit: u64) { mark_all(b, xs, limit) }
"##;

const ABORTS_AFTER_BRANCH_LOOPS_EVAL: &str = r##"import loopexit.M

open loopexit.M

abbrev U := BoundedNat (2^64)
abbrev Shop' := Prover.Mutation.Mutation AnyKey Shop
abbrev Book' := Prover.Mutation.Mutation AnyKey Book

def shop (isOpen : Bool) : Shop' :=
  Prover.Mutation.Mutation.ofLocal 0
    { open_ := isOpen, shelf := { items := [6], cap := 4 }, till := 50 }

def book (isOpen : Bool) : Book' :=
  Prover.Mutation.Mutation.ofLocal 0 { (default : Book) with open_ := isOpen }

/-- What `f` does for an open and a shut `start`, each list and each last
argument: `!code` when it aborts, else what `show_` reads off the result. -/
def outcomes {T : Type} (start : Bool → Prover.Mutation.Mutation AnyKey T) (show_ : T → String)
    (lists : List (List U)) (lasts : List U)
    (f : Prover.Mutation.Mutation AnyKey T → List U → U → Prover.Mutation.Mutation AnyKey T)
    (aborts : Prover.Mutation.Mutation AnyKey T → List U → U →
      Abort.AbortResult Abort.AbortCode) : List String :=
  [true, false].flatMap fun isOpen => lists.flatMap fun xs => lasts.map fun last =>
    match aborts (start isOpen) xs last with
    | .Aborted c => s!"!{c.code.val}"
    | .NoAbort => show_ (f (start isOpen) xs last).val

/-- The till and the number of items on the shelf. -/
abbrev shops := outcomes shop (fun p => s!"{p.till.val}/{p.shelf.items.length}")
  [[], [1, 2], [4, 0], [20], [1, 1, 1, 1], [3, 1], [18446744073709551615, 1]] [2, 60]

-- The expected outcomes are the Move VM's for the same calls. The first row of
-- each is an open shop, the second a shut one. Arithmetic that overflows has code 0.
#guard shops then_arm then_arm.aborts =
  ["48/1", "!3", "48/3", "!3", "48/3", "!3", "48/2", "!3", "!7", "!7", "48/3", "!3", "48/3", "!3",
   "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3"]
#guard shops else_arm else_arm.aborts =
  ["48/1", "!3", "48/3", "!3", "48/3", "!3", "48/2", "!3", "!7", "!7", "48/3", "!3", "48/3", "!3",
   "49/1", "!3", "49/1", "!3", "49/1", "!3", "49/1", "!3", "49/1", "!3", "49/1", "!3", "49/1", "!3"]
#guard shops both_arms both_arms.aborts =
  ["48/1", "!3", "48/3", "!3", "48/3", "!3", "48/2", "!3", "!7", "!7", "48/3", "!3", "48/3", "!3",
   "48/1", "!3", "!7", "!7", "!7", "!7", "48/3", "!3", "!7", "!7", "!7", "!7", "!7", "!7"]
#guard shops nested_if nested_if.aborts =
  ["48/1", "!3", "48/3", "!3", "48/3", "!3", "48/2", "!3", "!7", "!7", "48/3", "!3", "48/3", "!3",
   "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3"]
#guard shops two_calls two_calls.aborts =
  ["48/2", "!3", "48/4", "!3", "48/4", "!3", "48/3", "!3", "!7", "!7", "48/4", "!3", "48/4", "!3",
   "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3"]
#guard shops loop_aborts_too loop_aborts_too.aborts =
  ["48/1", "!3", "48/3", "!3", "!9", "!9", "48/2", "!3", "!7", "!7", "48/3", "!3", "48/3", "!3",
   "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3"]
#guard shops while_loop while_loop.aborts =
  ["48/1", "!3", "48/3", "!3", "48/3", "!3", "48/2", "!3", "!7", "!7", "48/3", "!3", "48/3", "!3",
   "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3"]
#guard shops whole_param whole_param.aborts =
  ["48/1", "!3", "48/3", "!3", "48/3", "!3", "48/2", "!3", "!7", "!7", "48/3", "!3", "48/3", "!3",
   "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3"]
#guard shops callee_returns callee_returns.aborts =
  ["49/1", "!3", "51/3", "!3", "51/3", "!3", "50/2", "!3", "!7", "!7", "51/3", "!3", "51/3", "!3",
   "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3"]
#guard shops assert_in_loop assert_in_loop.aborts =
  ["48/1", "!3", "51/1", "!3", "!5", "!5", "68/1", "10/1", "52/1", "!3", "52/1", "!3", "!0", "!0",
   "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3"]
#guard shops asserts_after_loop asserts_after_loop.aborts =
  ["!6", "!6", "51/1", "!3", "52/1", "!3", "!5", "!5", "52/1", "!3", "52/1", "!3", "!0", "!0",
   "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3"]
#guard shops nested_loops nested_loops.aborts =
  ["48/1", "!3", "!7", "!7", "!9", "!9", "48/3", "!3", "!7", "!7", "!7", "!7", "!7", "!7",
   "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3"]
#guard shops loop_after_loop loop_after_loop.aborts =
  ["48/1", "!3", "48/1", "!3", "48/3", "!3", "!4", "!4", "!7", "!7", "48/3", "!3", "!0", "!0",
   "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3"]
#guard shops three_deep three_deep.aborts =
  ["48/1", "!3", "50/3", "!3", "52/3", "!3", "!4", "!4", "!7", "!7", "51/3", "!3", "!0", "!0",
   "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3"]
#guard shops assert_check_then_loop assert_check_then_loop.aborts =
  ["48/1", "!3", "48/1", "!3", "!9", "!9", "!4", "!4", "!7", "!7", "!5", "!5", "!0", "!0",
   "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3"]
#guard shops assert_before_and_in_loop assert_before_and_in_loop.aborts =
  ["48/1", "!3", "51/1", "!3", "!5", "!5", "68/1", "10/1", "52/1", "!3", "52/1", "!3", "!0", "!0",
   "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3"]
#guard shops two_loops_one_value two_loops_one_value.aborts =
  ["48/1", "!3", "54/1", "!3", "!9", "!9", "!5", "!5", "56/1", "!3", "56/1", "!3", "!0", "!0",
   "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3"]
#guard shops two_loops_two_values two_loops_two_values.aborts =
  ["48/1", "!3", "60/1", "2/1", "!9", "!9", "!5", "!5", "67/1", "9/1", "64/1", "6/1", "!0", "!0",
   "49/1", "!3", "49/1", "!3", "49/1", "!3", "49/1", "!3", "49/1", "!3", "49/1", "!3", "49/1", "!3"]
#guard shops break_and_continue break_and_continue.aborts =
  ["48/1", "!3", "!9", "!9", "48/2", "!3", "48/1", "!3", "!9", "!9", "!9", "!9", "!9", "!9",
   "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3"]
#guard shops match_arm match_arm.aborts =
  ["48/1", "!3", "48/3", "!3", "48/3", "!3", "48/2", "!3", "!7", "!7", "48/3", "!3", "48/3", "!3",
   "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3"]
#guard shops no_mut no_mut.aborts =
  ["53/1", "!3", "50/1", "!3", "49/1", "!3", "!8", "!8", "49/1", "!3", "49/1", "!3", "!0", "!0",
   "49/1", "!3", "49/1", "!3", "49/1", "!3", "49/1", "!3", "49/1", "!3", "49/1", "!3", "49/1", "!3"]
#guard shops nested_then_loop nested_then_loop.aborts =
  ["48/1", "!3", "58/1", "0/1", "!9", "!9", "69/1", "11/1", "80/1", "22/1", "!5", "!5", "!0", "!0",
   "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3"]
#guard shops two_loops_then_call two_loops_then_call.aborts =
  ["48/1", "!3", "54/1", "!3", "!5", "!5", "88/1", "30/1", "56/1", "!3", "56/1", "!3", "!0", "!0",
   "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3"]
#guard shops three_loops_then_call three_loops_then_call.aborts =
  ["!9", "!9", "57/1", "!3", "!5", "!5", "108/1", "50/1", "60/1", "2/1", "60/1", "2/1", "!0", "!0",
   "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3"]
#guard shops call_before_two_loops call_before_two_loops.aborts =
  ["!9", "!9", "54/1", "!3", "56/1", "!3", "88/1", "30/1", "56/1", "!3", "56/1", "!3", "!0", "!0",
   "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3"]
#guard shops two_loops_then_loop two_loops_then_loop.aborts =
  ["48/1", "!3", "54/1", "!3", "!5", "!5", "88/1", "30/1", "56/1", "!3", "56/1", "!3", "!0", "!0",
   "48/1", "!3", "48/1", "!3", "!9", "!9", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3"]
#guard shops find_in_nested_loops find_in_nested_loops.aborts =
  ["48/1", "!3", "0/1", "!3", "52/1", "!3", "48/1", "!3", "60/1", "2/1", "52/1", "!3", "!0", "!0",
   "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3"]
#guard shops labeled_in_loop labeled_in_loop.aborts =
  ["48/1", "!3", "56/1", "0/1", "58/1", "!9", "70/1", "12/1", "68/1", "14/1", "58/1", "2/1", "!0", "!0",
   "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3"]
#guard shops labeled_without_exit labeled_without_exit.aborts =
  ["48/1", "!3", "58/1", "0/1", "!9", "!9", "69/1", "11/1", "80/1", "22/1", "60/1", "2/1", "!0", "!0",
   "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3"]
#guard shops labeled_outside_a_branch labeled_outside_a_branch.aborts =
  ["48/1", "!3", "!5", "!3", "!5", "!9", "68/1", "10/1", "!5", "6/1", "!5", "!3", "!0", "!0",
   "48/1", "!3", "!5", "!3", "!5", "!9", "68/1", "10/1", "!5", "6/1", "!5", "!3", "!0", "!0"]
#guard shops loop_only loop_only.aborts =
  ["48/0", "!3", "48/2", "!3", "48/2", "!3", "48/1", "!3", "48/4", "!3", "48/2", "!3", "48/2", "!3",
   "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3", "48/1", "!3"]
-- The total and the number of marks.
#guard outcomes book (fun b => s!"{b.total.val}/{b.marks.size.val}")
    [[], [5], [5, 6], [5, 5], [5, 0], [7, 8, 9]] [1, 9] mark_all mark_all.aborts =
  ["0/0", "0/0", "1/1", "1/1", "!6", "!2", "!0", "!0", "!9", "!9", "!6", "3/3",
   "0/0", "0/0", "0/0", "0/0", "0/0", "0/0", "0/0", "0/0", "0/0", "0/0", "0/0", "0/0"]
"##;

/// Regression: a branch that aborts only in or after a loop it holds. The code
/// after the loop moves into the loop's own helper, so the branch showed no
/// abort, the code after it was not lifted out, and the abort sat in a helper
/// typed for the loop's value: the package did not generate. The expected
/// outcomes pin which branch aborts, with which code, and that the code after
/// the branch runs exactly when nothing did. An `assert!` in such a loop must
/// not hide the aborts behind it (`assert_check_then_loop`, `assert_in_loop`).
#[test]
fn aborts_after_a_loop_in_a_branch() {
    generate_and_evaluate(
        "loopexit",
        "m",
        ABORTS_AFTER_BRANCH_LOOPS_SOURCE,
        "loopexit.M",
        ABORTS_AFTER_BRANCH_LOOPS_EVAL,
    );
}

/// A source `return` in or after such a loop has to skip the code after the
/// branch, and in the loop's helper it would only end the branch. The function
/// is left unmodelled, so it has no verdict that leaves out what the loop or the
/// code after it aborts on.
#[test]
fn a_return_in_or_after_a_loop_in_a_branch_has_no_verdict() {
    const LOOP: &str = "let mut i = 0; while (i < xs.length()) { let x = xs[i]; i = i + 1; \
        if (x == 5) return; check(x); n = n + x; };";
    let temp = TempDir::new().expect("tempdir");
    for (name, branch) in [
        ("inside", LOOP.to_string()),
        (
            "after",
            LOOP.replace("if (x == 5) return;", "") + "if (n == 5) return;",
        ),
        (
            "abort_before",
            format!("assert!(xs.length() > 0, 2); {LOOP}"),
        ),
        (
            "nested",
            format!(
                "assert!(xs.length() > 0, 2); let mut j = 0; \
                 while (j < xs.length()) {{ {LOOP} j = j + 1; }};"
            ),
        ),
        (
            "after_nested",
            "assert!(xs.length() > 0, 2); let mut j = 0; \
             while (j < xs.length()) { let y = xs[j]; j = j + 1; let mut i = 0; \
             while (i < xs.length()) { check(xs[i]); n = n + xs[i]; i = i + 1; }; \
             if (y == 5) return; };"
                .to_string(),
        ),
        (
            "behind_nested",
            "assert!(xs.length() > 0, 2); let mut j = 0; \
             while (j < xs.length()) { let y = xs[j]; j = j + 1; let mut i = 0; \
             while (i < xs.length()) { n = n + xs[i]; i = i + 1; }; check(y); }; \
             if (n > 5) return;"
                .to_string(),
        ),
    ] {
        let source = format!(
            r#"module xslots::m;

public fun check(x: u64) {{ assert!(x != 0, 9); }}

public fun leave(till: &mut u64, xs: &vector<u64>, open: bool) {{
    let mut n = 0;
    if (open) {{ {branch} }};
    *till = *till + n;
}}

#[spec(prove, target = xslots::m::leave)]
fun leave_spec(till: &mut u64, xs: &vector<u64>, open: bool) {{ leave(till, xs, open) }}
"#
        );
        let generated = run_lean_generate(&temp, name, &source);
        let output = lean_transcript(&generated);
        assert!(
            generated.status.success()
                && output.contains(
                    "`leave` returns from in or after a loop in a branch -- rendered as unmodelled"
                ),
            "{name} has a verdict, or failed for another reason:
{output}"
        );
    }
}

const RETURN_PAST_A_BRANCH_SOURCE: &str = r#"module loopret::m;

/// (true, 6) is (7, 8), and would be (107, 108).
public fun two_values(open: bool, n: u64): (u64, u64) {
    let mut p = n;
    let mut q = n;
    if (open) {
        assert!(n > 0, 2);
        let mut i = 0;
        while (i < 3) { i = i + 1; p = p + 1; q = q + 2; };
        if (n > 5) return (7, 8);
    };
    (p + 100, q + 100)
}

/// (true, 6) is 7, and would be 107.
public fun one_value(open: bool, n: u64): u64 {
    let mut p = n;
    if (open) {
        assert!(n > 0, 2);
        let mut i = 0;
        while (i < 3) { i = i + 1; p = p + 1; };
        if (n > 5) return 7;
    };
    p + 100
}

/// (true, 6, 0) is 7, and would be 107.
public fun behind_two_loops(open: bool, n: u64, k: u64): u64 {
    let mut p = n;
    if (open) {
        assert!(n > 0, 2);
        let mut i = 0;
        while (i < 3) { i = i + 1; p = p + 1; };
        if (k > 1) {
            let mut j = 0;
            while (j < 3) { j = j + 1; p = p + 1; };
            assert!(p < 100, 4);
        };
        if (n > 5) return 7;
    };
    p + 100
}

/// (true, false, 6) is 7, and would be 106: nothing reads `p` after its branch.
public fun value_not_read(a: bool, b: bool, n: u64): u64 {
    let mut p = 0;
    let mut q = n;
    if (a) {
        let mut i = 0;
        while (i < 3) { if (n > 5) return 7; i = i + 1; p = p + 1; };
    };
    if (b) {
        let mut j = 0;
        while (j < 3) { j = j + 1; q = q + 1; };
        assert!(q < 100, 4);
    };
    q + 100
}

/// The branch has no value, so the code after it moves into its arms.
public fun no_value(open: bool, n: u64): u64 {
    if (open) {
        let mut i = 0;
        while (i < 3) { if (n == i) return 7; i = i + 1; };
    };
    n + 100
}

/// The branch is the result. The compiler copies the value of the inner one
/// into the outer, as in Sui's `authenticator_state::string_bytes_lt`.
public fun else_if(a: bool, b: bool, n: u64): u64 {
    if (a) {
        1
    } else if (b) {
        2
    } else {
        let mut i = 0;
        while (i < 3) { if (n == i) return 7; i = i + 1; };
        9
    }
}

#[spec(prove, target = loopret::m::two_values)]
fun two_values_spec(open: bool, n: u64): (u64, u64) { two_values(open, n) }

#[spec(prove, target = loopret::m::one_value)]
fun one_value_spec(open: bool, n: u64): u64 { one_value(open, n) }

#[spec(prove, target = loopret::m::behind_two_loops)]
fun behind_two_loops_spec(open: bool, n: u64, k: u64): u64 { behind_two_loops(open, n, k) }

#[spec(prove, target = loopret::m::value_not_read)]
fun value_not_read_spec(a: bool, b: bool, n: u64): u64 { value_not_read(a, b, n) }

#[spec(prove, target = loopret::m::no_value)]
fun no_value_spec(open: bool, n: u64): u64 { no_value(open, n) }

#[spec(prove, target = loopret::m::else_if)]
fun else_if_spec(a: bool, b: bool, n: u64): u64 { else_if(a, b, n) }
"#;

/// What Move returns for the same calls.
const RETURN_PAST_A_BRANCH_EVAL: &str = r#"import loopret.M

open loopret.M

#guard no_value true 1 = 7
#guard no_value true 6 = 106
#guard no_value false 1 = 101
#guard else_if true false 1 = 1
#guard else_if false true 1 = 2
#guard else_if false false 1 = 7
#guard else_if false false 6 = 9
"#;

/// The same `return` with a value of the branch's type: the code after the
/// branch would go on from the returned value, with nothing to show for it.
#[test]
fn a_return_in_or_after_a_loop_in_a_branch_has_no_value() {
    let _cwd = lock_process_cwd();
    let temp = TempDir::new().expect("tempdir");
    let (out, generated) =
        generate_one_module_package(&temp, "loopret", "m", RETURN_PAST_A_BRANCH_SOURCE);
    generated.unwrap_or_else(|error| panic!("strict render of loopret::m: {error:?}"));
    let lean = std::fs::read_to_string(out.join("loopret/M.lean")).expect("loopret/M.lean");
    for (function, unmodelled) in [
        ("two_values", true),
        ("one_value", true),
        ("behind_two_loops", true),
        ("value_not_read", true),
        ("no_value", false),
        ("else_if", false),
    ] {
        for name in [function.to_string(), format!("{function}.aborts")] {
            let start = lean
                .find(&format!("def {name} "))
                .unwrap_or_else(|| panic!("`{name}` is rendered:\n{lean}"));
            let definition = lean[start..].split("\n\n").next().unwrap();
            assert_eq!(
                definition.contains("unmodelled"),
                unmodelled,
                "{name}:\n{lean}"
            );
        }
        // Its companions and loop helpers included.
        let own = [format!("def {function} "), format!("def {function}.")];
        let sorry = lean
            .split("\n\n")
            .any(|d| d.contains("sorry") && own.iter().any(|name| d.contains(name)));
        assert_eq!(sorry, unmodelled, "{function}:\n{lean}");
    }

    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() || which("lake").is_none() {
        eprintln!("lake unavailable or FOXY_SKIP_LAKE_TEST set; skipping the Lean half");
        return;
    }
    lake_build(&out, "loopret.M");
    let check = lean_check(&out, "Evaluation.lean", RETURN_PAST_A_BRANCH_EVAL);
    assert!(
        check.status.success(),
        "concrete evaluation of loopret.M failed in {}:\n{}",
        out.display(),
        lean_transcript(&check),
    );
}

const ADDRESS_LENGTH_SOURCE: &str = r#"module addrlen::m;

public fun peel(b: &vector<u8>): address {
    let mut x = sui::bcs::new(*b);
    x.peel_address()
}

public fun bytes(): u64 { sui::address::length() }

#[spec(prove, target = addrlen::m::peel)]
fun peel_spec(b: &vector<u8>): address {
    peel(b)
}

#[spec(prove, target = addrlen::m::bytes)]
fun bytes_spec(): u64 {
    bytes()
}
"#;

/// Regression: `sui::address::length` is in the native registry but had no Lean
/// model, so any spec reaching `bcs::peel_address` failed to generate.
#[test]
fn address_length_is_modelled() {
    let _cwd = lock_process_cwd();
    let temp = TempDir::new().expect("tempdir");
    let (out, generated) =
        generate_one_module_package(&temp, "addrlen", "m", ADDRESS_LENGTH_SOURCE);
    generated.expect("strict render of address::length");

    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() || which("lake").is_none() {
        eprintln!("lake unavailable or FOXY_SKIP_LAKE_TEST set; skipping the Lean half");
        return;
    }
    lake_build(&out, "addrlen.M");
}

/// The URL validator shape: a scheme must be at index 0, a marker below a bound.
const STRING_INDEX_OF_SOURCE: &str = r#"module strindex::m;

use std::string::String;
#[spec_only]
use prover::prover::asserts;

public fun assert_scheme(url: &String, scheme: &String) {
    assert!(url.index_of(scheme) == 0, 0);
}

public fun assert_marker_below(url: &String, marker: &String, max: u64) {
    assert!(url.index_of(marker) < max, 1);
}

#[spec(prove, target = strindex::m::assert_scheme)]
fun assert_scheme_spec(url: &String, scheme: &String) {
    asserts(url.index_of(scheme) == 0);
    assert_scheme(url, scheme)
}

#[spec(prove, target = strindex::m::assert_marker_below)]
fun assert_marker_below_spec(url: &String, marker: &String, max: u64) {
    asserts(url.index_of(marker) < max);
    assert_marker_below(url, marker, max)
}
"#;

const STRING_INDEX_OF_PROOFS: &str = r#"import strindex.M

open MoveStringFacts

private def bytes (l : List Nat) : List (BoundedNat (2^8)) :=
  l.map fun n => ⟨n % 2^8, Nat.mod_lt _ (by decide)⟩

private def find (s r : List Nat) : Nat :=
  (MoveString.index_of ⟨bytes s⟩ ⟨bytes r⟩).val

example : find [97, 98, 99, 100] [97, 98] = 0 := by decide
example : find [97, 98, 99, 100] [98, 99] = 1 := by decide
example : find [97, 98, 99, 100] [100] = 3 := by decide
-- the first of several, and one that overlaps a failed attempt
example : find [98, 97, 98, 97, 98] [97, 98] = 1 := by decide
example : find [97, 97, 98] [97, 98] = 1 := by decide
-- not found is the length, also when only a prefix of the pattern fits
example : find [97, 98, 99, 100] [98, 99, 101] = 4 := by decide
example : find [97, 98, 99] [98, 99, 100] = 3 := by decide
example : find [] [97] = 0 := by decide
-- the empty pattern
example : find [97, 98] [] = 0 := by decide
example : find [] [] = 0 := by decide
-- the pattern is the string, is longer than it, or overlaps itself
example : find [97, 98, 99] [97, 98, 99] = 0 := by decide
example : find [97, 98, 99] [97, 98, 99, 100] = 3 := by decide
example : find [97, 98, 97, 98, 97, 98, 99] [97, 98, 97, 98, 99] = 2 := by decide
-- UTF-8: byte offsets, and characters that share their leading bytes
example : find [104, 0xC3, 0xA9, 108] [108] = 3 := by decide
example : find [0xE2, 0x82, 0xAC, 0xE2, 0x82, 0xAD] [0xE2, 0x82, 0xAD] = 3 := by decide

example (world : Prover.World.World Unit Unit Unit Unit) :
    (MoveString.internal_index_of (bytes [97, 98, 99]) (bytes [100]) world).1.val = 3 := rfl

/-- A URL that starts with the scheme is accepted. -/
example (scheme rest : List (BoundedNat (2^8))) :
    strindex.M.assert_scheme.aborts ⟨scheme ++ rest⟩ ⟨scheme⟩ = .NoAbort := by
  have h : BoundedNat.eq (MoveString.index_of ⟨scheme ++ rest⟩ ⟨scheme⟩) 0 = true :=
    nat_beq_eq_true_of_eq
      ((index_of_val_eq_zero_iff _ _).mpr (.inr (List.prefix_append _ _)))
  simp [strindex.M.assert_scheme.aborts, h]

/-- Any other nonempty URL is rejected. -/
example (url scheme : MoveString.MoveString) (hne : url.bytes ≠ [])
    (hno : ¬ scheme.bytes <+: url.bytes) :
    strindex.M.assert_scheme.aborts url scheme ≠ .NoAbort := by
  have h : BoundedNat.eq (MoveString.index_of url scheme) 0 = false :=
    nat_beq_eq_false_of_ne (mt (index_of_val_eq_zero_iff url scheme).mp (by simp [hne, hno]))
  simp [strindex.M.assert_scheme.aborts, h]

/-- A marker found below the bound is accepted. -/
example (url marker : MoveString.MoveString) (max : BoundedNat (2^64)) (j : Nat)
    (hj : j < url.bytes.length) (hmax : j < max.val)
    (h : marker.bytes <+: url.bytes.drop j) :
    strindex.M.assert_marker_below.aborts url marker max = .NoAbort := by
  have hmax' := max.property
  have hidx := (index_of_val_lt_iff url marker (j + 1) hj (by omega)).mpr
    ⟨j, Nat.lt_succ_self j, h⟩
  have hlt : BoundedNat.lt (MoveString.index_of url marker) max = true :=
    nat_blt_eq_true (by omega)
  simp [strindex.M.assert_marker_below.aborts, hlt]

/-- A missing marker gives the length, so it is rejected when the bound is not
above the length. -/
example (url marker : MoveString.MoveString) (max : BoundedNat (2^64))
    (hmax : max.val ≤ url.bytes.length) (hlen : url.bytes.length < 2^64)
    (hno : ¬ marker.bytes <:+: url.bytes) :
    strindex.M.assert_marker_below.aborts url marker max ≠ .NoAbort := by
  have hidx := (index_of_val_eq_length_iff url marker hlen).mpr
    fun j _ hpre => hno (hpre.isInfix.trans (List.drop_suffix j _).isInfix)
  have hlt : BoundedNat.lt (MoveString.index_of url marker) max = false :=
    nat_blt_eq_false (by omega)
  simp [strindex.M.assert_marker_below.aborts, hlt]

/-- info: 'MoveStringFacts.index_of_val_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms index_of_val_eq_zero_iff
/-- info: 'MoveStringFacts.index_of_val_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms index_of_val_eq_iff
/-- info: 'MoveStringFacts.index_of_val_eq_length_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms index_of_val_eq_length_iff
"#;

/// `std::string::index_of` is the offset of the first occurrence, or the length
/// when there is none.
#[test]
fn string_index_of_is_modelled() {
    generate_and_evaluate(
        "strindex",
        "m",
        STRING_INDEX_OF_SOURCE,
        "strindex.M",
        STRING_INDEX_OF_PROOFS,
    );
}

const TABLE_DF_WRITE_SOURCE: &str = r#"module tablewb::m;

use sui::dynamic_field as df;
use sui::table::Table;

#[spec_only]
use prover::prover::{requires, ensures, asserts};

public struct Wrapper has store {
    id: UID,
}

public struct Holder has store {
    entries: Table<address, Wrapper>,
}

public struct Val has store, drop {
    x: u64,
}

fun wrapper_val_mut(w: &mut Wrapper): &mut Val {
    df::borrow_mut(&mut w.id, 0u64)
}

fun val_mut(h: &mut Holder, a: address): &mut Val {
    wrapper_val_mut(&mut h.entries[a])
}

public fun read(h: &Holder, a: address): u64 {
    df::borrow<u64, Val>(&h.entries[a].id, 0u64).x
}

public fun bump(h: &mut Holder, a: address) {
    let v = val_mut(h, a);
    v.x = v.x + 1;
}

#[spec(prove, target = tablewb::m::bump)]
public fun bump_spec(h: &mut Holder, a: address) {
    requires(h.entries.contains(a));
    requires(df::exists_with_type<u64, Val>(&h.entries[a].id, 0u64));
    let old = read(h, a);
    asserts(old < 18446744073709551615);
    bump(h, a);
    ensures(read(h, a) == old + 1);
}
"#;

const TABLE_DF_WRITE_PROOF: &str = r#"import tablewb.M

open tablewb.M in
theorem bump_increments (h : Mutation Holder) (a : Address) (world : World) :
    tablewb.M.bump_correct h a world := by
  intro hreq hasr
  unfold tablewb.M.bump_spec.requires at hreq
  unfold tablewb.M.bump_spec.asserts tablewb.M.read at hasr
  unfold tablewb.M.bump_spec.ensures tablewb.M.bump tablewb.M.val_mut
    tablewb.M.wrapper_val_mut tablewb.M.read
  simp [Prover.Mutation.Mutation.set, Prover.Mutation.Mutation.updateValue,
    Prover.Mutation.Mutation.borrowField, Prover.Mutation.Mutation.borrowMapKey,
    Prover.Mutation.Mutation.writeBackMapKeyLast, _root_.Dynamic_field.has_with_type,
    dynamic_field_borrow_snd] at hreq hasr ⊢
"#;

/// Regression: a `&mut` returned by a callee that borrowed it through a
/// `Table` entry and then a dynamic field under that entry's UID (sui-system's
/// `get_candidate_or_active_validator_mut` -> `candidate_validator_mut`) reaches
/// the caller as `[field, mapKey, field, mapKey]` with no Table content
/// placeholder: `lift_borrow_edge` collapses the Table's internal edge to
/// `Direct` because the `table` module is all-native. The world-threading gate
/// required the placeholder, so the caller's writeback stayed in value form,
/// rebuilt the entry's UID and dropped the write: `bump` left the stored `x`
/// unchanged, a spec saying `x` is unchanged proved, and the true spec below
/// was refutable. `validator_set::request_add_stake` dropped the staked
/// Validator of every candidate this way.
#[test]
fn callee_table_df_write_reaches_world() {
    let _cwd = lock_process_cwd();
    let temp = TempDir::new().expect("tempdir");
    let (out, generated) =
        generate_one_module_package(&temp, "tablewb", "m", TABLE_DF_WRITE_SOURCE);
    generated.expect("strict render of a callee-returned table df borrow");

    let lean = std::fs::read_to_string(out.join("tablewb").join("M.lean")).expect("read M.lean");
    let bump = lean
        .split("\ndef ")
        .find(|d| d.starts_with("bump "))
        .expect("bump is rendered");
    assert!(
        bump.contains("_root_.Dynamic_field.set"),
        "bump must store the updated Val into the World:\n{bump}"
    );

    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() || which("lake").is_none() {
        eprintln!("lake unavailable or FOXY_SKIP_LAKE_TEST set; skipping the Lean half");
        return;
    }
    lake_build(&out, "tablewb.M");
    let check = lean_check(&out, "TableDfWrite.lean", TABLE_DF_WRITE_PROOF);
    let transcript = lean_transcript(&check);
    assert!(
        check.status.success() && !transcript.contains("sorry"),
        "the true bump spec must prove in {}:\n{}",
        out.display(),
        transcript,
    );
}

const ENUM_FIELD_ABORTS_SOURCE: &str = r#"module playground::enum_field_aborts;

use sui::coin_registry::Currency;

#[spec_only]
use prover::prover::ensures;

public fun currency_flags<T>(currency: &Currency<T>): bool {
    currency.is_regulated() && currency.is_metadata_cap_claimed()
}

#[spec(prove, target = playground::enum_field_aborts::currency_flags)]
public fun currency_flags_spec<T>(currency: &Currency<T>): bool {
    let result = currency_flags(currency);
    ensures(result == (currency.is_regulated() && currency.is_metadata_cap_claimed()));
    result
}
"#;

/// Regression: `coin_registry::is_regulated` / `is_metadata_cap_claimed`
/// match on an enum field and bind its payload BY REFERENCE, so stage 2
/// lowers each payload to a `Borrow { VariantField }` that nothing reads.
/// Stage-6 eval-DCE kept those dead borrows (any `Borrow` counted as
/// impure) inside the `Stmt::Eval(Match)` the `.aborts` companion
/// inherited, and the renderer emits an eval-position match WITH its
/// discarded `let _ :=` statements -- so the lemma `.aborts` def mentioned
/// `AnyKey` and auto-bound the file-scoped `{__MutKey}` implicit. The
/// mutation-user analysis walked the same match as a VALUE (where those
/// discards are erased), so callers got no `(__MutKey := AnyKey)` bridge
/// and every user-package caller failed with "don't know how to
/// synthesize implicit argument `__MutKey`".
#[test]
fn framework_enum_field_borrow_aborts_lake_builds() {
    let _cwd = lock_process_cwd();
    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() {
        eprintln!("FOXY_SKIP_LAKE_TEST set; skipping");
        return;
    }
    if which("lake").is_none() {
        eprintln!("lake not on PATH; skipping Lean lake test");
        return;
    }
    let temp = TempDir::new().expect("tempdir");
    let pkg = temp.path().join("enum-field-aborts-package");
    let sources = pkg.join("sources");
    std::fs::create_dir_all(&sources).expect("create package sources");
    std::fs::copy(
        get_local_packages_dir()
            .join("playground")
            .join("Move.toml"),
        pkg.join("Move.toml"),
    )
    .expect("copy Move.toml");
    std::fs::write(
        sources.join("enum_field_aborts.move"),
        ENUM_FIELD_ABORTS_SOURCE,
    )
    .expect("write Move test source");
    let out = temp.path().join("enum-field-aborts-output");
    std::fs::create_dir_all(&out).expect("create output dir");

    tokio::runtime::Runtime::new()
        .unwrap()
        .block_on(execute(
            Some(&pkg),
            LeanConfig {
                keep_temp: false,
                generate_only: true,
                verbose: false,
                dump_bytecode: false,
                stats: false,
                ci: true,
                build_olean_seed: None,
                generation_mode: LeanGenerationMode::All,
                include_all: false,
                strict: true,
                audit_proofs: false,
                audit_existing: false,
                audit_strict_statements: false,
                audit_clean_room: false,
                clean_room_generation: false,
                generation_cache_only: false,
                dump_ir: None,
                dump_ir_stages: None,
                dump_ir_function: None,
            },
            test_build_config(),
            TargetFilterOptions::default(),
            TestConfig::default(),
            Some(&out),
        ))
        .expect("strict render");

    let registry = std::fs::read_to_string(out.join("Sui/Coin_registry.lean"))
        .expect("read rendered Sui/Coin_registry.lean");
    for name in ["is_regulated", "is_metadata_cap_claimed"] {
        let aborts = registry
            .split_once(&format!("\ndef {name}.aborts "))
            .unwrap_or_else(|| panic!("{name}.aborts body:\n{registry}"))
            .1
            .split_once("\n\n")
            .expect("end of .aborts body")
            .0;
        assert!(
            !aborts.contains("borrowEnumField") && !aborts.contains("AnyKey"),
            "{name}.aborts must not keep a dead enum-field borrow:\n{aborts}"
        );
    }

    let status = std::process::Command::new("lake")
        .args(["build", "playground.Enum_field_aborts"])
        .current_dir(&out)
        .status()
        .expect("invoke lake");
    assert!(
        status.success(),
        "lake build of playground.Enum_field_aborts failed in {}",
        out.display()
    );
}

const SPEC_ONLY_PURE_MODELS_SOURCE: &str = r#"module playground::pure_models;

use sui::object_table::ObjectTable;
use sui::table::Table;
use sui::vec_map::VecMap;
use sui::vec_set::VecSet;

#[spec_only]
use prover::prover::{clone, ensures};
#[spec_only]
use sui::table::{add_pure, remove_pure as table_remove_pure, borrow_or_unknown};
#[spec_only]
use sui::vec_set::{insert_pure, remove_pure as set_remove_pure};
#[spec_only]
use sui::vec_map::{insert_pure as map_insert_pure, remove_pure as map_remove_pure};
#[spec_only]
use sui::object_table::remove_pure as object_table_remove_pure;
#[spec_only]
use std::vector::push_back_pure;

public struct Item has key, store {
    id: UID,
}

public struct Config has store {
    quotes: Table<u64, bool>,
    decimals: VecSet<u8>,
    fees: VecMap<u64, u64>,
    items: ObjectTable<u64, Item>,
    history: vector<u64>,
}

public fun quotes(self: &Config): &Table<u64, bool> { &self.quotes }
public fun decimals(self: &Config): &VecSet<u8> { &self.decimals }
public fun fees(self: &Config): &VecMap<u64, u64> { &self.fees }
public fun items(self: &Config): &ObjectTable<u64, Item> { &self.items }
public fun history(self: &Config): &vector<u64> { &self.history }

public fun set_quote_allowed(self: &mut Config, quote: u64, allowed: bool) {
    if (allowed) {
        self.quotes.add(quote, true);
    } else {
        self.quotes.remove(quote);
    }
}

#[spec(prove, target = playground::pure_models::set_quote_allowed)]
public fun set_quote_allowed_spec(self: &mut Config, quote: u64, allowed: bool) {
    let quotes_before = clone!(quotes(self));
    set_quote_allowed(self, quote, allowed);
    let after = quotes(self);
    if (allowed) {
        ensures(after == add_pure(quotes_before, quote, &true));
        ensures(*borrow_or_unknown(after, quote));
    } else {
        ensures(after == table_remove_pure(quotes_before, quote));
    };
}

public fun set_decimals_allowed(self: &mut Config, d: u8, allowed: bool) {
    if (allowed) {
        self.decimals.insert(d);
    } else {
        self.decimals.remove(&d);
    }
}

#[spec(prove, target = playground::pure_models::set_decimals_allowed)]
public fun set_decimals_allowed_spec(self: &mut Config, d: u8, allowed: bool) {
    let before = clone!(decimals(self));
    set_decimals_allowed(self, d, allowed);
    let after = decimals(self);
    if (allowed) {
        ensures(*after == *insert_pure(before, &d));
    } else {
        ensures(*after == *set_remove_pure(before, &d));
    };
}

public fun set_fee(self: &mut Config, k: u64, fee: u64, present: bool) {
    if (present) {
        self.fees.insert(k, fee);
    } else {
        self.fees.remove(&k);
    }
}

#[spec(prove, target = playground::pure_models::set_fee)]
public fun set_fee_spec(self: &mut Config, k: u64, fee: u64, present: bool) {
    let before = clone!(fees(self));
    set_fee(self, k, fee, present);
    let after = fees(self);
    if (present) {
        ensures(*after == *map_insert_pure(before, &k, &fee));
    } else {
        ensures(*after == *map_remove_pure(before, &k));
    };
}

public fun drop_item(self: &mut Config, k: u64) {
    let Item { id } = self.items.remove(k);
    id.delete();
}

#[spec(prove, target = playground::pure_models::drop_item)]
public fun drop_item_spec(self: &mut Config, k: u64) {
    let before = clone!(items(self));
    drop_item(self, k);
    ensures(items(self) == object_table_remove_pure(before, k));
}

public fun record(self: &mut Config, x: u64) {
    self.history.push_back(x);
}

#[spec(prove, target = playground::pure_models::record)]
public fun record_spec(self: &mut Config, x: u64) {
    let before = clone!(history(self));
    record(self, x);
    ensures(*history(self) == *push_back_pure(before, &x));
}
"#;

/// Regression: the prover framework's spec-only functional helpers
/// (`table::{add_pure, remove_pure, borrow_or_unknown}`,
/// `vec_set::{insert_pure, remove_pure}`, `vec_map::{insert_pure,
/// remove_pure}`, `object_table::remove_pure`, `vector::push_back_pure`)
/// are `NATIVE_FUNCTIONS` rows, so every spec calling one renders
/// `<Ns>.<name> ..` against the shipped lemma bundle -- which did not define
/// `Table.add_pure`, `Table.remove_pure` or `Vec_set.remove_pure` (a launchpad
/// specs package failed at lake with `Unknown identifier`, 2026-10-09), and
/// whose `Object_table.remove_pure` returned `remove`'s `(V, table)` pair
/// where the Move signature returns the table. Mirrors the launchpad shape:
/// a getter returning `&Container`, a `clone!` snapshot, and an
/// `ensures(after == <op>_pure(before, ..))`.
#[test]
fn spec_only_pure_models_lake_build() {
    let _cwd = lock_process_cwd();
    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() {
        eprintln!("FOXY_SKIP_LAKE_TEST set; skipping");
        return;
    }
    if which("lake").is_none() {
        eprintln!("lake not on PATH; skipping Lean lake test");
        return;
    }
    let temp = TempDir::new().expect("tempdir");
    let pkg = temp.path().join("pure-models-package");
    let sources = pkg.join("sources");
    std::fs::create_dir_all(&sources).expect("create package sources");
    std::fs::copy(
        get_local_packages_dir()
            .join("playground")
            .join("Move.toml"),
        pkg.join("Move.toml"),
    )
    .expect("copy Move.toml");
    std::fs::write(
        sources.join("pure_models.move"),
        SPEC_ONLY_PURE_MODELS_SOURCE,
    )
    .expect("write Move test source");
    let out = temp.path().join("pure-models-output");
    std::fs::create_dir_all(&out).expect("create output dir");

    tokio::runtime::Runtime::new()
        .unwrap()
        .block_on(execute(
            Some(&pkg),
            LeanConfig {
                keep_temp: false,
                generate_only: true,
                verbose: false,
                dump_bytecode: false,
                stats: false,
                ci: true,
                build_olean_seed: None,
                generation_mode: LeanGenerationMode::All,
                include_all: false,
                strict: true,
                audit_proofs: false,
                audit_existing: false,
                audit_strict_statements: false,
                audit_clean_room: false,
                clean_room_generation: false,
                generation_cache_only: false,
                dump_ir: None,
                dump_ir_stages: None,
                dump_ir_function: None,
            },
            test_build_config(),
            TargetFilterOptions::default(),
            TestConfig::default(),
            Some(&out),
        ))
        .expect("strict render");

    let module = std::fs::read_to_string(out.join("playground/Pure_models.lean"))
        .expect("read rendered playground/Pure_models.lean");
    for call in [
        "Table.add_pure",
        "Table.remove_pure",
        "Table.borrow_or_unknown",
        "Vec_set.insert_pure",
        "Vec_set.remove_pure",
        "Vec_map.insert_pure",
        "Vec_map.remove_pure",
        "Object_table.remove_pure",
        "MoveVector.push_back_pure",
    ] {
        assert!(
            module.contains(call),
            "the spec must render a call to `{call}`:\n{module}"
        );
    }

    let status = std::process::Command::new("lake")
        .args(["build", "playground.Pure_models"])
        .current_dir(&out)
        .status()
        .expect("invoke lake");
    assert!(
        status.success(),
        "lake build of playground.Pure_models failed in {}",
        out.display()
    );
}

fn generation_cache_package(root: &Path) -> PathBuf {
    let package = root.join("pkg");
    std::fs::create_dir_all(package.join("sources")).expect("create package");
    std::fs::write(
        package.join("Move.toml"),
        "[package]\nname = \"cached\"\nedition = \"2024.beta\"\n\n\
         [addresses]\ncached = \"0x0\"\n\n[dependencies]\n",
    )
    .expect("write Move.toml");
    std::fs::write(
        package.join("sources").join("math.move"),
        "module cached::math;\n\nuse prover::prover::ensures;\n\n\
         public fun add(a: u64, b: u64): u64 {\n    a + b\n}\n\n\
         #[ext(backend = b\"lean\")]\n\
         #[spec(prove, target = cached::math::add, ignore_abort)]\n\
         fun add_spec(a: u64, b: u64): u64 {\n    let result = add(a, b);\n    \
         ensures(result == a + b);\n    result\n}\n",
    )
    .expect("write math.move");
    package
}

/// `--generation-mode all --generate-only`, with the project's Lake store when
/// one is given and with no store otherwise.
fn generate_all_command(
    package: &Path,
    store: Option<&Path>,
    extra: &[(&str, &str)],
) -> std::process::Command {
    let mut command = std::process::Command::new(env!("CARGO_BIN_EXE_sui-prover"));
    command
        .arg("--path")
        .arg(package)
        .args([
            "--backend",
            "lean",
            "--skip-fetch-latest-git-deps",
            "--generation-mode",
            "all",
            "--generate-only",
        ])
        .current_dir(package.parent().expect("package has a parent"))
        .env_remove("LAKE_CACHE_DIR")
        .env_remove("LAKE_ARTIFACT_CACHE")
        .env_remove("SUI_LEAN_GENERATION_CACHE")
        .envs(extra.iter().copied());
    if let Some(store) = store {
        command
            .env("LAKE_CACHE_DIR", store)
            .env("LAKE_ARTIFACT_CACHE", "true");
    }
    command
}

/// Runs `generate_all_command`. Returns stderr.
fn generate_all(package: &Path, store: Option<&Path>, extra: &[(&str, &str)]) -> String {
    let output = generate_all_command(package, store, extra)
        .output()
        .expect("run sui-prover");
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    assert!(output.status.success(), "generation failed:\n{stderr}");
    stderr
}

/// Every file under `root` outside Lake's build directory and sui-prover's own
/// log, by path relative to `root`.
fn generated_tree(root: &Path) -> std::collections::BTreeMap<PathBuf, Vec<u8>> {
    fn walk(root: &Path, directory: &Path, out: &mut std::collections::BTreeMap<PathBuf, Vec<u8>>) {
        for entry in std::fs::read_dir(directory).expect("read directory") {
            let path = entry.expect("directory entry").path();
            let name = path
                .file_name()
                .and_then(|name| name.to_str())
                .unwrap_or("");
            if name == ".lake" || name.starts_with("sui-prover.log") {
                continue;
            }
            if path.is_dir() {
                walk(root, &path, out);
            } else {
                out.insert(
                    path.strip_prefix(root).expect("under root").to_path_buf(),
                    std::fs::read(&path).expect("read generated file"),
                );
            }
        }
    }
    let mut out = std::collections::BTreeMap::new();
    walk(root, root, &mut out);
    out
}

// The generation cache end to end, with the built binary: a package generated
// in one checkout is a hit in a second checkout at another path, and the hit
// leaves the tree an uncached generation of the same package leaves --
// generated project, Move.lock, and the proof source generation seeds under
// `lean/`. Needs the Lean toolchain and the Move framework checkouts under
// MOVE_HOME, like the other generating tests here:
//   cargo test -p sui-prover --test lean_translate generation_cache
#[test]
fn generation_cache_hit_in_a_second_checkout_matches_an_uncached_generation() {
    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() || which("lake").is_none() {
        eprintln!("lake unavailable or FOXY_SKIP_LAKE_TEST set; skipping");
        return;
    }
    let temp = TempDir::new().expect("tempdir");
    let store = temp.path().join("project.lake-store");
    let entries = store.join("sui-lean-generations").join("entries");
    let first = generation_cache_package(&temp.path().join("first"));
    let second = generation_cache_package(&temp.path().join("somewhere/else/second"));
    let uncached = generation_cache_package(&temp.path().join("uncached"));
    let switched_off = generation_cache_package(&temp.path().join("switched-off"));
    let asking = generation_cache_package(&temp.path().join("asking"));

    let off = generate_all(
        &switched_off,
        Some(&store),
        &[("SUI_LEAN_GENERATION_CACHE", "off")],
    );
    assert!(
        off.contains("generation cache: not-cached (SUI_LEAN_GENERATION_CACHE=off)"),
        "{off}"
    );
    assert!(!entries.exists(), "a switched-off run stores nothing");

    let cache_only = |package: &Path, extra: &[(&str, &str)]| {
        let output = generate_all_command(package, Some(&store), extra)
            .arg("--generation-cache-only")
            .output()
            .expect("run sui-prover");
        let said = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stderr),
            String::from_utf8_lossy(&output.stdout)
        );
        assert!(!said.contains("IR pipeline took"), "{said}");
        (output.status.success(), said)
    };
    let (published, said) = cache_only(&asking, &[]);
    assert!(!published, "{said}");
    assert!(said.contains("generation cache: miss"), "{said}");
    assert!(said.contains("no kept project was published"), "{said}");
    assert!(!entries.exists() && !asking.join("output").exists());

    let miss = generate_all(&first, Some(&store), &[]);
    assert!(miss.contains("generation cache: miss"), "{miss}");
    assert!(miss.contains("generation cache: stored"), "{miss}");
    assert_eq!(std::fs::read_dir(&entries).expect("entries").count(), 1);

    let (published, said) = cache_only(&asking, &[("SUI_LEAN_GENERATION_CACHE", "off")]);
    assert!(!published, "{said}");
    let (published, said) = cache_only(&asking, &[]);
    assert!(published, "{said}");
    assert!(said.contains("generation cache: hit"), "{said}");

    let hit = generate_all(&second, Some(&store), &[]);
    assert!(hit.contains("generation cache: hit"), "{hit}");
    assert!(
        !hit.contains("IR pipeline took"),
        "a hit must not build the model or render:\n{hit}"
    );

    let plain = generate_all(&uncached, None, &[]);
    assert!(!plain.contains("generation cache"), "{plain}");

    let restored = generated_tree(&second);
    let generated = generated_tree(&uncached);
    assert_eq!(
        restored.keys().collect::<Vec<_>>(),
        generated.keys().collect::<Vec<_>>()
    );
    for (path, contents) in &generated {
        assert!(
            restored[path] == *contents,
            "{} differs between the hit and an uncached generation",
            path.display()
        );
    }
    assert!(generated
        .keys()
        .any(|path| path.starts_with("lean") && path.extension().is_some_and(|e| e == "lean")));
    assert!(generated.contains_key(Path::new("output/lakefile.lean")));
    assert_eq!(generated_tree(&first), generated);
    assert_eq!(generated_tree(&asking), generated);

    std::fs::write(
        second.join("sources").join("math.move"),
        std::fs::read_to_string(second.join("sources").join("math.move"))
            .expect("read source")
            .replace("a + b\n}", "b + a\n}"),
    )
    .expect("edit source");
    let changed = generate_all(&second, Some(&store), &[]);
    assert!(changed.contains("generation cache: miss"), "{changed}");
    assert!(changed.contains("generation cache: stored"), "{changed}");
}

/// A generation with the store during which `source` holds `edited` from the
/// moment the key is taken and its own content again before the project is
/// kept: the edit goes in at the cache's miss line, which the model build
/// follows, and comes out at the pipeline's timing line, which the render
/// follows. Returns stderr.
fn generate_all_with_an_edit_put_back(
    package: &Path,
    store: &Path,
    source: &Path,
    edited: &str,
) -> String {
    use std::io::BufRead as _;

    let clean = std::fs::read(source).expect("read source");
    let mut child = std::process::Command::new(env!("CARGO_BIN_EXE_sui-prover"))
        .arg("--path")
        .arg(package)
        .args([
            "--backend",
            "lean",
            "--skip-fetch-latest-git-deps",
            "--generation-mode",
            "all",
            "--generate-only",
        ])
        .current_dir(package.parent().expect("package has a parent"))
        .env_remove("SUI_LEAN_GENERATION_CACHE")
        .env("LAKE_CACHE_DIR", store)
        .env("LAKE_ARTIFACT_CACHE", "true")
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("run sui-prover");
    let mut stderr = String::new();
    for line in std::io::BufReader::new(child.stderr.take().expect("stderr")).lines() {
        let line = line.expect("read stderr");
        if line.starts_with("generation cache: miss") {
            std::fs::write(source, edited).expect("edit source");
        }
        if line.contains("IR pipeline took") {
            std::fs::write(source, &clean).expect("put source back");
        }
        stderr.push_str(&line);
        stderr.push('\n');
    }
    assert!(
        child.wait().expect("wait for sui-prover").success(),
        "generation failed:\n{stderr}"
    );
    stderr
}

// A source edited while a generation runs and put back before it ends leaves
// the tree as it was keyed and the project rendered from the edit. That
// project must not become the clean tree's entry.
//   cargo test -p sui-prover --test lean_translate generation_cache
#[test]
fn generation_cache_keeps_no_project_rendered_from_an_edit_that_was_put_back() {
    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() || which("lake").is_none() {
        eprintln!("lake unavailable or FOXY_SKIP_LAKE_TEST set; skipping");
        return;
    }
    let temp = TempDir::new().expect("tempdir");
    let uncached = generation_cache_package(&temp.path().join("uncached"));
    generate_all(&uncached, None, &[]);
    let clean = generated_tree(&uncached);
    let source = |package: &Path| package.join("sources").join("math.move");
    let weaker = std::fs::read_to_string(source(&uncached))
        .expect("read source")
        .replace("ensures(result == a + b)", "ensures(result >= a)");

    // The edit races the model build for the source. A run whose build read
    // the clean source shows nothing and is run again.
    for attempt in 0..5 {
        let root = temp.path().join(format!("attempt-{attempt}"));
        let store = root.join("project.lake-store");
        let edited = generation_cache_package(&root.join("edited"));
        let log = generate_all_with_an_edit_put_back(&edited, &store, &source(&edited), &weaker);
        assert_eq!(
            std::fs::read(source(&edited)).expect("read source"),
            std::fs::read(source(&uncached)).expect("read source"),
        );
        if generated_tree(&edited) == clean {
            eprintln!("attempt {attempt}: the model was built from the clean source");
            continue;
        }
        assert!(
            log.contains("(the inputs changed while generating)"),
            "a project rendered from an edit was kept:\n{log}"
        );
        let fresh = generation_cache_package(&root.join("fresh"));
        let log = generate_all(&fresh, Some(&store), &[]);
        assert!(log.contains("generation cache: miss"), "{log}");
        assert!(
            generated_tree(&fresh) == clean,
            "a clean tree was given the project of the edit"
        );
        return;
    }
    panic!("no generation read the edit; the interleaving was never produced");
}

// Generation names a module's package after the nearest `Move.toml` above its
// source, so two trees that differ only in a manifest nested under `sources/`
// generate different projects and must not share an entry.
//   cargo test -p sui-prover --test lean_translate generation_cache
#[test]
fn generation_cache_tells_trees_apart_by_a_manifest_nested_under_sources() {
    if std::env::var("FOXY_SKIP_LAKE_TEST").is_ok() || which("lake").is_none() {
        eprintln!("lake unavailable or FOXY_SKIP_LAKE_TEST set; skipping");
        return;
    }
    let temp = TempDir::new().expect("tempdir");
    let store = temp.path().join("project.lake-store");
    let nested = |root: &str, name: &str| {
        let package = generation_cache_package(&temp.path().join(root));
        let inner = package.join("sources").join("inner");
        std::fs::create_dir_all(&inner).expect("create nested directory");
        std::fs::rename(
            package.join("sources").join("math.move"),
            inner.join("math.move"),
        )
        .expect("move source");
        std::fs::write(
            inner.join("Move.toml"),
            format!("[package]\nname = \"{name}\"\n"),
        )
        .expect("write nested manifest");
        package
    };
    let first = nested("first", "inner");
    let second = nested("second", "renamed");
    let uncached = nested("uncached", "renamed");

    let stored = generate_all(&first, Some(&store), &[]);
    assert!(stored.contains("generation cache: stored"), "{stored}");
    let other = generate_all(&second, Some(&store), &[]);
    assert!(other.contains("generation cache: miss"), "{other}");
    generate_all(&uncached, None, &[]);
    assert_ne!(generated_tree(&first), generated_tree(&uncached));
    assert!(
        generated_tree(&second) == generated_tree(&uncached),
        "the tree was given the project of another nested manifest"
    );
}

fn which(cmd: &str) -> Option<PathBuf> {
    let path = std::env::var_os("PATH")?;
    std::env::split_paths(&path)
        .map(|p| p.join(format!("{cmd}{}", std::env::consts::EXE_SUFFIX)))
        .find(|p| p.is_file())
}
