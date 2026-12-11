//! Integration test for commit 80b6c71f: native module stub
//! dual-package fallback. When a `Sui::<m>` native module has no
//! `Sui/<Ns>Natives.lean` sibling but `MoveStdlib/<Ns>Natives.lean`
//! exists, the Sui-side stub must forward to the MoveStdlib mirror.
//!
//! Real-world case: `Sui::bcs` is the Sui framework's re-export of
//! `MoveStdlib::bcs`. The Sui side has no hand-written
//! `BcsNatives.lean`; the canonical implementation lives at
//! `MoveStdlib/BcsNatives.lean`. Without the fallback, a Move
//! package that imports bcs via Sui would render to a `Sui/Bcs.lean`
//! stub declaring an empty namespace, and `Bcs.to_bytes` at call
//! sites would fail with `Unknown identifier`.

use lean_pipeline::ir::{Module, Program};
use lean_pipeline::render::render_program_to_dir;
use std::path::PathBuf;
use tempfile::tempdir;

#[test]
fn sui_native_module_with_movestdlib_mirror_forwards_to_mirror() {
    let mut prog = Program::default();
    // `Sui::bcs` native module. The lemmas directory has
    // `MoveStdlib/BcsNatives.lean` but no `Sui/BcsNatives.lean`,
    // so the renderer must emit a forward stub.
    prog.modules.insert(
        0,
        Module {
            name: "bcs".to_string(),
            package_name: "Sui".to_string(),
            address: String::new(),
            required_imports: vec![],
            is_native: true,
        },
    );

    let tmp = tempdir().unwrap();
    let out = tmp.path();

    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let lemmas = manifest.join("lemmas");

    render_program_to_dir(
        &prog,
        out,
        Some(&lemmas),
        None,
        None,
        lean_pipeline::render::loop_termination::LoopMode::Proof,
        None,
        None,
    )
    .expect("render");

    // The renderer writes `Sui/Bcs.lean` (the `bcs` module name
    // capitalises to `Bcs` via `module_name_to_namespace`).
    let bcs_stub = out.join("Sui").join("Bcs.lean");
    assert!(
        bcs_stub.exists(),
        "expected Sui/Bcs.lean stub, dir contents:\n{:?}",
        std::fs::read_dir(out.join("Sui")).ok()
    );

    let content = std::fs::read_to_string(&bcs_stub).unwrap();
    // The rendered file imports the MoveStdlib mirror so call sites
    // referencing `Bcs.to_bytes` etc. resolve through the prelude
    // implementation. With the post-refactor "always emit body"
    // renderer the file ALSO carries a `namespace Bcs ... end Bcs`
    // wrapper -- it's empty (no translated structs / functions) but
    // it makes the file a uniform shape across native, hybrid, and
    // translated modules.
    assert!(
        content.contains("import MoveStdlib.BcsNatives"),
        "expected forward `import MoveStdlib.BcsNatives` in rendered file, got:\n{}",
        content
    );
    assert!(
        content.contains("namespace Bcs"),
        "expected `namespace Bcs` wrapper in rendered file, got:\n{}",
        content
    );
    assert!(
        content.contains("end Bcs"),
        "expected `end Bcs` closer in rendered file, got:\n{}",
        content
    );

    // Sanity: the MoveStdlib mirror was copied through from the
    // lemmas dir, so the `import` resolves.
    assert!(
        out.join("MoveStdlib").join("BcsNatives.lean").exists(),
        "expected MoveStdlib/BcsNatives.lean to be copied from lemmas"
    );
}

#[test]
fn unrelated_native_package_with_movestdlib_mirror_also_forwards() {
    let mut prog = Program::default();
    prog.modules.insert(
        0,
        Module {
            name: "bcs".to_string(),
            package_name: "Unrelated".to_string(),
            address: String::new(),
            required_imports: vec![],
            is_native: true,
        },
    );

    let tmp = tempdir().unwrap();
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let lemmas = manifest.join("lemmas");

    render_program_to_dir(
        &prog,
        tmp.path(),
        Some(&lemmas),
        None,
        None,
        lean_pipeline::render::loop_termination::LoopMode::Proof,
        None,
        None,
    )
    .expect("render");

    let content = std::fs::read_to_string(tmp.path().join("Unrelated").join("Bcs.lean")).unwrap();
    assert!(
        content.contains("import MoveStdlib.BcsNatives"),
        "the existing fallback applies to every non-MoveStdlib package, got:\n{content}"
    );
    assert!(
        content.contains("namespace Unrelated.Bcs"),
        "the forwarding package keeps its own rendered namespace, got:\n{content}"
    );
}

#[test]
fn movestdlib_native_module_without_natives_emits_empty_namespace() {
    // Regression guard: the dual-package fallback must NOT fire
    // when the package IS MoveStdlib -- self-import is a cycle.
    // A MoveStdlib native module without a hand-written
    // `<Ns>Natives.lean` falls through to the empty-namespace stub.
    let mut prog = Program::default();
    prog.modules.insert(
        0,
        Module {
            // A made-up module name that has no <X>Natives.lean
            // anywhere in the lemmas tree.
            name: "no_such_native_module_xyz".to_string(),
            package_name: "MoveStdlib".to_string(),
            address: String::new(),
            required_imports: vec![],
            is_native: true,
        },
    );

    let tmp = tempdir().unwrap();
    let out = tmp.path();

    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let lemmas = manifest.join("lemmas");

    render_program_to_dir(
        &prog,
        out,
        Some(&lemmas),
        None,
        None,
        lean_pipeline::render::loop_termination::LoopMode::Proof,
        None,
        None,
    )
    .expect("render");

    let stub = out
        .join("MoveStdlib")
        .join("No_such_native_module_xyz.lean");
    assert!(stub.exists(), "stub missing");

    let content = std::fs::read_to_string(&stub).unwrap();
    // Empty-namespace fallback fired.
    assert!(
        content.contains("namespace No_such_native_module_xyz"),
        "expected empty-namespace stub, got:\n{}",
        content
    );
    assert!(
        !content.contains("import MoveStdlib"),
        "MoveStdlib native MUST NOT forward to itself, got:\n{}",
        content
    );
}

#[test]
fn mixed_module_skips_native_struct_emits_translated_struct() {
    use lean_pipeline::ir::{Field, Struct, Type};

    // Construct a `Sui::object` module with two structs:
    //   - `ID`: marked `is_native = true`. The natives sibling
    //     (`Sui/ObjectNatives.lean`) declares this; rendered file
    //     MUST skip the structure to avoid duplicates.
    //   - `NewThing`: marked `is_native = false`. A made-up
    //     translated struct that must appear in the rendered file.
    let mut prog = Program::default();
    prog.modules.insert(
        0,
        Module {
            name: "object".to_string(),
            package_name: "Sui".to_string(),
            address: String::new(),
            required_imports: vec![],
            is_native: true,
        },
    );
    prog.structs.insert(
        0,
        Struct {
            module_id: 0,
            name: "ID".to_string(),
            qualified_name: "object::ID".to_string(),
            type_params: vec![],
            fields: vec![],
            variants: None,
            is_native: true,
        },
    );
    prog.structs.insert(
        1,
        Struct {
            module_id: 0,
            name: "NewThing".to_string(),
            qualified_name: "object::NewThing".to_string(),
            type_params: vec![],
            fields: vec![Field {
                name: "value".to_string(),
                field_type: Type::UInt(64),
            }],
            variants: None,
            is_native: false,
        },
    );

    let tmp = tempdir().unwrap();
    let out = tmp.path();
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let lemmas = manifest.join("lemmas");

    render_program_to_dir(
        &prog,
        out,
        Some(&lemmas),
        None,
        None,
        lean_pipeline::render::loop_termination::LoopMode::Proof,
        None,
        None,
    )
    .expect("render");

    let object_file = out.join("Sui").join("Object.lean");
    assert!(object_file.exists(), "Sui/Object.lean missing");
    let content = std::fs::read_to_string(&object_file).unwrap();

    // Imports ObjectNatives sibling.
    assert!(
        content.contains("import Sui.ObjectNatives"),
        "expected `import Sui.ObjectNatives` in mixed module file, got:\n{}",
        content
    );
    // Translated struct emitted.
    assert!(
        content.contains("structure NewThing"),
        "expected `structure NewThing` (translated struct), got:\n{}",
        content
    );
    // Native struct skipped: do NOT emit `structure Coin {`, which
    // would conflict with ObjectNatives.lean's own declaration.
    assert!(
        !content.contains("structure ID "),
        "rendered file MUST NOT redeclare native struct `ID` -- the sibling provides it. Got:\n{}",
        content
    );
}
