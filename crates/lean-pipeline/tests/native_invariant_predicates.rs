//! P5 -- native invariant predicates: the pipeline mechanism for
//! user-declared `native fun`s (hand-defined datatype-invariant
//! predicates declared in `#[spec_only]` Move modules and used via
//! ordinary requires/ensures). Exercised on hand-built IR +
//! `render_program_to_dir` (the crate's render-test convention -- no
//! Move compiler in the test path):
//!
//! - a referenced ROOT-package user native (`NativeDecl::user_native = Some(true)`,
//!   the `#[ext(world)]` world-reading shape) makes its module import a
//!   copied `<Module>Natives.lean` sibling INSTEAD of emitting a stub;
//! - the hand-written natives file is copied from
//!   `<package-root>/lean/natives/<Module>Natives.lean` next to the
//!   generated module;
//! - the hard error `MissingNativesFile` (the spec_only gate was removed:
//!   a non-spec_only user native is now backed by the file too);
//! - proof-mode native-model policy accepts a referenced spec-only native with
//!   an exact definition, while a referenced runtime native remains gated;
//! - referenced dependency-package user natives require a package-qualified
//!   `<package-root>/lean/natives/<Package>/<Module>Natives.lean`
//!   overlay and never fall back to a generated stub;
//! - unreferenced dependency natives need no overlay and emit no default;
//! - a root-package flat overlay cannot accidentally bind a dependency,
//!   and removing a dependency overlay removes its stale generated copy.

use lean_pipeline::ir::{
    Block, BlockTail, Const, Effects, Expr, Function, FunctionKind, Module, NativeDecl, Param,
    Program, Signature, Type, VarId,
};
use lean_pipeline::render::loop_termination::LoopMode;
use lean_pipeline::render::{
    render_program_to_dir, render_program_to_dir_with_policy, RenderError,
};
use std::path::{Path, PathBuf};
use tempfile::tempdir;

const NATIVE_FID: usize = 0;
const TOUCH_FID: usize = 1;

/// A program with package `pkg`, module `invs`, one user native
/// `counter_inv` (world-reading `Effects::WORLD`, `user_native =
/// Some(spec_only)`), plus one translated function so a Funcs file is
/// emitted. `pkg` is the module's package; the caller decides whether
/// it matches `root_package`.
fn program(pkg: &str, spec_only: bool) -> Program {
    let mut prog = Program::default();
    prog.modules.insert(
        0,
        Module {
            name: "invs".to_string(),
            package_name: pkg.to_string(),
            address: String::new(),
            required_imports: vec![],
            is_native: false,
        },
    );
    prog.natives.decls.insert(
        NATIVE_FID,
        NativeDecl {
            module: 0,
            name: "counter_inv".to_string(),
            signature: Signature {
                type_params: vec![],
                params: vec![Param {
                    name: "c".to_string(),
                    var: VarId::from("c"),
                    ty: Type::Bool,
                }],
                return_type: Type::Bool,
            },
            effects: Effects::WORLD,
            explicit_pure: false,
            is_framework: false,
            spec_target: None,
            user_native: Some(spec_only),
        },
    );
    // A trivial translated Source function guarantees the module emits a
    // Funcs file (`invs/Invs.lean`) that carries the natives import.
    prog.functions.insert(
        TOUCH_FID,
        Function {
            module: 0,
            name: "touch".to_string(),
            signature: Signature {
                type_params: vec![],
                params: vec![],
                return_type: Type::Bool,
            },
            body: Block {
                stmts: vec![],
                tail: BlockTail::Value(Expr::Const(Const::Bool(true))),
            },
            kind: FunctionKind::Source,
            effects: Effects::PURE,
            explicit_pure: false,
        },
    );
    prog
}

fn program_referencing_pure_native(pkg: &str, spec_only: bool) -> Program {
    let mut prog = program(pkg, spec_only);
    let native = prog.natives.decls.get_mut(&NATIVE_FID).unwrap();
    native.effects = Effects::PURE;
    native.explicit_pure = true;
    let touch = prog.functions.get_mut(&TOUCH_FID).unwrap();
    touch.signature.params = vec![Param {
        name: "c".to_string(),
        var: VarId::from("c"),
        ty: Type::Bool,
    }];
    touch.body = Block {
        stmts: vec![],
        tail: BlockTail::Value(Expr::Call {
            fun: NATIVE_FID,
            type_args: vec![],
            args: vec![Expr::Var(VarId::from("c"))],
        }),
    };
    prog
}

fn program_referencing_shipped_ed25519() -> Program {
    let mut prog = program_referencing_pure_native("Sui", /*spec_only=*/ false);
    let module = prog.modules.get_mut(&0).unwrap();
    module.name = "ed25519".to_string();
    module.address = "2".to_string();
    let native = prog.natives.decls.get_mut(&NATIVE_FID).unwrap();
    native.name = "ed25519_verify".to_string();
    let bytes = Type::Vector(Box::new(Type::UInt(8)));
    native.signature.params = ["signature", "public_key", "msg"]
        .into_iter()
        .map(|name| Param {
            name: name.to_string(),
            var: VarId::from(name),
            ty: bytes.clone(),
        })
        .collect();
    let touch = prog.functions.get_mut(&TOUCH_FID).unwrap();
    touch.signature.params = native.signature.params.clone();
    touch.body = Block {
        stmts: vec![],
        tail: BlockTail::Value(Expr::Call {
            fun: NATIVE_FID,
            type_args: vec![],
            args: ["signature", "public_key", "msg"]
                .into_iter()
                .map(|name| Expr::Var(VarId::from(name)))
                .collect(),
        }),
    };
    prog
}

fn lemmas_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lemmas")
}

fn write_pure_natives_file(pkg_root: &Path) {
    let natives = pkg_root.join("lean").join("natives");
    std::fs::create_dir_all(&natives).unwrap();
    std::fs::write(
        natives.join("InvsNatives.lean"),
        "namespace fix.Invs\n\nnoncomputable def counter_inv (c : Bool) : Bool := c\n\nend fix.Invs\n",
    )
    .unwrap();
}

fn write_dependency_pure_natives_file(pkg_root: &Path) -> PathBuf {
    let natives = pkg_root.join("lean").join("natives").join("SuiSystem");
    std::fs::create_dir_all(&natives).unwrap();
    let path = natives.join("InvsNatives.lean");
    std::fs::write(
        &path,
        "namespace SuiSystem.Invs\n\nnoncomputable def counter_inv (c : Bool) : Bool := c\n\nend SuiSystem.Invs\n",
    )
    .unwrap();
    path
}

fn write_trusted_native_policy(policy_dir: &Path, package: &str, address: &str) {
    std::fs::create_dir_all(policy_dir).unwrap();
    std::fs::write(
        policy_dir.join("native_model_policy.toml"),
        format!(
            "version = 1\n\n[[rule]]\npackage = \"{package}\"\nmodule = \"invs\"\nfunction = \"counter_inv\"\naddress = \"{address}\"\nsource = \"handwritten\"\nclassification = \"trusted\"\njustification = \"test-only reviewed native model\"\n"
        ),
    )
    .unwrap();
}

#[test]
fn referenced_spec_only_user_native_is_an_authored_spec_model() {
    let prog = program_referencing_pure_native("fix", /*spec_only=*/ true);
    let pkg_root = tempdir().unwrap();
    write_pure_natives_file(pkg_root.path());
    let out = tempdir().unwrap();
    let lemmas = lemmas_dir();

    render_program_to_dir(
        &prog,
        out.path(),
        Some(&lemmas),
        None,
        None,
        LoopMode::Proof,
        Some(&pkg_root.path().join("loop_termination.txt")),
        Some("fix"),
    )
    .expect("referenced spec-only native with an exact Lean definition must render");

    let manifest = std::fs::read_to_string(out.path().join("native_models.toml")).unwrap();
    assert!(manifest.contains("native = \"fix::invs::counter_inv\""));
    assert!(manifest.contains("source = \"handwritten\""));
    assert!(manifest.contains("classification = \"modeled_spec_native\""));
}

#[test]
fn referenced_runtime_user_native_still_requires_explicit_trust() {
    let mut prog = program_referencing_pure_native("fix", /*spec_only=*/ false);
    prog.modules.get_mut(&0).unwrap().address = "42".to_string();
    let pkg_root = tempdir().unwrap();
    write_pure_natives_file(pkg_root.path());
    let out = tempdir().unwrap();
    let lemmas = lemmas_dir();

    let error = render_program_to_dir(
        &prog,
        out.path(),
        Some(&lemmas),
        None,
        None,
        LoopMode::Proof,
        Some(&pkg_root.path().join("loop_termination.txt")),
        Some("fix"),
    )
    .expect_err("runtime native model must remain policy-gated");

    assert!(matches!(
        error,
        RenderError::NativeModelPolicy { what }
            if what.contains("fix::invs::counter_inv (unclassified)")
    ));
}

#[test]
fn root_user_native_imports_copied_natives_file_and_emits_no_stub() {
    let prog = program_referencing_pure_native("fix", /*spec_only=*/ true);
    let pkg_root = tempdir().unwrap();
    write_pure_natives_file(pkg_root.path());
    let out = tempdir().unwrap();
    let lemmas = lemmas_dir();

    render_program_to_dir(
        &prog,
        out.path(),
        Some(&lemmas),
        None,
        None,
        LoopMode::Proof,
        Some(&pkg_root.path().join("loop_termination.txt")),
        Some("fix"),
    )
    .expect("render");

    // The hand-written natives file was copied next to the module.
    let copied = out.path().join("fix").join("InvsNatives.lean");
    assert!(
        copied.exists(),
        "expected copied fix/InvsNatives.lean, dir:\n{:?}",
        std::fs::read_dir(out.path().join("fix")).ok()
    );

    // The generated module's Funcs file imports the natives sibling and
    // does NOT redeclare `counter_inv` as a stub (the sibling owns it).
    let funcs = std::fs::read_to_string(out.path().join("fix").join("Invs.lean")).unwrap();
    assert!(
        funcs.contains("import fix.InvsNatives"),
        "expected `import fix.InvsNatives`, got:\n{funcs}"
    );
    assert!(
        !funcs.contains("def counter_inv"),
        "user native MUST NOT be stubbed -- the natives sibling owns it. Got:\n{funcs}"
    );
}

#[test]
fn missing_natives_file_hard_errors() {
    let prog = program_referencing_pure_native("fix", /*spec_only=*/ true);
    let pkg_root = tempdir().unwrap();
    // Intentionally do NOT write the natives file.
    let out = tempdir().unwrap();
    let lemmas = lemmas_dir();

    let err = render_program_to_dir(
        &prog,
        out.path(),
        Some(&lemmas),
        None,
        None,
        LoopMode::Proof,
        Some(&pkg_root.path().join("loop_termination.txt")),
        Some("fix"),
    )
    .expect_err("missing natives file must hard-error");

    match err {
        RenderError::MissingNativesFile { module, looked_up } => {
            assert_eq!(module, "fix::invs");
            assert!(
                std::path::Path::new(&looked_up).ends_with("lean/natives/InvsNatives.lean"),
                "looked_up should name the searched path, got: {looked_up}"
            );
        }
        other => panic!("expected MissingNativesFile, got {other:?}"),
    }
}

#[test]
fn non_spec_only_user_native_backed_by_file() {
    // A ROOT-package user native that is NOT `#[spec_only]` (genuine VM
    // natives like `validator::validate_metadata_bcs` are legitimately
    // non-spec_only) is now backed by the hand-written natives file,
    // exactly like a spec_only one -- the spec_only gate was removed. With
    // the file PRESENT the render succeeds and imports the sibling; with
    // it ABSENT the render fails with `MissingNativesFile`.
    let mut prog = program_referencing_pure_native("fix", /*spec_only=*/ false);
    prog.modules.get_mut(&0).unwrap().address = "42".to_string();

    // Present: renders, copies the sibling, emits no stub.
    {
        let pkg_root = tempdir().unwrap();
        write_pure_natives_file(pkg_root.path());
        let policy = tempdir().unwrap();
        write_trusted_native_policy(policy.path(), "fix", "0x42");
        let out = tempdir().unwrap();
        let lemmas = lemmas_dir();

        render_program_to_dir_with_policy(
            &prog,
            out.path(),
            Some(&lemmas),
            None,
            None,
            Some(policy.path()),
            LoopMode::Proof,
            Some(&pkg_root.path().join("loop_termination.txt")),
            Some("fix"),
        )
        .expect("non-spec_only native backed by a present natives file must render");

        let copied = out.path().join("fix").join("InvsNatives.lean");
        assert!(copied.exists(), "expected copied fix/InvsNatives.lean");
        let funcs = std::fs::read_to_string(out.path().join("fix").join("Invs.lean")).unwrap();
        assert!(
            funcs.contains("import fix.InvsNatives"),
            "expected `import fix.InvsNatives`, got:\n{funcs}"
        );
        assert!(
            !funcs.contains("def counter_inv"),
            "user native MUST NOT be stubbed -- the natives sibling owns it. Got:\n{funcs}"
        );
    }

    // Absent: the fail-closed guard is now `MissingNativesFile`.
    {
        let pkg_root = tempdir().unwrap();
        // Intentionally do NOT write the natives file.
        let policy = tempdir().unwrap();
        write_trusted_native_policy(policy.path(), "fix", "0x42");
        let out = tempdir().unwrap();
        let lemmas = lemmas_dir();

        let err = render_program_to_dir_with_policy(
            &prog,
            out.path(),
            Some(&lemmas),
            None,
            None,
            Some(policy.path()),
            LoopMode::Proof,
            Some(&pkg_root.path().join("loop_termination.txt")),
            Some("fix"),
        )
        .expect_err("non-spec_only native with no natives file must hard-error");

        match err {
            RenderError::MissingNativesFile { module, looked_up } => {
                assert_eq!(module, "fix::invs");
                assert!(
                    std::path::Path::new(&looked_up).ends_with("lean/natives/InvsNatives.lean"),
                    "looked_up should name the searched path, got: {looked_up}"
                );
            }
            other => panic!("expected MissingNativesFile, got {other:?}"),
        }
    }
}

#[test]
fn unreferenced_injected_placeholder_renders_without_model_or_default() {
    // sui-prover's `add_stub_module` injects a `native fun
    // __stub_placeholder` into the ROOT package (modules `ghost` /
    // `prover` / `log`) for packages that depend on Sui explicitly.
    // Stage 2's classification exempts it (`user_native = None`), so it
    // reaches the renderer as an unreferenced native and is omitted -- it
    // must not enter the user-native model policy path, demand a
    // `lean/natives/` file, or receive a default. Regression guard for
    // the render side of that exemption. Faithful to the injected shape: a
    // `__stub_placeholder` native with an empty signature in a `ghost`
    // module of the ROOT package.
    let mut prog = Program::default();
    prog.modules.insert(
        0,
        Module {
            name: "ghost".to_string(),
            package_name: "fix".to_string(),
            address: String::new(),
            required_imports: vec![],
            is_native: false,
        },
    );
    prog.natives.decls.insert(
        NATIVE_FID,
        NativeDecl {
            module: 0,
            name: "__stub_placeholder".to_string(),
            signature: Signature {
                type_params: vec![],
                params: vec![],
                return_type: Type::Bool,
            },
            effects: Effects::CONSERVATIVE,
            explicit_pure: false,
            is_framework: false,
            spec_target: None,
            // The exemption in `module_lift` yields `None` here.
            user_native: None,
        },
    );
    // A trivial translated function so the module emits a Funcs file.
    prog.functions.insert(
        TOUCH_FID,
        Function {
            module: 0,
            name: "touch".to_string(),
            signature: Signature {
                type_params: vec![],
                params: vec![],
                return_type: Type::Bool,
            },
            body: Block {
                stmts: vec![],
                tail: BlockTail::Value(Expr::Const(Const::Bool(true))),
            },
            kind: FunctionKind::Source,
            effects: Effects::PURE,
            explicit_pure: false,
        },
    );

    let pkg_root = tempdir().unwrap();
    // No `natives/` dir: an injected placeholder must not demand one.
    let out = tempdir().unwrap();
    let lemmas = lemmas_dir();

    render_program_to_dir(
        &prog,
        out.path(),
        Some(&lemmas),
        None,
        None,
        LoopMode::Proof,
        Some(&pkg_root.path().join("loop_termination.txt")),
        Some("fix"),
    )
    .expect("unreferenced injected placeholder must require no native model");

    let funcs = std::fs::read_to_string(out.path().join("fix").join("Ghost.lean")).unwrap();
    assert!(
        !funcs.contains("__stub_placeholder"),
        "unreferenced injected placeholder received a default definition:\n{funcs}"
    );
}

#[test]
fn unreferenced_dependency_native_requires_no_overlay_and_emits_no_default() {
    let prog = program("SuiSystem", /*spec_only=*/ false);
    let pkg_root = tempdir().unwrap();
    let out = tempdir().unwrap();
    let lemmas = lemmas_dir();

    render_program_to_dir(
        &prog,
        out.path(),
        Some(&lemmas),
        None,
        None,
        LoopMode::Proof,
        Some(&pkg_root.path().join("loop_termination.txt")),
        Some("fix"),
    )
    .expect("an unreferenced dependency native requires no model");

    assert!(!out
        .path()
        .join("SuiSystem")
        .join("InvsNatives.lean")
        .exists());
    let funcs = std::fs::read_to_string(out.path().join("SuiSystem").join("Invs.lean")).unwrap();
    assert!(!funcs.contains("import SuiSystem.InvsNatives"));
    assert!(
        !funcs.contains("def counter_inv"),
        "unreferenced dependency native received a default definition:\n{funcs}"
    );
}

#[test]
fn shipped_dependency_model_takes_precedence_over_project_overlay() {
    let prog = program_referencing_shipped_ed25519();
    let pkg_root = tempdir().unwrap();
    let out = tempdir().unwrap();
    let lemmas = lemmas_dir();

    render_program_to_dir(
        &prog,
        out.path(),
        Some(&lemmas),
        None,
        None,
        LoopMode::Test,
        Some(&pkg_root.path().join("loop_termination.txt")),
        Some("fix"),
    )
    .expect("a selected shipped model must not require a project overlay");

    assert!(out.path().join("Sui").join("Ed25519Natives.lean").exists());
    assert!(!pkg_root.path().join("lean").join("natives").exists());
    let manifest = std::fs::read_to_string(out.path().join("native_models.toml")).unwrap();
    assert!(manifest.contains("native = \"Sui::ed25519::ed25519_verify\""));
    assert!(manifest.contains("model_file = \"Sui/Ed25519Natives.lean\""));
    assert!(manifest.contains("classification = \"trusted\""));
}

#[test]
fn dependency_package_native_requires_package_qualified_file() {
    let prog = program_referencing_pure_native("SuiSystem", /*spec_only=*/ false);
    let pkg_root = tempdir().unwrap();
    let out = tempdir().unwrap();
    let lemmas = lemmas_dir();

    let err = render_program_to_dir(
        &prog,
        out.path(),
        Some(&lemmas),
        None,
        None,
        LoopMode::Proof,
        Some(&pkg_root.path().join("loop_termination.txt")),
        // Root package is `fix`; the native lives in `SuiSystem`.
        Some("fix"),
    )
    .expect_err("dependency user native without a qualified overlay must hard-error");

    match err {
        RenderError::MissingNativesFile { module, looked_up } => {
            assert_eq!(module, "SuiSystem::invs");
            assert!(
                std::path::Path::new(&looked_up)
                    .ends_with("lean/natives/SuiSystem/InvsNatives.lean"),
                "looked_up should name the package-qualified path, got: {looked_up}"
            );
        }
        other => panic!("expected MissingNativesFile, got {other:?}"),
    }
    assert!(!out
        .path()
        .join("SuiSystem")
        .join("InvsNatives.lean")
        .exists());
    let funcs = out.path().join("SuiSystem").join("Invs.lean");
    assert!(
        !funcs.exists(),
        "failed render emitted a native stub module"
    );
}

#[test]
fn dependency_overlay_requires_explicit_root_package_identity() {
    let prog = program_referencing_pure_native("SuiSystem", /*spec_only=*/ false);
    let pkg_root = tempdir().unwrap();
    write_dependency_pure_natives_file(pkg_root.path());
    let out = tempdir().unwrap();
    let lemmas = lemmas_dir();

    let error = render_program_to_dir(
        &prog,
        out.path(),
        Some(&lemmas),
        None,
        None,
        LoopMode::Proof,
        Some(&pkg_root.path().join("loop_termination.txt")),
        None,
    )
    .expect_err("an overlay lookup without a root package identity must hard-error");

    assert!(matches!(
        error,
        RenderError::MissingRootPackage { module } if module == "SuiSystem::invs"
    ));
    assert!(!out
        .path()
        .join("SuiSystem")
        .join("InvsNatives.lean")
        .exists());
    assert!(!out.path().join("SuiSystem").join("Invs.lean").exists());
}

#[test]
fn dependency_package_native_imports_package_qualified_file_in_both_modes() {
    let mut prog = program_referencing_pure_native("SuiSystem", /*spec_only=*/ false);
    prog.modules.get_mut(&0).unwrap().address = "3".to_string();
    let pkg_root = tempdir().unwrap();
    write_dependency_pure_natives_file(pkg_root.path());
    let policy = tempdir().unwrap();
    write_trusted_native_policy(policy.path(), "SuiSystem", "0x3");
    let lemmas = lemmas_dir();

    for mode in [LoopMode::Proof, LoopMode::Test] {
        let out = tempdir().unwrap();
        render_program_to_dir_with_policy(
            &prog,
            out.path(),
            Some(&lemmas),
            None,
            None,
            Some(policy.path()),
            mode,
            Some(&pkg_root.path().join("loop_termination.txt")),
            Some("fix"),
        )
        .expect("dependency user native with a qualified overlay must render");

        let copied = out.path().join("SuiSystem").join("InvsNatives.lean");
        assert!(copied.exists(), "expected copied dependency overlay");
        let funcs =
            std::fs::read_to_string(out.path().join("SuiSystem").join("Invs.lean")).unwrap();
        assert!(
            funcs.contains("import SuiSystem.InvsNatives"),
            "expected dependency natives import, got:\n{funcs}"
        );
        assert!(
            !funcs.contains("def counter_inv"),
            "dependency user native must not be stubbed, got:\n{funcs}"
        );
        let manifest = std::fs::read_to_string(out.path().join("native_models.toml")).unwrap();
        assert!(manifest.contains("native = \"SuiSystem::invs::counter_inv\""));
        assert!(manifest.contains("source = \"handwritten\""));
        assert!(manifest.contains("classification = \"trusted\""));
    }
}

#[test]
fn dependency_native_companion_alone_selects_its_base_overlay() {
    let mut prog = program_referencing_pure_native("SuiSystem", /*spec_only=*/ false);
    prog.modules.get_mut(&0).unwrap().address = "3".to_string();
    let companion_fid = 2;
    let signature = prog.natives.decls[&NATIVE_FID].signature.clone();
    prog.natives.decls.insert(
        companion_fid,
        NativeDecl {
            module: 0,
            name: "counter_inv.aborts".to_string(),
            signature,
            effects: Effects::PURE,
            explicit_pure: true,
            is_framework: false,
            spec_target: Some(NATIVE_FID),
            user_native: None,
        },
    );
    prog.functions.get_mut(&TOUCH_FID).unwrap().body = Block {
        stmts: vec![],
        tail: BlockTail::Value(Expr::Call {
            fun: companion_fid,
            type_args: vec![],
            args: vec![Expr::Var(VarId::from("c"))],
        }),
    };
    let pkg_root = tempdir().unwrap();
    let source = write_dependency_pure_natives_file(pkg_root.path());
    std::fs::write(
        source,
        "namespace SuiSystem.Invs\n\nnoncomputable def counter_inv (c : Bool) : Bool := c\nnoncomputable def counter_inv.aborts (_c : Bool) : Bool := false\n\nend SuiSystem.Invs\n",
    )
    .unwrap();
    let policy = tempdir().unwrap();
    std::fs::write(
        policy.path().join("native_model_policy.toml"),
        "version = 1\n\n[[rule]]\npackage = \"SuiSystem\"\nmodule = \"invs\"\nfunction = \"counter_inv.aborts\"\naddress = \"0x3\"\nsource = \"handwritten\"\nclassification = \"trusted\"\njustification = \"reviewed companion model\"\n",
    )
    .unwrap();
    let out = tempdir().unwrap();
    let lemmas = lemmas_dir();

    render_program_to_dir_with_policy(
        &prog,
        out.path(),
        Some(&lemmas),
        None,
        None,
        Some(policy.path()),
        LoopMode::Proof,
        Some(&pkg_root.path().join("loop_termination.txt")),
        Some("fix"),
    )
    .expect("a referenced companion must select its user-native base overlay");

    assert!(out.path().join("SuiSystem/InvsNatives.lean").exists());
    let manifest = std::fs::read_to_string(out.path().join("native_models.toml")).unwrap();
    assert!(manifest.contains("native = \"SuiSystem::invs::counter_inv.aborts\""));
    assert!(!manifest.contains("native = \"SuiSystem::invs::counter_inv\"\n"));
    assert!(manifest.contains("classification = \"trusted\""));
}

#[test]
fn dependency_overlay_must_match_generated_call_signature() {
    let mut prog = program_referencing_pure_native("SuiSystem", /*spec_only=*/ false);
    prog.modules.get_mut(&0).unwrap().address = "3".to_string();
    let pkg_root = tempdir().unwrap();
    let source = write_dependency_pure_natives_file(pkg_root.path());
    std::fs::write(
        source,
        "namespace SuiSystem.Invs\n\nnoncomputable def counter_inv (c : Bool) : Nat := 0\n\nend SuiSystem.Invs\n",
    )
    .unwrap();
    let policy = tempdir().unwrap();
    write_trusted_native_policy(policy.path(), "SuiSystem", "0x3");
    let out = tempdir().unwrap();
    let lemmas = lemmas_dir();

    let error = render_program_to_dir_with_policy(
        &prog,
        out.path(),
        Some(&lemmas),
        None,
        None,
        Some(policy.path()),
        LoopMode::Proof,
        Some(&pkg_root.path().join("loop_termination.txt")),
        Some("fix"),
    )
    .expect_err("a wrong-signature native model must fail at its generated call site");

    assert!(matches!(error, RenderError::LeanEnvironmentQuery { .. }));
    assert!(!out.path().join("native_models.toml").exists());
}

#[test]
fn root_flat_natives_file_does_not_bind_dependency() {
    let prog = program_referencing_pure_native("SuiSystem", /*spec_only=*/ false);
    let pkg_root = tempdir().unwrap();
    write_pure_natives_file(pkg_root.path());
    let out = tempdir().unwrap();
    let lemmas = lemmas_dir();

    let err = render_program_to_dir(
        &prog,
        out.path(),
        Some(&lemmas),
        None,
        None,
        LoopMode::Proof,
        Some(&pkg_root.path().join("loop_termination.txt")),
        Some("fix"),
    )
    .expect_err("a root flat overlay must not satisfy a dependency native");

    assert!(matches!(
        err,
        RenderError::MissingNativesFile { module, looked_up }
            if module == "SuiSystem::invs"
                && std::path::Path::new(&looked_up).ends_with("lean/natives/SuiSystem/InvsNatives.lean")
    ));
    assert!(!out
        .path()
        .join("SuiSystem")
        .join("InvsNatives.lean")
        .exists());
}

#[test]
fn failed_render_after_removed_dependency_overlay_preserves_previous_output() {
    let mut prog = program_referencing_pure_native("SuiSystem", /*spec_only=*/ false);
    prog.modules.get_mut(&0).unwrap().address = "3".to_string();
    let pkg_root = tempdir().unwrap();
    let source = write_dependency_pure_natives_file(pkg_root.path());
    let policy = tempdir().unwrap();
    write_trusted_native_policy(policy.path(), "SuiSystem", "0x3");
    let out = tempdir().unwrap();
    let lemmas = lemmas_dir();

    render_program_to_dir_with_policy(
        &prog,
        out.path(),
        Some(&lemmas),
        None,
        None,
        Some(policy.path()),
        LoopMode::Proof,
        Some(&pkg_root.path().join("loop_termination.txt")),
        Some("fix"),
    )
    .expect("initial dependency overlay render");

    let copied = out.path().join("SuiSystem").join("InvsNatives.lean");
    let funcs = out.path().join("SuiSystem").join("Invs.lean");
    let manifest = out.path().join("native_models.toml");
    assert!(copied.exists());
    assert!(manifest.exists());
    assert!(std::fs::read_to_string(&funcs)
        .unwrap()
        .contains("import SuiSystem.InvsNatives"));
    let before = [
        std::fs::read(&copied).unwrap(),
        std::fs::read(&funcs).unwrap(),
        std::fs::read(&manifest).unwrap(),
    ];

    std::fs::remove_file(source).unwrap();
    let err = render_program_to_dir_with_policy(
        &prog,
        out.path(),
        Some(&lemmas),
        None,
        None,
        Some(policy.path()),
        LoopMode::Proof,
        Some(&pkg_root.path().join("loop_termination.txt")),
        Some("fix"),
    )
    .expect_err("removing a required dependency overlay must hard-error");

    assert!(matches!(err, RenderError::MissingNativesFile { .. }));
    assert_eq!(std::fs::read(&copied).unwrap(), before[0]);
    assert_eq!(std::fs::read(&funcs).unwrap(), before[1]);
    assert_eq!(std::fs::read(&manifest).unwrap(), before[2]);
}

#[test]
fn removed_native_module_cleans_its_generated_overlay_and_module() {
    let mut prog = program_referencing_pure_native("SuiSystem", /*spec_only=*/ false);
    prog.modules.get_mut(&0).unwrap().address = "3".to_string();
    let pkg_root = tempdir().unwrap();
    write_dependency_pure_natives_file(pkg_root.path());
    let policy = tempdir().unwrap();
    write_trusted_native_policy(policy.path(), "SuiSystem", "0x3");
    let out = tempdir().unwrap();
    let lemmas = lemmas_dir();

    render_program_to_dir_with_policy(
        &prog,
        out.path(),
        Some(&lemmas),
        None,
        None,
        Some(policy.path()),
        LoopMode::Proof,
        Some(&pkg_root.path().join("loop_termination.txt")),
        Some("fix"),
    )
    .unwrap();
    let stale_model = out.path().join("SuiSystem/InvsNatives.lean");
    let stale_module = out.path().join("SuiSystem/Invs.lean");
    assert!(stale_model.exists() && stale_module.exists());

    let mut next = program("SuiSystem", /*spec_only=*/ false);
    next.modules.get_mut(&0).unwrap().name = "other".to_string();
    next.natives.decls.clear();
    render_program_to_dir_with_policy(
        &next,
        out.path(),
        Some(&lemmas),
        None,
        None,
        Some(policy.path()),
        LoopMode::Proof,
        Some(&pkg_root.path().join("loop_termination.txt")),
        Some("fix"),
    )
    .unwrap();

    assert!(!stale_model.exists());
    assert!(!stale_module.exists());
    assert!(out.path().join("SuiSystem/Other.lean").exists());
}

#[test]
fn removed_shipped_native_module_cleans_its_generated_counterpart() {
    let prog = program_referencing_shipped_ed25519();
    let pkg_root = tempdir().unwrap();
    let out = tempdir().unwrap();
    let lemmas = lemmas_dir();

    render_program_to_dir(
        &prog,
        out.path(),
        Some(&lemmas),
        None,
        None,
        LoopMode::Proof,
        Some(&pkg_root.path().join("loop_termination.txt")),
        Some("fix"),
    )
    .unwrap();
    let shipped_model = out.path().join("Sui/Ed25519Natives.lean");
    let stale_module = out.path().join("Sui/Ed25519.lean");
    assert!(shipped_model.exists() && stale_module.exists());

    let mut next = program("Sui", /*spec_only=*/ false);
    let module = next.modules.get_mut(&0).unwrap();
    module.name = "other".to_string();
    module.address = "2".to_string();
    next.natives.decls.clear();
    render_program_to_dir(
        &next,
        out.path(),
        Some(&lemmas),
        None,
        None,
        LoopMode::Proof,
        Some(&pkg_root.path().join("loop_termination.txt")),
        Some("fix"),
    )
    .unwrap();

    assert!(shipped_model.exists());
    assert!(!stale_module.exists());
    assert!(out.path().join("Sui/Other.lean").exists());
}

#[test]
fn invalid_dependency_overlay_preserves_previous_generated_state() {
    let mut prog = program_referencing_pure_native("SuiSystem", /*spec_only=*/ false);
    prog.modules.get_mut(&0).unwrap().address = "3".to_string();
    let pkg_root = tempdir().unwrap();
    let source = write_dependency_pure_natives_file(pkg_root.path());
    let policy = tempdir().unwrap();
    write_trusted_native_policy(policy.path(), "SuiSystem", "0x3");
    let out = tempdir().unwrap();
    let lemmas = lemmas_dir();

    render_program_to_dir_with_policy(
        &prog,
        out.path(),
        Some(&lemmas),
        None,
        None,
        Some(policy.path()),
        LoopMode::Proof,
        Some(&pkg_root.path().join("loop_termination.txt")),
        Some("fix"),
    )
    .unwrap();

    let copied = out.path().join("SuiSystem").join("InvsNatives.lean");
    let funcs = out.path().join("SuiSystem").join("Invs.lean");
    let manifest = out.path().join("native_models.toml");
    assert!(copied.exists() && funcs.exists() && manifest.exists());
    let before = [
        std::fs::read(&copied).unwrap(),
        std::fs::read(&funcs).unwrap(),
        std::fs::read(&manifest).unwrap(),
    ];

    std::fs::remove_file(&source).unwrap();
    std::fs::create_dir(&source).unwrap();
    let error = render_program_to_dir_with_policy(
        &prog,
        out.path(),
        Some(&lemmas),
        None,
        None,
        Some(policy.path()),
        LoopMode::Proof,
        Some(&pkg_root.path().join("loop_termination.txt")),
        Some("fix"),
    )
    .unwrap_err();

    assert!(matches!(error, RenderError::Io { .. }));
    assert_eq!(std::fs::read(&copied).unwrap(), before[0]);
    assert_eq!(std::fs::read(&funcs).unwrap(), before[1]);
    assert_eq!(std::fs::read(&manifest).unwrap(), before[2]);
}

#[cfg(unix)]
#[test]
fn symlinked_dependency_overlay_parent_is_rejected() {
    use std::os::unix::fs::symlink;

    let mut prog = program_referencing_pure_native("SuiSystem", /*spec_only=*/ false);
    prog.modules.get_mut(&0).unwrap().address = "3".to_string();
    let pkg_root = tempdir().unwrap();
    let source = write_dependency_pure_natives_file(pkg_root.path());
    let policy = tempdir().unwrap();
    write_trusted_native_policy(policy.path(), "SuiSystem", "0x3");
    let out = tempdir().unwrap();
    let lemmas = lemmas_dir();

    render_program_to_dir_with_policy(
        &prog,
        out.path(),
        Some(&lemmas),
        None,
        None,
        Some(policy.path()),
        LoopMode::Proof,
        Some(&pkg_root.path().join("loop_termination.txt")),
        Some("fix"),
    )
    .unwrap();
    let generated_model = out.path().join("SuiSystem/InvsNatives.lean");
    let generated_module = out.path().join("SuiSystem/Invs.lean");
    let generated_manifest = out.path().join("native_models.toml");
    let before = [
        std::fs::read(&generated_model).unwrap(),
        std::fs::read(&generated_module).unwrap(),
        std::fs::read(&generated_manifest).unwrap(),
    ];

    let package_overlay_dir = source.parent().unwrap();
    std::fs::remove_file(&source).unwrap();
    std::fs::remove_dir(package_overlay_dir).unwrap();
    let redirected = tempdir().unwrap();
    std::fs::write(
        redirected.path().join("InvsNatives.lean"),
        "namespace SuiSystem.Invs\ndef counter_inv (c : Bool) : Bool := c\nend SuiSystem.Invs\n",
    )
    .unwrap();
    symlink(redirected.path(), package_overlay_dir).unwrap();

    let error = render_program_to_dir_with_policy(
        &prog,
        out.path(),
        Some(&lemmas),
        None,
        None,
        Some(policy.path()),
        LoopMode::Proof,
        Some(&pkg_root.path().join("loop_termination.txt")),
        Some("fix"),
    )
    .unwrap_err();

    assert!(matches!(error, RenderError::Io { .. }));
    assert_eq!(std::fs::read(generated_model).unwrap(), before[0]);
    assert_eq!(std::fs::read(generated_module).unwrap(), before[1]);
    assert_eq!(std::fs::read(generated_manifest).unwrap(), before[2]);
}

#[cfg(unix)]
#[test]
fn symlinked_output_package_cannot_redirect_generated_files() {
    use std::os::unix::fs::symlink;

    let mut prog = program_referencing_pure_native("SuiSystem", /*spec_only=*/ false);
    prog.modules.get_mut(&0).unwrap().address = "3".to_string();
    let pkg_root = tempdir().unwrap();
    write_dependency_pure_natives_file(pkg_root.path());
    let policy = tempdir().unwrap();
    write_trusted_native_policy(policy.path(), "SuiSystem", "0x3");
    let out = tempdir().unwrap();
    let redirected = tempdir().unwrap();
    symlink(redirected.path(), out.path().join("SuiSystem")).unwrap();
    let lemmas = lemmas_dir();

    let error = render_program_to_dir_with_policy(
        &prog,
        out.path(),
        Some(&lemmas),
        None,
        None,
        Some(policy.path()),
        LoopMode::Proof,
        Some(&pkg_root.path().join("loop_termination.txt")),
        Some("fix"),
    )
    .unwrap_err();

    assert!(matches!(error, RenderError::Io { .. }));
    assert!(!redirected.path().join("InvsNatives.lean").exists());
    assert!(!redirected.path().join("Invs.lean").exists());
}

#[cfg(unix)]
#[test]
fn symlinked_existing_lemma_destination_cannot_be_overwritten() {
    use std::os::unix::fs::symlink;

    let prog = program("fix", /*spec_only=*/ false);
    let pkg_root = tempdir().unwrap();
    let out = tempdir().unwrap();
    let redirected = tempdir().unwrap();
    let outside = redirected.path().join("BoundedNat.lean");
    std::fs::write(&outside, "outside sentinel\n").unwrap();
    std::fs::create_dir(out.path().join("Prelude")).unwrap();
    symlink(&outside, out.path().join("Prelude/BoundedNat.lean")).unwrap();
    let lemmas = lemmas_dir();

    let error = render_program_to_dir(
        &prog,
        out.path(),
        Some(&lemmas),
        None,
        None,
        LoopMode::Proof,
        Some(&pkg_root.path().join("loop_termination.txt")),
        Some("fix"),
    )
    .unwrap_err();

    assert!(matches!(error, RenderError::Io { .. }));
    assert_eq!(
        std::fs::read_to_string(outside).unwrap(),
        "outside sentinel\n"
    );
}

#[cfg(unix)]
#[test]
fn symlinked_generated_module_cannot_be_overwritten() {
    use std::os::unix::fs::symlink;

    let mut prog = program_referencing_pure_native("SuiSystem", /*spec_only=*/ false);
    prog.modules.get_mut(&0).unwrap().address = "3".to_string();
    let pkg_root = tempdir().unwrap();
    write_dependency_pure_natives_file(pkg_root.path());
    let policy = tempdir().unwrap();
    write_trusted_native_policy(policy.path(), "SuiSystem", "0x3");
    let out = tempdir().unwrap();
    std::fs::create_dir(out.path().join("SuiSystem")).unwrap();
    let redirected = tempdir().unwrap();
    let outside = redirected.path().join("Invs.lean");
    std::fs::write(&outside, "outside sentinel\n").unwrap();
    symlink(&outside, out.path().join("SuiSystem/Invs.lean")).unwrap();
    let lemmas = lemmas_dir();

    let error = render_program_to_dir_with_policy(
        &prog,
        out.path(),
        Some(&lemmas),
        None,
        None,
        Some(policy.path()),
        LoopMode::Proof,
        Some(&pkg_root.path().join("loop_termination.txt")),
        Some("fix"),
    )
    .unwrap_err();

    assert!(matches!(error, RenderError::Io { .. }));
    assert_eq!(
        std::fs::read_to_string(outside).unwrap(),
        "outside sentinel\n"
    );
}
