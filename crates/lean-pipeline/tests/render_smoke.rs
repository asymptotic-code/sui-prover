//! End-to-end render smoke test: build a minimal `add(a, b) = a + b`
//! `Program`, render it to a temp dir with the legacy crate's
//! `lemmas/` available, and confirm the directory layout matches what
//! `lake` would expect.
//!
//! Does NOT invoke `lake build` from the test (lake is slow and the
//! prelude assumes a lot of context). The point is to lock the
//! file-shape invariants: `NewPipeline/Code.lean` exists, lakefile
//! exists, prelude was copied.

use ethnum::U256;
use lean_pipeline::ir::{
    BinOp, Block, BlockTail, Expr, Function, FunctionKind, Module, NativeDecl, Param, Program,
    Signature, Stmt, VarId,
};
use lean_pipeline::render::render_program_to_dir;
use std::path::PathBuf;
use tempfile::tempdir;

fn file_snapshot(root: &std::path::Path) -> std::collections::BTreeMap<PathBuf, Vec<u8>> {
    fn walk(
        root: &std::path::Path,
        directory: &std::path::Path,
        files: &mut std::collections::BTreeMap<PathBuf, Vec<u8>>,
    ) {
        let mut entries = std::fs::read_dir(directory)
            .unwrap()
            .collect::<Result<Vec<_>, _>>()
            .unwrap();
        entries.sort_by_key(|entry| entry.file_name());
        for entry in entries {
            let path = entry.path();
            let relative = path.strip_prefix(root).unwrap();
            let preserved = relative
                .components()
                .next()
                .and_then(|component| component.as_os_str().to_str())
                .is_some_and(|name| [".lake", "Drivers", "Proofs", "Correctness"].contains(&name));
            if preserved {
                continue;
            }
            if path.is_dir() {
                walk(root, &path, files);
            } else {
                files.insert(relative.to_path_buf(), std::fs::read(path).unwrap());
            }
        }
    }

    let mut files = std::collections::BTreeMap::new();
    walk(root, root, &mut files);
    files
}

fn minimal_add_program() -> Program {
    let mut prog = Program::default();
    prog.modules.insert(
        0,
        Module {
            name: "math".to_string(),
            package_name: "Playground".to_string(),
            address: String::new(),
            required_imports: vec![],
            is_native: false,
        },
    );
    prog.functions.insert(
        0,
        Function {
            module: 0,
            name: "add".to_string(),
            signature: Signature {
                type_params: vec![],
                params: vec![
                    Param {
                        name: "a".to_string(),
                        var: VarId::from("a"),
                        ty: lean_pipeline::ir::Type::UInt(64),
                    },
                    Param {
                        name: "b".to_string(),
                        var: VarId::from("b"),
                        ty: lean_pipeline::ir::Type::UInt(64),
                    },
                ],
                return_type: lean_pipeline::ir::Type::UInt(64),
            },
            body: Block {
                stmts: vec![Stmt::Let {
                    pattern: vec![Some(VarId::from("r"))],
                    value: Expr::BinOp {
                        op: BinOp::Add,
                        lhs: Box::new(Expr::Var(VarId::from("a"))),
                        rhs: Box::new(Expr::Var(VarId::from("b"))),
                    },
                }],
                tail: BlockTail::Value(Expr::Var(VarId::from("r"))),
            },
            kind: FunctionKind::Source,
            effects: lean_pipeline::ir::Effects {
                aborts: lean_pipeline::ir::AbortBit::Partial,
                det: lean_pipeline::ir::DetBit::Det,
                mutation: lean_pipeline::ir::MutLevel::NoMut,
                world_writes: false,
            },
            explicit_pure: false,
        },
    );
    prog
}

#[test]
fn minimal_add_renders_to_dir_with_lemmas() {
    let prog = minimal_add_program();

    let tmp = tempdir().unwrap();
    let out = tmp.path();

    // Locate the new pipeline's lemmas dir.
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

    // Sanity checks on the output layout. Per-module file emission:
    // the module lives at `<package>/<namespace>.lean`.
    let math_path = out.join("Playground").join("Math.lean");
    assert!(math_path.exists(), "Playground/Math.lean missing");
    assert!(out.join("lakefile.lean").exists(), "lakefile missing");
    assert_eq!(
        std::fs::read_to_string(out.join("lean-toolchain")).unwrap(),
        "leanprover/lean4:v4.32.2\n"
    );
    assert!(
        out.join("Prelude/BoundedNat.lean").exists(),
        "Prelude not copied"
    );
    let lakefile = std::fs::read_to_string(out.join("lakefile.lean")).unwrap();
    assert!(lakefile.contains("package new_pipeline_output where\n  fixedToolchain := true"));
    for dependency in ["batteries", "aesop", "auto"] {
        assert!(
            lakefile.contains(&format!("require {dependency} from \"")),
            "lakefile does not materialize `{dependency}` as an offline path dependency"
        );
    }
    assert!(!lakefile.contains(" from git "));
    let lake_manifest: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(out.join("lake-manifest.json")).unwrap())
            .unwrap();
    assert_eq!(lake_manifest["version"], "1.2.0");
    assert_eq!(lake_manifest["fixedToolchain"], true);
    let packages = lake_manifest["packages"].as_array().unwrap();
    assert_eq!(packages.len(), 3);
    assert!(packages
        .iter()
        .all(|package| package["type"] == "path" && package["dir"].is_string()));
    let owned_manifest =
        std::fs::read_to_string(out.join(".sui-lean-generated-files.toml")).unwrap();
    assert!(owned_manifest.contains("\"lean-toolchain\""));

    let code = std::fs::read_to_string(&math_path).unwrap();
    assert!(code.contains("def add"), "code missing add: {}", code);
    assert!(code.contains("(a + b)"), "code missing body: {}", code);

    // U256 unused suppression
    let _ = U256::from(0u32);
}

#[test]
fn reserved_lean_module_roots_cannot_be_shadowed() {
    let lemmas = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lemmas");

    for package in ["Auto", "Lean"] {
        let mut colliding_program = Program::default();
        colliding_program.modules.insert(
            0,
            Module {
                name: "tactic".to_string(),
                package_name: package.to_string(),
                address: String::new(),
                required_imports: vec![],
                is_native: false,
            },
        );
        let generated = tempdir().unwrap();
        let error = render_program_to_dir(
            &colliding_program,
            generated.path(),
            Some(&lemmas),
            None,
            None,
            lean_pipeline::render::loop_termination::LoopMode::Proof,
            None,
            None,
        )
        .unwrap_err();
        assert!(format!("{error:?}").contains(&format!(
            "collides with reserved Lean module root `{package}`"
        )));
    }

    let mut ordinary_program = Program::default();
    ordinary_program.modules.insert(
        0,
        Module {
            name: "math".to_string(),
            package_name: "Playground".to_string(),
            address: String::new(),
            required_imports: vec![],
            is_native: false,
        },
    );
    for (relative, module_root) in [("Auto/Tactic.lean", "Auto"), ("Lean.lean", "Lean")] {
        let temp = tempdir().unwrap();
        let output = temp.path().join("output");
        let overlay = temp.path().join("lean");
        let shadow = overlay.join(relative);
        std::fs::create_dir_all(shadow.parent().unwrap()).unwrap();
        std::fs::write(shadow, "def harmless := True\n").unwrap();
        let error = render_program_to_dir(
            &ordinary_program,
            &output,
            Some(&lemmas),
            None,
            Some(&overlay),
            lean_pipeline::render::loop_termination::LoopMode::Proof,
            None,
            None,
        )
        .unwrap_err();
        assert!(format!("{error:?}").contains(&format!(
            "collides with reserved Lean module root `{module_root}`"
        )));
    }
}

#[test]
fn missing_internal_lemma_import_fails_without_generating_a_stub() {
    let temp = tempdir().unwrap();
    let output = temp.path().join("output");
    let lemmas = temp.path().join("lemmas");
    let mut program = Program::default();
    program.modules.insert(
        0,
        Module {
            name: "math".to_string(),
            package_name: "User".to_string(),
            address: String::new(),
            required_imports: vec![],
            is_native: false,
        },
    );
    std::fs::create_dir_all(output.join("scratch")).unwrap();
    std::fs::write(output.join("scratch/sentinel.txt"), "preserve me").unwrap();
    std::fs::create_dir_all(lemmas.join("Prelude")).unwrap();
    std::fs::write(
        lemmas.join("Prelude/BoundedNat.lean"),
        "import Prelude.Missing\n",
    )
    .unwrap();

    let error = render_program_to_dir(
        &program,
        &output,
        Some(&lemmas),
        None,
        None,
        lean_pipeline::render::loop_termination::LoopMode::Proof,
        None,
        None,
    )
    .expect_err("a missing renderer-owned import must fail generation");

    assert!(matches!(
        error,
        lean_pipeline::render::RenderError::Io { what }
            if what.contains("Prelude.Missing")
    ));
    assert!(!output.join("Prelude/Missing.lean").exists());
    assert_eq!(
        std::fs::read_to_string(output.join("scratch/sentinel.txt")).unwrap(),
        "preserve me"
    );
}

#[test]
fn render_output_must_be_disjoint_from_package_lean_state() {
    let temp = tempdir().unwrap();
    let same = temp.path().join("same");
    std::fs::create_dir_all(&same).unwrap();
    let error = render_program_to_dir(
        &Program::default(),
        &same,
        None,
        None,
        Some(&same),
        lean_pipeline::render::loop_termination::LoopMode::Proof,
        None,
        None,
    )
    .unwrap_err();
    assert!(matches!(
        error,
        lean_pipeline::render::RenderError::Io { what } if what.contains("must be disjoint")
    ));

    let output = temp.path().join("ancestor");
    let proofs = output.join("lean");
    std::fs::create_dir_all(&proofs).unwrap();
    let error = render_program_to_dir(
        &Program::default(),
        &output,
        None,
        None,
        Some(&proofs),
        lean_pipeline::render::loop_termination::LoopMode::Proof,
        None,
        None,
    )
    .unwrap_err();
    assert!(matches!(
        error,
        lean_pipeline::render::RenderError::Io { what } if what.contains("must be disjoint")
    ));

    let package = temp.path().join("package");
    let proofs = package.join("lean");
    std::fs::create_dir_all(&proofs).unwrap();
    let missing = temp.path().join("missing");
    let output = missing.join("..").join("package").join("lean");
    let error = render_program_to_dir(
        &Program::default(),
        &output,
        None,
        None,
        Some(&proofs),
        lean_pipeline::render::loop_termination::LoopMode::Proof,
        None,
        None,
    )
    .unwrap_err();
    assert!(matches!(
        error,
        lean_pipeline::render::RenderError::Io { what } if what.contains("must be disjoint")
    ));
    assert!(!missing.exists());
}

#[test]
fn render_output_lock_serializes_caller_managed_artifacts() {
    let temp = tempdir().unwrap();
    let output = temp.path().join("output");
    let first = lean_pipeline::render::acquire_render_output_lock(&output, None, None).unwrap();
    let (started_sender, started_receiver) = std::sync::mpsc::channel();
    let (acquired_sender, acquired_receiver) = std::sync::mpsc::channel();
    let second_output = output.clone();
    let handle = std::thread::spawn(move || {
        started_sender.send(()).unwrap();
        let _second =
            lean_pipeline::render::acquire_render_output_lock(&second_output, None, None).unwrap();
        acquired_sender.send(()).unwrap();
    });

    started_receiver.recv().unwrap();
    assert!(matches!(
        acquired_receiver.recv_timeout(std::time::Duration::from_millis(100)),
        Err(std::sync::mpsc::RecvTimeoutError::Timeout)
    ));
    drop(first);
    acquired_receiver
        .recv_timeout(std::time::Duration::from_secs(2))
        .unwrap();
    handle.join().unwrap();

    let proofs = temp.path().join("lean");
    let first_output = temp.path().join("first-output");
    let second_output = temp.path().join("second-output");
    let first = lean_pipeline::render::acquire_render_output_lock(
        &first_output,
        Some(&proofs),
        Some(&proofs),
    )
    .unwrap();
    let (started_sender, started_receiver) = std::sync::mpsc::channel();
    let (acquired_sender, acquired_receiver) = std::sync::mpsc::channel();
    let handle = std::thread::spawn(move || {
        started_sender.send(()).unwrap();
        let _second = lean_pipeline::render::acquire_render_output_lock(
            &second_output,
            Some(&proofs),
            Some(&proofs),
        )
        .unwrap();
        acquired_sender.send(()).unwrap();
    });

    started_receiver.recv().unwrap();
    assert!(matches!(
        acquired_receiver.recv_timeout(std::time::Duration::from_millis(100)),
        Err(std::sync::mpsc::RecvTimeoutError::Timeout)
    ));
    drop(first);
    acquired_receiver
        .recv_timeout(std::time::Duration::from_secs(2))
        .unwrap();
    handle.join().unwrap();
}

#[cfg(unix)]
#[test]
fn render_overlap_check_resolves_symlinks_before_parent_components() {
    use std::os::unix::fs::symlink;

    let temp = tempdir().unwrap();
    let base = temp.path().join("base");
    let package = temp.path().join("package");
    let package_subdir = package.join("subdir");
    let proofs = package.join("lean");
    std::fs::create_dir_all(&base).unwrap();
    std::fs::create_dir_all(&package_subdir).unwrap();
    std::fs::create_dir_all(&proofs).unwrap();
    symlink(&package_subdir, base.join("link")).unwrap();
    let output = base.join("link").join("..").join("lean");

    let error = render_program_to_dir(
        &Program::default(),
        &output,
        None,
        None,
        Some(&proofs),
        lean_pipeline::render::loop_termination::LoopMode::Proof,
        None,
        None,
    )
    .unwrap_err();

    assert!(matches!(
        error,
        lean_pipeline::render::RenderError::Io { what } if what.contains("must be disjoint")
    ));
}

#[cfg(unix)]
#[test]
fn proof_root_discovery_rejects_symlinks_without_seed_updates() {
    use std::os::unix::fs::symlink;

    let temp = tempdir().unwrap();
    let output = temp.path().join("output");
    let proofs = temp.path().join("lean");
    let outside = temp.path().join("outside.lean");
    std::fs::create_dir_all(&proofs).unwrap();
    std::fs::write(&outside, "theorem outside : True := by trivial\n").unwrap();
    symlink(&outside, proofs.join("Outside_Proofs.lean")).unwrap();

    let error = render_program_to_dir(
        &Program::default(),
        &output,
        None,
        None,
        Some(&proofs),
        lean_pipeline::render::loop_termination::LoopMode::Proof,
        None,
        None,
    )
    .unwrap_err();

    assert!(matches!(
        error,
        lean_pipeline::render::RenderError::Io { what }
            if what.contains("proof overlay entries must not be symlinks")
    ));
}

#[test]
fn render_removes_stale_unemitted_proof_siblings() {
    let mut prog = Program::default();
    prog.modules.insert(
        0,
        Module {
            name: "math".to_string(),
            package_name: "Playground".to_string(),
            address: String::new(),
            required_imports: vec![],
            is_native: false,
        },
    );
    prog.functions.insert(
        0,
        Function {
            module: 0,
            name: "add".to_string(),
            signature: Signature {
                type_params: vec![],
                params: vec![
                    Param {
                        name: "a".to_string(),
                        var: VarId::from("a"),
                        ty: lean_pipeline::ir::Type::UInt(64),
                    },
                    Param {
                        name: "b".to_string(),
                        var: VarId::from("b"),
                        ty: lean_pipeline::ir::Type::UInt(64),
                    },
                ],
                return_type: lean_pipeline::ir::Type::UInt(64),
            },
            body: Block {
                stmts: vec![Stmt::Let {
                    pattern: vec![Some(VarId::from("r"))],
                    value: Expr::BinOp {
                        op: BinOp::Add,
                        lhs: Box::new(Expr::Var(VarId::from("a"))),
                        rhs: Box::new(Expr::Var(VarId::from("b"))),
                    },
                }],
                tail: BlockTail::Value(Expr::Var(VarId::from("r"))),
            },
            kind: FunctionKind::Source,
            effects: lean_pipeline::ir::Effects {
                aborts: lean_pipeline::ir::AbortBit::Partial,
                det: lean_pipeline::ir::DetBit::Det,
                mutation: lean_pipeline::ir::MutLevel::NoMut,
                world_writes: false,
            },
            explicit_pure: false,
        },
    );

    let tmp = tempdir().unwrap();
    let out = tmp.path();
    let pkg_dir = out.join("Playground");
    std::fs::create_dir_all(&pkg_dir).unwrap();
    let stale_proof = pkg_dir.join("Math_Proofs.lean");
    std::fs::write(&stale_proof, "import Playground.Math\n\n").unwrap();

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

    assert!(
        !stale_proof.exists(),
        "stale proof sibling without current theorem obligations should be removed"
    );
}

#[test]
fn axiom_obligations_do_not_seed_proofs_file() {
    // Trusted obligations (FunctionKind::Axiom) live entirely in the
    // module file (Prop def + `axiom _holds`); there is nothing to
    // prove, so no `<Mod>_Proofs.lean` sibling is seeded.
    let mut prog = Program::default();
    prog.modules.insert(
        0,
        Module {
            name: "math".to_string(),
            package_name: "Playground".to_string(),
            address: String::new(),
            required_imports: vec![],
            is_native: false,
        },
    );
    let bool_param = |name: &str| Param {
        name: name.to_string(),
        var: VarId::from(name),
        ty: lean_pipeline::ir::Type::Bool,
    };
    let bool_fn = |name: &str, kind: FunctionKind| Function {
        module: 0,
        name: name.to_string(),
        signature: Signature {
            type_params: vec![],
            params: vec![bool_param("x")],
            return_type: lean_pipeline::ir::Type::Bool,
        },
        body: Block {
            stmts: vec![],
            tail: BlockTail::Value(Expr::Var(VarId::from("x"))),
        },
        kind,
        effects: lean_pipeline::ir::Effects::PURE,
        explicit_pure: false,
    };
    prog.functions
        .insert(0, bool_fn("foo", FunctionKind::Source));
    prog.functions.insert(
        1,
        bool_fn(
            "foo_correct",
            FunctionKind::Axiom {
                target: 0,
                source: 0,
                reason: lean_pipeline::ir::TrustReason::Boogie,
            },
        ),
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

    let math_path = out.join("Playground").join("Math.lean");
    let code = std::fs::read_to_string(&math_path).unwrap();
    assert!(
        code.contains("axiom foo_correct_holds"),
        "axiom decl missing:\n{}",
        code
    );
    assert!(
        !out.join("Playground").join("Math_Proofs.lean").exists(),
        "axiom-only module must not seed a _Proofs.lean"
    );

    // The obligations manifest records the trusted axiom with its
    // reason and the namespaced `_holds` declaration to audit.
    let manifest_toml = std::fs::read_to_string(out.join("obligations.toml")).unwrap();
    assert!(
        manifest_toml.contains("name = \"foo_correct\"")
            && manifest_toml.contains("kind = \"trusted_axiom\"")
            && manifest_toml.contains("reason = \"run_on_boogie\"")
            && manifest_toml.contains("lean_decl = \"Playground.Math.foo_correct_holds\"")
            && manifest_toml.contains("target = \"Playground.Math.foo\"")
            && manifest_toml.contains("target_source = \"Playground::math::foo\""),
        "obligations.toml missing trusted-axiom entry:\n{manifest_toml}"
    );
}

#[test]
fn source_proof_mode_preserves_existing_axiom_only_proofs_file() {
    // A module whose obligations ALL became trusted axioms (specs gained
    // skip / run_on="boogie") may carry a durable _Proofs.lean with real
    // human proofs from when they were theorems. The prop defs those
    // theorems reference are still emitted, so the file still compiles --
    // it must survive the orphan cleanup.
    let mut prog = Program::default();
    prog.modules.insert(
        0,
        Module {
            name: "math".to_string(),
            package_name: "Playground".to_string(),
            address: String::new(),
            required_imports: vec![],
            is_native: false,
        },
    );
    let bool_param = |name: &str| Param {
        name: name.to_string(),
        var: VarId::from(name),
        ty: lean_pipeline::ir::Type::Bool,
    };
    let bool_fn = |name: &str, kind: FunctionKind| Function {
        module: 0,
        name: name.to_string(),
        signature: Signature {
            type_params: vec![],
            params: vec![bool_param("x")],
            return_type: lean_pipeline::ir::Type::Bool,
        },
        body: Block {
            stmts: vec![],
            tail: BlockTail::Value(Expr::Var(VarId::from("x"))),
        },
        kind,
        effects: lean_pipeline::ir::Effects::PURE,
        explicit_pure: false,
    };
    prog.functions
        .insert(0, bool_fn("foo", FunctionKind::Source));
    prog.functions.insert(
        1,
        bool_fn(
            "foo_correct",
            FunctionKind::Axiom {
                target: 0,
                source: 0,
                reason: lean_pipeline::ir::TrustReason::Boogie,
            },
        ),
    );

    let tmp = tempdir().unwrap();
    let out = tmp.path().join("output");
    let source_dir = tmp.path().join("lean");
    let pkg_dir = source_dir.join("Playground");
    std::fs::create_dir_all(&pkg_dir).unwrap();
    let proofs = pkg_dir.join("Math_Proofs.lean");
    std::fs::write(
        &proofs,
        "import Playground.Math\n\ntheorem foo_correct (x : Bool) : Playground.Math.foo_correct x := by sorry\n",
    )
    .unwrap();

    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let lemmas = manifest.join("lemmas");

    render_program_to_dir(
        &prog,
        &out,
        Some(&lemmas),
        None,
        Some(&source_dir),
        lean_pipeline::render::loop_termination::LoopMode::Proof,
        None,
        None,
    )
    .expect("render");

    assert!(
        proofs.exists(),
        "existing proofs file for an axiom-only module must be preserved"
    );
    assert!(!out.join("Playground/Math_Proofs.lean").exists());
}

#[test]
fn proof_stub_names_preserve_continuation_path() {
    let mut prog = Program::default();
    prog.modules.insert(
        0,
        Module {
            name: "math".to_string(),
            package_name: "Playground".to_string(),
            address: String::new(),
            required_imports: vec![],
            is_native: false,
        },
    );
    let bool_fn = |name: &str, kind: FunctionKind| Function {
        module: 0,
        name: name.to_string(),
        signature: Signature {
            type_params: vec![],
            params: vec![],
            return_type: lean_pipeline::ir::Type::Bool,
        },
        body: Block {
            stmts: vec![],
            tail: BlockTail::Value(Expr::Const(lean_pipeline::ir::Const::Bool(true))),
        },
        kind,
        effects: lean_pipeline::ir::Effects::PURE,
        explicit_pure: false,
    };
    prog.functions
        .insert(0, bool_fn("pow", FunctionKind::Source));
    prog.functions.insert(
        1,
        bool_fn(
            &lean_pipeline::ir::names::correct_theorem_name("pow_spec.aborts"),
            FunctionKind::Theorem {
                target: 0,
                source: 0,
            },
        ),
    );
    prog.functions.insert(
        2,
        bool_fn(
            &lean_pipeline::ir::names::correct_theorem_name("pow_spec.aborts.cont_0"),
            FunctionKind::Theorem {
                target: 0,
                source: 0,
            },
        ),
    );
    prog.functions.insert(
        3,
        bool_fn(
            &lean_pipeline::ir::names::correct_theorem_name("pow_spec.aborts.cont_0.cont_0"),
            FunctionKind::Theorem {
                target: 0,
                source: 0,
            },
        ),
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

    let proofs = std::fs::read_to_string(out.join("Playground").join("Math_Proofs.lean"))
        .expect("proofs file");
    assert!(
        !proofs.contains("sui-lean:proof-source"),
        "disposable output proofs must retain their marker-free file header"
    );
    let theorem_names: Vec<&str> = proofs
        .lines()
        .filter_map(|line| line.strip_prefix("theorem "))
        .filter_map(|rest| rest.split_whitespace().next())
        .collect();
    assert_eq!(
        theorem_names,
        vec![
            "_root_.pow_spec_aborts_correct",
            "_root_.pow_spec_aborts_cont_0_correct",
            "_root_.pow_spec_aborts_cont_0_cont_0_correct"
        ],
        "proof-stub theorem names must stay unique:\n{proofs}"
    );
}

#[test]
fn source_proof_mode_seeds_and_wires_proofs_from_sources() {
    let mut prog = Program::default();
    prog.modules.insert(
        0,
        Module {
            name: "math".to_string(),
            package_name: "Playground".to_string(),
            address: String::new(),
            required_imports: vec![],
            is_native: false,
        },
    );
    let bool_fn = |name: &str, kind: FunctionKind| Function {
        module: 0,
        name: name.to_string(),
        signature: Signature {
            type_params: vec![],
            params: vec![],
            return_type: lean_pipeline::ir::Type::Bool,
        },
        body: Block {
            stmts: vec![],
            tail: BlockTail::Value(Expr::Const(lean_pipeline::ir::Const::Bool(true))),
        },
        kind,
        effects: lean_pipeline::ir::Effects::PURE,
        explicit_pure: false,
    };
    prog.functions
        .insert(0, bool_fn("pow", FunctionKind::Source));
    prog.functions.insert(
        1,
        bool_fn(
            &lean_pipeline::ir::names::correct_theorem_name("pow_spec.aborts"),
            FunctionKind::Theorem {
                target: 0,
                source: 0,
            },
        ),
    );

    let tmp = tempdir().unwrap();
    let out = tmp.path().join("output");
    let source_dir = tmp.path().join("lean");
    std::fs::create_dir_all(out.join("Playground")).unwrap();
    std::fs::create_dir_all(&source_dir).unwrap();
    std::fs::create_dir_all(out.join("proof_scaffolds/Playground")).unwrap();
    std::fs::write(
        out.join("proof_scaffolds/Playground/retired.lean"),
        "stale template\n",
    )
    .unwrap();
    let stale_output_proof = out.join("Playground").join("Math_Proofs.lean");
    std::fs::write(&stale_output_proof, "import Playground.Math\n\n").unwrap();

    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let lemmas = manifest.join("lemmas");

    render_program_to_dir(
        &prog,
        &out,
        Some(&lemmas),
        None,
        Some(&source_dir),
        lean_pipeline::render::loop_termination::LoopMode::Proof,
        None,
        None,
    )
    .expect("render");

    let source_proof = source_dir
        .join("Playground/Math_Proofs")
        .join("pow_spec_aborts_correct.lean");
    assert!(source_proof.exists(), "source proof stub was not seeded");
    let seeded = std::fs::read(&source_proof).unwrap();
    assert_eq!(
        String::from_utf8_lossy(&seeded)
            .matches("export Playground.Math_Proofs (pow_spec_aborts_correct)")
            .count(),
        1
    );
    assert_eq!(
        String::from_utf8_lossy(&seeded)
            .matches("sui-lean:obligation-fingerprint v1")
            .count(),
        1
    );
    assert!(String::from_utf8_lossy(&seeded).starts_with("-- sui-lean:proof-source v1\n"));
    assert!(!out.join("proof_scaffolds").exists());
    assert!(
        !stale_output_proof.exists(),
        "source-proof mode must remove generated/output proof siblings"
    );

    let lakefile = std::fs::read_to_string(out.join("lakefile.lean")).unwrap();
    assert!(lakefile.contains("@[default_target]\nlean_lib SourceProofs where"));
    assert!(lakefile.contains("srcDir := \"../lean\""));
    assert!(lakefile.contains("roots := sourceProofRoots"));
    assert_eq!(
        source_proof_roots(&lakefile),
        vec!["Playground.Math_Proofs.pow_spec_aborts_correct".to_string()]
    );
    assert!(!lakefile.contains("lean_lib Proofs where"));

    std::fs::create_dir_all(out.join("proof_scaffolds")).unwrap();
    let unmanaged_retired_file = out.join("proof_scaffolds/user-note.txt");
    std::fs::write(&unmanaged_retired_file, "not generated\n").unwrap();

    render_program_to_dir(
        &prog,
        &out,
        Some(&lemmas),
        None,
        Some(&source_dir),
        lean_pipeline::render::loop_termination::LoopMode::Proof,
        None,
        None,
    )
    .expect("second render");

    assert_eq!(
        std::fs::read_to_string(&unmanaged_retired_file).unwrap(),
        "not generated\n",
        "post-migration cleanup must not delete unmanaged files"
    );
    assert_eq!(std::fs::read(&source_proof).unwrap(), seeded);

    // The obligations manifest records the prove obligation: `lean_decl`
    // is the stable short label resolved inside the proof module, while
    // the proposition itself is namespaced in the generated module.
    let ob_name = lean_pipeline::ir::names::correct_theorem_name("pow_spec.aborts");
    let manifest_toml = std::fs::read_to_string(out.join("obligations.toml")).unwrap();
    assert!(
        manifest_toml.contains(&format!("name = \"{ob_name}\""))
            && manifest_toml.contains("kind = \"theorem\"")
            && manifest_toml.contains(&format!("lean_decl = \"{ob_name}\""))
            && manifest_toml.contains(&format!("prop = \"Playground.Math.{ob_name}\""))
            && manifest_toml.contains("target = \"Playground.Math.pow\"")
            && manifest_toml.contains("target_source = \"Playground::math::pow\""),
        "obligations.toml missing theorem entry:\n{manifest_toml}"
    );
    let manifest: toml::Value = toml::from_str(&manifest_toml).unwrap();
    let theorem_row = manifest["obligation"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["kind"].as_str() == Some("theorem"))
        .unwrap();
    let declaration_fingerprint = theorem_row["proof_declaration_sha256"].as_str().unwrap();
    assert_eq!(declaration_fingerprint.len(), 64);
    assert!(declaration_fingerprint
        .bytes()
        .all(|byte| byte.is_ascii_hexdigit() && !byte.is_ascii_uppercase()));
}

#[test]
fn source_proof_mode_can_seed_one_module_per_obligation() {
    let mut prog = Program::default();
    prog.modules.insert(
        0,
        Module {
            name: "math".to_string(),
            package_name: "Playground".to_string(),
            address: String::new(),
            required_imports: vec![],
            is_native: false,
        },
    );
    let mk = |name: &str, kind: FunctionKind| Function {
        module: 0,
        name: name.to_string(),
        signature: Signature {
            type_params: vec![],
            params: vec![],
            return_type: lean_pipeline::ir::Type::Bool,
        },
        body: Block {
            stmts: vec![],
            tail: BlockTail::Value(Expr::Const(lean_pipeline::ir::Const::Bool(true))),
        },
        kind,
        effects: lean_pipeline::ir::Effects::PURE,
        explicit_pure: false,
    };
    prog.functions.insert(0, mk("pow", FunctionKind::Source));
    for (fid, name) in [(1, "pow_correct"), (2, "pow_asserts_correct")] {
        prog.functions.insert(
            fid,
            mk(
                name,
                FunctionKind::Theorem {
                    target: 0,
                    source: 0,
                },
            ),
        );
    }

    let tmp = tempdir().unwrap();
    let out = tmp.path().join("output");
    let source_dir = tmp.path().join("lean");
    std::fs::create_dir_all(&source_dir).unwrap();
    let lemmas = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lemmas");
    render_program_to_dir(
        &prog,
        &out,
        Some(&lemmas),
        None,
        Some(&source_dir),
        lean_pipeline::render::loop_termination::LoopMode::Proof,
        None,
        None,
    )
    .expect("render split proofs");

    for name in ["pow_correct", "pow_asserts_correct"] {
        let path = source_dir
            .join("Playground/Math_Proofs")
            .join(format!("{name}.lean"));
        let source = std::fs::read_to_string(path).unwrap();
        assert!(source.contains("namespace Playground.Math_Proofs"));
        assert!(source.contains(&format!("theorem {name}")));
        assert!(source.contains(&format!("export Playground.Math_Proofs ({name})")));
    }
    assert!(!source_dir.join("Playground/Math_Proofs.lean").exists());
    let lakefile = std::fs::read_to_string(out.join("lakefile.lean")).unwrap();
    assert!(source_proof_roots(&lakefile)
        .contains(&"Playground.Math_Proofs.pow_asserts_correct".to_string()));
    assert!(
        source_proof_roots(&lakefile).contains(&"Playground.Math_Proofs.pow_correct".to_string())
    );
}

#[test]
fn source_proof_mode_rejects_a_monolithic_compatibility_aggregator() {
    let mut prog = Program::default();
    prog.modules.insert(
        0,
        Module {
            name: "math".to_string(),
            package_name: "Playground".to_string(),
            address: String::new(),
            required_imports: vec![],
            is_native: false,
        },
    );
    let function = |name: &str, kind: FunctionKind| Function {
        module: 0,
        name: name.to_string(),
        signature: Signature {
            type_params: vec![],
            params: vec![],
            return_type: lean_pipeline::ir::Type::Bool,
        },
        body: Block {
            stmts: vec![],
            tail: BlockTail::Value(Expr::Const(lean_pipeline::ir::Const::Bool(true))),
        },
        kind,
        effects: lean_pipeline::ir::Effects::PURE,
        explicit_pure: false,
    };
    prog.functions
        .insert(0, function("pow", FunctionKind::Source));
    prog.functions.insert(
        1,
        function(
            "pow_correct",
            FunctionKind::Theorem {
                target: 0,
                source: 0,
            },
        ),
    );

    let tmp = tempdir().unwrap();
    let out = tmp.path().join("output");
    let source_dir = tmp.path().join("lean");
    let lemmas = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lemmas");
    let aggregator = source_dir.join("Playground/Math_Proofs.lean");
    std::fs::create_dir_all(aggregator.parent().unwrap()).unwrap();
    let aggregator_source = "import Playground.Math_Proofs.Core\n";
    std::fs::write(&aggregator, aggregator_source).unwrap();

    let error = render_program_to_dir(
        &prog,
        &out,
        Some(&lemmas),
        None,
        Some(&source_dir),
        lean_pipeline::render::loop_termination::LoopMode::Proof,
        None,
        None,
    )
    .expect_err("monolithic compatibility layout must be rejected");
    assert!(matches!(
        error,
        lean_pipeline::render::RenderError::Io { what }
            if what.contains("monolithic durable proof module is unsupported")
                && what.contains("Math_Proofs.lean")
    ));
    assert_eq!(
        std::fs::read_to_string(&aggregator).unwrap(),
        aggregator_source
    );
}

#[test]
fn source_proof_mode_sets_a_drifted_proof_aside_and_keeps_the_others() {
    let mut prog = Program::default();
    prog.modules.insert(
        0,
        Module {
            name: "math".to_string(),
            package_name: "Playground".to_string(),
            address: String::new(),
            required_imports: vec![],
            is_native: false,
        },
    );
    let function = |name: &str, kind: FunctionKind, value: bool| Function {
        module: 0,
        name: name.to_string(),
        signature: Signature {
            type_params: vec![],
            params: vec![],
            return_type: lean_pipeline::ir::Type::Bool,
        },
        body: Block {
            stmts: vec![],
            tail: BlockTail::Value(Expr::Const(lean_pipeline::ir::Const::Bool(value))),
        },
        kind,
        effects: lean_pipeline::ir::Effects::PURE,
        explicit_pure: false,
    };
    prog.functions
        .insert(0, function("pow_spec", FunctionKind::Source, true));
    prog.functions
        .insert(1, function("pow", FunctionKind::Source, true));
    prog.functions.insert(
        2,
        function(
            "pow_correct",
            FunctionKind::Theorem {
                target: 1,
                source: 0,
            },
            true,
        ),
    );
    prog.functions.insert(
        3,
        function(
            "pow_asserts_correct",
            FunctionKind::Theorem {
                target: 1,
                source: 0,
            },
            true,
        ),
    );

    let temp = tempdir().unwrap();
    let output = temp.path().join("output");
    let source_dir = temp.path().join("lean");
    let shards = source_dir.join("Playground/Math_Proofs");
    let drifted = shards.join("pow_correct.lean");
    let kept = shards.join("pow_asserts_correct.lean");
    let lemmas = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lemmas");
    let render = |prog: &Program| {
        render_program_to_dir(
            prog,
            &output,
            Some(&lemmas),
            None,
            Some(&source_dir),
            lean_pipeline::render::loop_termination::LoopMode::Proof,
            None,
            None,
        )
    };
    let roots =
        || source_proof_roots(&std::fs::read_to_string(output.join("lakefile.lean")).unwrap());
    let manifest = || -> toml::Table {
        toml::from_str(&std::fs::read_to_string(output.join("obligations.toml")).unwrap()).unwrap()
    };
    let drift_of = |manifest: &toml::Table, name: &str| {
        manifest["obligation"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["name"].as_str() == Some(name))
            .unwrap()
            .get("proof_drift")
            .cloned()
    };
    render(&prog).expect("initial render");
    assert!(roots().contains(&"Playground.Math_Proofs.pow_correct".to_string()));
    let original = std::fs::read(&drifted).unwrap();
    let kept_original = std::fs::read(&kept).unwrap();

    prog.functions.get_mut(&2).unwrap().body.tail =
        BlockTail::Value(Expr::Const(lean_pipeline::ir::Const::Bool(false)));
    render(&prog).expect("a drifted proof must not fail the render");

    assert_eq!(std::fs::read(&drifted).unwrap(), original);
    assert_eq!(std::fs::read(&kept).unwrap(), kept_original);
    let built = roots();
    assert!(
        !built.contains(&"Playground.Math_Proofs.pow_correct".to_string()),
        "{built:?}"
    );
    assert!(
        built.contains(&"Playground.Math_Proofs.pow_asserts_correct".to_string()),
        "{built:?}"
    );
    let rows = manifest();
    assert!(drift_of(&rows, "pow_asserts_correct").is_none());
    let drift = drift_of(&rows, "pow_correct").expect("the drift is recorded");
    assert_eq!(
        drift["path"].as_str(),
        Some("Playground/Math_Proofs/pow_correct.lean")
    );
    let recorded = drift["recorded_fingerprint"].as_str().unwrap();
    let generated = drift["generated_fingerprint"].as_str().unwrap();
    assert_ne!(recorded, generated);
    let replacement = drift["replacement_marker"].as_str().unwrap();
    assert!(replacement.contains("name=pow_correct"));
    assert!(replacement.ends_with(generated.trim_start_matches("sha256:")));

    let source = String::from_utf8(original).unwrap();
    let marker = source
        .lines()
        .find(|line| line.contains("sui-lean:obligation-fingerprint"))
        .unwrap()
        .to_string();
    std::fs::write(&drifted, source.replace(&marker, replacement)).unwrap();
    render(&prog).expect("an acknowledged statement renders");
    assert!(roots().contains(&"Playground.Math_Proofs.pow_correct".to_string()));
    assert!(drift_of(&manifest(), "pow_correct").is_none());
}

#[test]
fn source_proof_mode_inserts_missing_stubs_once_without_replacing_existing_proofs() {
    let mut prog = Program::default();
    prog.modules.insert(
        0,
        Module {
            name: "math".to_string(),
            package_name: "Playground".to_string(),
            address: String::new(),
            required_imports: vec![],
            is_native: false,
        },
    );
    let mk = |name: &str, kind: FunctionKind| Function {
        module: 0,
        name: name.to_string(),
        signature: Signature {
            type_params: vec![],
            params: vec![],
            return_type: lean_pipeline::ir::Type::Bool,
        },
        body: Block {
            stmts: vec![],
            tail: BlockTail::Value(Expr::Const(lean_pipeline::ir::Const::Bool(true))),
        },
        kind,
        effects: lean_pipeline::ir::Effects::PURE,
        explicit_pure: false,
    };
    prog.functions
        .insert(0, mk("pow_spec", FunctionKind::Source));
    prog.functions.insert(1, mk("pow", FunctionKind::Source));
    prog.functions.insert(
        2,
        mk(
            "pow_correct",
            FunctionKind::Theorem {
                target: 1,
                source: 0,
            },
        ),
    );
    prog.functions.insert(
        3,
        mk(
            "pow_asserts_correct",
            FunctionKind::Theorem {
                target: 1,
                source: 0,
            },
        ),
    );

    let tmp = tempdir().unwrap();
    let out = tmp.path().join("output");
    let source_dir = tmp.path().join("lean");
    let source_proof = source_dir
        .join("Playground/Math_Proofs")
        .join("pow_correct.lean");
    std::fs::create_dir_all(source_proof.parent().unwrap()).unwrap();
    let human = "import Playground.Math\n\ntheorem pow_correct : Playground.Math.pow_correct := by\n  -- preserved human proof\n  simpa [Playground.Math.pow_correct]\n\nnamespace Shadow\n  theorem unrelated_helper : True := by trivial\nend Shadow";
    std::fs::write(&source_proof, human).unwrap();
    let lemmas = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lemmas");

    render_program_to_dir(
        &prog,
        &out,
        Some(&lemmas),
        None,
        Some(&source_dir),
        lean_pipeline::render::loop_termination::LoopMode::Proof,
        None,
        None,
    )
    .expect("render");

    let after_first = std::fs::read_to_string(&source_proof).unwrap();
    assert!(after_first.starts_with("import Playground.Math\n"));
    assert!(after_first.contains(
        "theorem pow_correct : Playground.Math.pow_correct := by\n  -- preserved human proof\n  simpa [Playground.Math.pow_correct]"
    ));
    assert!(after_first
        .contains("namespace Shadow\n  theorem unrelated_helper : True := by trivial\nend Shadow"));
    assert_eq!(after_first.matches("theorem pow_correct").count(), 1);
    let inserted = source_dir
        .join("Playground/Math_Proofs")
        .join("pow_asserts_correct.lean");
    let inserted_source = std::fs::read_to_string(&inserted).unwrap();
    assert!(inserted_source.contains("export Playground.Math_Proofs (pow_asserts_correct)"));
    assert!(inserted_source.contains("by sorry"));
    assert_eq!(
        inserted_source
            .matches("sui-lean:obligation-fingerprint v1")
            .count(),
        1
    );

    render_program_to_dir(
        &prog,
        &out,
        Some(&lemmas),
        None,
        Some(&source_dir),
        lean_pipeline::render::loop_termination::LoopMode::Proof,
        None,
        None,
    )
    .expect("second render");

    assert_eq!(std::fs::read_to_string(&source_proof).unwrap(), after_first);
    let lakefile = std::fs::read_to_string(out.join("lakefile.lean")).unwrap();
    assert!(
        source_proof_roots(&lakefile).contains(&"Playground.Math_Proofs.pow_correct".to_string())
    );
    assert!(source_proof_roots(&lakefile)
        .contains(&"Playground.Math_Proofs.pow_asserts_correct".to_string()));
}

#[test]
fn native_policy_failure_does_not_seed_source_proofs() {
    let mut program = Program::default();
    program.modules.insert(
        0,
        Module {
            name: "m".to_string(),
            package_name: "P".to_string(),
            address: String::new(),
            required_imports: vec![],
            is_native: false,
        },
    );
    let signature = Signature {
        type_params: vec![],
        params: vec![],
        return_type: lean_pipeline::ir::Type::Bool,
    };
    program.natives.decls.insert(
        2,
        NativeDecl {
            module: 0,
            name: "implicit".to_string(),
            signature: signature.clone(),
            effects: lean_pipeline::ir::Effects::PURE,
            explicit_pure: true,
            is_framework: false,
            spec_target: None,
            user_native: None,
        },
    );
    program.functions.insert(
        0,
        Function {
            module: 0,
            name: "caller".to_string(),
            signature: signature.clone(),
            body: Block {
                stmts: vec![],
                tail: BlockTail::Value(lean_pipeline::ir::builder::call(2, vec![])),
            },
            kind: FunctionKind::Source,
            effects: lean_pipeline::ir::Effects::PURE,
            explicit_pure: true,
        },
    );
    program.functions.insert(
        1,
        Function {
            module: 0,
            name: "caller_correct".to_string(),
            signature,
            body: Block {
                stmts: vec![],
                tail: BlockTail::Value(Expr::Const(lean_pipeline::ir::Const::Bool(true))),
            },
            kind: FunctionKind::Theorem {
                target: 0,
                source: 0,
            },
            effects: lean_pipeline::ir::Effects::PURE,
            explicit_pure: false,
        },
    );

    let temp = tempdir().unwrap();
    let output = temp.path().join("output");
    let source_dir = temp.path().join("lean");
    let lemmas = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lemmas");
    let error = render_program_to_dir(
        &program,
        &output,
        Some(&lemmas),
        None,
        Some(&source_dir),
        lean_pipeline::render::loop_termination::LoopMode::Proof,
        None,
        None,
    )
    .expect_err("implicit native must fail proof policy");

    assert!(matches!(
        error,
        lean_pipeline::render::RenderError::NativeModelPolicy { .. }
    ));
    assert!(!source_dir.join("P").join("M_Proofs.lean").exists());
}

#[test]
fn source_proof_mode_fails_closed_when_existing_proof_is_not_utf8() {
    let mut prog = Program::default();
    prog.modules.insert(
        0,
        Module {
            name: "math".to_string(),
            package_name: "Playground".to_string(),
            address: String::new(),
            required_imports: vec![],
            is_native: false,
        },
    );
    let function = |name: &str, kind: FunctionKind| Function {
        module: 0,
        name: name.to_string(),
        signature: Signature {
            type_params: vec![],
            params: vec![],
            return_type: lean_pipeline::ir::Type::Bool,
        },
        body: Block {
            stmts: vec![],
            tail: BlockTail::Value(Expr::Const(lean_pipeline::ir::Const::Bool(true))),
        },
        kind,
        effects: lean_pipeline::ir::Effects::PURE,
        explicit_pure: false,
    };
    prog.functions
        .insert(0, function("pow_spec", FunctionKind::Source));
    prog.functions
        .insert(1, function("pow", FunctionKind::Source));
    prog.functions.insert(
        2,
        function(
            "pow_correct",
            FunctionKind::Theorem {
                target: 1,
                source: 0,
            },
        ),
    );

    let temp = tempdir().unwrap();
    let output = temp.path().join("output");
    let source_dir = temp.path().join("lean");
    let proof = source_dir
        .join("Playground/Math_Proofs")
        .join("pow_correct.lean");
    std::fs::create_dir_all(proof.parent().unwrap()).unwrap();
    let original = [0xff, 0xfe, b'\n'];
    std::fs::write(&proof, original).unwrap();
    let lemmas = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lemmas");

    let error = render_program_to_dir(
        &prog,
        &output,
        Some(&lemmas),
        None,
        Some(&source_dir),
        lean_pipeline::render::loop_termination::LoopMode::Proof,
        None,
        None,
    )
    .expect_err("invalid proof source must fail closed");

    assert!(matches!(
        error,
        lean_pipeline::render::RenderError::Io { what }
            if what.contains("pow_correct.lean") && what.contains("read")
    ));
    assert_eq!(std::fs::read(&proof).unwrap(), original);
}

#[test]
fn output_only_proof_file_is_regenerated() {
    let mut prog = Program::default();
    prog.modules.insert(
        0,
        Module {
            name: "math".to_string(),
            package_name: "Playground".to_string(),
            address: String::new(),
            required_imports: vec![],
            is_native: false,
        },
    );
    let function = |name: &str, kind: FunctionKind| Function {
        module: 0,
        name: name.to_string(),
        signature: Signature {
            type_params: vec![],
            params: vec![],
            return_type: lean_pipeline::ir::Type::Bool,
        },
        body: Block {
            stmts: vec![],
            tail: BlockTail::Value(Expr::Const(lean_pipeline::ir::Const::Bool(true))),
        },
        kind,
        effects: lean_pipeline::ir::Effects::PURE,
        explicit_pure: false,
    };
    prog.functions
        .insert(0, function("pow_spec", FunctionKind::Source));
    prog.functions
        .insert(1, function("pow", FunctionKind::Source));
    prog.functions.insert(
        2,
        function(
            "first_correct",
            FunctionKind::Theorem {
                target: 1,
                source: 0,
            },
        ),
    );
    let temp = tempdir().unwrap();
    let output = temp.path().join("output");
    let lemmas = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lemmas");

    render_program_to_dir(
        &prog,
        &output,
        Some(&lemmas),
        None,
        None,
        lean_pipeline::render::loop_termination::LoopMode::Proof,
        None,
        None,
    )
    .expect("first render");
    let proof = output.join("Playground").join("Math_Proofs.lean");
    let first = std::fs::read_to_string(&proof).unwrap();
    assert!(first.contains("theorem _root_.first_correct"));
    assert_eq!(
        first.matches("sui-lean:obligation-fingerprint v1").count(),
        1
    );

    prog.functions.remove(&2);
    prog.functions.insert(
        3,
        function(
            "second_correct",
            FunctionKind::Theorem {
                target: 1,
                source: 0,
            },
        ),
    );
    render_program_to_dir(
        &prog,
        &output,
        Some(&lemmas),
        None,
        None,
        lean_pipeline::render::loop_termination::LoopMode::Proof,
        None,
        None,
    )
    .expect("second render");

    let regenerated = std::fs::read_to_string(&proof).unwrap();
    assert!(regenerated.contains("theorem _root_.second_correct"));
    assert!(!regenerated.contains("theorem _root_.first_correct"));
    assert_eq!(
        regenerated
            .matches("sui-lean:obligation-fingerprint v1")
            .count(),
        1
    );

    prog.functions.remove(&3);
    prog.functions.insert(
        4,
        function(
            "second_correct",
            FunctionKind::Axiom {
                target: 1,
                source: 0,
                reason: lean_pipeline::ir::TrustReason::Boogie,
            },
        ),
    );
    render_program_to_dir(
        &prog,
        &output,
        Some(&lemmas),
        None,
        None,
        lean_pipeline::render::loop_termination::LoopMode::Proof,
        None,
        None,
    )
    .expect("axiom render");

    assert!(
        !proof.exists(),
        "output-only theorem-to-axiom render retained a stale proof file"
    );
}

/// A render into a tree the RETIRED `move-prover-lean-backend` also wrote must
/// reclaim that backend's leftovers, not just on the first render.
///
/// The legacy backend keeps no owned manifest, so its files are unowned and no
/// manifest diff reaches them. While the sweep was gated on the manifest being
/// ABSENT it only ever ran once, and a corpus contaminated after that first
/// render stayed contaminated forever -- which is how `Prelude/AbortsTactics.lean`
/// (a `syntax` declaration nothing imports) survived in a client tree and made
/// the audit's import-time-execution gate refuse the whole corpus.
#[test]
fn render_reclaims_legacy_backend_leftovers_after_bootstrap() {
    let prog = minimal_add_program();

    let tmp = tempdir().unwrap();
    let out = tmp.path();
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let lemmas = manifest.join("lemmas");

    let render = |program: &Program| {
        render_program_to_dir(
            program,
            out,
            Some(&lemmas),
            None,
            None,
            lean_pipeline::render::loop_termination::LoopMode::Proof,
            None,
            None,
        )
        .expect("render")
    };

    render(&prog);
    assert!(
        out.join(".sui-lean-generated-files.toml").is_file(),
        "first render must establish the owned manifest"
    );

    // Exactly what the legacy Lean renderer of an earlier release leaves behind:
    // legacy-only Prelude modules, and the lowercase `_types` / `_types_skeleton`
    // splits the retired renderer emits beside the live `_Types` files.
    let legacy_prelude = out.join("Prelude/AbortsTactics.lean");
    let legacy_types = out.join("Playground/math_types.lean");
    let legacy_skeleton = out.join("Playground/math_types_skeleton.lean");
    std::fs::write(
        &legacy_prelude,
        "import Prelude.BoundedArith\nsyntax \"discharge_aborts\" : tactic\n",
    )
    .unwrap();
    std::fs::write(&legacy_skeleton, "import Prelude.AbortsTactics\n").unwrap();

    // The live renderer owns `<Mod>_Types.lean`. On a case-INSENSITIVE volume
    // (APFS default, so every stock macOS runner) the legacy lowercase
    // `<Mod>_types.lean` IS that same file: a legacy run could only have
    // clobbered the live file's contents, which the next render rewrites. The
    // leftover is therefore unrepresentable there -- writing it would assert
    // that a live, manifest-owned output had been deleted. The splits with no
    // live counterpart stay covered on every filesystem -- `legacy_skeleton`
    // only because `minimal_add_program` has no Bag-containing struct, so the
    // renderer emits no `<Mod>_Types_Skeleton.lean` to collide with. Give that
    // fixture such a struct and the skeleton needs this same gate.
    let case_sensitive = {
        let probe = out.join("Playground/.CaseProbe");
        std::fs::write(&probe, "").unwrap();
        let insensitive = out.join("Playground/.caseprobe").exists();
        std::fs::remove_file(&probe).unwrap();
        !insensitive
    };
    let mut expected_stale = vec![&legacy_prelude, &legacy_skeleton];
    if case_sensitive {
        std::fs::write(&legacy_types, "import Prelude.AbortsTactics\n").unwrap();
        expected_stale.push(&legacy_types);
    }

    // A user-owned proof root must survive the sweep untouched.
    let preserved = out.join("Proofs/Keepme.lean");
    std::fs::create_dir_all(preserved.parent().unwrap()).unwrap();
    std::fs::write(&preserved, "-- hand written\n").unwrap();

    render(&prog);

    for stale in expected_stale {
        assert!(
            !stale.exists(),
            "second render retained legacy-backend leftover {}",
            stale.display()
        );
    }
    assert!(
        preserved.is_file(),
        "sweep removed a file under a preserved root"
    );
    assert!(
        out.join("Prelude/BoundedNat.lean").is_file(),
        "sweep removed a live lemma-bundle module"
    );
    assert!(
        out.join("Playground/Math.lean").is_file(),
        "sweep removed a freshly rendered module"
    );
}

/// The module names of the `SourceProofs` roots string in a rendered lakefile.
fn source_proof_roots(lakefile: &str) -> Vec<String> {
    let line = lakefile
        .split("def sourceProofRoots")
        .nth(1)
        .and_then(|rest| rest.lines().nth(1))
        .unwrap_or_default();
    let start = line.find('"').map_or(0, |at| at + 1);
    let end = line.find("\".splitOn").unwrap_or(start);
    line[start..end]
        .split("\\n")
        .filter(|name| !name.is_empty())
        .map(str::to_string)
        .collect()
}
