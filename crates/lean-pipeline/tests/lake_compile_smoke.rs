//! Integration test: render a small program and compile the output
//! with the real Lean prelude via `lake env lean`. Catches regressions
//! the unit-test snapshots can't (arity mismatches in `@`-prefixed
//! Mutation calls, missing imports, type-inference dead-ends).
//!
//! Always runs; assumes `lake` / `lean` are available on the test
//! host. The test writes the rendered Lean into
//! `lean-backend/packages/ember-vaults/` (the prelude has been
//! pre-built there by `lake build`) and runs `lake env lean` on it.
//! Stderr is asserted empty.
//!
//! If the ember-vaults package directory isn't present (e.g. on a
//! minimal CI checkout), the test panics with a clear message --
//! the harness expects the lean-backend package layout to be set
//! up.

use std::process::Command;
use std::sync::Mutex;

use lean_pipeline::ir::{
    Block, BlockTail, BorrowEdge, BorrowNode, Expr, Field, Function, FunctionKind, Module, Param,
    Program, ProverFnIds, Signature, Stmt, Struct, Type, VarId, Variant,
};
use lean_pipeline::render::{render_program, render_program_to_dir};

fn ember_vaults_dir() -> Option<std::path::PathBuf> {
    // Walk up from the crate dir to find lean-backend/packages/ember-vaults
    let mut p = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    for _ in 0..6 {
        let candidate = p.join("packages").join("ember-vaults");
        if candidate.join("lakefile.lean").exists() {
            return Some(candidate);
        }
        if !p.pop() {
            return None;
        }
    }
    None
}

fn ensure_prelude_built(dir: &std::path::Path) {
    // The renderer emits `import Prelude.Mutation` and
    // `import Prelude.World`; without up-to-date `.olean` files the
    // `lean` invocation can't resolve them.
    //
    // For each prelude module:
    // 1. Copy the canonical source from
    //    `crates/lean-pipeline/lemmas/Prelude/` into the
    //    test package -- otherwise the package's `Prelude/` drifts
    //    from the canonical source and we silently test against
    //    stale symbols.
    // 2. Always invoke `lake build`. Lake is incremental (sub-second
    //    when nothing changed; ~30s cold) and detects source mtime
    //    changes, so this guarantees the .olean matches the source.
    let workspace_root = ember_vaults_workspace_root()
        .expect("could not locate workspace root containing crates/lean-pipeline/");
    let prelude_src_dir = workspace_root
        .join("crates")
        .join("lean-pipeline")
        .join("lemmas")
        .join("Prelude");
    for module_file in &["BoundedNat.lean", "Mutation.lean", "World.lean"] {
        let canonical = prelude_src_dir.join(module_file);
        let package_copy = dir.join("Prelude").join(module_file);
        std::fs::create_dir_all(package_copy.parent().unwrap())
            .expect("create Prelude/ in test package");
        std::fs::copy(&canonical, &package_copy).unwrap_or_else(|e| {
            panic!(
                "copy canonical Prelude/{} into test package: {}",
                module_file, e
            )
        });
    }

    for module_name in &[
        "Prelude.BoundedNat",
        "Prelude.Mutation",
        "Prelude.ProgramState",
        "Prelude.TypedMap",
        "Prelude.World",
    ] {
        let status = Command::new("lake")
            .arg("build")
            .arg(module_name)
            .current_dir(dir)
            .status()
            .expect("spawn lake build");
        assert!(
            status.success(),
            "failed to build {} in {}",
            module_name,
            dir.display()
        );
    }
}

/// Walk up from `CARGO_MANIFEST_DIR` to find the lean-backend
/// workspace root (the dir containing `crates/lean-pipeline/`).
fn ember_vaults_workspace_root() -> Option<std::path::PathBuf> {
    let mut p = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    for _ in 0..6 {
        if p.join("crates").join("lean-pipeline").is_dir() {
            return Some(p);
        }
        if !p.pop() {
            return None;
        }
    }
    None
}

fn build_borrow_field_program() -> Program {
    let mut prog = Program::default();
    prog.modules.insert(
        0,
        Module {
            name: "test".to_string(),
            package_name: "p".to_string(),
            address: String::new(),
            required_imports: vec![],
            is_native: false,
        },
    );
    let s = Struct {
        module_id: 0,
        name: "S".to_string(),
        qualified_name: "p::test::S".to_string(),
        type_params: vec![],
        fields: vec![Field {
            name: "f".to_string(),
            field_type: Type::UInt(64),
        }],
        variants: None,
        is_native: false,
    };
    prog.structs.insert(7, s);

    // bump_f(s: S): S {
    //   let r = &mut s;
    //   let r2 = &mut r.f;        -- legitimate two-step borrow
    //   let r3 = WriteRef(r2, 42);
    //   WriteBack(LocalRoot(s), StructField, r3);
    //   s
    // }
    let f = Function {
        module: 0,
        name: "bump_f".to_string(),
        signature: Signature {
            type_params: vec![],
            params: vec![Param {
                name: "s".to_string(),
                var: VarId::from("s"),
                ty: Type::Struct {
                    struct_id: 7,
                    type_args: vec![],
                },
            }],
            return_type: Type::Struct {
                struct_id: 7,
                type_args: vec![],
            },
        },
        body: Block {
            stmts: vec![
                Stmt::Let {
                    pattern: vec![Some(VarId::from("r"))],
                    value: Expr::BorrowLoc(VarId::from("s")),
                },
                Stmt::Let {
                    pattern: vec![Some(VarId::from("r2"))],
                    value: Expr::Borrow {
                        step: lean_pipeline::ir::path::PathStep::Field {
                            struct_id: 7,
                            field_index: 0,
                        },
                        base: Box::new(Expr::Var(VarId::from("r"))),
                    },
                },
                Stmt::Let {
                    pattern: vec![Some(VarId::from("r3"))],
                    value: Expr::WriteRef {
                        reference: Box::new(Expr::Var(VarId::from("r2"))),
                        value: Box::new(Expr::Const(lean_pipeline::ir::Const::UInt {
                            bits: 64,
                            value: ethnum::U256::from(42u64),
                        })),
                    },
                },
                Stmt::Eval(Expr::WriteBack {
                    node: BorrowNode::LocalRoot(VarId::from("s")),
                    edge: BorrowEdge::StructField {
                        struct_id: 7,
                        field_index: 0,
                    },
                    child: VarId::from("r3"),
                    world: None,
                }),
            ],
            tail: BlockTail::Value(Expr::Var(VarId::from("s"))),
        },
        kind: FunctionKind::Source,
        effects: lean_pipeline::ir::Effects::CONSERVATIVE,
        explicit_pure: false,
    };
    prog.functions.insert(0, f);
    prog
}

fn build_generic_enum_field_program() -> Program {
    let mut prog = Program::default();
    prog.modules.insert(
        0,
        Module {
            name: "enum_field_test".to_string(),
            package_name: "p".to_string(),
            address: String::new(),
            required_imports: vec![],
            is_native: false,
        },
    );
    prog.structs.insert(
        8,
        Struct {
            module_id: 0,
            name: "Payload".to_string(),
            qualified_name: "p::enum_field_test::Payload".to_string(),
            type_params: vec!["T".to_string()],
            fields: vec![Field {
                name: "value".to_string(),
                field_type: Type::TypeParam(0),
            }],
            variants: None,
            is_native: false,
        },
    );
    let payload = Type::Struct {
        struct_id: 8,
        type_args: vec![Type::TypeParam(0)],
    };
    prog.structs.insert(
        7,
        Struct {
            module_id: 0,
            name: "Carrier".to_string(),
            qualified_name: "p::enum_field_test::Carrier".to_string(),
            type_params: vec!["T".to_string()],
            fields: Vec::new(),
            variants: Some(vec![
                Variant {
                    name: "Other".to_string(),
                    tag: 3,
                    fields: Vec::new(),
                },
                Variant {
                    name: "Selected".to_string(),
                    tag: 9,
                    fields: vec![Field {
                        name: "payload".to_string(),
                        field_type: payload.clone(),
                    }],
                },
            ]),
            is_native: false,
        },
    );
    let carrier = Type::Struct {
        struct_id: 7,
        type_args: vec![Type::TypeParam(0)],
    };
    let parent_mutation = Type::MutableRef {
        inner: Box::new(carrier.clone()),
        root: Box::new(carrier.clone()),
    };
    prog.functions.insert(
        0,
        Function {
            module: 0,
            name: "borrow_payload".to_string(),
            signature: Signature {
                type_params: vec!["T".to_string()],
                params: vec![Param {
                    name: "parent".to_string(),
                    var: VarId::from("parent"),
                    ty: parent_mutation.clone(),
                }],
                return_type: Type::MutableRef {
                    inner: Box::new(payload),
                    root: Box::new(carrier.clone()),
                },
            },
            body: Block {
                stmts: Vec::new(),
                tail: BlockTail::Value(Expr::Borrow {
                    step: lean_pipeline::ir::path::PathStep::VariantField {
                        struct_id: 7,
                        variant: 9,
                        field_index: 0,
                    },
                    base: Box::new(Expr::Var(VarId::from("parent"))),
                }),
            },
            kind: FunctionKind::Source,
            effects: lean_pipeline::ir::Effects::CONSERVATIVE,
            explicit_pure: false,
        },
    );
    prog.functions.insert(
        1,
        Function {
            module: 0,
            name: "write_value".to_string(),
            signature: Signature {
                type_params: vec!["T".to_string()],
                params: vec![
                    Param {
                        name: "parent".to_string(),
                        var: VarId::from("parent"),
                        ty: parent_mutation,
                    },
                    Param {
                        name: "child".to_string(),
                        var: VarId::from("child"),
                        ty: Type::MutableRef {
                            inner: Box::new(Type::TypeParam(0)),
                            root: Box::new(carrier),
                        },
                    },
                ],
                return_type: Type::Unit,
            },
            body: Block {
                stmts: vec![Stmt::Eval(Expr::WriteBack {
                    node: BorrowNode::Reference(VarId::from("parent")),
                    edge: BorrowEdge::Hyper(vec![
                        BorrowEdge::EnumField {
                            struct_id: 7,
                            variant: 9,
                            field_index: 0,
                        },
                        BorrowEdge::StructField {
                            struct_id: 8,
                            field_index: 0,
                        },
                    ]),
                    child: VarId::from("child"),
                    world: None,
                })],
                tail: BlockTail::Value(Expr::Unit),
            },
            kind: FunctionKind::Source,
            effects: lean_pipeline::ir::Effects::CONSERVATIVE,
            explicit_pure: false,
        },
    );
    prog
}

/// Treat lake-emitted lines as "non-fatal noise" when they belong to
/// the unused-variable / sorry-uses linters. Real compile errors come
/// with `error:` and surface either way.
fn is_compile_warning(line: &str) -> bool {
    line.contains("warning:")
        || line.contains("Note: This linter can be disabled")
        || line.starts_with("Build completed successfully")
        || line.starts_with("\u{2714}")     // checkmark prefix on built lines
        || line.starts_with("\u{26a0}")     // warning sign prefix
        || line.starts_with("\u{2716}") // cross prefix (lake replays)
}

// All these tests build into the shared `packages/ember-vaults` lake
// project. Running `lake build` / `lake env lean` there concurrently
// races on the `.lake` build configuration, surfacing as
// "compiled configuration is invalid; run with '-R' to reconfigure".
// Serialize the lake-touching section with a process-wide lock. The
// `into_inner()` recovery keeps a panic in one test (poisoning the
// lock) from cascading into spurious failures in the rest.
static LAKE_BUILD_LOCK: Mutex<()> = Mutex::new(());

fn compile_against_real_prelude(prog: &Program, test_label: &str) {
    let _guard = LAKE_BUILD_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let mut temp_project = None;
    let dir = if let Some(dir) = ember_vaults_dir() {
        ensure_prelude_built(&dir);
        dir
    } else {
        let tmp = tempfile::tempdir().expect("tempdir");
        let manifest = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        let lemmas = manifest.join("lemmas");
        render_program_to_dir(
            &Program::default(),
            tmp.path(),
            Some(&lemmas),
            None,
            None,
            lean_pipeline::render::loop_termination::LoopMode::Proof,
            None,
            None,
        )
        .expect("render temp Lake package");
        ensure_prelude_built(tmp.path());
        let dir = tmp.path().to_path_buf();
        temp_project = Some(tmp);
        dir
    };

    let rendered = render_program(prog).expect("render");
    let filename = format!("__RenderSmokeTest_{}.lean", test_label);
    let path = dir.join(&filename);
    std::fs::write(&path, &rendered).expect("write");

    let output = Command::new("lake")
        .arg("env")
        .arg("lean")
        .arg(path.file_name().unwrap())
        .current_dir(&dir)
        .output()
        .expect("spawn lake");

    // Always clean up before asserting.
    let _ = std::fs::remove_file(&path);

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    // Lean's `unused variable` linter is on by default and fires on
    // any name in scope that's not referenced by the body. Function
    // stubs emitted for user-package natives (post-augmentation
    // `def foo (p : T) : R := sorry`) trigger it on every parameter.
    // Treat those as cosmetic noise -- the compile is fine.
    let has_real_errors = stdout
        .lines()
        .any(|l| !l.is_empty() && !is_compile_warning(l));
    if !output.status.success() || has_real_errors {
        panic!(
            "rendered Lean (for `{test_label}`) failed to compile:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}\n--- rendered:\n{rendered}"
        );
    }
    drop(temp_project);
}

fn compile_generated_project(prog: &Program, test_label: &str) {
    let _guard = LAKE_BUILD_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().expect("tempdir");
    let manifest = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let lemmas = manifest.join("lemmas");
    render_program_to_dir(
        prog,
        tmp.path(),
        Some(&lemmas),
        Some("p"),
        None,
        lean_pipeline::render::loop_termination::LoopMode::Proof,
        None,
        Some("p"),
    )
    .unwrap_or_else(|error| panic!("render generated project `{test_label}`: {error:?}"));

    let output = Command::new("lake")
        .arg("build")
        .current_dir(tmp.path())
        .output()
        .expect("spawn lake build");
    if !output.status.success() {
        panic!(
            "generated project `{test_label}` failed to compile:\nSTDOUT:\n{}\nSTDERR:\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
        );
    }
}

fn compile_lean_snippet_with_modules(test_label: &str, source: &str, modules: &[&str]) {
    let _guard = LAKE_BUILD_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().expect("tempdir");
    let manifest = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let lemmas = manifest.join("lemmas");
    render_program_to_dir(
        &Program::default(),
        tmp.path(),
        Some(&lemmas),
        None,
        None,
        lean_pipeline::render::loop_termination::LoopMode::Proof,
        None,
        None,
    )
    .expect("render temp Lake package");
    if modules
        .iter()
        .any(|module| *module == "MoveStdlib.MoveOptionLemmas")
    {
        write_generated_like_abort(tmp.path());
        write_generated_like_move_option(tmp.path());
        // The render above is of `Program::default()`, so `MoveStdlib.MoveOption`
        // is ABSENT from the program and the companion guard correctly withholds
        // the copy -- the fixture then hand-writes the subject, and `lake build
        // MoveStdlib.MoveOptionLemmas` had nothing to build. Install the
        // companion the same way its subject is installed.
        std::fs::copy(
            lemmas.join("natives/MoveStdlib/MoveOptionLemmas.lean"),
            tmp.path().join("MoveStdlib").join("MoveOptionLemmas.lean"),
        )
        .expect("install the companion beside its hand-written subject");
    }
    if modules
        .iter()
        .any(|module| *module == "Prover.IntConjFixture")
    {
        write_generated_like_int_conj(tmp.path());
    }

    let filename = format!("__LeanSnippet_{}.lean", test_label);
    let path = tmp.path().join(&filename);
    std::fs::write(&path, source).expect("write");

    for module in modules {
        let build_status = Command::new("lake")
            .arg("build")
            .arg(module)
            .current_dir(tmp.path())
            .status()
            .unwrap_or_else(|_| panic!("spawn lake build {module}"));
        assert!(
            build_status.success(),
            "failed to build {} in {}",
            module,
            tmp.path().display()
        );
    }

    let output = Command::new("lake")
        .arg("env")
        .arg("lean")
        .arg(path.file_name().unwrap())
        .current_dir(tmp.path())
        .output()
        .expect("spawn lake");

    let _ = std::fs::remove_file(&path);

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let has_real_errors = stdout
        .lines()
        .any(|l| !l.is_empty() && !is_compile_warning(l));
    if !output.status.success() || has_real_errors {
        panic!(
            "Lean snippet `{test_label}` failed to compile:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}\n--- source:\n{source}"
        );
    }
}

// A generated-shape conjunction companion that imports NOTHING from the
// automation layer, exactly like a rendered `specs.*` module: its `==` on the
// `Int`-backed `Integer` model elaborates with core's `BEq Int`. An overlay that
// names its conjuncts with `spec_conjuncts` elaborates the PATTERNS in its own
// module, so the two only match while `Prover.MoveAuto` leaves `BEq Int` alone.
fn write_generated_like_int_conj(dir: &std::path::Path) {
    let module_dir = dir.join("Prover");
    std::fs::create_dir_all(&module_dir).expect("create Prover dir");
    std::fs::write(
        module_dir.join("IntConjFixture.lean"),
        r#"
import Prelude.BoundedNat

namespace IntFixture

abbrev Integer := Int

end IntFixture

namespace IntConjFixture

def guard.asserts (a b : IntFixture.Integer) : Bool := ((a == b) && (a == a))

def guard.asserts.c1 (a b : IntFixture.Integer) : Bool := (a == b)
def guard.asserts.c2 (a : IntFixture.Integer) : Bool := (a == a)

theorem guard.asserts_conj (a b : IntFixture.Integer) :
    guard.asserts a b = ((guard.asserts.c1 a b) && (guard.asserts.c2 a)) := rfl

end IntConjFixture
"#,
    )
    .expect("write generated-like Prover.IntConjFixture");
}

fn write_generated_like_abort(dir: &std::path::Path) {
    let module_dir = dir.join("Prover");
    std::fs::create_dir_all(&module_dir).expect("create Prover dir");
    std::fs::write(
        module_dir.join("Abort.lean"),
        r#"
import Prelude.BoundedNat

namespace Abort

inductive AbortResult (T : Type) where
  | NoAbort
  | Aborted (code : T)
deriving DecidableEq, Inhabited

structure AbortCode where
  code : BoundedNat (2^64)
deriving DecidableEq
instance : Inhabited AbortCode where default := ⟨default⟩

end Abort
"#,
    )
    .expect("write generated-like Prover.Abort");
}

fn write_generated_like_move_option(dir: &std::path::Path) {
    let module_dir = dir.join("MoveStdlib");
    std::fs::create_dir_all(&module_dir).expect("create MoveStdlib dir");
    std::fs::write(
        module_dir.join("MoveOption.lean"),
        r#"
import MoveStdlib.MoveVectorNatives
import Prelude.BoundedNat
import Prelude.Helpers
import Prelude.MoveAbort
import Prover.Abort

namespace MoveOption

opaque large_uint_u64_262145 : BoundedNat (2^64) := 262145

theorem large_uint_u64_262145_val : large_uint_u64_262145.val = 262145 := by
  native_decide

structure MoveOption (t_tv0 : Type) where
  vec : (List t_tv0)
deriving DecidableEq
instance [Inhabited t_tv0] : Inhabited (MoveOption t_tv0) where default := ⟨default⟩

def is_some (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] (t : (MoveOption t_tv0)) : Bool :=
  let t_t2_0 := (_root_.MoveVector.is_empty t_tv0 t.vec)
  (!t_t2_0)

def borrow (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] (t : (MoveOption t_tv0)) : t_tv0 :=
  if (MoveOption.is_some t_tv0 t) then
    let t_t5_0 := (_root_.MoveVector.borrow t_tv0 t.vec (0 : BoundedNat (2^64)))
    t_t5_0
  else
    default

def none (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] : (MoveOption t_tv0) :=
  let t_t0_0 := (_root_.MoveVector.empty t_tv0)
  ({ vec := t_t0_0 : MoveOption t_tv0 })

def some (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] (e : t_tv0) : (MoveOption t_tv0) :=
  let t_t1_0 := (_root_.MoveVector.singleton t_tv0 e)
  ({ vec := t_t1_0 : MoveOption t_tv0 })

@[simp]
def is_some.aborts (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] (t : (MoveOption t_tv0)) : (_root_.Abort.AbortResult _root_.Abort.AbortCode) :=
  (Abort.AbortResult.NoAbort)

def borrow.aborts (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] (t : (MoveOption t_tv0)) : (_root_.Abort.AbortResult _root_.Abort.AbortCode) :=
  match (MoveOption.is_some.aborts t_tv0 t) with
    | .NoAbort =>
      if (MoveOption.is_some t_tv0 t) then
        let t_t3_0 := t.vec
        if (_root_.MoveVector.borrow.aborts t_tv0 t_t3_0 (0 : BoundedNat (2^64))) then
          (Abort.AbortResult.Aborted ({ code := (0 : BoundedNat (2^64)) : Abort.AbortCode }))
        else
          let _ := (_root_.MoveVector.borrow t_tv0 t_t3_0 (0 : BoundedNat (2^64)))
          (Abort.AbortResult.NoAbort)
      else
        (Abort.AbortResult.Aborted ({ code := large_uint_u64_262145 : Abort.AbortCode }))
    | .Aborted __c_1 =>
      (Abort.AbortResult.Aborted __c_1)

@[simp]
def none.aborts (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] : (_root_.Abort.AbortResult _root_.Abort.AbortCode) :=
  (Abort.AbortResult.NoAbort)

@[simp]
def some.aborts (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] (e : t_tv0) : (_root_.Abort.AbortResult _root_.Abort.AbortCode) :=
  (Abort.AbortResult.NoAbort)

end MoveOption
"#,
    )
    .expect("write generated-like MoveOption");
}

fn compile_lean_snippet_against_real_prelude(test_label: &str, source: &str) {
    compile_lean_snippet_with_modules(test_label, source, &["Prelude.Mutation"]);
}

#[test]
fn wide_struct_tags_reduce_under_decide_rfl_and_simp() {
    // `Generated/StructIdx.lean` emits name-derived tags just below 2^62.
    compile_lean_snippet_against_real_prelude(
        "wide_struct_tags",
        r#"
import Prelude.Mutation

namespace StructIdx
abbrev p__m__Holder : Nat := 4557082035795190080
abbrev p__m__Other : Nat := 4257330222897415533
end StructIdx

example : StructIdx.p__m__Holder = 4557082035795190080 := rfl
example : StructIdx.p__m__Holder ≠ StructIdx.p__m__Other := by decide
example : StructIdx.p__m__Holder ≠ StructIdx.p__m__Other := by native_decide
example : StructIdx.p__m__Holder ≠ StructIdx.p__m__Other := by
  simp [StructIdx.p__m__Holder, StructIdx.p__m__Other]

example :
    ((Prover.Mutation.Edge.structField StructIdx.p__m__Holder 3 : Prover.Mutation.Edge Nat) ==
      Prover.Mutation.Edge.structField StructIdx.p__m__Holder 3) = true := by
  decide

example :
    ((Prover.Mutation.Edge.structField StructIdx.p__m__Holder 3 : Prover.Mutation.Edge Nat) ==
      Prover.Mutation.Edge.structField StructIdx.p__m__Other 3) = false := by
  decide

example :
    ((Prover.Mutation.Edge.enumField StructIdx.p__m__Holder 1 3 : Prover.Mutation.Edge Nat) ==
      Prover.Mutation.Edge.enumField StructIdx.p__m__Holder 1 3) = true := rfl

example {Key S T : Type} (m : Prover.Mutation.Mutation Key S) (sel : S -> T) :
    (Prover.Mutation.Mutation.borrowField m StructIdx.p__m__Holder 3 sel).path =
      m.path ++ [Prover.Mutation.Edge.structField 4557082035795190080 3] := rfl
"#,
    );
}

#[test]
fn mutation_value_simp_facts_compile_against_real_prelude() {
    compile_lean_snippet_against_real_prelude(
        "mutation_value_simp",
        r#"
import Prelude.Mutation

example {Key T : Type} (m : Prover.Mutation.Mutation Key T) (v : T) :
    (Prover.Mutation.Mutation.updateValue m v).val = v := by
  simp

example {Key S T : Type} (m : Prover.Mutation.Mutation Key S)
    (sid offset : Nat) (sel : S -> T) :
    (Prover.Mutation.Mutation.borrowField m sid offset sel).val = sel m.val := by
  simp
"#,
    );
}

#[test]
fn shared_move_auto_closes_checked_leaf_shapes() {
    compile_lean_snippet_with_modules(
        "shared_move_auto",
        r#"
import Prover.MoveAuto

open Prover.Mutation

inductive TestAbort where
  | noAbort
  | aborted
deriving DecidableEq

@[irreducible] def registeredAbort (n : Nat) : TestAbort :=
  if n = 0 then .aborted else .noAbort

@[move_summary] theorem registeredAbort_summary (n : Nat) :
    registeredAbort n = .noAbort ↔ n ≠ 0 := by
  by_cases h : n = 0 <;> simp [registeredAbort, h]

@[irreducible] def abortChain (r : TestAbort) (guard : Bool) : TestAbort :=
  match r with
  | .noAbort => if guard then .aborted else .noAbort
  | .aborted => .aborted

@[move_summary] theorem abortChain_summary (r : TestAbort) (guard : Bool) :
    abortChain r guard = .noAbort ↔ r = .noAbort ∧ guard = false := by
  cases r <;> cases guard <;> simp [abortChain]

@[irreducible] def registeredEffect (n : Nat) : Nat := n + 1

@[move_summary] theorem registeredEffect_summary (n : Nat) :
    registeredEffect n = n + 1 := by
  unfold registeredEffect
  rfl

@[irreducible] def explicitEffect (n : Nat) : Nat := n + 2

theorem explicitEffect_summary (n : Nat) :
    explicitEffect n = n + 2 := by
  unfold explicitEffect
  rfl

@[irreducible] def squared (x : Int) : Int := x * x

theorem squared_summary (x : Int) : squared x = x * x := by
  unfold squared
  rfl

theorem squared_reverse_summary (x : Int) : x * x = squared x :=
  (squared_summary x).symm

@[irreducible] def registeredMutationEffect {Key T : Type}
    (m : Mutation Key T) (v : T) : Mutation Key T :=
  Mutation.set m v

@[move_summary] theorem registeredMutationEffect_summary {Key T : Type}
    (m : Mutation Key T) (v : T) :
    (registeredMutationEffect m v).val = v := by
  unfold registeredMutationEffect
  rfl

example (n : Nat) (h : 0 < n) : registeredAbort n = .noAbort := by
  move_auto

example (r : TestAbort) (guard : Bool) (h : abortChain r guard = .noAbort) :
    r = .noAbort := by
  move_auto

example (n : Nat) : registeredEffect n = n + 1 := by
  move_auto

example (n : Nat) : registeredEffect n = n + 1 := by
  fail_if_success simp
  exact registeredEffect_summary n

example (n : Nat) : registeredEffect n = n + 1 := by
  fail_if_success move_auto only [Nat.add_zero]
  exact registeredEffect_summary n

example (n : Nat) : explicitEffect n = n + 2 := by
  move_auto [explicitEffect_summary]

example (n : Nat) : explicitEffect n = n + 2 := by
  move_auto only [explicitEffect_summary]

example (n : Nat) : registeredEffect n = n + 1 := by
  move_auto (solver := simp)

example (n : Nat) : explicitEffect n = n + 2 := by
  move_auto (solver := simp) [explicitEffect_summary]

example (n : Nat) : explicitEffect n = n + 2 := by
  move_auto (solver := simp) only [explicitEffect_summary]

example (a b : BoundedNat (2^64)) (h : a.val < b.val) :
    BoundedNat.lt a b = true := by
  move_auto (solver := omega)

example (a b : BoundedNat (2^64)) (h : BoundedNat.lt a b = true) :
    a.val + 1 ≤ b.val := by
  move_auto (solver := omega)

example (a : BoundedNat (2^64)) : a.val + 1 ≤ 2^64 := by
  move_auto (solver := omega)

example (i n : BoundedNat (2^64)) (h : i.val < n.val) :
    (BoundedNat.add i 1).val = i.val + 1 := by
  move_auto (solver := omega)

example (i n : BoundedNat (2^64)) (h : BoundedNat.lt i n = true) :
    (BoundedNat.add i 1).val = i.val + 1 := by
  move_auto (solver := omega)

example {bound : Nat} (a b : BoundedNat bound) (h : a.val + b.val < bound) :
    (BoundedNat.add a b).val = a.val + b.val := by
  move_auto (solver := omega)

example {bound : Nat} (a b : BoundedNat bound) (h : a.val * b.val < bound) :
    (BoundedNat.mul a b).val = a.val * b.val := by
  move_auto (solver := omega)

example : (1000000000 : BoundedNat (2^64)).val = 1000000000 := by
  move_auto (solver := simp)

example {bound : Nat} (a b : BoundedNat bound) :
    (BoundedNat.sub a b).val = a.val - b.val := by
  move_auto (solver := simp)

example {bound : Nat} (a b : BoundedNat bound) :
    (BoundedNat.div a b).val = a.val / b.val := by
  move_auto (solver := simp)

example {bound : Nat} (a b : BoundedNat bound) :
    (BoundedNat.mod a b).val = a.val % b.val := by
  move_auto (solver := simp)

example (n k : Nat) (h : n + 2 < k) : explicitEffect n < k := by
  move_auto (solver := omega) [explicitEffect_summary]

example (n k : Nat) (h : n + 2 < k) : explicitEffect n < k := by
  move_auto (solver := omega) only [explicitEffect_summary]

example (P Q R : Prop) (hpq : P → Q) (hqr : Q → R) (hp : P) : R := by
  move_auto (solver := grind)

example (n k : Nat) (h : n + 2 = k) : explicitEffect n = k := by
  move_auto (solver := grind) [explicitEffect_summary]

example (n k : Nat) (h : n + 2 = k) : explicitEffect n = k := by
  move_auto (solver := grind) only [explicitEffect_summary]

example (a b : Nat) (h : a < b) : a + 1 ≤ b ∧ a ≤ b := by
  move_auto (solver := aesop)

example (P Q : Prop) (hP : P) (hQ : Q) : P ∧ Q := by
  move_aesop

example (n : Nat) : explicitEffect n = n + 2 := by
  move_auto (solver := aesop) [explicitEffect_summary]

example (n : Nat) : explicitEffect n = n + 2 := by
  move_auto (solver := aesop) only [explicitEffect_summary]

theorem z3_leaf (x : Int) : 0 ≤ x * x := by
  move_auto (solver := z3)

theorem z3_target_quick_leaf (x : Int) : 0 ≤ x * x := by
  move_auto
    (solver := z3)
    (profile := target)
    (budget := quick)
    only []
    facts []
    unfold []
    defeq []

theorem z3_all_quick_leaf (x : Int) : 0 ≤ x * x := by
  move_auto
    (solver := z3)
    (profile := all)
    (budget := quick)
    only []
    facts []
    unfold []
    defeq []

theorem z3_zeta_quick_leaf (x : Int) : 0 ≤ x * x := by
  move_auto
    (solver := z3)
    (profile := zeta)
    (budget := quick)
    only []
    facts []
    unfold []
    defeq []

theorem z3_target_deep_leaf (x : Int) : 0 ≤ x * x := by
  move_auto
    (solver := z3)
    (profile := target)
    (budget := deep)
    only []
    facts []
    unfold []
    defeq []

theorem z3_all_deep_leaf (x : Int) : 0 ≤ x * x := by
  move_auto
    (solver := z3)
    (profile := all)
    (budget := deep)
    only []
    facts []
    unfold []
    defeq []

theorem z3_zeta_deep_leaf (x : Int) : 0 ≤ x * x := by
  move_auto
    (solver := z3)
    (profile := zeta)
    (budget := deep)
    only []
    facts []
    unfold []
    defeq []

@[irreducible] def z3FactPredicate : Prop := True

theorem z3FactPredicate_fact : z3FactPredicate := by
  unfold z3FactPredicate
  trivial

@[irreducible] def z3UnfoldedSquare (x : Int) : Int := x * x

def z3DefeqSquare (x : Int) : Int := x * x

example (x : Int) : 0 ≤ squared x := by
  move_auto
    (solver := z3)
    (profile := target)
    (budget := quick)
    only [squared_summary]
    facts []
    unfold []
    defeq []

example (x : Int) : squared x = x * x := by
  fail_if_success
    move_auto
      (solver := z3)
      (profile := target)
      (budget := quick)
      only [← squared_reverse_summary]
      facts []
      unfold []
      defeq []
  move_auto (solver := simp) only [← squared_reverse_summary]

example (x : Int) : 0 ≤ x * x := by
  move_auto
    (solver := z3)
    (profile := target)
    (budget := quick)
    only [-Nat.add_zero]
    facts []
    unfold []
    defeq []

example : z3FactPredicate := by
  move_auto
    (solver := z3)
    (profile := target)
    (budget := quick)
    only []
    facts [z3FactPredicate_fact]
    unfold []
    defeq []

example (x : Int) : 0 ≤ z3UnfoldedSquare x := by
  move_auto
    (solver := z3)
    (profile := target)
    (budget := quick)
    only []
    facts []
    unfold [z3UnfoldedSquare]
    defeq []

example (x : Int) : 0 ≤ z3DefeqSquare x := by
  move_auto
    (solver := z3)
    (profile := target)
    (budget := quick)
    only []
    facts []
    unfold []
    defeq [z3DefeqSquare]

set_option auto.smt.save true in
set_option auto.smt.savepath "move-auto-hostile.smt2" in
set_option auto.smt.rconsProof true in
set_option auto.smt.additionalFlags "--move-auto-must-ignore-this" in
theorem hostile_options_z3_leaf (x : Int) : 0 ≤ x * x := by
  move_auto (solver := z3)

example (x : Int) : 0 ≤ squared x := by
  move_auto (solver := z3) [squared_summary]

example (x : Int) : 0 ≤ squared x := by
  move_auto (solver := z3) only [squared_summary]

example (x : Int) : 0 ≤ x * x := by
  fail_if_success move_auto
  exact z3_leaf x

theorem checked_aesop_leaf (a b : Nat) (h : a < b) : a + 1 ≤ b ∧ a ≤ b := by
  move_auto (solver := aesop)

example (n : Nat) : registeredEffect n = n + 1 := by
  move_auto (solver := simp) (rung := target)

example (n : Nat) : explicitEffect n = n + 2 := by
  move_auto (solver := simp) (rung := target) [explicitEffect_summary]

example (n : Nat) : explicitEffect n = n + 2 := by
  move_auto (solver := simp) (rung := target) only [explicitEffect_summary]

example (n m : Nat) (h : registeredEffect n = m) : n + 1 = m := by
  move_auto (solver := simp) (rung := all)

example (n : Nat) : registeredEffect n = n + 1 := by
  let result := registeredEffect n
  show result = n + 1
  move_auto (solver := simp) (rung := zeta)

example {bound : Nat} (a b : BoundedNat bound) (h : a.val + b.val < bound) :
    (BoundedNat.add a b).val = a.val + b.val := by
  move_auto (solver := omega) (rung := arith)

example (a b : BoundedNat (2^64)) (h : a.val < b.val) :
    BoundedNat.lt a b = true := by
  move_auto (solver := omega) (rung := target)

example (a b : BoundedNat (2^64)) (h : BoundedNat.lt a b = true) :
    a.val + 1 ≤ b.val := by
  move_auto (solver := omega) (rung := all)

example (n k : Nat) (h : n + 2 < k) : explicitEffect n < k := by
  move_auto (solver := omega) (rung := target) only [explicitEffect_summary]

example (n k : Nat) (h : n + 1 < k) :
    (let next := n + 1; next ≤ k) := by
  move_auto (solver := omega) (rung := zeta)

theorem checked_rung_pinned_aesop_leaf (a b : Nat) (h : a < b) :
    a + 1 ≤ b ∧ a ≤ b := by
  move_auto (solver := aesop) (rung := target)

example (a b : Nat) (h : a < b) : a + 1 ≤ b ∧ a ≤ b := by
  move_auto (solver := aesop) (rung := all)

example (a b : Nat) (h : a < b) : a + 1 ≤ b ∧ a ≤ b := by
  move_auto (solver := aesop) (rung := zeta)

example (P Q R : Prop) (hpq : P → Q) (hqr : Q → R) (hp : P) : R := by
  move_auto (solver := grind) (rung := target)

example (n k : Nat) (h : n + 2 = k) : explicitEffect n = k := by
  move_auto (solver := grind) (rung := target) only [explicitEffect_summary]

-- Tolerant path: this rung's normalization closes the goal on its own, so the
-- pinned solver step runs on no goals and must still count as closed.
example (n k : Nat) (h : n + 2 = k) : explicitEffect n = k := by
  move_auto (solver := grind) (rung := all) [explicitEffect_summary]

example (n : Nat) : explicitEffect n = n + 2 := by
  move_auto (solver := aesop) (rung := zeta) only [explicitEffect_summary]

-- A rung-pinned form must fail rather than fall through to a later rung.
example (n : Nat) : registeredEffect n = n + 1 := by
  fail_if_success move_auto (solver := omega) (rung := arith)
  move_auto (solver := simp) (rung := target)

theorem generic_checked_aesop_leaf (a b : Nat) (h : a < b) :
    a + 1 ≤ b ∧ a ≤ b := by
  move_auto

open Lean in
run_cmd do
  let env ← getEnv
  let usesMarker (name marker : Name) := match env.find? name with
    | some (.thmInfo value) =>
      (value.value.find? fun expression => expression.isConstOf marker).isSome
    | _ => false
  let z3Axioms ← Lean.collectAxioms ``z3_leaf
  let portfolioAxioms ← Lean.collectAxioms ``z3_zeta_deep_leaf
  let hostileZ3Axioms ← Lean.collectAxioms ``hostile_options_z3_leaf
  let checkedAxioms ← Lean.collectAxioms ``checked_aesop_leaf
  let rungPinnedAxioms ← Lean.collectAxioms ``checked_rung_pinned_aesop_leaf
  let genericCheckedAxioms ← Lean.collectAxioms ``generic_checked_aesop_leaf
  unless z3Axioms.contains ``autoSMTSorry &&
      hostileZ3Axioms.contains ``autoSMTSorry &&
      portfolioAxioms.contains ``autoSMTSorry do
    throwError "trusted Z3 leaves must expose autoSMTSorry"
  if ← System.FilePath.pathExists "move-auto-hostile.smt2" then
    throwError "move_z3 inherited the caller's SMT save options"
  unless usesMarker ``z3_leaf ``Prover.MoveAuto.z3OracleResult &&
      usesMarker ``z3_leaf ``Prover.MoveAuto.explicitZ3OracleResult &&
      usesMarker ``z3_zeta_deep_leaf ``Prover.MoveAuto.z3OracleResult &&
      usesMarker ``z3_zeta_deep_leaf ``Prover.MoveAuto.explicitZ3OracleResult do
    throwError "explicit Z3 leaves must carry query and explicit-call attestations"
  if checkedAxioms.contains ``autoSMTSorry then
    throwError "checked Aesop leaf unexpectedly crossed the Z3 trust boundary"
  if rungPinnedAxioms.contains ``autoSMTSorry then
    throwError "rung-pinned Aesop leaf unexpectedly crossed the Z3 trust boundary"
  if genericCheckedAxioms.contains ``autoSMTSorry then
    throwError "generic move_auto reached Z3 before its checked Aesop rung"
  if usesMarker ``checked_aesop_leaf ``Prover.MoveAuto.z3OracleResult then
    throwError "checked Aesop leaf unexpectedly carries a Z3 attestation"
  if usesMarker ``generic_checked_aesop_leaf ``Prover.MoveAuto.z3OracleResult then
    throwError "generic checked Aesop leaf unexpectedly carries a Z3 attestation"

example {Key T : Type} (m : Mutation Key T) (v : T) :
    (Mutation.set m v).val = v := by
  move_auto (solver := simp)

example {Key T : Type} (m : Mutation Key T) (v : T) :
    (registeredMutationEffect m v).val = v := by
  move_auto (solver := simp)

example {Key T : Type} (m : Mutation Key T) (v : T) :
    (Mutation.updateValue m v).path = m.path := by
  move_auto (solver := simp)

example {Key S T : Type} (m : Mutation Key S)
    (sid offset : Nat) (sel : S → T) :
    Mutation.borrowField m sid offset sel =
      { loc := m.loc, path := m.path ++ [Edge.structField sid offset],
        val := sel m.val } := by
  move_auto (solver := simp)

example {Key S T : Type} [BEq Key] (a : Mutation Key S)
    (b : Mutation Key T) (u : S) (v : T) :
    Mutation.isSameMutation (a.set u) (b.set v) =
      Mutation.isSameMutation a b := by
  move_auto (solver := simp)

example (n k : Nat) (h : n + 1 < k) :
    (let next := n + 1; next ≤ k) := by
  move_auto (solver := omega)

example (n : Nat) : registeredEffect n = n + 1 := by
  let result := registeredEffect n
  show result = n + 1
  move_auto (solver := simp)
"#,
        &["Prover.MoveAuto"],
    );
}

#[test]
fn move_auto_discovery_guards_and_structural_helpers_compile() {
    let mut source = r#"
import Prover.MoveAuto

open Prover.Mutation
set_option linter.unusedVariables false

inductive ChainResult where
  | noAbort
  | aborted
deriving DecidableEq

@[irreducible] def chainStep (result : ChainResult) (guard : Bool) : ChainResult :=
  match result with
  | .noAbort => if guard then .aborted else .noAbort
  | .aborted => .aborted

theorem chainStep_summary (result : ChainResult) (guard : Bool) :
    chainStep result guard = .noAbort ↔
      result = .noAbort ∧ guard = false := by
  cases result <;> cases guard <;> simp [chainStep]

@[irreducible] def orderedChain
    (result : ChainResult) (first second : Bool) : ChainResult :=
  chainStep (chainStep result first) second

theorem orderedChain_summary
    (result : ChainResult) (first second : Bool) :
    orderedChain result first second = .noAbort ↔
      chainStep result first = .noAbort ∧ second = false := by
  cases result <;> cases first <;> cases second <;>
    simp [orderedChain, chainStep]

example (result : ChainResult) (first second : Bool)
    (h : orderedChain result first second = .noAbort) :
    result = .noAbort ∧ first = false ∧ second = false := by
  abort_obtain h [orderedChain_summary] with ⟨hFirst, hSecond⟩
  abort_obtain hFirst only [chainStep_summary] with ⟨hResult, hFirstGuard⟩
  exact ⟨hResult, hFirstGuard, hSecond⟩

example {Key T : Type} (a b : Mutation Key T) (h : a = b) :
    a.val = b.val := by
  mutation_obtain h with ⟨_, _, hVal⟩
  exact hVal

example {Key T : Type} (m : Mutation Key T) (v : T) :
    m.set v = { m with val := v } := by
  move_frame

@[irreducible] def framedSet {Key T : Type}
    (m : Mutation Key T) (v : T) : Mutation Key T :=
  m.set v

theorem framedSet_summary {Key T : Type}
    (m : Mutation Key T) (v : T) :
    framedSet m v = m.set v := by
  unfold framedSet
  rfl

example {Key T : Type} (m : Mutation Key T) (v : T) :
    framedSet m v = { m with val := v } := by
  move_frame only [framedSet_summary]

example {Key T : Type} (m : Mutation Key T) (v : T) :
    framedSet m v = { m with val := v } := by
  move_mutation_ext [framedSet_summary]

@[irreducible] def contractPre (n : Nat) : Prop := 0 < n
@[irreducible] def contractPost (n : Nat) : Prop := 1 < n + 1

@[move_summary] theorem effectContract (n : Nat) :
    contractPre n → contractPost n := by
  simp only [contractPre, contractPost]
  omega

example (n : Nat) (h : contractPre n) : contractPost n := by
  move_auto (solver := aesop) only [effectContract]

def rawLoop (n : Nat) : Option Nat :=
  if n = 0 then some 0 else rawLoop (n - 1)
partial_fixpoint

theorem rawLoop_zero : rawLoop 0 = some 0 := by
  rw [rawLoop.eq_def]
  simp

@[irreducible] def wrappedLoop (n : Nat) : Option Nat :=
  rawLoop n

theorem wrappedLoop_zero : wrappedLoop 0 = some 0 := by
  rw [wrappedLoop]
  exact rawLoop_zero

-- `faedcf888` replaced the partial_fixpoint REFUSAL with sealing: the leaf guard
-- now ACCEPTS a carrier and harvests its summary instead of rejecting the goal,
-- which is the whole point of that commit. The assertion is inverted to match,
-- and each site below additionally pins the harvest record itself -- so the seal
-- is now checked positively, by the record it emits, rather than negatively by
-- the absence of a refusal.
open Lean Elab Tactic in
elab "expect_partial_fixpoint_seal" : tactic => do
  try
    evalTactic (← `(tactic| move_auto_leaf_guard))
  catch error =>
    let rendered := toString (← error.toMessageData.format)
    throwError "move_auto refused a partial_fixpoint carrier instead of sealing it: {rendered}"

-- The dependency scan must CONCLUDE, so an inconclusive traversal is never a
-- refusal. `expect_no_scan_refusal` pins the negative half of that: whatever
-- else the ladder does with the goal, the leaf guard must not reject it for a
-- dependency-scan reason.
open Lean Elab Tactic in
elab "expect_no_scan_refusal" : tactic => do
  try
    evalTactic (← `(tactic| move_auto_leaf_guard))
  catch error =>
    let rendered := toString (← error.toMessageData.format)
    if (rendered.splitOn "partial_fixpoint dependency scan").length > 1 then
      throwError "move_auto refused a loop-free goal for a dependency-scan reason: {rendered}"
    throwError "move_auto refused a loop-free goal: {rendered}"

/-- info: MOVE_AUTO_FIXPOINT_V1 {"carriers":["rawLoop"],"version":"1"} -/
#guard_msgs in
example : rawLoop 0 = some 0 := by
  expect_partial_fixpoint_seal
  move_auto (solver := simp) only [rawLoop_zero]

/-- info: MOVE_AUTO_FIXPOINT_V1 {"carriers":["rawLoop"],"version":"1"} -/
#guard_msgs in
example : wrappedLoop 0 = some 0 := by
  expect_partial_fixpoint_seal
  move_auto (solver := simp) only [wrappedLoop_zero]

@[irreducible] def deepLoop01 (n : Nat) := rawLoop n
@[irreducible] def deepLoop02 (n : Nat) := deepLoop01 n
@[irreducible] def deepLoop03 (n : Nat) := deepLoop02 n
@[irreducible] def deepLoop04 (n : Nat) := deepLoop03 n
@[irreducible] def deepLoop05 (n : Nat) := deepLoop04 n
@[irreducible] def deepLoop06 (n : Nat) := deepLoop05 n
@[irreducible] def deepLoop07 (n : Nat) := deepLoop06 n
@[irreducible] def deepLoop08 (n : Nat) := deepLoop07 n
@[irreducible] def deepLoop09 (n : Nat) := deepLoop08 n
@[irreducible] def deepLoop10 (n : Nat) := deepLoop09 n
@[irreducible] def deepLoop11 (n : Nat) := deepLoop10 n
@[irreducible] def deepLoop12 (n : Nat) := deepLoop11 n
@[irreducible] def deepLoop13 (n : Nat) := deepLoop12 n

theorem deepLoop13_zero : deepLoop13 0 = some 0 := by
  simp only [deepLoop13, deepLoop12, deepLoop11, deepLoop10, deepLoop09,
    deepLoop08, deepLoop07, deepLoop06, deepLoop05, deepLoop04, deepLoop03,
    deepLoop02, deepLoop01, rawLoop_zero]

-- Fourteen links from the goal to the `partial_fixpoint`. The scan carries no
-- depth cap, so this is a CONCLUSIVE loop finding, not an inconclusive
-- traversal reported as one -- and it is the ROOT carrier that gets harvested,
-- not the thirteen wrappers.
/-- info: MOVE_AUTO_FIXPOINT_V1 {"carriers":["rawLoop"],"version":"1"} -/
#guard_msgs in
example : deepLoop13 0 = some 0 := by
  expect_partial_fixpoint_seal
  exact deepLoop13_zero

-- The width guard counts the context the ladder will actually see, and since
-- `f2338d606` that is the PRUNED context. Forty-nine locals with a `True` goal
-- therefore no longer refuse -- pruning clears all of them and the guard sees a
-- width of zero, which is the measured win of the pruning work, not a hole in
-- the guard. To keep pinning the guard itself the goal now MENTIONS all
-- forty-nine, so pruning cannot shrink the context and the refusal is real.
--
-- The two halves of the goal are PERMUTATIONS of one another, not the same sum
-- twice: since the cheap-rung prefilter, a syntactically reflexive goal closes
-- at any width and would no longer pin anything. This one needs the ladder --
-- which is exactly what the width policy withholds.
example
    (a01 a02 a03 a04 a05 a06 a07 a08 a09 a10
     a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
     a21 a22 a23 a24 a25 a26 a27 a28 a29 a30
     a31 a32 a33 a34 a35 a36 a37 a38 a39 a40
     a41 a42 a43 a44 a45 a46 a47 a48 a49 : Nat) :
    a01 + a02 + a03 + a04 + a05 + a06 + a07 + a08 + a09 + a10 + a11 + a12 + a13
      + a14 + a15 + a16 + a17 + a18 + a19 + a20 + a21 + a22 + a23 + a24 + a25
      + a26 + a27 + a28 + a29 + a30 + a31 + a32 + a33 + a34 + a35 + a36 + a37
      + a38 + a39 + a40 + a41 + a42 + a43 + a44 + a45 + a46 + a47 + a48 + a49 =
    a49 + a48 + a47 + a46 + a45 + a44 + a43 + a42 + a41 + a40 + a39 + a38 + a37
      + a36 + a35 + a34 + a33 + a32 + a31 + a30 + a29 + a28 + a27 + a26 + a25
      + a24 + a23 + a22 + a21 + a20 + a19 + a18 + a17 + a16 + a15 + a14 + a13
      + a12 + a11 + a10 + a09 + a08 + a07 + a06 + a05 + a04 + a03 + a02 + a01 := by
  fail_if_success move_auto
  omega

-- The positive half of the prefilter: the SAME width, refused for the ladder by
-- the same policy, but the goal is literally one of the hypotheses. `assumption`
-- is one scan of the telescope and cannot reach the exhaustion tail the width
-- policy exists to withhold, so the leaf closes -- and it closes through the
-- ordinary ladder, so its replay is an ordinary `assumption` replay.
example
    (a01 a02 a03 a04 a05 a06 a07 a08 a09 a10
     a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
     a21 a22 a23 a24 a25 a26 a27 a28 a29 a30
     a31 a32 a33 a34 a35 a36 a37 a38 a39 a40
     a41 a42 a43 a44 a45 a46 a47 a48 a49 : Nat)
    (hsum : a01 + a02 + a03 + a04 + a05 + a06 + a07 + a08 + a09 + a10 + a11
      + a12 + a13 + a14 + a15 + a16 + a17 + a18 + a19 + a20 + a21 + a22 + a23
      + a24 + a25 + a26 + a27 + a28 + a29 + a30 + a31 + a32 + a33 + a34 + a35
      + a36 + a37 + a38 + a39 + a40 + a41 + a42 + a43 + a44 + a45 + a46 + a47
      + a48 + a49 = 0) :
    a01 + a02 + a03 + a04 + a05 + a06 + a07 + a08 + a09 + a10 + a11 + a12 + a13
      + a14 + a15 + a16 + a17 + a18 + a19 + a20 + a21 + a22 + a23 + a24 + a25
      + a26 + a27 + a28 + a29 + a30 + a31 + a32 + a33 + a34 + a35 + a36 + a37
      + a38 + a39 + a40 + a41 + a42 + a43 + a44 + a45 + a46 + a47 + a48 + a49
      = 0 := by
  move_auto

-- The same forty-nine locals with a goal that depends on NONE of them: pruning
-- empties the context, the width guard passes, and the ladder closes `True`.
-- This is the positive half of the pin above and the behaviour `f2338d606`
-- was written to produce.
example
    (a01 a02 a03 a04 a05 a06 a07 a08 a09 a10
     a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
     a21 a22 a23 a24 a25 a26 a27 a28 a29 a30
     a31 a32 a33 a34 a35 a36 a37 a38 a39 a40
     a41 a42 a43 a44 a45 a46 a47 a48 a49 : Nat) : True := by
  move_auto (solver := simp) only []

open Lean Elab Tactic Meta in
elab "check_focused_bn_props" : tactic => do
  let countLocals : TacticM Nat := do
    let goal ← getMainGoal
    goal.withContext do
      let mut count : Nat := 0
      for _ in ← getLCtx do
        count := count + 1
      return count
  let before ← countLocals
  evalTactic (← `(tactic| move_bn_props))
  let after ← countLocals
  unless after = before + 2 do
    throwError "move_bn_props added {after - before} facts; expected exactly two relevant facts"

example (a b c : BoundedNat 10) (h : a.val = b.val) : a.val < 10 := by
  check_focused_bn_props
  exact a.property

example (a b : BoundedNat 10) : a.val = a.val ∧ b.val = b.val := by
  let h : Prop := a.val = a.val ∧ b.val = b.val
  change h
  check_focused_bn_props
  simp [h]

@[irreducible] def discoveredFirst (n : Nat) : Nat := n + 3

@[irreducible] def discoveredSecond (n : Nat) : Nat :=
  discoveredFirst n + 4

theorem irrelevant_summary (n : Nat) : n + 0 = n := Nat.add_zero n

theorem discoveredFirst_summary (n : Nat) :
    discoveredFirst n = n + 3 := by
  unfold discoveredFirst
  rfl

theorem discoveredSecond_summary (n : Nat) :
    discoveredSecond n = discoveredFirst n + 4 := by
  unfold discoveredSecond
  rfl

@[irreducible] def channelUnfold (n : Nat) : Nat := n + 5

@[irreducible] def channelEffect (n : Nat) : Nat := n + 6

@[move_summary] theorem channelEffect_summary (n : Nat) :
    channelEffect n = n + 6 := by
  unfold channelEffect
  rfl

@[irreducible] def unrelatedEffect (n : Nat) : Nat := n + 100

@[move_summary] theorem unrelatedEffect_summary (n : Nat) :
    unrelatedEffect n = n + 100 := by
  unfold unrelatedEffect
  rfl

@[irreducible] def channelPremise (n : Nat) : Prop := n = 0
@[irreducible] def channelConclusion (n : Nat) : Prop := n ≤ 0

theorem channelRule (n : Nat) : channelPremise n → channelConclusion n := by
  simp only [channelPremise, channelConclusion]
  omega

example (n : Nat) : channelUnfold n = n + 5 := by
  move_auto (solver := simp) (rung := target)
    only [] unfold [channelUnfold] rules [] effects []

example (n : Nat) : channelEffect n = n + 6 := by
  fail_if_success move_auto only []
  move_auto (solver := simp) (rung := target)
    only [] unfold [] rules [] effects [channelEffect_summary]

example (n : Nat) (h : channelPremise n) : channelConclusion n := by
  move_auto (solver := aesop) (rung := target)
    only [] unfold [] rules [channelRule] effects []

example (n : Nat) (h : channelPremise n) : channelConclusion n := by
  move_auto (solver := grind) (rung := target)
    only [] unfold [] rules [channelRule] effects []

open Lean Elab Tactic in
elab "expect_unsupported_simp_rules" : tactic => do
  try
    evalTactic (← `(tactic|
      move_auto (solver := simp) (rung := target)
        only [] unfold [] rules [channelRule] effects []))
    throwError "move_auto unexpectedly ignored simp rules"
  catch error =>
    let rendered := toString (← error.toMessageData.format)
    unless (rendered.splitOn "rules channel is unsupported").length > 1 do
      throwError "move_auto did not reject rules for simp"

example (n : Nat) (h : channelPremise n) : channelConclusion n := by
  expect_unsupported_simp_rules
  exact channelRule n h

open Lean Elab Tactic in
elab "expect_unsupported_omega_arith_channels" : tactic => do
  try
    evalTactic (← `(tactic|
      move_auto (solver := omega) (rung := arith)
        only [] unfold [channelUnfold] rules [] effects []))
    throwError "move_auto unexpectedly ignored an omega arith unfold"
  catch error =>
    let rendered := toString (← error.toMessageData.format)
    unless (rendered.splitOn "arith rung does not normalize hint channels").length > 1 do
      throwError "move_auto did not reject channels for the omega arith rung"

example : True := by
  expect_unsupported_omega_arith_channels
  trivial

/--
info: [trust_pending_audit] Try this durable proof: move_auto_pruned move_auto (solver := simp) (rung := target) only [] unfold [] rules [] effects [channelEffect_summary]
-/
#guard_msgs in
example (n : Nat) : channelEffect n = n + 6 := by
  move_auto?

/--
info: MOVE_AUTO_PROBE_V1 {"candidate_id":"effect-leaf-1","replay":"move_auto_pruned move_auto (solver := simp) (rung := target) only [] unfold [] rules [] effects [channelEffect_summary]","token":"nonce-7f19","trust":"trust_pending_audit","version":"1"}
-/
#guard_msgs in
example (n : Nat) : channelEffect n = n + 6 := by
  move_auto_probe "effect-leaf-1" "nonce-7f19"

inductive AutoAbortResult where
  | NoAbort
  | Aborted (code : Nat)
deriving DecidableEq

@[irreducible] def autoInnerAborts (b : Bool) : AutoAbortResult :=
  if b then .Aborted 7 else .NoAbort

@[move_summary] theorem autoInnerAborts_noAbort (b : Bool) :
    autoInnerAborts b = .NoAbort ↔ b = false := by
  cases b <;> simp [autoInnerAborts]

@[irreducible] def autoOuter.aborts.cont_0 (b : Bool) : AutoAbortResult :=
  autoInnerAborts b

@[irreducible] def autoOuter.aborts (b : Bool) : AutoAbortResult :=
  autoOuter.aborts.cont_0 b

@[irreducible] def abortUnfoldNoise01 : Prop := True
@[irreducible] def abortUnfoldNoise02 : Prop := True
@[irreducible] def abortUnfoldNoise03 : Prop := True
@[irreducible] def abortUnfoldNoise04 : Prop := True
@[irreducible] def abortUnfoldNoise05 : Prop := True
@[irreducible] def abortUnfoldNoise06 : Prop := True
@[irreducible] def abortUnfoldNoise07 : Prop := True
@[irreducible] def abortUnfoldNoise08 : Prop := True
@[irreducible] def abortUnfoldNoise09 : Prop := True

/--
info: [trust_pending_audit] Try this durable proof: move_auto_pruned move_auto (solver := simp) (rung := target) only [] unfold [autoOuter.aborts,
    autoOuter.aborts.cont_0] rules [] effects [autoInnerAborts_noAbort]
-/
#guard_msgs in
example (b : Bool)
    (_h01 : abortUnfoldNoise01) (_h02 : abortUnfoldNoise02)
    (_h03 : abortUnfoldNoise03) (_h04 : abortUnfoldNoise04)
    (_h05 : abortUnfoldNoise05) (_h06 : abortUnfoldNoise06)
    (_h07 : abortUnfoldNoise07) (_h08 : abortUnfoldNoise08)
    (_h09 : abortUnfoldNoise09) :
    autoOuter.aborts b = .NoAbort ↔ b = false := by
  move_auto?

@[irreducible] def unfoldCapTarget (n : Nat) : Nat := n + 1
@[irreducible] def unfoldNoise01 (n : Nat) : Nat := n
@[irreducible] def unfoldNoise02 (n : Nat) : Nat := n
@[irreducible] def unfoldNoise03 (n : Nat) : Nat := n
@[irreducible] def unfoldNoise04 (n : Nat) : Nat := n
@[irreducible] def unfoldNoise05 (n : Nat) : Nat := n
@[irreducible] def unfoldNoise06 (n : Nat) : Nat := n
@[irreducible] def unfoldNoise07 (n : Nat) : Nat := n
@[irreducible] def unfoldNoise08 (n : Nat) : Nat := n
@[irreducible] def unfoldNoise09 (n : Nat) : Nat := n

/--
info: [trust_pending_audit] Try this durable proof: move_auto_pruned move_auto (solver := simp) (rung := target) only [] unfold [unfoldCapTarget] rules [] effects []
-/
#guard_msgs in
example (n : Nat)
    (_h01 : unfoldNoise01 n = n) (_h02 : unfoldNoise02 n = n)
    (_h03 : unfoldNoise03 n = n) (_h04 : unfoldNoise04 n = n)
    (_h05 : unfoldNoise05 n = n) (_h06 : unfoldNoise06 n = n)
    (_h07 : unfoldNoise07 n = n) (_h08 : unfoldNoise08 n = n)
    (_h09 : unfoldNoise09 n = n) :
    unfoldCapTarget n = n + 1 := by
  move_auto?

-- REPAIRED (was a REGRESSION PIN from `f2338d606`). `pruneContextToGoalDeps`
-- seeds its keep-set from the free variables of the GOAL, so a goal with no
-- free variables -- `False` is the canonical one -- used to prune the ENTIRE
-- context, and discovery could no longer refute a contradictory hypothesis it
-- could no longer see. Pruning is now a no-op on variable-free goals, and both
-- examples report their `unfold [contextNat]` / `unfold [contextBool]` channel
-- proof again, byte-identical to what pre-pruning `e2dc654f3` reported.
--
-- The pin is now POSITIVE on both halves: discovery emits the durable proof,
-- and the emitted text closes the goal when replayed. Note the replay carries
-- NO `move_auto_pruned` marker -- the goal has no free variables, so pruning
-- was a no-op and there is no discovery context to reproduce.
--
-- (Plain rung-less `move_auto` does not close these and never did, on any arm
-- back to `e2dc654f3`: its ladder has no unfold channel for an `@[irreducible]`
-- definition. The capability under test is discovery's, not the bare ladder's.)
@[irreducible] def contextNat (n : Nat) : Nat := n

/--
info: [trust_pending_audit] Try this durable proof: move_auto (solver := omega) (rung := all) only [] unfold [contextNat] rules [] effects []
-/
#guard_msgs in
example (n : Nat) (h : contextNat n = n + 1) : False := by
  move_auto?

example (n : Nat) (h : contextNat n = n + 1) : False := by
  move_auto (solver := omega) (rung := all) only [] unfold [contextNat] rules [] effects []

@[irreducible] def contextBool (n : Nat) : Bool := false

/--
info: [trust_pending_audit] Try this durable proof: move_auto (solver := simp) (rung := all) only [] unfold [contextBool] rules [] effects []
-/
#guard_msgs in
example (n : Nat) (h : contextBool n = true) : False := by
  move_auto?

example (n : Nat) (h : contextBool n = true) : False := by
  move_auto (solver := simp) (rung := all) only [] unfold [contextBool] rules [] effects []

-- REPLAY PARITY (`move_auto_pruned`). Discovery runs behind
-- `move_auto_leaf_guard`, which PRUNES the context; a durable replay runs
-- behind `move_auto_base_guard`, which does not. `ec6496601` made that split on
-- the stated ground that replaying on the full context is monotone for the
-- checked solvers -- false for Aesop, whose `maxRuleApplications := 64` budget
-- is spent on whatever the context offers, so a discovery can fail to replay in
-- the very version that found it. Discovery now MARKS a replay it found under
-- pruning and the marker re-prunes before replaying.
--
-- Four pins, and the group above is the fifth: emission of the marker, the
-- emitted text replaying to closure, the SAME replay without the marker still
-- closing (unmarked replays keep today's behaviour -- the guarantee every
-- already-adopted proof rests on), the marker actually clearing context, and
-- (contextNat/contextBool) no marker when the goal has no free variable.
@[irreducible] def parityTarget (n : Nat) : Nat := n + 1
@[irreducible] def parityNoise01 (n : Nat) : Nat := n
@[irreducible] def parityNoise02 (n : Nat) : Nat := n

/--
info: [trust_pending_audit] Try this durable proof: move_auto_pruned move_auto (solver := simp) (rung := target) only [] unfold [parityTarget] rules [] effects []
-/
#guard_msgs in
example (n : Nat) (_h01 : parityNoise01 n = n) (_h02 : parityNoise02 n = n) :
    parityTarget n = n + 1 := by
  move_auto?

example (n : Nat) (_h01 : parityNoise01 n = n) (_h02 : parityNoise02 n = n) :
    parityTarget n = n + 1 := by
  move_auto_pruned move_auto (solver := simp) (rung := target) only [] unfold [parityTarget] rules [] effects []

example (n : Nat) (_h01 : parityNoise01 n = n) (_h02 : parityNoise02 n = n) :
    parityTarget n = n + 1 := by
  move_auto (solver := simp) (rung := target) only [] unfold [parityTarget] rules [] effects []

example (n m : Nat) (hm : m = 0) (h : parityTarget n = n + 1) :
    parityTarget n = n + 1 := by
  move_auto_pruned skip
  fail_if_success revert hm
  revert h
  exact fun hh => hh

example {Key S T : Type} (m : Mutation Key S)
    (sid offset : Nat) (select : S → T) :
    (Mutation.borrowField m sid offset select).path =
      m.path ++ [.structField sid offset] := by
  simp only [move_effect]

example {Key T : Type} (m : Mutation Key T) (v : T) :
    (m.updateValue v).path = m.path :=
  Prover.MoveAuto.path_updateValue m v

example {bound : Nat} (a b : BoundedNat bound)
    (h : BoundedNat.add_aborts a b = false) :
    (BoundedNat.add a b).val = a.val + b.val := by
  simp only [move_effect, h]

@[irreducible] def transitiveEffectSource : Prop := True
@[irreducible] def transitiveEffectMiddle : Prop := True
@[irreducible] def transitiveNoisePremise : Prop := True

@[move_summary] theorem transitiveEffectSource_summary :
    transitiveEffectSource ↔ transitiveEffectMiddle := by
  unfold transitiveEffectSource transitiveEffectMiddle
  simp

@[move_summary] theorem transitiveEffectMiddle_summary :
    transitiveEffectMiddle ↔ True := by
  unfold transitiveEffectMiddle
  simp

@[irreducible] def transitiveNoise01 : Prop := True
@[irreducible] def transitiveNoise02 : Prop := True
@[irreducible] def transitiveNoise03 : Prop := True
@[irreducible] def transitiveNoise04 : Prop := True
@[irreducible] def transitiveNoise05 : Prop := True
@[irreducible] def transitiveNoise06 : Prop := True
@[irreducible] def transitiveNoise07 : Prop := True
@[irreducible] def transitiveNoise08 : Prop := True
@[irreducible] def transitiveNoise09 : Prop := True
@[irreducible] def transitiveNoise10 : Prop := True
@[irreducible] def transitiveNoise11 : Prop := True
@[irreducible] def transitiveNoise12 : Prop := True
@[irreducible] def transitiveNoise13 : Prop := True
@[irreducible] def transitiveNoise14 : Prop := True
@[irreducible] def transitiveNoise15 : Prop := True
@[irreducible] def transitiveNoise16 : Prop := True

@[move_summary] theorem transitiveNoise01_summary (n : Nat) :
    transitiveNoisePremise → n + 1 = n + 1 → transitiveNoise01 := by simp [transitiveNoise01]
@[move_summary] theorem transitiveNoise02_summary (n : Nat) :
    transitiveNoisePremise → n + 1 = n + 1 → transitiveNoise02 := by simp [transitiveNoise02]
@[move_summary] theorem transitiveNoise03_summary (n : Nat) :
    transitiveNoisePremise → n + 1 = n + 1 → transitiveNoise03 := by simp [transitiveNoise03]
@[move_summary] theorem transitiveNoise04_summary (n : Nat) :
    transitiveNoisePremise → n + 1 = n + 1 → transitiveNoise04 := by simp [transitiveNoise04]
@[move_summary] theorem transitiveNoise05_summary (n : Nat) :
    transitiveNoisePremise → n + 1 = n + 1 → transitiveNoise05 := by simp [transitiveNoise05]
@[move_summary] theorem transitiveNoise06_summary (n : Nat) :
    transitiveNoisePremise → n + 1 = n + 1 → transitiveNoise06 := by simp [transitiveNoise06]
@[move_summary] theorem transitiveNoise07_summary (n : Nat) :
    transitiveNoisePremise → n + 1 = n + 1 → transitiveNoise07 := by simp [transitiveNoise07]
@[move_summary] theorem transitiveNoise08_summary (n : Nat) :
    transitiveNoisePremise → n + 1 = n + 1 → transitiveNoise08 := by simp [transitiveNoise08]
@[move_summary] theorem transitiveNoise09_summary (n : Nat) :
    transitiveNoisePremise → n + 1 = n + 1 → transitiveNoise09 := by simp [transitiveNoise09]
@[move_summary] theorem transitiveNoise10_summary (n : Nat) :
    transitiveNoisePremise → n + 1 = n + 1 → transitiveNoise10 := by simp [transitiveNoise10]
@[move_summary] theorem transitiveNoise11_summary (n : Nat) :
    transitiveNoisePremise → n + 1 = n + 1 → transitiveNoise11 := by simp [transitiveNoise11]
@[move_summary] theorem transitiveNoise12_summary (n : Nat) :
    transitiveNoisePremise → n + 1 = n + 1 → transitiveNoise12 := by simp [transitiveNoise12]
@[move_summary] theorem transitiveNoise13_summary (n : Nat) :
    transitiveNoisePremise → n + 1 = n + 1 → transitiveNoise13 := by simp [transitiveNoise13]
@[move_summary] theorem transitiveNoise14_summary (n : Nat) :
    transitiveNoisePremise → n + 1 = n + 1 → transitiveNoise14 := by simp [transitiveNoise14]
@[move_summary] theorem transitiveNoise15_summary (n : Nat) :
    transitiveNoisePremise → n + 1 = n + 1 → transitiveNoise15 := by simp [transitiveNoise15]
@[move_summary] theorem transitiveNoise16_summary (n : Nat) :
    transitiveNoisePremise → n + 1 = n + 1 → transitiveNoise16 := by simp [transitiveNoise16]

-- Was `(solver := aesop) (rung := target)`, demoted to the simp rung by the
-- ite/Bool closure for the same reason as `contextBool` above.
/--
info: [trust_pending_audit] Try this durable proof: move_auto_pruned move_auto (solver := simp) (rung := target) only [] unfold [] rules [] effects [transitiveEffectSource_summary,
    transitiveEffectMiddle_summary]
-/
#guard_msgs in
example (n : Nat) (_h : transitiveNoisePremise) :
    transitiveEffectSource ∧ n + 1 = n + 1 := by
  move_auto?

@[irreducible] def explicitPiece (n : Nat) : Nat := n + 7

theorem explicitPiece_summary (n : Nat) : explicitPiece n = n + 7 := by
  unfold explicitPiece
  rfl

/--
info: [trust_pending_audit] Try this durable proof: move_auto_pruned move_auto (solver := simp) (rung := target) only [explicitPiece_summary] unfold [] rules [] effects [channelEffect_summary]
-/
#guard_msgs in
example (n : Nat) :
    channelEffect n + explicitPiece n = (n + 6) + (n + 7) := by
  move_auto? [explicitPiece_summary]

example (b : Bool) : b = true ∨ b = false := by
  move_auto cases [hb : b]
    using (solver := simp) (rung := target)
    only [] unfold [] rules [] effects []

example (a b : Bool) :
    (a = true ∨ a = false) ∧ (b = true ∨ b = false) := by
  move_auto cases [ha : a, hb : b]
    using (solver := simp) (rung := target)
    only [] unfold [] rules [] effects []

example (P : Prop) [Decidable P] : P ∨ ¬P := by
  move_auto guards [hP : P]
    using (solver := simp) (rung := all)
    only [] unfold [] rules [] effects []

-- The four structural pins below carry a type ascription on every delaborated
-- scrutinee -- `(b : Bool)` where it used to be a bare `b`. `72f0a1183` made
-- structural discovery ascribe delaborated case/guard terms at construction,
-- because unascribed structure-instance notation re-elaborated without an
-- expected type and leaked `invalid {...} notation` errors at declaration end.
-- The ascription is the fix, not noise: the reported invocation is now
-- copy-pasteable in a context where the scrutinee's type is not inferable.
opaque structuralValue : Bool → Nat

@[move_summary] axiom structuralValue_false :
  structuralValue false = 2

@[move_summary] axiom structuralValue_true :
  structuralValue true = 1

/--
info: [trust_pending_audit] Try this durable proof: move_auto_pruned move_auto cases [h_move_auto_case_1 : (b : Bool)] using (solver := simp) (rung := target) only [] unfold [] rules [] effects [structuralValue_false, structuralValue_true]
-/
#guard_msgs in
example (b : Bool) :
    structuralValue b = if b then 1 else 2 := by
  move_auto?

opaque abortResultValue : AutoAbortResult → Nat

@[move_summary] axiom abortResultValue_noAbort :
  abortResultValue .NoAbort = 0

@[move_summary] axiom abortResultValue_aborted (code : Nat) :
  abortResultValue (.Aborted code) = code + 1

/--
info: [trust_pending_audit] Try this durable proof: move_auto_pruned move_auto cases [h_move_auto_case_1 : (result : AutoAbortResult)] using (solver := simp) (rung := target) only [] unfold [] rules [] effects [abortResultValue_aborted, abortResultValue_noAbort]
-/
#guard_msgs in
example (result : AutoAbortResult) :
    abortResultValue result =
      match result with
      | .NoAbort => 0
      | .Aborted code => code + 1 := by
  move_auto?

opaque guardedValue (P : Prop) : Nat

@[move_summary] axiom guardedValue_true
    (P : Prop) (h : P) : guardedValue P = 1

@[move_summary] axiom guardedValue_false
    (P : Prop) (h : ¬P) : guardedValue P = 2

/--
info: [trust_pending_audit] Try this durable proof: move_auto_pruned move_auto guards [h_move_auto_guard_1 : (P : Prop)] using (solver := simp) (rung := target) only [] unfold [] rules [] effects [guardedValue_false, guardedValue_true]
-/
#guard_msgs in
example (P : Prop) [Decidable P] :
    guardedValue P = if P then 1 else 2 := by
  move_auto?

example (P : Prop) [Decidable P] :
    guardedValue P = if P then 1 else 2 := by
  move_auto guards [hP : P]
    using (solver := aesop) (rung := all)
    only [] unfold [] rules []
    effects [guardedValue_false, guardedValue_true]

opaque twoBoolValue : Bool → Bool → Nat

@[move_summary] axiom twoBoolValue_ff : twoBoolValue false false = 0
@[move_summary] axiom twoBoolValue_ft : twoBoolValue false true = 1
@[move_summary] axiom twoBoolValue_tf : twoBoolValue true false = 2
@[move_summary] axiom twoBoolValue_tt : twoBoolValue true true = 3

/--
info: [trust_pending_audit] Try this durable proof: move_auto_pruned move_auto cases [h_move_auto_case_1 : (a : Bool), h_move_auto_case_2 : (b : Bool)] using (solver := simp) (rung := target) only [] unfold [] rules [] effects [twoBoolValue_ff, twoBoolValue_ft, twoBoolValue_tf, twoBoolValue_tt]
-/
#guard_msgs in
example (a b : Bool) :
    twoBoolValue a b =
      match a, b with
      | false, false => 0
      | false, true => 1
      | true, false => 2
      | true, true => 3 := by
  move_auto?

open Lean Elab Tactic in
elab "expect_move_auto_cases_cap" : tactic => do
  try
    evalTactic (← `(tactic|
      move_auto cases [h1 : true, h2 : false, h3 : true]
        using (solver := simp) (rung := target)
        only [] unfold [] rules [] effects []))
    throwError "move_auto unexpectedly accepted three cases"
  catch error =>
    let rendered := toString (← error.toMessageData.format)
    unless (rendered.splitOn "requires one or two").length > 1 do
      throwError "move_auto did not report its cases cap"

open Lean Elab Tactic in
elab "expect_move_auto_cases_type_guard" : tactic => do
  try
    evalTactic (← `(tactic|
      move_auto cases [h : (0 : Nat)]
        using (solver := simp) (rung := target)
        only [] unfold [] rules [] effects []))
    throwError "move_auto unexpectedly accepted a Nat cases discriminant"
  catch error =>
    let rendered := toString (← error.toMessageData.format)
    unless (rendered.splitOn "only Bool or Option").length > 1 do
      throwError "move_auto did not report its cases type guard"

example : True := by
  expect_move_auto_cases_cap
  expect_move_auto_cases_type_guard
  trivial

inductive DecidableOnly : Prop where
  | intro

instance : Decidable DecidableOnly := isTrue .intro

/--
info: Try this durable proof: decide
-/
#guard_msgs in
example : DecidableOnly := by
  move_auto?

/--
info: [trust_pending_audit] Try this durable proof: move_auto_pruned move_auto (solver := simp) (rung := target) only [discoveredFirst_summary, discoveredSecond_summary]
-/
#guard_msgs in
example (n : Nat) : discoveredSecond n = n + 7 := by
  move_auto? [discoveredFirst_summary, irrelevant_summary, discoveredSecond_summary]

theorem smtTrustedSquare (x : Int) : 0 ≤ x * x := by
  move_auto (solver := z3)

@[irreducible] def discoveredFact : Prop := True

theorem discoveredFact_proof : discoveredFact := by
  unfold discoveredFact
  trivial

def discoveredUnfold : Int := 0

def discoveredDefeq : Int := 0

/--
info: [trust_pending_audit] Try this durable proof: move_auto_pruned move_auto (solver := simp) (rung := target) only [smtTrustedSquare]
-/
#guard_msgs in
example (x : Int) : 0 ≤ x * x := by
  move_auto? only [smtTrustedSquare]

/--
warning: Trusting SMT solvers. `autoSMTSorry` is used to discharge the goal.
---
info: [smt_trusted] Try this durable proof: move_auto (solver := z3) (profile := target) (budget := quick) only [] facts [discoveredFact_proof] unfold [discoveredUnfold] defeq [discoveredDefeq]
-/
#guard_msgs in
example : discoveredFact := by
  move_auto?
    only []
    facts [discoveredFact_proof]
    unfold [discoveredUnfold]
    defeq [discoveredDefeq]

/--
warning: Trusting SMT solvers. `autoSMTSorry` is used to discharge the goal.
---
info: [smt_trusted] Try this durable proof: move_auto_pruned move_auto (solver := z3) (profile := target) (budget := quick) only [] facts [] unfold [] defeq []
-/
#guard_msgs in
theorem discovered_z3_leaf (x : Int) : 0 ≤ x * x := by
  move_auto?

@[irreducible] def discoveredEffectEnvelope (x : Int) : Int := x * x

@[move_summary] theorem discoveredEffectEnvelope_lower (x : Int) :
    x * x ≤ discoveredEffectEnvelope x := by
  unfold discoveredEffectEnvelope
  exact Int.le_refl _

/--
warning: Trusting SMT solvers. `autoSMTSorry` is used to discharge the goal.
---
info: [smt_trusted] Try this durable proof: move_auto_pruned move_auto (solver := z3) (profile := target) (budget := quick) only [discoveredEffectEnvelope_lower] facts [discoveredEffectEnvelope_lower] unfold [] defeq []
-/
#guard_msgs in
theorem discovered_effect_z3_leaf (x : Int) :
    0 ≤ discoveredEffectEnvelope x := by
  move_auto?

@[irreducible] def explicitEnvelopeFloor (_ : Int) : Int := 0

theorem explicitEnvelopeFloor_summary (x : Int) :
    explicitEnvelopeFloor x = 0 := by
  unfold explicitEnvelopeFloor
  rfl

/--
warning: Trusting SMT solvers. `autoSMTSorry` is used to discharge the goal.
---
info: [smt_trusted] Try this durable proof: move_auto_pruned move_auto (solver := z3) (profile := target) (budget := quick) only [explicitEnvelopeFloor_summary,
    discoveredEffectEnvelope_lower] facts [discoveredEffectEnvelope_lower] unfold [] defeq []
-/
#guard_msgs in
theorem discovered_hint_effect_z3_leaf (x : Int) :
    explicitEnvelopeFloor x ≤ discoveredEffectEnvelope x := by
  move_auto? [explicitEnvelopeFloor_summary]

open Lean in
run_cmd do
  let env ← getEnv
  let usesMarker (name marker : Name) := match env.find? name with
    | some (.thmInfo value) =>
      (value.value.find? fun expression => expression.isConstOf marker).isSome
    | _ => false
  unless usesMarker ``discovered_z3_leaf ``Prover.MoveAuto.z3OracleResult &&
      usesMarker ``discovered_z3_leaf ``Prover.MoveAuto.explicitZ3OracleResult do
    throwError "move_auto? Z3 discovery did not emit the explicit trust marker chain"
  unless usesMarker ``discovered_effect_z3_leaf ``Prover.MoveAuto.z3OracleResult &&
      usesMarker ``discovered_effect_z3_leaf ``Prover.MoveAuto.explicitZ3OracleResult do
    throwError "move_auto? effect-assisted Z3 discovery did not emit the trust marker chain"
  unless usesMarker ``discovered_hint_effect_z3_leaf ``Prover.MoveAuto.z3OracleResult &&
      usesMarker ``discovered_hint_effect_z3_leaf ``Prover.MoveAuto.explicitZ3OracleResult do
    throwError "move_auto? hint/effect-assisted Z3 discovery did not emit the trust marker chain"

open Lean Elab Tactic in
elab "check_move_auto_diagnostics" : tactic => do
  try
    evalTactic (← `(tactic| move_auto))
    throwError "move_auto unexpectedly closed the diagnostic goal"
  catch error =>
    let rendered := toString (← error.toMessageData.format)
    unless (rendered.splitOn "rfl").length > 1 &&
        (rendered.splitOn "omega / target normalization").length > 1 &&
        (rendered.splitOn "Aesop / zeta normalization").length > 1 &&
        (rendered.splitOn "grind / zeta normalization").length > 1 &&
        (rendered.splitOn "Residual goal fingerprint").length > 1 &&
        (rendered.splitOn "class=arithmetic").length > 1 do
      throwError "move_auto did not report every checked rung"
    evalTactic (← `(tactic| move_auto (solver := z3) only []))

example (x : Int) : 0 ≤ x * x := by
  check_move_auto_diagnostics
"#
    .to_string();

    let state_goal = std::iter::repeat_n("(m = m)", 150)
        .collect::<Vec<_>>()
        .join(" ∧ ");
    source.push_str("\nexample {Key T : Type} (m : Mutation Key T) :\n  ");
    source.push_str(&state_goal);
    source.push_str(
        r#" := by
  fail_if_success move_auto
  move_auto! only []
"#,
    );
    // A SMALL goal over a WIDE constant closure: one constant in the target
    // whose definition reaches 257 leaves. This is the shape of every generated
    // Move obligation -- a two-token statement sitting on top of a whole
    // package's `.aborts` chain -- and it is the shape the old 256-constant,
    // depth-12 traversal reported as "exhausted" and refused. There is no loop
    // anywhere in the closure, so the only correct verdict is to accept.
    let scan_nodes = (1..=257)
        .map(|index| format!("@[irreducible] def scanNode{index:03} : Nat := {index}\n"))
        .collect::<String>();
    source.push_str(&scan_nodes);
    source.push_str(&format!(
        "@[irreducible] def scanWideRoot : Nat := {}\n",
        (1..=257)
            .map(|index| format!("scanNode{index:03}"))
            .collect::<Vec<_>>()
            .join(" + ")
    ));
    source.push_str(
        r#"
example : scanWideRoot = scanWideRoot := by
  expect_no_scan_refusal
  rfl
"#,
    );
    // The partial_fixpoint dependency scan is threaded across the target and
    // every hypothesis with one shared `visited` set, so a context that
    // mentions the same closure from forty hypotheses walks it once.
    let shared_leaves = (1..=20)
        .map(|index| format!("@[irreducible] def sharedLeaf{index:02} : Nat := {index}\n"))
        .collect::<String>();
    let shared_root = format!(
        "@[irreducible] def sharedRoot : Nat := {}\n",
        (1..=20)
            .map(|index| format!("sharedLeaf{index:02}"))
            .collect::<Vec<_>>()
            .join(" + ")
    );
    source.push_str(&shared_leaves);
    source.push_str(&shared_root);
    let repeated_hypotheses = (1..=40)
        .map(|index| format!("    (h{index:02} : sharedRoot = sharedRoot)"))
        .collect::<Vec<_>>()
        .join("\n");
    source.push_str(&format!(
        "\nexample\n{repeated_hypotheses} : True := by\n  move_auto\n"
    ));

    // DISTINCT constants spread thinly across many hypotheses (fourteen each,
    // 280 in total) used to overrun the shared 256-constant budget and fail
    // closed. Nothing here is a loop, so the scan now walks all 280 and
    // accepts; this is the hypothesis-count half of the same regression the
    // wide-closure case above pins for the target.
    let mut distinct_defs = String::new();
    for group in 1..=20 {
        for leaf in 1..=13 {
            distinct_defs.push_str(&format!(
                "@[irreducible] def distinctLeaf{group:02}_{leaf:02} : Nat := {leaf}\n"
            ));
        }
        distinct_defs.push_str(&format!(
            "@[irreducible] def distinctRoot{group:02} : Nat := {}\n",
            (1..=13)
                .map(|leaf| format!("distinctLeaf{group:02}_{leaf:02}"))
                .collect::<Vec<_>>()
                .join(" + ")
        ));
    }
    source.push_str(&distinct_defs);
    let distinct_hypotheses = (1..=20)
        .map(|group| format!("    (h{group:02} : distinctRoot{group:02} = distinctRoot{group:02})"))
        .collect::<Vec<_>>()
        .join("\n");
    source.push_str(&format!(
        "\nexample\n{distinct_hypotheses} : True := by\n  expect_no_scan_refusal\n  trivial\n"
    ));

    source.push_str(
        r#"
section

@[irreducible] def injectedIdentity (n : Nat) : Nat := n

theorem injectedMoveAutoBase (n : Nat) : injectedIdentity n = n := by
  unfold injectedIdentity
  rfl

attribute [-move_auto_base] Prover.MoveAuto.boundedAdd_val
attribute [local move_auto_base] injectedMoveAutoBase

open Lean Elab Tactic in
elab "expect_move_auto_base_guard" : tactic => do
  try
    evalTactic (← `(tactic| move_auto_base_guard))
    throwError "move_auto unexpectedly accepted an extended move_auto_base"
  catch error =>
    let rendered := toString (← error.toMessageData.format)
    unless (rendered.splitOn "move_auto_base was extended or altered").length > 1 do
      throwError "move_auto did not report its fixed-base guard"

example : True := by
  expect_move_auto_base_guard
  trivial

end
"#,
    );

    compile_lean_snippet_with_modules("move_auto_discovery_guards", &source, &["Prover.MoveAuto"]);
}

// A winning invocation names constants by the name they carry in the
// ENVIRONMENT, and a `private` declaration carries a mangled one:
// `_private.<module>.0.<declared name>`. Emitted verbatim that replay is
// unadoptable twice over -- `_private._stdin.0.foo` does not even lex as an
// identifier ("unexpected token '.'"), and the module component names the file
// discovery ran in, not the file the replay lands in. The cetus sweep held out
// 18 confirmed-close leaves for exactly this.
//
// Emission now prints the declared name instead. The `#guard_msgs` pins are the
// A/B: they are byte-exact, so they fail on the old emission (measured: all
// three report `_private._stdin.0.…`). The examples that FOLLOW each pin replay
// the pinned text verbatim, which is the other half of the claim -- the emitted
// string is not merely prefix-free, it parses and closes the same goal in the
// module that declares the constant.
#[test]
fn move_auto_replay_names_private_constants_portably() {
    compile_lean_snippet_with_modules(
        "move_auto_replay_private_names",
        r#"
import Prover.MoveAuto

set_option linter.unusedVariables false

-- Root-of-file private helper: the shape cetus overlays use for
-- `settled_rewarder` / `tick_math_frac_bit`.
@[irreducible] private def rootPrivateStep (n : Nat) : Nat := n + 3

/--
info: [trust_pending_audit] Try this durable proof: move_auto_pruned move_auto (solver := simp) (rung := target) only [] unfold [rootPrivateStep] rules [] effects []
-/
#guard_msgs in
example (n : Nat) : rootPrivateStep n = n + 3 := by
  move_auto?

example (n : Nat) : rootPrivateStep n = n + 3 := by
  move_auto_pruned move_auto (solver := simp) (rung := target) only [] unfold [rootPrivateStep] rules [] effects []

-- The probe channel carries the same text, so a sweep harvests a portable
-- replay too -- that is the channel the 18 held-out leaves came through.
/--
info: MOVE_AUTO_PROBE_V1 {"candidate_id":"private-leaf-1","replay":"move_auto_pruned move_auto (solver := simp) (rung := target) only [] unfold [rootPrivateStep] rules [] effects []","token":"nonce-priv","trust":"trust_pending_audit","version":"1"}
-/
#guard_msgs in
example (n : Nat) : rootPrivateStep n = n + 3 := by
  move_auto_probe "private-leaf-1" "nonce-priv"

namespace PrivateNs.Inner

-- Namespaced shape (`CetusProofs.Rewarder.settled_rewarder`): what survives the
-- strip is the FULLY namespaced declared name, not the last component.
@[irreducible] private def nestedPrivateStep (n : Nat) : Nat := n + 5

/--
info: [trust_pending_audit] Try this durable proof: move_auto_pruned move_auto (solver := simp) (rung := target) only [] unfold [PrivateNs.Inner.nestedPrivateStep] rules [] effects []
-/
#guard_msgs in
example (n : Nat) : nestedPrivateStep n = n + 5 := by
  move_auto?

example (n : Nat) : nestedPrivateStep n = n + 5 := by
  move_auto_pruned move_auto (solver := simp) (rung := target) only [] unfold [PrivateNs.Inner.nestedPrivateStep] rules [] effects []

end PrivateNs.Inner
"#,
        &["Prover.MoveAuto"],
    );
}

// Was `(solver := omega) (rung := target) … unfold [Integer.Integer,
// Integer.signed_from_u64] … effects [Integer.from_u64_eq_val]`, reported as
// `trust_pending_audit` because the winning candidate carried a non-empty
// channel. `move_effect` is now applied by every `move_norm*` form, so
// `Integer.signed_from_u64_eq_signedValue` and `Integer.from_u64_eq_val` arrive
// through the ambient set and the BASELINE simp rung closes the goal with no
// channels at all. The pin is strictly stronger than it was: shorter
// invocation, cheaper rung, and `checked` instead of `trust_pending_audit`.
#[test]
fn move_auto_discovers_integer_native_effect_chain() {
    compile_lean_snippet_with_modules(
        "move_auto_integer_effect_chain",
        r#"
import MoveStdlib.IntegerNatives
import Prover.MoveAuto

/--
info: Try this durable proof: move_auto_pruned move_auto (solver := simp) (rung := target) only []
-/
#guard_msgs in
example (x y : BoundedNat (2^64)) :
    Integer.signed_from_u64 x = Integer.signed_from_u64 y ↔ x.val = y.val := by
  move_auto?
"#,
        &["MoveStdlib.IntegerNatives", "Prover.MoveAuto"],
    );
}

/// The `move_effect` registry must be APPLIED by every `move_norm*` form, not
/// merely ranked into a discovery channel. Each example below is closable only
/// through a shipped `@[move_effect]` fact, and each spelling exercises a
/// different expansion: the bare form, the `only [...]` form (which drops
/// `move_summary` but keeps the shipped substrate), the `simp_all` forms, and
/// the renderer-emitted pinned rung. A regression that removes `move_effect`
/// from any one of those lists turns exactly that example red.
#[test]
fn move_effect_registry_applies_during_normalization() {
    compile_lean_snippet_with_modules(
        "move_effect_applies",
        r#"
import MoveStdlib.IntegerNatives
import Sui.TableNatives
import Prover.MoveAuto

set_option maxHeartbeats 400000
set_option linter.unusedVariables false

-- bare `move_norm`
example (x : BoundedNat (2^64)) : Integer.to_u64 (Integer.from_u64 x) = x := by
  move_norm

-- `move_norm only [...]`: the shipped registry stays on inside `only`
example (x : BoundedNat (2^64)) : Integer.to_u64 (Integer.from_u64 x) = x := by
  move_norm only []

-- `move_norm_all` / `move_norm_all_zeta`
example (x : BoundedNat (2^64)) (h : Integer.to_u64 (Integer.from_u64 x) = x) :
    True := by
  move_norm_all only []

example (x : BoundedNat (2^64)) : Integer.to_u64 (Integer.from_u64 x) = x := by
  move_norm_all_zeta only []

-- the renderer-emitted pinned rung
example (x : BoundedNat (2^64)) : Integer.to_u64 (Integer.from_u64 x) = x := by
  move_auto (solver := simp) (rung := target)

-- Table presence after a write, and the same fact under a nest of writes with
-- disequality side conditions discharged from the context. Termination of the
-- registry is what makes the nested case terminate rather than diverge.
example (K V : Type) [BEq K] [LawfulBEq K] [Inhabited V]
    (t : Table.Table K V) (k : K) (v : V) :
    Table.contains K V (Table.add K V t k v) k = true := by
  move_norm

example (K V : Type) [BEq K] [LawfulBEq K] [Inhabited V]
    (t : Table.Table K V) (a b c : K) (v : V)
    (hab : a ≠ b) (hac : a ≠ c) :
    Table.contains K V
      (Table.set K V (Table.add K V t b v) c v) a =
    Table.contains K V t a := by
  move_norm [hab, hac]

-- Signed round trip: the effect fact rewrites toward `signedValue`, and nothing
-- rewrites back.
example (x : BoundedNat (2^32)) :
    Integer.signed_from_u32 x = Integer.signedValue (2^32) (2^31) x.val := by
  move_norm
"#,
        &[
            "MoveStdlib.IntegerNatives",
            "Sui.TableNatives",
            "Prover.MoveAuto",
        ],
    );
}

#[test]
fn move_auto_z3_attestation_rejects_a_reversed_marker_chain() {
    let source = format!(
        "import Prover.MoveAuto\n\n{}\n\n{}",
        include_str!("../../sui-prover/src/lean/z3_attestation_query.lean"),
        r#"
theorem orderedZ3Chain (p : Prop) : p :=
  Prover.MoveAuto.explicitZ3OracleResult
    (Prover.MoveAuto.z3OracleResult (autoSMTSorry p))

theorem reversedZ3Chain (p : Prop) : p :=
  Prover.MoveAuto.z3OracleResult
    (Prover.MoveAuto.explicitZ3OracleResult (autoSMTSorry p))

theorem nestedZ3Chain (p : Prop) : p :=
  Prover.MoveAuto.explicitZ3OracleResult (orderedZ3Chain p)

theorem bareOracleWrapper (p : Prop) : p :=
  autoSMTSorry p

theorem launderingAttempt (p : Prop) : p :=
  Prover.MoveAuto.explicitZ3OracleResult (bareOracleWrapper p)

open Lean Meta in
run_cmd Lean.Elab.Command.liftTermElabM do
  let ordered ←
    (inspectZ3Decl ``Prover.MoveAuto.z3OracleResult
      ``Prover.MoveAuto.explicitZ3OracleResult ``autoSMTSorry
      ``orderedZ3Chain 0).run' {}
  unless ordered.used && ordered.valid do
    throwError "ordered explicit/query/oracle chain was not attested"
  let reversed ←
    (inspectZ3Decl ``Prover.MoveAuto.z3OracleResult
      ``Prover.MoveAuto.explicitZ3OracleResult ``autoSMTSorry
      ``reversedZ3Chain 0).run' {}
  if reversed.used && reversed.valid then
    throwError "reversed query/explicit/oracle chain was incorrectly attested"
  let nested ←
    (inspectZ3Decl ``Prover.MoveAuto.z3OracleResult
      ``Prover.MoveAuto.explicitZ3OracleResult ``autoSMTSorry
      ``nestedZ3Chain 0).run' {}
  unless nested.used && nested.valid do
    throwError "independently attested nested Z3 theorem was rejected"
  let laundering ←
    (inspectZ3Decl ``Prover.MoveAuto.z3OracleResult
      ``Prover.MoveAuto.explicitZ3OracleResult ``autoSMTSorry
      ``launderingAttempt 0).run' {}
  if laundering.used && laundering.valid then
    throwError "bare SMT oracle wrapper was laundered through a declaration boundary"
"#,
    );
    compile_lean_snippet_with_modules(
        "move_auto_z3_attestation_order",
        &source,
        &["Prover.MoveAuto"],
    );
}

/// The attestation query caches, per query, whether a constant's axiom closure
/// reaches the SMT oracle. The cache may only remove redundant
/// `collectAxioms` walks: repeated occurrences of an attested constant, of an
/// oracle-free constant, and of a constant whose oracle use is laundered
/// through a reversed marker chain must all keep the verdict they had when
/// every occurrence recomputed the closure.
#[test]
fn move_auto_z3_attestation_memoized_closures_keep_repeated_constant_verdicts() {
    let source = format!(
        "import Prover.MoveAuto\n\n{}\n\n{}",
        include_str!("../../sui-prover/src/lean/z3_attestation_query.lean"),
        r#"
theorem memoOrderedChain (p : Prop) : p :=
  Prover.MoveAuto.explicitZ3OracleResult
    (Prover.MoveAuto.z3OracleResult (autoSMTSorry p))

theorem memoReversedChain (p : Prop) : p :=
  Prover.MoveAuto.z3OracleResult
    (Prover.MoveAuto.explicitZ3OracleResult (autoSMTSorry p))

theorem memoOracleFree (p : Prop) (h : p) : p := h

theorem memoRepeatedAttested (p q : Prop) : p ∧ q :=
  And.intro (memoOrderedChain p) (memoOrderedChain q)

theorem memoRepeatedOracleFree (p : Prop) (h : p) : p ∧ p :=
  And.intro (memoOracleFree p h) (memoOracleFree p h)

theorem memoMixedChain (p q : Prop) (h : q) : p ∧ q :=
  And.intro (memoOrderedChain p) (memoOracleFree q h)

theorem memoRepeatedReversed (p q : Prop) : p ∧ q :=
  And.intro (memoReversedChain p) (memoReversedChain q)

open Lean Meta in
run_cmd Lean.Elab.Command.liftTermElabM do
  let inspect := fun (name : Name) =>
    (inspectZ3Decl ``Prover.MoveAuto.z3OracleResult
      ``Prover.MoveAuto.explicitZ3OracleResult ``autoSMTSorry name 0).run' {}
  let repeatedAttested ← inspect ``memoRepeatedAttested
  unless repeatedAttested.used && repeatedAttested.valid do
    throwError "repeated attested constant lost its attestation"
  let repeatedOracleFree ← inspect ``memoRepeatedOracleFree
  if repeatedOracleFree.used then
    throwError "repeated oracle-free constant was attested"
  let mixed ← inspect ``memoMixedChain
  unless mixed.used && mixed.valid do
    throwError "attested constant beside an oracle-free constant was rejected"
  let repeatedReversed ← inspect ``memoRepeatedReversed
  if repeatedReversed.used && repeatedReversed.valid then
    throwError "repeated reversed marker chain was incorrectly attested"
"#,
    );
    compile_lean_snippet_with_modules(
        "move_auto_z3_attestation_memo",
        &source,
        &["Prover.MoveAuto"],
    );
}

#[test]
fn discarded_mutation_result_with_named_key_compiles() {
    compile_lean_snippet_against_real_prelude(
        "discarded_mutation_result_key",
        r#"
import Prelude.Mutation

namespace MutKeyDiscardRegression

variable {__MutKey : Type}
local notation:max "AnyKey" => __MutKey

def target (x : Nat) : Prover.Mutation.Mutation AnyKey Nat :=
  Prover.Mutation.Mutation.ofLocal 0 x

def caller (x : Nat) : Unit :=
  let _ := target (__MutKey := AnyKey) x
  ()

end MutKeyDiscardRegression
"#,
    );
}

#[test]
fn bag_destroy_empty_aborts_reads_storage() {
    compile_lean_snippet_with_modules(
        "bag_destroy_empty_storage",
        r#"
import Sui.BagNatives

example {U : Type} [Universe U] (bag : _root_.Bag.Bag U) :
    _root_.Bag.destroy_empty.aborts bag = (!_root_.Bag.is_empty bag) := by
  rfl
"#,
        &["Sui.BagNatives"],
    );
}

/// `move_option_eq_some_of_is_some_borrow` takes Move's Option invariant
/// (`vec.length <= 1`) as a HYPOTHESIS. It used to cite a blanket bundle
/// axiom `move_option_vec_length_le_one : forall opt, opt.vec.length <= 1`,
/// which is refutable at a two-element literal and so proved `False` from
/// the trusted lemma base; the second example pins that refutation.
#[test]
fn move_option_exact_some_follows_from_length_hypothesis() {
    compile_lean_snippet_with_modules(
        "move_option_exact_some",
        r#"
import MoveStdlib.MoveOptionLemmas

example {T : Type} [DecidableEq T] [Inhabited T]
    (opt : _root_.MoveOption.MoveOption T) (v : T)
    (h_len : opt.vec.length <= 1)
    (h_some : _root_.MoveOption.is_some T opt = true)
    (h_borrow : _root_.MoveOption.borrow T opt = v) :
    opt = _root_.MoveOption.some T v :=
  _root_.move_option_eq_some_of_is_some_borrow T opt v h_len h_some h_borrow

example : ¬ (∀ (opt : _root_.MoveOption.MoveOption Nat), opt.vec.length <= 1) := by
  intro h
  have := h ⟨[0, 1]⟩
  simp at this
"#,
        &["MoveStdlib.MoveOptionLemmas"],
    );
}

#[test]
fn read_only_world_mutual_fixpoint_induction_preserves_entry_world() {
    compile_lean_snippet_with_modules(
        "read_only_world_mutual_fixpoint",
        r#"
import Prelude.World

namespace ReadOnlyWorldRegression

structure FrameWorld where
  value : Nat
deriving Inhabited

mutual
def loopA (n : Nat) (world_1 : FrameWorld) (world_0 : FrameWorld) :
    Prover.World.ReadOnlyWorldResult FrameWorld (Option Nat) world_0 :=
  if n = 0 then
    (none, world_1)
  else
    let (_, world_2) := (0, world_1)
    loopB (n - 1) world_2 world_0
partial_fixpoint

def loopB (n : Nat) (world_2 : FrameWorld) (world_0 : FrameWorld) :
    Prover.World.ReadOnlyWorldResult FrameWorld (Option Nat) world_0 :=
  loopA n world_2 world_0
partial_fixpoint
end

def motiveA (world_0 : FrameWorld)
    (f : Nat → FrameWorld →
      Prover.World.ReadOnlyWorldResult FrameWorld (Option Nat) world_0) : Prop :=
  ∀ n world, world = world_0 → (f n world).snd = world_0

def motiveB (world_0 : FrameWorld)
    (f : Nat → FrameWorld →
      Prover.World.ReadOnlyWorldResult FrameWorld (Option Nat) world_0) : Prop :=
  ∀ n world, world = world_0 → (f n world).snd = world_0

theorem loopA_preserves_entry_world (n : Nat) (world_0 : FrameWorld) :
    (loopA n world_0 world_0).snd = world_0 := by
  have h := loopA.mutual_fixpoint_induct world_0
    (motiveA world_0) (motiveB world_0)
    (by
      apply Lean.Order.admissible_pi
      intro n
      apply Lean.Order.admissible_pi
      intro world
      by_cases h : world = world_0
      · subst world
        simp only [true_implies]
        refine Lean.Order.admissible_apply
          (β := fun _ : Nat => FrameWorld →
            Prover.World.ReadOnlyWorldResult FrameWorld (Option Nat) world_0)
          (P := fun _ f => (f world_0).snd = world_0) n ?_
        refine Lean.Order.admissible_apply
          (β := fun _ : FrameWorld =>
            Prover.World.ReadOnlyWorldResult FrameWorld (Option Nat) world_0)
          (P := fun _ r => r.snd = world_0) world_0 ?_
        apply Lean.Order.admissible_flatOrder
        rfl
      · simp only [h, false_implies]
        intro c hc hp
        trivial)
    (by
      apply Lean.Order.admissible_pi
      intro n
      apply Lean.Order.admissible_pi
      intro world
      by_cases h : world = world_0
      · subst world
        simp only [true_implies]
        refine Lean.Order.admissible_apply
          (β := fun _ : Nat => FrameWorld →
            Prover.World.ReadOnlyWorldResult FrameWorld (Option Nat) world_0)
          (P := fun _ f => (f world_0).snd = world_0) n ?_
        refine Lean.Order.admissible_apply
          (β := fun _ : FrameWorld =>
            Prover.World.ReadOnlyWorldResult FrameWorld (Option Nat) world_0)
          (P := fun _ r => r.snd = world_0) world_0 ?_
        apply Lean.Order.admissible_flatOrder
        rfl
      · simp only [h, false_implies]
        intro c hc hp
        trivial)
    (by
      intro loopB ih
      intro n world hworld
      dsimp only
      split
      · simp [hworld]
      · simpa using ih (n - 1) world hworld)
    (by
      intro loopA ih
      exact ih)
  exact h.1 n world_0 rfl

end ReadOnlyWorldRegression
"#,
        &["Prelude.World"],
    );
}

fn build_asymmetric_recursive_loop_program() -> Program {
    let mut program = Program::default();
    program.modules.insert(
        0,
        Module {
            name: "test".to_string(),
            package_name: "p".to_string(),
            address: String::new(),
            required_imports: vec![],
            is_native: false,
        },
    );

    let state_type = Type::MutableRef {
        inner: Box::new(Type::UInt(64)),
        root: Box::new(Type::UInt(64)),
    };
    program.functions.insert(
        0,
        Function {
            module: 0,
            name: "asymmetric_loop".to_string(),
            signature: Signature {
                type_params: Vec::new(),
                params: vec![
                    Param {
                        name: "state".to_string(),
                        var: "state".into(),
                        ty: state_type.clone(),
                    },
                    Param {
                        name: "loop_cond".to_string(),
                        var: "loop_cond".into(),
                        ty: Type::Bool,
                    },
                    Param {
                        name: "take_continue".to_string(),
                        var: "take_continue".into(),
                        ty: Type::Bool,
                    },
                ],
                return_type: state_type,
            },
            body: Block {
                stmts: vec![Stmt::Let {
                    pattern: vec![Some("result".into())],
                    value: Expr::While {
                        header: Box::new(Block::just(Expr::Unit)),
                        cond: Box::new(Expr::Var("loop_cond".into())),
                        body: Box::new(Block {
                            stmts: vec![Stmt::Eval(Expr::If {
                                cond: Box::new(Expr::Var("take_continue".into())),
                                then_branch: Box::new(Block {
                                    stmts: Vec::new(),
                                    tail: BlockTail::Continue {
                                        level: 0,
                                        value: Box::new(Expr::Var("state_loop".into())),
                                    },
                                }),
                                else_branch: Box::new(Block::just(Expr::Unit)),
                            })],
                            tail: BlockTail::Value(Expr::Var("state_loop".into())),
                        }),
                        iter_locals: vec![("state_loop".into(), Expr::Var("state".into()))],
                        // Positionally parallel to `iter_locals` -- the carried
                        // slot's SSA name after `header` has run. This fixture
                        // hand-builds the stage-5 output shape, so it must
                        // satisfy stage 5's own postcondition (see the field
                        // doc on `Expr::While`): equal arity with `iter_locals`.
                        // The header binds nothing, so the post-header name for
                        // the sole slot is the iteration-entry binder itself.
                        header_exit_locals: vec!["state_loop".into()],
                        live_out: Vec::new(),
                    },
                }],
                tail: BlockTail::Value(Expr::Var("result".into())),
            },
            kind: FunctionKind::Source,
            effects: lean_pipeline::ir::Effects::CONSERVATIVE,
            explicit_pure: false,
        },
    );

    lean_pipeline::stage_07_dejumps::run(&mut program, &ProverFnIds::default())
        .expect("stage 7 run");
    program.functions.retain(|_, function| {
        matches!(function.kind, FunctionKind::Source)
            || matches!(
                function.kind,
                FunctionKind::LoopBody { parent: 0, .. }
                    | FunctionKind::LoopAfter { parent: 0, .. }
            )
    });
    program.structs.clear();
    program.modules.retain(|id, _| *id == 0);
    program
}

#[test]
fn rendered_asymmetric_recursive_loop_compiles_as_partial_fixpoint() {
    let program = build_asymmetric_recursive_loop_program();
    let (loop_id, loop_function) = program
        .functions
        .iter()
        .find(|(_, function)| matches!(function.kind, FunctionKind::LoopBody { parent: 0, .. }))
        .expect("source loop helper");
    let BlockTail::Value(Expr::If { then_branch, .. }) = &loop_function.body.tail else {
        panic!("loop helper must retain its outer condition")
    };
    let BlockTail::Value(Expr::If {
        then_branch: continue_branch,
        else_branch: fallthrough_branch,
        ..
    }) = &then_branch.tail
    else {
        panic!("asymmetric continue must become an inner tail conditional")
    };
    for branch in [continue_branch, fallthrough_branch] {
        assert!(matches!(
            branch.tail,
            BlockTail::Value(Expr::Call { fun, .. }) if fun == *loop_id
        ));
    }
    let rendered = render_program(&program).expect("render");
    assert!(rendered.contains("partial_fixpoint"));
    compile_against_real_prelude(&program, "asymmetric_recursive_loop");
}

#[test]
fn rendered_borrow_chain_compiles_against_real_prelude() {
    // Full-project build, not a snippet against a host project: a borrow
    // path names its datatype's tag, which resolves only against the
    // `Generated/StructIdx.lean` generated for THIS program.
    let prog = build_borrow_field_program();
    compile_generated_project(&prog, "borrow_chain");
}

#[test]
fn rendered_generic_enum_field_paths_compile_against_real_prelude() {
    let prog = build_generic_enum_field_program();
    compile_generated_project(&prog, "generic_enum_field_paths");
}

/// Build a program with a `Hyper([StructField, StructField])` writeback
/// to exercise the recursive composition path through the renderer.
fn build_hyper_struct_chain_program() -> Program {
    let mut prog = Program::default();
    prog.modules.insert(
        0,
        Module {
            name: "test".to_string(),
            package_name: "p".to_string(),
            address: String::new(),
            required_imports: vec![],
            is_native: false,
        },
    );
    // Inner struct: `Inner { g: u64 }`.
    let inner = Struct {
        module_id: 0,
        name: "Inner".to_string(),
        qualified_name: "p::test::Inner".to_string(),
        type_params: vec![],
        fields: vec![Field {
            name: "g".to_string(),
            field_type: Type::UInt(64),
        }],
        variants: None,
        is_native: false,
    };
    // Outer struct: `Outer { f: Inner }`.
    let outer = Struct {
        module_id: 0,
        name: "Outer".to_string(),
        qualified_name: "p::test::Outer".to_string(),
        type_params: vec![],
        fields: vec![Field {
            name: "f".to_string(),
            field_type: Type::Struct {
                struct_id: 5,
                type_args: vec![],
            },
        }],
        variants: None,
        is_native: false,
    };
    prog.structs.insert(5, inner);
    prog.structs.insert(6, outer);

    // bump(o: Outer): Outer {
    //   let r0 = &mut o;
    //   let r1 = &mut r0.f;
    //   let r2 = &mut r1.g;
    //   let r3 = WriteRef(r2, 42);
    //   WriteBack(LocalRoot(o), Hyper([StructField(Outer, 0), StructField(Inner, 0)]), r3);
    //   o
    // }
    let f = Function {
        module: 0,
        name: "bump".to_string(),
        signature: Signature {
            type_params: vec![],
            params: vec![Param {
                name: "o".to_string(),
                var: VarId::from("o"),
                ty: Type::Struct {
                    struct_id: 6,
                    type_args: vec![],
                },
            }],
            return_type: Type::Struct {
                struct_id: 6,
                type_args: vec![],
            },
        },
        body: Block {
            stmts: vec![
                Stmt::Let {
                    pattern: vec![Some(VarId::from("r0"))],
                    value: Expr::BorrowLoc(VarId::from("o")),
                },
                Stmt::Let {
                    pattern: vec![Some(VarId::from("r1"))],
                    value: Expr::Borrow {
                        step: lean_pipeline::ir::path::PathStep::Field {
                            struct_id: 6,
                            field_index: 0,
                        },
                        base: Box::new(Expr::Var(VarId::from("r0"))),
                    },
                },
                Stmt::Let {
                    pattern: vec![Some(VarId::from("r2"))],
                    value: Expr::Borrow {
                        step: lean_pipeline::ir::path::PathStep::Field {
                            struct_id: 5,
                            field_index: 0,
                        },
                        base: Box::new(Expr::Var(VarId::from("r1"))),
                    },
                },
                Stmt::Let {
                    pattern: vec![Some(VarId::from("r3"))],
                    value: Expr::WriteRef {
                        reference: Box::new(Expr::Var(VarId::from("r2"))),
                        value: Box::new(Expr::Const(lean_pipeline::ir::Const::UInt {
                            bits: 64,
                            value: ethnum::U256::from(42u64),
                        })),
                    },
                },
                Stmt::Eval(Expr::WriteBack {
                    node: BorrowNode::LocalRoot(VarId::from("o")),
                    edge: BorrowEdge::Hyper(vec![
                        BorrowEdge::StructField {
                            struct_id: 6,
                            field_index: 0,
                        },
                        BorrowEdge::StructField {
                            struct_id: 5,
                            field_index: 0,
                        },
                    ]),
                    child: VarId::from("r3"),
                    world: None,
                }),
            ],
            tail: BlockTail::Value(Expr::Var(VarId::from("o"))),
        },
        kind: FunctionKind::Source,
        effects: lean_pipeline::ir::Effects::CONSERVATIVE,
        explicit_pure: false,
    };
    prog.functions.insert(0, f);
    prog
}

#[test]
fn rendered_hyper_struct_chain_compiles_against_real_prelude() {
    let prog = build_hyper_struct_chain_program();
    compile_generated_project(&prog, "hyper_struct_chain");
}

/// Smoke test: SpecGlobalRoot writeback emits the
/// `Prover.Mutation.writeBackSpecGlobal` stub and should compile.
fn build_spec_global_writeback_program() -> Program {
    let mut prog = Program::default();
    prog.modules.insert(
        0,
        Module {
            name: "test".to_string(),
            package_name: "p".to_string(),
            address: String::new(),
            required_imports: vec![],
            is_native: false,
        },
    );
    let f = Function {
        module: 0,
        name: "ghost_write".to_string(),
        signature: Signature {
            type_params: vec![],
            params: vec![Param {
                name: "child".to_string(),
                var: VarId::from("child"),
                ty: Type::UInt(64),
            }],
            return_type: Type::Unit,
        },
        body: Block {
            stmts: vec![Stmt::Eval(Expr::WriteBack {
                node: BorrowNode::SpecGlobalRoot {
                    type_args: vec![Type::UInt(64), Type::Bool],
                },
                edge: BorrowEdge::Direct,
                child: VarId::from("child"),
                world: None,
            })],
            tail: BlockTail::Value(Expr::Unit),
        },
        kind: FunctionKind::Source,
        effects: lean_pipeline::ir::Effects::CONSERVATIVE,
        explicit_pure: false,
    };
    prog.functions.insert(0, f);
    prog
}

#[test]
fn rendered_spec_global_writeback_compiles_against_real_prelude() {
    let prog = build_spec_global_writeback_program();
    compile_against_real_prelude(&prog, "spec_global_writeback");
}

/// Build a program exercising arithmetic + cast on `UInt(64)`. Stage
/// 10 lowers each `BinOp` / `Cast` to a `BoundedU{N}_<op>` Call; the
/// renderer maps those to `BoundedNat.<op>` / `(BoundedNat.convert
/// x : BoundedU8)` expressions. End-to-end check: the lowered output
/// compiles against the real Prelude.
fn build_bounded_nat_arithmetic_program() -> Program {
    let mut prog = Program::default();
    prog.modules.insert(
        0,
        Module {
            name: "test".to_string(),
            package_name: "p".to_string(),
            address: String::new(),
            required_imports: vec![],
            is_native: false,
        },
    );

    // fn arithmetic(a: u64, b: u64): u64 { (a + b) * (a - b) }
    let f_arith = Function {
        module: 0,
        name: "arithmetic".to_string(),
        signature: Signature {
            type_params: vec![],
            params: vec![
                Param {
                    name: "a".to_string(),
                    var: VarId::from("a"),
                    ty: Type::UInt(64),
                },
                Param {
                    name: "b".to_string(),
                    var: VarId::from("b"),
                    ty: Type::UInt(64),
                },
            ],
            return_type: Type::UInt(64),
        },
        body: Block {
            stmts: vec![],
            tail: BlockTail::Value(Expr::BinOp {
                op: lean_pipeline::ir::ops::BinOp::Mul,
                lhs: Box::new(Expr::BinOp {
                    op: lean_pipeline::ir::ops::BinOp::Add,
                    lhs: Box::new(Expr::Var(VarId::from("a"))),
                    rhs: Box::new(Expr::Var(VarId::from("b"))),
                }),
                rhs: Box::new(Expr::BinOp {
                    op: lean_pipeline::ir::ops::BinOp::Sub,
                    lhs: Box::new(Expr::Var(VarId::from("a"))),
                    rhs: Box::new(Expr::Var(VarId::from("b"))),
                }),
            }),
        },
        kind: FunctionKind::Source,
        effects: lean_pipeline::ir::Effects::CONSERVATIVE,
        explicit_pure: false,
    };
    prog.functions.insert(0, f_arith);

    // fn narrow(x: u64): u8 { (x as u8) }
    let f_cast = Function {
        module: 0,
        name: "narrow".to_string(),
        signature: Signature {
            type_params: vec![],
            params: vec![Param {
                name: "x".to_string(),
                var: VarId::from("x"),
                ty: Type::UInt(64),
            }],
            return_type: Type::UInt(8),
        },
        body: Block {
            stmts: vec![],
            tail: BlockTail::Value(Expr::UnOp {
                op: lean_pipeline::ir::ops::UnOp::Cast(8),
                operand: Box::new(Expr::Var(VarId::from("x"))),
            }),
        },
        kind: FunctionKind::Source,
        effects: lean_pipeline::ir::Effects::CONSERVATIVE,
        explicit_pure: false,
    };
    prog.functions.insert(1, f_cast);

    // fn lt_check(a: u64, b: u64): bool { a < b }
    let f_lt = Function {
        module: 0,
        name: "lt_check".to_string(),
        signature: Signature {
            type_params: vec![],
            params: vec![
                Param {
                    name: "a".to_string(),
                    var: VarId::from("a"),
                    ty: Type::UInt(64),
                },
                Param {
                    name: "b".to_string(),
                    var: VarId::from("b"),
                    ty: Type::UInt(64),
                },
            ],
            return_type: Type::Bool,
        },
        body: Block {
            stmts: vec![],
            tail: BlockTail::Value(Expr::BinOp {
                op: lean_pipeline::ir::ops::BinOp::Lt,
                lhs: Box::new(Expr::Var(VarId::from("a"))),
                rhs: Box::new(Expr::Var(VarId::from("b"))),
            }),
        },
        kind: FunctionKind::Source,
        effects: lean_pipeline::ir::Effects::CONSERVATIVE,
        explicit_pure: false,
    };
    prog.functions.insert(2, f_lt);

    // Run stage 10 to lower BinOps/Cast into BoundedU... Calls.
    lean_pipeline::stage_10_bounded_nat::run(&mut prog).expect("stage 10 run");
    prog
}

#[test]
fn rendered_bounded_nat_arithmetic_compiles_against_real_prelude() {
    let prog = build_bounded_nat_arithmetic_program();
    compile_against_real_prelude(&prog, "bounded_nat_arithmetic");
}

/// Render `prog`, append `appendix` after the rendered module, and
/// compile the whole file under the real prelude. Used for the
/// prefix-agnostic writeback value differential: the appendix is an
/// `example : … := by rfl` that reduces a rendered def applied to
/// concrete Mutations.
fn compile_program_with_appendix(prog: &Program, test_label: &str, appendix: &str) {
    let _guard = LAKE_BUILD_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let mut temp_project = None;
    let dir = if let Some(dir) = ember_vaults_dir() {
        ensure_prelude_built(&dir);
        dir
    } else {
        let tmp = tempfile::tempdir().expect("tempdir");
        let manifest = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        let lemmas = manifest.join("lemmas");
        render_program_to_dir(
            &Program::default(),
            tmp.path(),
            Some(&lemmas),
            None,
            None,
            lean_pipeline::render::loop_termination::LoopMode::Proof,
            None,
            None,
        )
        .expect("render temp Lake package");
        ensure_prelude_built(tmp.path());
        let dir = tmp.path().to_path_buf();
        temp_project = Some(tmp);
        dir
    };

    let rendered = render_program(prog).expect("render");
    let source = format!("{rendered}\n{appendix}\n");
    let filename = format!("__RenderSmokeTest_{}.lean", test_label);
    let path = dir.join(&filename);
    std::fs::write(&path, &source).expect("write");

    let output = Command::new("lake")
        .arg("env")
        .arg("lean")
        .arg(path.file_name().unwrap())
        .current_dir(&dir)
        .output()
        .expect("spawn lake");

    let _ = std::fs::remove_file(&path);

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let has_real_errors = stdout
        .lines()
        .any(|l| !l.is_empty() && !is_compile_warning(l));
    if !output.status.success() || has_real_errors {
        panic!(
            "prefix-agnostic differential `{test_label}` failed to compile:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}\n--- source:\n{source}"
        );
    }
    drop(temp_project);
}

/// A single function `wb(parent : &mut Vector<u64>, child : &mut u64)`
/// whose body is a `WriteBack { node: Reference(parent), edge: VecIndex,
/// child }`. The child is a bare parameter (borrowed in a caller / loop
/// continuation), so `vec_index_recoverable=false` forces the VecIndex
/// Auto arm: the renderer emits `writeBackVecIndexLast`, which recovers
/// the write index from the child's LAST path edge and ignores the path
/// prefix entirely.
fn build_prefix_agnostic_writeback_program() -> Program {
    let mut prog = Program::default();
    prog.modules.insert(
        0,
        Module {
            name: "test".to_string(),
            package_name: "p".to_string(),
            address: String::new(),
            required_imports: vec![],
            is_native: false,
        },
    );
    let vec_ref = Type::MutableRef {
        inner: Box::new(Type::Vector(Box::new(Type::UInt(64)))),
        root: Box::new(Type::Vector(Box::new(Type::UInt(64)))),
    };
    let u64_ref = Type::MutableRef {
        inner: Box::new(Type::UInt(64)),
        root: Box::new(Type::UInt(64)),
    };
    let f = Function {
        module: 0,
        name: "wb".to_string(),
        signature: Signature {
            type_params: vec![],
            params: vec![
                Param {
                    name: "parent".to_string(),
                    var: VarId::from("parent"),
                    ty: vec_ref.clone(),
                },
                Param {
                    name: "child".to_string(),
                    var: VarId::from("child"),
                    ty: u64_ref,
                },
            ],
            return_type: vec_ref,
        },
        body: Block {
            stmts: vec![],
            tail: BlockTail::Value(Expr::WriteBack {
                node: BorrowNode::Reference(VarId::from("parent")),
                edge: BorrowEdge::VecIndex,
                child: VarId::from("child"),
                world: None,
            }),
        },
        kind: FunctionKind::Source,
        effects: lean_pipeline::ir::Effects::CONSERVATIVE,
        explicit_pure: false,
    };
    prog.functions.insert(0, f);
    prog
}

/// End-to-end value differential (design §5.3). The rendered `wb`
/// (VecIndex Auto path -> `writeBackVecIndexLast`) is applied to a
/// parent Mutation carrying a foreign `.vecIndex 1` PREFIX and a child
/// whose real write index is its LAST path edge (`.vecIndex 2`) under an
/// unrelated `[.vecIndex 1, .structField 7 0]` prefix. The write must
/// land at index 2 (from the child's own last edge), ignore both
/// prefixes, and leave every other slot intact: `[10,11,12,13]` becomes
/// `[10,11,99,13]`. This is a regression net for drop-writes / prefix
/// handling (at renderer-emittable shapes the old absolute scan agrees,
/// since the deepest edge is the matching kind -- the old/new
/// discriminators are the Prelude `#guard`s).
#[test]
fn rendered_prefix_agnostic_auto_writeback_value_differential() {
    let prog = build_prefix_agnostic_writeback_program();
    let appendix = r#"example :
    (p.Test.wb
        { loc := .localRoot 0, path := [.vecIndex 1], val := [10, 11, 12, 13] }
        { loc := .localRoot 0, path := [.vecIndex 1, .structField 7 0, .vecIndex 2], val := 99 }).val
      = [10, 11, 99, 13] := by rfl"#;
    compile_program_with_appendix(&prog, "prefix_agnostic_auto_wb", appendix);
}

// ---------------------------------------------------------------------------
// FvKit proof infrastructure, absorbed into `Prover.MoveAuto`.
//
// These replace the compile-time test files that used to live next to the
// tactics in the client overlays (`Proofs/FvKit/{AbortTests,AbortRealTest,
// SpecConjTests}.lean` plus the inline `section Tests` blocks of
// `Bounded.lean` / `Conj.lean` / `Mutation.lean`). Shipping them inside
// `lemmas/natives/` would recompile them in every generated client project,
// so the assertions live here instead and run against the real prelude.
// ---------------------------------------------------------------------------

#[test]
fn fvkit_bn_omega_closes_corpus_bounded_nat_shapes() {
    compile_lean_snippet_with_modules(
        "fvkit_bounded",
        r#"
import Prover.MoveAuto

set_option linter.unusedVariables false

-- ember Process.lean, copy 1/3: add-one non-overflow `.val` under a loop guard.
example (i num_requests : BoundedNat (2^64)) (h : i.val < num_requests.val) :
    (BoundedNat.add i (1 : BoundedNat (2^64))).val = i.val + 1 := by
  bn_omega

-- ember Process.lean, copy 2/3: the `i+1 ≤ num_requests` loop-invariant bump.
example (i num_requests : BoundedNat (2^64)) (h : i.val < num_requests.val) :
    BoundedNat.le (BoundedNat.add i (1 : BoundedNat (2^64))) num_requests = true := by
  bn_omega

-- ember Process.lean, copy 3/3: counter equality `total_processed+1 = i+1`.
example (i tp num_requests : BoundedNat (2^64))
    (_h : i.val < num_requests.val) (heq : tp.val = i.val) :
    BoundedNat.eq (BoundedNat.add tp (1 : BoundedNat (2^64)))
      (BoundedNat.add i (1 : BoundedNat (2^64))) = true := by
  bn_omega

-- ember Math_specs_Proofs.lean div_ceil_correct: `b > 0` positivity plumbing.
example (b : BoundedNat (2^64)) (h_pos : 0 < b.val) :
    BoundedNat.gt b (0 : BoundedNat (2^64)) = true := by
  bn_omega

-- ember div_ceil_correct, false branch: `b > 0 = false` when `b.val = 0`.
example (b : BoundedNat (2^64)) (h_zero : b.val = 0) :
    BoundedNat.gt b (0 : BoundedNat (2^64)) = false := by
  bn_omega

-- ember div_ceil_correct: `quotient ≤ max` fit check (the `h_le_bool` step).
example (quotient mx : BoundedNat (2^128)) (h : quotient.val ≤ mx.val) :
    BoundedNat.le quotient mx = true := by
  bn_omega

-- scallop Decimal from_bps_spec `hmul_val`: mul `.val` collapses under the
-- no-overflow hypothesis the caller already has in context.
example (a b : BoundedNat (2^256)) (hno : a.val * b.val < 2^256) :
    (BoundedNat.mul a b).val = a.val * b.val := by
  bn_omega

-- scallop Decimal: sub-abort discharge from a `≤` fact (the classic repair).
example (a n : BoundedNat (2^256)) (hle : n.val ≤ a.val) :
    BoundedNat.sub_aborts a n = false := by
  bn_omega

-- `bn_val` alone, at a hypothesis location, decodes the comparator.
example (a b : BoundedNat (2^64)) (h : BoundedNat.lt a b = true) : a.val < b.val := by
  bn_val at h
  exact h

-- The literal `.val` facts overlays reference by qualified name.
example : (0 : BoundedNat (2^64)).val = 0 := FvKit.bn0_val_u64
example : (1 : BoundedNat (2^64)).val = 1 := FvKit.bn1_val_u64

-- Reusable Nat.blt-vs-Int-decide bridge (scallop `Decimal_specs_lt_spec`).
example (m n : Nat) : Nat.blt m n = decide ((m : Int) < (n : Int)) :=
  FvKit.nat_blt_int_decide m n
"#,
        &["Prover.MoveAuto"],
    );
}

#[test]
fn fvkit_mut_norm_bridges_generated_borrow_records() {
    compile_lean_snippet_with_modules(
        "fvkit_mutation",
        r#"
import Prover.MoveAuto

open Prover.Mutation Prover.Mutation.Mutation

set_option linter.unusedVariables false

-- Probe: `mut_norm` is a live, non-empty normalization bundle.
example {Key T : Type} (m : Mutation Key T) (v : T) :
    (m.set v).val = v := by mut_norm

-- Shape A -- `coin_mint_aborts_no_abort_of_lte_max`'s `h_supply_no_abort_norm`:
-- the generated `borrowField` op must meet the hand-written `{ loc, path, val }`
-- record literal the downstream lemma is stated against.
structure TCap (t : Type) where
  total_supply : Nat

example {K : Type} (t : Type) (cap : Mutation K (TCap t)) :
    (borrowField cap 143 1 (fun s : TCap t => s.total_supply)) =
      { loc := cap.loc,
        path := cap.path ++ [Edge.structField 143 1],
        val := cap.val.total_supply } := by
  mut_norm

-- Same, driven from a hypothesis (the actual `simpa [borrowField] using h` move).
example {K : Type} (t : Type) (P : Mutation K Nat -> Prop)
    (cap : Mutation K (TCap t))
    (h : P (borrowField cap 143 1 (fun s : TCap t => s.total_supply))) :
    P { loc := cap.loc,
        path := cap.path ++ [Edge.structField 143 1],
        val := cap.val.total_supply } := by
  mut_norm at h
  exact h

-- Shape B -- `h_vaultSeq_generated`: the inner `(set (borrowField …) v).val`
-- collapses to `v` by `val_set`, so the generated nested write equals the clean
-- `set vault { vault.val with … }` form.
structure TVault where
  sequence_number : Nat

example {K : Type} (vault : Mutation K TVault) (sequence : Nat) :
    (set vault
        { vault.val with
          sequence_number :=
            (set
              (borrowField vault 182 17
                (fun s : TVault => s.sequence_number))
              sequence).val }) =
      vault.set { vault.val with sequence_number := sequence } := by
  mut_norm

-- Shape C -- `isSameMutation` set-invariance (cetus `isSameMutation_set_right`
-- idiom): a value-write on either side is transparent to the predicate.
example {K : Type} [BEq K] {S T : Type}
    (a : Mutation K S) (b : Mutation K T) (u : S) (v : T) :
    isSameMutation (a.set u) (b.set v) = isSameMutation a b := by
  mut_norm
"#,
        &["Prover.MoveAuto"],
    );
}

#[test]
fn fvkit_peel_conj_splits_any_association() {
    compile_lean_snippet_with_modules(
        "fvkit_conj",
        r#"
import Prover.MoveAuto

set_option linter.unusedVariables false

-- 13-conjunct Bool shape (models current-lending uo_gpwc_asserts_of_noab and the
-- scallop/ember `simp only [spec.asserts, Bool.and_eq_true]` + nested-rcases sites).
-- The chain is deliberately built with mixed association to exercise "any assoc".
theorem peel_bool13
    (a b c d e f g h i j k l m : Bool)
    (hh : (((a && b && c && d) && (e && f && g)) && ((h && i) && j && k && l && m)) = true) :
    m = true := by
  peel_conj hh
  exact h_13

theorem assemble_bool13
    (a b c d e f g h i j k l m : Bool)
    (h_1 : a = true) (h_2 : b = true) (h_3 : c = true) (h_4 : d = true)
    (h_5 : e = true) (h_6 : f = true) (h_7 : g = true) (h_8 : h = true)
    (h_9 : i = true) (h_10 : j = true) (h_11 : k = true) (h_12 : l = true)
    (h_13 : m = true) :
    (((a && b && c && d) && (e && f && g)) && ((h && i) && j && k && l && m)) = true := by
  assemble_conj

-- Mixed And / Bool shape: a Prop And chain whose leaves are Bool-equalities and a
-- raw Prop, with an embedded `&&`. Models the mixed obtain-ladders in the corpus.
theorem peel_mixed
    (p q r s : Bool) (P : Prop) (_hP : P)
    (hh : ((p && q) = true) ∧ P ∧ (r = true ∧ (s && p) = true)) :
    s = true := by
  peel_conj hh
  exact h_5

theorem peel_mixed_with
    (p q r s : Bool) (P : Prop) (_hP : P)
    (hh : ((p && q) = true) ∧ P ∧ (r = true ∧ (s && p) = true)) :
    r = true ∧ q = true := by
  peel_conj hh with ⟨⟨hp, hq⟩, hP', hr, hs, hp2⟩
  exact ⟨hr, hq⟩

theorem assemble_mixed
    (p q r s : Bool) (P : Prop)
    (h_1 : p = true) (h_2 : q = true) (hP : P) (h_4 : r = true) (h_5 : s = true) :
    ((p && q) = true) ∧ P ∧ (r = true ∧ (s && p) = true) := by
  assemble_conj
"#,
        &["Prover.MoveAuto"],
    );
}

#[test]
fn fvkit_abort_peel_walks_a_composed_aborts_chain() {
    compile_lean_snippet_with_modules(
        "fvkit_abort_peel",
        r#"
import Prover.MoveAuto

set_option linter.unusedVariables false

-- A miniature `.aborts` / `.aborts.cont_0` / `.aborts.cont_1` chain over a local
-- two-constructor abort type (mirroring `Prover.Abort.AbortResult`), unfolded up
-- front with `simp only [<def names>]` and exercised by `abort_peel`, the
-- `: callee` form, and `abort_peel_all`.
namespace FvKitAbortTests

inductive AR where
  | NoAbort
  | Aborted (c : Nat)
  deriving DecidableEq, Inhabited

opaque cA : Bool → AR
opaque cB : Bool → AR
opaque cC : Bool → AR

def chain.cont_1 (x : Bool) : AR := cC x

def chain.cont_0 (x : Bool) : AR :=
  match cB x with
  | .NoAbort => chain.cont_1 x
  | .Aborted c => .Aborted c

def chain.aborts (x : Bool) : AR :=
  match cA x with
  | .NoAbort => chain.cont_0 x
  | .Aborted c => .Aborted c

-- Single named peels; each advances `h` to the residual continuation.
theorem peel_named (x : Bool) (h : chain.aborts x = AR.NoAbort) :
    cA x = AR.NoAbort ∧ cB x = AR.NoAbort ∧ cC x = AR.NoAbort := by
  simp only [chain.aborts, chain.cont_0, chain.cont_1] at h
  abort_peel h with hA
  abort_peel h with hB
  exact ⟨hA, hB, h⟩

-- `: callee` informational form.
theorem peel_annotated (x : Bool) (h : chain.aborts x = AR.NoAbort) :
    cA x = AR.NoAbort := by
  simp only [chain.aborts, chain.cont_0, chain.cont_1] at h
  abort_peel h : cA x with hA
  exact hA

-- Bare peel (discriminant left inaccessible, recovered with rename_i).
theorem peel_bare (x : Bool) (h : chain.aborts x = AR.NoAbort) :
    cA x = AR.NoAbort := by
  simp only [chain.aborts, chain.cont_0, chain.cont_1] at h
  abort_peel h
  rename_i hA
  exact hA

-- Driver peels the whole chain down to the tail leaf.
theorem peel_all_drives (x : Bool) (h : chain.aborts x = AR.NoAbort) :
    cC x = AR.NoAbort := by
  simp only [chain.aborts, chain.cont_0, chain.cont_1] at h
  abort_peel_all h
  exact h

end FvKitAbortTests

-- Generated-shape chain: callee `match`es interleaved with the abort-guard `if`s
-- the renderer emits (the shape `FvKit/AbortRealTest.lean` exercised on the real
-- `specs.Vault_specs.calculate_amount_from_shares_spec.aborts`:
-- `match rate.aborts | if !gt | match div_ceil.aborts | if !lte | leaf`).
namespace FvKitAbortGuardTests

inductive AR where
  | NoAbort
  | Aborted (c : Nat)
  deriving DecidableEq, Inhabited

opaque rateAborts : Bool → AR
opaque divAborts : Bool → AR
opaque leafAborts : Bool → AR
opaque gtGuard : Bool → Bool
opaque lteGuard : Bool → Bool

def composed.aborts (x : Bool) : AR :=
  match rateAborts x with
  | .NoAbort =>
    if !(gtGuard x) then
      AR.Aborted 1
    else
      match divAborts x with
      | .NoAbort =>
        if !(lteGuard x) then
          AR.Aborted 2
        else
          leafAborts x
      | .Aborted c => .Aborted c
  | .Aborted c => .Aborted c

theorem real_peel_head (x : Bool) (h : composed.aborts x = AR.NoAbort) :
    rateAborts x = AR.NoAbort := by
  simp only [composed.aborts] at h
  abort_peel h with hRate
  exact hRate

theorem real_peel_all (x : Bool) (h : composed.aborts x = AR.NoAbort) :
    leafAborts x = AR.NoAbort := by
  simp only [composed.aborts] at h
  abort_peel_all h
  exact h

end FvKitAbortGuardTests
"#,
        &["Prover.MoveAuto"],
    );
}

#[test]
fn fvkit_abort_derive_extracts_callees_without_consuming() {
    compile_lean_snippet_with_modules(
        "fvkit_abort_derive",
        r#"
import Prover.MoveAuto

set_option linter.unusedVariables false

-- Dialect 2 (targeted, non-consuming): each callee's no-abort fact is re-derived
-- straight from the *raw* composed hypothesis, which stays intact for later blocks.
-- `abort_derive` discovers its unfold set automatically, so the continuation defs
-- MUST carry the generator's real naming -- `head.aborts`, `head.aborts.cont_0`,
-- `head.aborts.cont_0.cont_0` -- for the family walk to find them. The three
-- callees sit at three depths, so the tactic's *lazy* layering (add cont layers by
-- increasing depth, stop at the shallowest that closes) is exercised end to end.
namespace FvKitAbortDeriveTests

inductive AR where
  | NoAbort
  | Aborted (c : Nat)
  deriving DecidableEq, Inhabited

opaque eA : Bool → AR
opaque eB : Bool → AR
opaque eC : Bool → AR

def echain.aborts.cont_0.cont_0 (x : Bool) : AR :=
  match eC x with
  | .NoAbort => .NoAbort
  | .Aborted c => .Aborted c

def echain.aborts.cont_0 (x : Bool) : AR :=
  match eB x with
  | .NoAbort => echain.aborts.cont_0.cont_0 x
  | .Aborted c => .Aborted c

def echain.aborts (x : Bool) : AR :=
  match eA x with
  | .NoAbort => echain.aborts.cont_0 x
  | .Aborted c => .Aborted c

-- Head-level callee (depth 0): the head def alone closes it; no cont is unfolded.
theorem derive_head (x : Bool) (h : echain.aborts x = AR.NoAbort) :
    eA x = AR.NoAbort := by
  abort_derive h : eA x with hA
  exact hA

-- Depth-1 callee: depth 0 fails, one `.cont_0` layer added lazily closes it --
-- and `h` is left untouched (the derivation runs inside the isolated `have`).
theorem derive_cont0 (x : Bool) (h : echain.aborts x = AR.NoAbort) :
    eB x = AR.NoAbort := by
  abort_derive h : eA x with hA
  abort_derive h : eB x with hB
  have _keep : echain.aborts x = AR.NoAbort := h
  exact hB

-- Depth-2 callee: two `.cont_0` layers added lazily.
theorem derive_cont0_cont0 (x : Bool) (h : echain.aborts x = AR.NoAbort) :
    eC x = AR.NoAbort := by
  abort_derive h : eA x with hA
  abort_derive h : eB x with hB
  abort_derive h : eC x with hC
  exact hC

theorem derive_from_goal_head (x : Bool) (h : echain.aborts x = AR.NoAbort) :
    eA x = AR.NoAbort := by
  abort_from h

theorem derive_from_goal_cont (x : Bool) (h : echain.aborts x = AR.NoAbort) :
    eC x = AR.NoAbort := by
  abort_from h

/--
info: Try this durable proof: move_auto_pruned abort_from h
-/
#guard_msgs in
theorem discover_from_goal_cont
    (x : Bool) (h : echain.aborts x = AR.NoAbort) :
    eC x = AR.NoAbort := by
  move_auto?

-- Full chain, corpus-style: every callee derived from the same raw composed
-- hypothesis, priors accumulating, `h` never consumed.
theorem derive_chain (x : Bool) (h : echain.aborts x = AR.NoAbort) :
    eA x = AR.NoAbort ∧ eB x = AR.NoAbort ∧ eC x = AR.NoAbort := by
  abort_derive h : eA x with hA
  abort_derive h : eB x with hB
  abort_derive h : eC x with hC
  have _keep : echain.aborts x = AR.NoAbort := h
  exact ⟨hA, hB, hC⟩

-- `unfolding [...]` escape hatch: a helper `.aborts` outside the cont family.
def helperAborts (x : Bool) : AR := eA x

def hchain.aborts (x : Bool) : AR :=
  match helperAborts x with
  | .NoAbort => .NoAbort
  | .Aborted c => .Aborted c

theorem derive_with_unfolding (x : Bool) (h : hchain.aborts x = AR.NoAbort) :
    eA x = AR.NoAbort := by
  abort_derive h : eA x unfolding [helperAborts] with hA
  exact hA

theorem derive_from_goal_with_unfolding
    (x : Bool) (h : hchain.aborts x = AR.NoAbort) :
    eA x = AR.NoAbort := by
  abort_from h unfolding [helperAborts]

end FvKitAbortDeriveTests
"#,
        &["Prover.MoveAuto"],
    );
}

#[test]
fn fvkit_spec_conjuncts_names_conjuncts_across_companion_shapes() {
    compile_lean_snippet_with_modules(
        "fvkit_spec_conj",
        r##"
import Prover.MoveAuto

open FvKit.SpecConj FvKit.ScFold

set_option linter.unusedVariables false

-- Each mock reproduces the renderer's contract exactly: a parent companion `def`
-- in one of the companion shapes, the anonymous leaf defs `<parent>.c<k>`, and ONE
-- characterization `<parent>_conj`. `spec_conjuncts` then names the conjuncts, the
-- generated projection theorems are exercised, and every error path is ASSERTED.

/-! Shape 1: fused `&&` (Bool) -/

namespace Mock1

def foo.asserts (x y z : Bool) : Bool :=
  ((x && y) && z)

def foo.asserts.c1 (x y : Bool) : Bool := (x && y)
def foo.asserts.c2 (z : Bool) : Bool := z

theorem foo.asserts_conj (x y z : Bool) :
    foo.asserts x y z = ((foo.asserts.c1 x y) && (foo.asserts.c2 z)) := rfl

spec_conjuncts Mock1.foo.asserts with
  | inputs_ok => (x && y)
  | z_set     => z

example (x y z : Bool) (h : foo.asserts x y z = true) : foo.asserts.c1 x y = true :=
  foo.asserts.inputs_ok x y z h
example (x y z : Bool) (h : foo.asserts x y z = true) : z = true :=
  foo.asserts.z_set x y z h

end Mock1

/-! Shape 2: pure-Bool short-circuit `ite` (Bool) -/

namespace Mock2

def bar.asserts (c d e : Bool) : Bool :=
  let t := if c then d else false
  (e && t)

def bar.asserts.c1 (e : Bool) : Bool := e
def bar.asserts.c2 (c d : Bool) : Bool := (c && d)

theorem bar.asserts_conj (c d e : Bool) :
    bar.asserts c d e = ((bar.asserts.c1 e) && (bar.asserts.c2 c d)) := by
  cases c <;> rfl

spec_conjuncts Mock2.bar.asserts with
  | e_ok        => e
  | shortcircuit => (c && d)

example (c d e : Bool) (h : bar.asserts c d e = true) : bar.asserts.c2 c d = true :=
  bar.asserts.shortcircuit c d e h

-- `sc_fold` folds the raw short-circuit shape, after which the fused conjunct
-- (the projection's conclusion, defeq `c && d = true`) is directly available.
example (c d : Bool) (h : (if c then d else false) = true) : (c && d) = true := by
  sc_fold at h
  exact h

example (c d : Bool) : (if c then true else d) = (c || d) := by
  sc_fold

end Mock2

/-! Shape 3: world-threaded pair `ite` (Bool) -/

namespace Mock3

structure TestWorld where
  tick : Nat

def baz.asserts (a b : Bool) (world : TestWorld) : Bool :=
  let t := (if (!a) then (true, world) else (b, world)).1
  (a && t)

def baz.asserts.c1 (a : Bool) : Bool := a
def baz.asserts.c2 (a b : Bool) (_world : TestWorld) : Bool := ((!a) || b)

theorem baz.asserts_conj (a b : Bool) (world : TestWorld) :
    baz.asserts a b world = ((baz.asserts.c1 a) && (baz.asserts.c2 a b world)) := by
  cases a <;> rfl

spec_conjuncts Mock3.baz.asserts with
  | admin_ok    => a
  | guard_holds => ((!a) || b)

example (a b : Bool) (world : TestWorld) (h : baz.asserts a b world = true) :
    baz.asserts.c2 a b world = true :=
  baz.asserts.guard_holds a b world h

-- `sc_fold` folds the pair-`ite` projection shape.
example (a b : Bool) (world : TestWorld) :
    (if (!a) then (true, world) else (b, world)).1 = (if (!a) then true else b) := by
  sc_fold

example (a b : Bool) (world world' : TestWorld) :
    (if (!a) then (true, world) else (b, world')).2 = (if (!a) then world else world') := by
  sc_fold

end Mock3

/-! Shape 4: Prop `∧` (ensures / requires); leaf `c1` carries a beta-redex to
prove defeq sees through generated noise. -/

namespace Mock4

def qux.ensures (p q r : Prop) : Prop :=
  ((p ∧ q) ∧ r)

def qux.ensures.c1 (p : Prop) : Prop := (fun _ : Nat => p) 0
def qux.ensures.c2 (q : Prop) : Prop := q
def qux.ensures.c3 (r : Prop) : Prop := r

theorem qux.ensures_conj (p q r : Prop) :
    qux.ensures p q r = (((qux.ensures.c1 p) ∧ (qux.ensures.c2 q)) ∧ (qux.ensures.c3 r)) := rfl

spec_conjuncts Mock4.qux.ensures with
  | p_holds => p
  | q_holds => q
  | r_holds => r

example (p q r : Prop) (h : qux.ensures p q r) : qux.ensures.c1 p :=
  qux.ensures.p_holds p q r h
example (p q r : Prop) (h : qux.ensures p q r) : r :=
  qux.ensures.r_holds p q r h

-- Index-pinned fallback binds the same conjunct by position.
spec_conjuncts Mock4.qux.ensures with
  | 1 as first_by_index
  | _ => _
  | _ => _
example (p q r : Prop) (h : qux.ensures p q r) : qux.ensures.c1 p :=
  qux.ensures.first_by_index p q r h

-- Explicit `| _ => _` skips let a subset be named.
spec_conjuncts Mock4.qux.ensures with
  | just_r => r
  | _ => _
  | _ => _

end Mock4

/-! Shape 5: Prop `↔` companion over a coerced Bool `&&`-tree (real ensures /
requires). `spec_conjuncts` accepts the `↔` head, peels the coercion, walks the
`&&`-tree, and bridges the Prop companion hypothesis with `Iff.mp`. -/

namespace Mock5

def quux.ensures (p q r : Bool) : Prop :=
  (((p && q) && r) = true)

def quux.ensures.c1 (p : Bool) : Bool := (fun _ : Nat => p) 0
def quux.ensures.c2 (q : Bool) : Bool := q
def quux.ensures.c3 (r : Bool) : Bool := r

theorem quux.ensures_conj (p q r : Bool) :
    quux.ensures p q r ↔ ((((quux.ensures.c1 p) && (quux.ensures.c2 q)) && (quux.ensures.c3 r)) = true) := Iff.rfl

spec_conjuncts Mock5.quux.ensures with
  | p_holds => p
  | q_holds => q
  | r_holds => r

-- Projection: bare Prop hypothesis, Bool-leaf conclusion (`= true`).
example (p q r : Bool) (h : quux.ensures p q r) : quux.ensures.c1 p = true :=
  quux.ensures.p_holds p q r h
-- The conclusion is defeq the underlying Bool leaf, so `r = true` is accepted.
example (p q r : Bool) (h : quux.ensures p q r) : r = true :=
  quux.ensures.r_holds p q r h

-- Index-pinned fallback binds the same conjunct by position on the iff shape.
spec_conjuncts Mock5.quux.ensures with
  | 1 as first_by_index
  | _ => _
  | _ => _
example (p q r : Bool) (h : quux.ensures p q r) : quux.ensures.c1 p = true :=
  quux.ensures.first_by_index p q r h

end Mock5

/-! Shape 6: Prop `↔` companion over a genuine `∧`-tree (Prop leaves). -/

namespace Mock6

def corge.requires (p q r : Prop) : Prop :=
  ((p ∧ q) ∧ r)

def corge.requires.c1 (p : Prop) : Prop := p
def corge.requires.c2 (q : Prop) : Prop := q
def corge.requires.c3 (r : Prop) : Prop := r

theorem corge.requires_conj (p q r : Prop) :
    corge.requires p q r ↔ (((corge.requires.c1 p) ∧ (corge.requires.c2 q)) ∧ (corge.requires.c3 r)) := Iff.rfl

spec_conjuncts Mock6.corge.requires with
  | p_holds => p
  | q_holds => q
  | r_holds => r

example (p q r : Prop) (h : corge.requires p q r) : corge.requires.c2 q :=
  corge.requires.q_holds p q r h
example (p q r : Prop) (h : corge.requires p q r) : r :=
  corge.requires.r_holds p q r h

end Mock6

/-! Error paths (each ASSERTED with `#guard_msgs`) -/

-- Unbound conjunct: fewer names than conjuncts, no skip -> error lists index + body.
/-- error: spec_conjuncts: 1 conjunct(s) unbound (add a naming entry or `| _ => _`):
  #2: z -/
#guard_msgs in
spec_conjuncts Mock1.foo.asserts with
  | inputs_ok => (x && y)

-- Ambiguous pattern: two identical conjuncts, one pattern matches both.
namespace MockAmb
def dup.asserts (x : Bool) : Bool := (x && x)
def dup.asserts.c1 (x : Bool) : Bool := x
def dup.asserts.c2 (x : Bool) : Bool := x
theorem dup.asserts_conj (x : Bool) :
    dup.asserts x = ((dup.asserts.c1 x) && (dup.asserts.c2 x)) := rfl
end MockAmb

/-- error: spec_conjuncts: pattern for `both` is ambiguous (matches conjuncts [1, 2]) -/
#guard_msgs in
spec_conjuncts MockAmb.dup.asserts with
  | both => x
  | _ => _

-- Wrong pattern: a pattern that is defeq to no conjunct.
/-- error: spec_conjuncts: pattern for `wrong` matched no conjunct -/
#guard_msgs in
spec_conjuncts Mock1.foo.asserts with
  | inputs_ok => (x && y)
  | wrong     => (z && z)

-- Iff shape, unbound conjunct: the coerced-Bool leaf is unfolded in the listing.
/-- error: spec_conjuncts: 1 conjunct(s) unbound (add a naming entry or `| _ => _`):
  #3: r -/
#guard_msgs in
spec_conjuncts Mock5.quux.ensures with
  | p_holds => p
  | q_holds => q
"##,
        &["Prover.MoveAuto"],
    );
}

// ---------------------------------------------------------------------------
// Import neutrality of `Prover.MoveAuto`.
//
// `Prover.MoveAuto` is the single overlay-facing import for this layer, so it
// must not change how anything else in the importing file parses or elaborates.
// Its `Auto.Tactic` dependency breaks elaboration on its own: lean-auto ships instances
// that outrank core's on purely core types, and generated Move models define
// `abbrev Integer := Int`, so `==` on `Integer` silently re-elaborates against a
// different instance than the generated module used. `Prover.MoveAuto` demotes
// those instances. Its syntax must also not reserve common binder names such as
// `as`, `solver`, `cases`, `unfolding`, or `spec_conjuncts`; these tests are the
// guard.
// ---------------------------------------------------------------------------

#[test]
fn move_auto_import_is_elaboration_neutral() {
    compile_lean_snippet_with_modules(
        "move_auto_elaboration_neutral",
        r##"
import Prover.MoveAuto

set_option linter.unusedVariables false

def importNeutralBinder : List Nat → Nat
  | [] => 0
  | _ :: as => as.length

def importNeutralOptionBinders
    (budget facts unfold defeq only effects solver simp rung omega grind aesop z3
      profile rules cases guards unfolding spec_conjuncts : Nat) : Nat :=
  budget + facts + unfold + defeq + only + effects + solver + simp + rung + omega +
    grind + aesop + z3 + profile + rules + cases + guards + unfolding + spec_conjuncts

open Lean Elab Command Meta in
/-- Synthesize `ty` and fail unless the winning instance is exactly `expected`. -/
elab "#assert_inst " ty:term " => " expected:ident : command =>
  liftTermElabM do
    let tyE ← instantiateMVars (← Lean.Elab.Term.elabTerm ty none)
    let want ← realizeGlobalConstNoOverload expected
    match ← trySynthInstance tyE with
    | .some inst =>
      let some head := inst.getAppFn.constName?
        | throwError "instance for {tyE} has no constant head: {inst}"
      unless head == want do
        throwError "instance for {tyE} resolved to `{head}`, expected `{want}`"
    | _ => throwError "no instance for {tyE}"

-- The two classes lean-auto shadows on `Int`. `BEq Int` is the one that broke
-- scallop's `simp [BEq.beq]` / `Eq.mp _ rfl` steps and ember's `spec_conjuncts`
-- pattern binding; `LawfulBEq Int` drags it back in if left at default priority.
#assert_inst (BEq Int) => instBEqOfDecidableEq
#assert_inst (LawfulBEq Int) => Int.instLawfulBEq

-- The `Unit ⊕ σ` shadow, demoted so neutrality does not rest on Move models
-- happening never to use `Sum`.
#assert_inst (BEq (Unit ⊕ Nat)) => Sum.instBEq

-- Neighbours that must be unchanged.
#assert_inst (BEq Nat) => instBEqOfDecidableEq
#assert_inst (BEq Bool) => instBEqOfDecidableEq
#assert_inst (BEq String) => instBEqOfDecidableEq
#assert_inst (BEq (List Nat)) => List.instBEq
#assert_inst (BEq (Option Nat)) => Option.instBEq
#assert_inst (BEq (Nat × Nat)) => instBEqProd
#assert_inst (LawfulBEq Nat) => Nat.instLawfulBEq
#assert_inst (DecidableEq Int) => Int.instDecidableEq
#assert_inst (Hashable Int) => instHashableInt
#assert_inst (Ord Int) => instOrdInt
#assert_inst (LT Int) => Int.instLTInt
#assert_inst (LE Int) => Int.instLEInt
#assert_inst (Inhabited Int) => Int.instInhabited

-- Term-level restatement: `==` on `Int` must still mean core's decidable
-- equality, not `Auto.Int.beq`.
example (p q : Int) : (p == q) = decide (p = q) := rfl

-- Change detector. Every instance from the automation dependencies whose type
-- mentions no constant of their own is a candidate shadow on a core type. The
-- set is pinned: when lean-auto is revendored and this list changes, review the
-- newcomers and demote any that compete with a core instance (see the
-- `attribute [instance low]` block at the top of `Prover/MoveAuto.lean`).
open Lean Elab Command Meta in
run_cmd liftTermElabM do
  let env ← getEnv
  let roots : List Name := [`Auto, `Aesop, `Batteries]
  let expected : Array Name :=
    #[`Auto.SMT.instBEqLamAtomic, `Auto.SMT.instHashableLamAtomic,
      `Auto.SMT.instInhabitedLamAtomic, `Auto.SMT.instToStringLamAtomic,
      `Auto.instBEqInt_auto, `Auto.instBEqSumUnit_auto,
      `Auto.instHashableSumUnit_auto,
      `Auto.instToExprBinderInfo_auto, `Auto.instToExprExpr_auto,
      `Auto.instToExprFVarId_auto, `Auto.instToExprFilePath_auto,
      `Auto.instToExprInt_auto, `Auto.instToExprLevelMVarId_auto,
      `Auto.instToExprLevel_auto, `Auto.instToExprLiteral_auto,
      `Auto.instToExprMData_auto, `Auto.instToExprMVarId_auto,
      `Auto.instToExprPreresolved_auto, `Auto.instToExprRaw_auto,
      `Auto.instToExprRaw_auto_1, `Auto.instToExprSourceInfo_auto,
      `Auto.instToExprSyntax_auto]
  let mut found : Array Name := #[]
  for (n, _) in (Lean.Meta.instanceExtension.getState env).instanceNames.toList do
    if roots.contains n.getRoot then
      let ci ← getConstInfo n
      unless ci.type.getUsedConstants.any (fun c => roots.contains c.getRoot) do
        found := found.push n
  let missing := expected.filter (fun n => !found.contains n)
  let extra := found.filter (fun n => !expected.contains n)
  unless missing.isEmpty && extra.isEmpty do
    throwError "automation-dependency instances stated over core types changed\n  \
      new: {extra}\n  gone: {missing}"
"##,
        &["Prover.MoveAuto"],
    );
}

#[test]
fn move_auto_import_preserves_corpus_bequal_int_proof_shapes() {
    compile_lean_snippet_with_modules(
        "move_auto_bequal_int_shapes",
        r#"
import Prover.MoveAuto
import Prover.IntConjFixture

set_option linter.unusedVariables false

-- Generated-module shape: `MoveStdlib/IntegerNatives.lean` models the spec-only
-- `std::integer::Integer` as Lean `Int`, and struct models derive `DecidableEq`.
namespace Integer
abbrev Integer := Int
end Integer

namespace Q_wad
structure Q_wad where
  val : _root_.Integer.Integer
deriving DecidableEq
end Q_wad

-- scallop `Decimal_specs_{add,sub}_spec` verbatim: the derived-BEq bridge. With
-- the shadow in place `simp [BEq.beq]` stalls on
-- `decide (p = q) = Auto.Int.beq p q`.
theorem qwad_beq (p q : _root_.Integer.Integer) :
    ((_root_.Q_wad.Q_wad.mk p) == (_root_.Q_wad.Q_wad.mk q)) = (p == q) := by
  simp [BEq.beq]

-- The same mismatch in its smallest form. `Eq.mp _ rfl` connectives like
-- scallop `Borrow_dynamics_specs_Proofs:397` / `Reserve_specs_Proofs:2679` fail
-- as an application type mismatch precisely because `==` on `Integer` stops
-- being core's `decide (_ = _)`.
theorem wad_beq_decide (p q : _root_.Integer.Integer) :
    (p == q) = decide (p = q) := rfl

-- ember `Proofs/SpecNames/Vault_specs.lean`, reproduced across the real module
-- boundary: `Prover.IntConjFixture` is a generated-shape companion compiled
-- WITHOUT the automation layer, and `spec_conjuncts` binds the patterns written
-- HERE to its leaves by `isDefEq`. With the shadow in place every `==` pattern
-- reports "matched no conjunct".
spec_conjuncts IntConjFixture.guard.asserts with
  | values_agree => (a == b)
  | value_refl   => (a == a)

example (a b : IntFixture.Integer) (h : IntConjFixture.guard.asserts a b = true) :
    IntConjFixture.guard.asserts.c1 a b = true :=
  IntConjFixture.guard.asserts.values_agree a b h

-- A `move_auto` leaf keeps working in the same file.
example (n k : Nat) (h : n + 1 < k) : n < k := by
  move_auto (solver := omega)
"#,
        &["Prover.MoveAuto", "Prover.IntConjFixture"],
    );
}
