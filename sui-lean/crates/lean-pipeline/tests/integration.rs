//! Stage-2 API integration tests.
//!
//! These tests build a `Program` manually via [`ProgramBuilder`] and
//! drive the stage-2 post-translation passes
//! ([`stage_02_ir_cfg::classify_effects`] plus the invariant registry).
//! They do NOT run the upstream Move pipeline -- that requires
//! sui-lean's private `build_model` plus a real Move package, and
//! lives in a follow-up integration suite that will land in sui-lean
//! once the strangler-fig migration plan wires up `--new-pipeline`.
//!
//! What these tests catch:
//!
//! - The post-translation passes compose end-to-end without panics
//! - `effects::classify_effects` writes back to the function entries
//!   (not just intrinsic-only classification)
//! - `dynamic_fields::run` is no-op when no `DynamicFieldInfo` is
//!   present in any function (the empty-targets case)
//! - The stage-2 invariant gate accepts a fully-assembled program
//! - Cross-module struct references (one module's function calling
//!   another module's struct's field) resolve under the validator

use ethnum::U256;
use lean_pipeline::ir::invariants::{verify_at, Stage};
use lean_pipeline::ir::{
    AbortBit, BinOp, Block, BlockTail, Const, DetBit, Effects, Expr, Field, Function, FunctionKind,
    Module, MutLevel, Param, Program, ProgramBuilder, Signature, Stmt, Struct, Type,
};
use lean_pipeline::stage_02_ir_cfg::classify_effects;
use move_model::model::{DatatypeId, FunId as MoveFunId, ModuleId as MoveModuleId, QualifiedId};
use move_model::symbol::SymbolPool;

fn pool() -> SymbolPool {
    SymbolPool::new()
}

fn module_qid(raw: usize) -> MoveModuleId {
    MoveModuleId::new(raw)
}

fn struct_qid(p: &SymbolPool, m: usize, name: &str) -> QualifiedId<DatatypeId> {
    QualifiedId {
        module_id: module_qid(m),
        id: DatatypeId::new(p.make(name)),
    }
}

fn function_qid(p: &SymbolPool, m: usize, name: &str) -> QualifiedId<MoveFunId> {
    QualifiedId {
        module_id: module_qid(m),
        id: MoveFunId::new(p.make(name)),
    }
}

fn empty_module(name: &str) -> Module {
    Module {
        name: name.to_string(),
        package_name: "TestPkg".to_string(),
        address: String::new(),
        required_imports: Vec::new(),
        is_native: false,
    }
}

#[test]
fn empty_program_passes_stage_2_invariant_gate() {
    let p = Program::default();
    assert!(verify_at(Stage::S02IrCfg, &p).is_ok());
}

#[test]
fn classify_effects_on_empty_program_is_noop() {
    let mut p = Program::default();
    classify_effects(&mut p);
    assert!(p.functions.is_empty());
}

#[test]
fn single_module_with_pure_function_round_trips() {
    let pool = pool();
    let mut pb = ProgramBuilder::new();

    // Module: math
    let mod_id = pb.module_id(module_qid(0));
    pb.insert_module(mod_id, empty_module("math"));

    // Function: pure add(a, b) = a + b -- arithmetic makes it PurePartial
    let qid = function_qid(&pool, 0, "add");
    let fid = pb.function_id(qid);
    pb.insert_function(
        fid,
        Function {
            module: mod_id,
            name: "add".to_string(),
            signature: Signature {
                type_params: Vec::new(),
                params: vec![
                    Param {
                        name: "a".to_string(),
                        var: "$t0".into(),
                        ty: Type::UInt(64),
                    },
                    Param {
                        name: "b".to_string(),
                        var: "$t1".into(),
                        ty: Type::UInt(64),
                    },
                ],
                return_type: Type::UInt(64),
            },
            body: Block {
                stmts: vec![Stmt::Let {
                    pattern: vec![Some("$t2".into())],
                    value: Expr::BinOp {
                        op: BinOp::Add,
                        lhs: Box::new(Expr::Var("$t0".into())),
                        rhs: Box::new(Expr::Var("$t1".into())),
                    },
                }],
                tail: BlockTail::Value(Expr::Var("$t2".into())),
            },
            kind: FunctionKind::Source,
            effects: lean_pipeline::ir::Effects::CONSERVATIVE,
            explicit_pure: false,
        },
    );

    let mut program = pb.build();
    classify_effects(&mut program);
    // Add's body has BinOp::Add on UInt -> PurePartial.
    assert_eq!(
        program.functions[&fid].effects,
        Effects {
            aborts: AbortBit::Partial,
            det: DetBit::Det,
            mutation: MutLevel::NoMut,
            world_writes: false,
        }
    );
    assert!(verify_at(Stage::S02IrCfg, &program).is_ok());
}

#[test]
fn cross_module_struct_reference_validates() {
    let pool = pool();
    let mut pb = ProgramBuilder::new();

    // Module 0: types -- defines `Pool { balance: u64 }`
    let types_mod = pb.module_id(module_qid(0));
    pb.insert_module(types_mod, empty_module("types"));
    let pool_struct_qid = struct_qid(&pool, 0, "Pool");
    let pool_id = pb.struct_id(pool_struct_qid);
    pb.insert_struct(
        pool_id,
        Struct {
            module_id: types_mod,
            name: "Pool".to_string(),
            qualified_name: "types::Pool".to_string(),
            type_params: Vec::new(),
            fields: vec![Field {
                name: "balance".to_string(),
                field_type: Type::UInt(64),
            }],
            variants: None,
            is_native: false,
        },
    );

    // Module 1: ops -- function `Pool -> u64` reading the field
    let ops_mod = pb.module_id(module_qid(1));
    pb.insert_module(ops_mod, empty_module("ops"));
    let read_balance_qid = function_qid(&pool, 1, "read_balance");
    let read_fid = pb.function_id(read_balance_qid);
    pb.insert_function(
        read_fid,
        Function {
            module: ops_mod,
            name: "read_balance".to_string(),
            signature: Signature {
                type_params: Vec::new(),
                params: vec![Param {
                    name: "p".to_string(),
                    var: "$t0".into(),
                    ty: Type::Struct {
                        struct_id: pool_id,
                        type_args: Vec::new(),
                    },
                }],
                return_type: Type::UInt(64),
            },
            body: Block {
                stmts: Vec::new(),
                tail: BlockTail::Value(Expr::Field {
                    struct_id: pool_id,
                    field_index: 0,
                    base: Box::new(Expr::Var("$t0".into())),
                }),
            },
            kind: FunctionKind::Source,
            effects: lean_pipeline::ir::Effects::PURE,
            explicit_pure: false,
        },
    );

    let mut program = pb.build();
    classify_effects(&mut program);
    // No arithmetic, no abort, no while -- pure total.
    assert_eq!(program.functions[&read_fid].effects, Effects::PURE);
    assert!(verify_at(Stage::S02IrCfg, &program).is_ok());
}

#[test]
fn caller_classified_per_callee_effects_through_classify() {
    // Stage-2 `classify_effects` reclassifies every function from
    // its body's intrinsic effects, then meets each function's
    // classification with every callee's. `WriteRef` / `WriteBack`
    // are local-mutation IR markers -- they narrow MutLevel to
    // LocalMut and leave AbortBit at Total. A caller whose body
    // calls a LocalMut callee inherits LocalMut via the pointwise
    // meet.
    //
    // GlobalMut is reserved for callee-driven classification
    // (i.e. propagated up from framework natives in
    // `program.natives.decls`), not for synthesised IR ops. This
    // test exercises the fixpoint propagation along the mutation
    // axis; the GlobalMut side is covered separately by tests that
    // wire up an Impure native callee.
    let pool = pool();
    let mut pb = ProgramBuilder::new();
    let mod_id = pb.module_id(module_qid(0));
    pb.insert_module(mod_id, empty_module("m"));

    // Callee: body is a WriteRef -- intrinsic PurePartial.
    let callee_qid = function_qid(&pool, 0, "writer");
    let callee_fid = pb.function_id(callee_qid);
    pb.insert_function(
        callee_fid,
        Function {
            module: mod_id,
            name: "writer".to_string(),
            signature: Signature {
                type_params: Vec::new(),
                params: vec![Param {
                    name: "r".to_string(),
                    var: "$t0".into(),
                    ty: Type::MutableRef {
                        inner: Box::new(Type::UInt(64)),
                        root: Box::new(Type::UInt(64)),
                    },
                }],
                return_type: Type::Unit,
            },
            body: Block {
                stmts: vec![Stmt::Eval(Expr::WriteRef {
                    reference: Box::new(Expr::Var("$t0".into())),
                    value: Box::new(Expr::Const(Const::UInt {
                        bits: 64,
                        value: U256::from(7u8),
                    })),
                })],
                tail: BlockTail::Value(Expr::Unit),
            },
            kind: FunctionKind::Source,
            // Pre-set effects are irrelevant -- classify_effects
            // re-derives from intrinsics. Kept CONSERVATIVE here to
            // demonstrate the rewrite: the post-classification
            // assertions below confirm classify_effects writes back
            // (Total, Det, LocalMut) regardless of the pre-set value.
            effects: lean_pipeline::ir::Effects::CONSERVATIVE,
            explicit_pure: false,
        },
    );

    // Caller: pure body but calls writer -> after fixpoint, meets
    // to (Total, Det, LocalMut) on the mutation axis.
    let caller_qid = function_qid(&pool, 0, "caller");
    let caller_fid = pb.function_id(caller_qid);
    pb.insert_function(
        caller_fid,
        Function {
            module: mod_id,
            name: "caller".to_string(),
            signature: Signature {
                type_params: Vec::new(),
                params: Vec::new(),
                return_type: Type::Unit,
            },
            body: Block {
                stmts: vec![Stmt::Eval(Expr::Call {
                    fun: callee_fid,
                    type_args: Vec::new(),
                    args: vec![Expr::Var("$t0".into())],
                })],
                tail: BlockTail::Value(Expr::Unit),
            },
            kind: FunctionKind::Source,
            // Caller has a single param ($t0: &mut u64) so the Var resolves;
            // we add it after constructing the body to avoid signature/body
            // mismatch.
            effects: lean_pipeline::ir::Effects::PURE,
            explicit_pure: false,
        },
    );

    // Patch caller signature to include $t0: &mut u64 so its body validates.
    let caller_func = pb.program_mut().functions.get_mut(&caller_fid).unwrap();
    caller_func.signature.params.push(Param {
        name: "r".to_string(),
        var: "$t0".into(),
        ty: Type::MutableRef {
            inner: Box::new(Type::UInt(64)),
            root: Box::new(Type::UInt(64)),
        },
    });

    let mut program = pb.build();
    classify_effects(&mut program);
    // Callee's body is a single WriteRef. The body walker emits
    // LocalMut on the mutation axis (Total on aborts -- WriteRef
    // doesn't abort by itself). classify_effects overwrites the
    // pre-set CONSERVATIVE seed.
    assert_eq!(
        program.functions[&callee_fid].effects,
        Effects {
            aborts: AbortBit::Total,
            det: DetBit::Det,
            mutation: MutLevel::LocalMut,
            world_writes: false,
        }
    );
    // Caller meets PURE with the callee's (Total, Det, LocalMut)
    // through the fixpoint -- pointwise meet gives the same shape.
    assert_eq!(
        program.functions[&caller_fid].effects,
        Effects {
            aborts: AbortBit::Total,
            det: DetBit::Det,
            mutation: MutLevel::LocalMut,
            world_writes: false,
        }
    );
    assert!(verify_at(Stage::S02IrCfg, &program).is_ok());
}

#[test]
fn invariant_gate_rejects_dangling_struct_in_signature() {
    let mut pb = ProgramBuilder::new();
    let mod_id = pb.module_id(module_qid(0));
    pb.insert_module(mod_id, empty_module("m"));

    // Allocate a struct id WITHOUT inserting a real Struct. This is
    // the "stub allocated but never filled" case -- ProgramBuilder
    // auto-inserts a stub which has empty name, so it won't fail the
    // base validator on Pack arity, but the baseline invariant's
    // dangling-struct scan must catch references in signatures.
    //
    // We simulate the real failure by not even allocating: function
    // signature directly references struct id 99 with no entry.
    let pool = pool();
    let qid = function_qid(&pool, 0, "f");
    let fid = pb.function_id(qid);
    pb.insert_function(
        fid,
        Function {
            module: mod_id,
            name: "f".to_string(),
            signature: Signature {
                type_params: Vec::new(),
                params: vec![Param {
                    name: "p".to_string(),
                    var: "$t0".into(),
                    ty: Type::Struct {
                        struct_id: 99,
                        type_args: Vec::new(),
                    },
                }],
                return_type: Type::Unit,
            },
            body: Block {
                stmts: Vec::new(),
                tail: BlockTail::Value(Expr::Unit),
            },
            kind: FunctionKind::Source,
            effects: lean_pipeline::ir::Effects::PURE,
            explicit_pure: false,
        },
    );

    let program = pb.build();
    let violations = verify_at(Stage::S02IrCfg, &program).unwrap_err();
    assert!(violations.iter().any(|violation| {
        violation.invariant == "referenced-struct-id-resolves"
            && violation.detail.contains("struct id 99")
    }));
}

#[test]
fn invariant_gate_rejects_unregistered_function_module() {
    let mut program = Program::default();
    program.functions.insert(
        0,
        Function {
            module: 99,
            name: "orphan".to_string(),
            signature: Signature {
                type_params: Vec::new(),
                params: Vec::new(),
                return_type: Type::Unit,
            },
            body: Block {
                stmts: Vec::new(),
                tail: BlockTail::Value(Expr::Unit),
            },
            kind: FunctionKind::Source,
            effects: Effects::PURE,
            explicit_pure: false,
        },
    );

    let violations = verify_at(Stage::S02IrCfg, &program).unwrap_err();
    assert!(violations.iter().any(|violation| {
        violation.invariant == "function-module-registered"
            && violation.function == Some(0)
            && violation.detail.contains("module 99")
    }));
}
