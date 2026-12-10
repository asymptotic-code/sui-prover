//! Tests for sub-pass 2d (`eval_dce`).

use super::fixtures::*;
use crate::ir::{AbortBit, DetBit, Effects, Expr, MutLevel, Stmt, Type};
use crate::stage_06_let_inline::eval_dce::eval_dce_once;

#[test]
fn eval_const_dropped() {
    let mut body = block_value(vec![Stmt::Eval(u64_const(5))], u64_const(0));
    let p = empty_program();
    let changed = eval_dce_once(&mut body, &p);
    assert!(changed);
    assert_eq!(body.stmts.len(), 0);
}

#[test]
fn eval_pure_total_call_dropped() {
    let callee = stub_callee("pure", Effects::PURE, Type::Unit);
    let p = program_with(vec![(7, callee)]);
    let mut body = block_value(vec![Stmt::Eval(call(7, vec![]))], u64_const(0));
    let changed = eval_dce_once(&mut body, &p);
    assert!(changed);
    assert_eq!(body.stmts.len(), 0);
}

#[test]
fn eval_pure_partial_call_kept() {
    let callee = stub_callee(
        "partial",
        Effects {
            aborts: AbortBit::Partial,
            det: DetBit::Det,
            mutation: MutLevel::NoMut,
            world_writes: false,
        },
        Type::Unit,
    );
    let p = program_with(vec![(7, callee)]);
    let mut body = block_value(vec![Stmt::Eval(call(7, vec![]))], u64_const(0));
    let changed = eval_dce_once(&mut body, &p);
    assert!(!changed);
    assert_eq!(body.stmts.len(), 1);
}

#[test]
fn eval_impure_call_kept() {
    let callee = stub_callee("imp", Effects::CONSERVATIVE, Type::Unit);
    let p = program_with(vec![(7, callee)]);
    let mut body = block_value(vec![Stmt::Eval(call(7, vec![]))], u64_const(0));
    let changed = eval_dce_once(&mut body, &p);
    assert!(!changed);
    assert_eq!(body.stmts.len(), 1);
}

#[test]
fn eval_arithmetic_kept() {
    // BinOp::Add on UInt is partial -- the Eval is retained.
    let mut body = block_value(
        vec![Stmt::Eval(add(u64_const(1), u64_const(2)))],
        u64_const(0),
    );
    let p = empty_program();
    let changed = eval_dce_once(&mut body, &p);
    assert!(!changed);
    assert_eq!(body.stmts.len(), 1);
}

#[test]
fn multiple_pure_evals_all_dropped() {
    let mut body = block_value(
        vec![
            Stmt::Eval(u64_const(1)),
            Stmt::Eval(var("x")),
            Stmt::Eval(Expr::Unit),
        ],
        u64_const(0),
    );
    let p = empty_program();
    let changed = eval_dce_once(&mut body, &p);
    assert!(changed);
    assert_eq!(body.stmts.len(), 0);
}

#[test]
fn descends_into_if_arm() {
    let then_b = block_value(vec![Stmt::Eval(u64_const(1))], u64_const(0));
    let else_b = block_value(vec![], u64_const(0));
    let mut body = block_value(vec![], if_expr(var("c"), then_b, else_b));
    let p = empty_program();
    let changed = eval_dce_once(&mut body, &p);
    assert!(changed);
}

fn borrow(step: crate::ir::path::PathStep, base: Expr) -> Expr {
    Expr::Borrow {
        step,
        base: Box::new(base),
    }
}

fn variant_field(field_index: usize) -> crate::ir::path::PathStep {
    crate::ir::path::PathStep::VariantField {
        struct_id: 7,
        variant: 0,
        field_index,
    }
}

/// Shape of `coin_registry::is_regulated.aborts` after stage 7: a by-ref
/// enum match whose payload borrows are never read. Its arms are droppable,
/// so the whole match is dropped in one pass.
#[test]
fn dead_variant_field_borrows_in_eval_match_are_dropped() {
    use crate::ir::MatchArm;
    let arm_regulated = block_value(
        vec![
            Stmt::Eval(borrow(variant_field(0), var("state"))),
            Stmt::Eval(borrow(variant_field(1), var("state"))),
        ],
        bool_const(true),
    );
    let arm_unregulated = block_value(vec![], bool_const(false));
    let mut body = block_value(
        vec![Stmt::Eval(Expr::Match {
            struct_id: 7,
            selector: Box::new(var("state")),
            cases: vec![
                MatchArm {
                    variant: 0,
                    bindings: vec![vid("a"), vid("b")],
                    body: Box::new(arm_regulated),
                },
                MatchArm {
                    variant: 1,
                    bindings: vec![],
                    body: Box::new(arm_unregulated),
                },
            ],
        })],
        Expr::Unit,
    );
    let p = empty_program();
    assert!(eval_dce_once(&mut body, &p));
    assert!(
        body.stmts.is_empty(),
        "dead match must be dropped: {body:?}"
    );
}

#[test]
fn dead_struct_field_borrow_is_dropped() {
    let step = crate::ir::path::PathStep::Field {
        struct_id: 7,
        field_index: 0,
    };
    let mut body = block_value(vec![Stmt::Eval(borrow(step, var("s")))], u64_const(0));
    let p = empty_program();
    assert!(eval_dce_once(&mut body, &p));
    assert!(body.stmts.is_empty());
}

/// A vector-index borrow can abort out of bounds: never dropped.
#[test]
fn dead_vec_index_borrow_is_kept() {
    let step = crate::ir::path::PathStep::VecIndex(Box::new(u64_const(3)));
    let mut body = block_value(vec![Stmt::Eval(borrow(step, var("v")))], u64_const(0));
    let p = empty_program();
    assert!(!eval_dce_once(&mut body, &p));
    assert_eq!(body.stmts.len(), 1);
}

/// A field borrow over a partial base keeps the base's abort.
#[test]
fn dead_field_borrow_over_partial_base_is_kept() {
    let mut body = block_value(
        vec![Stmt::Eval(borrow(
            variant_field(0),
            add(u64_const(1), u64_const(2)),
        ))],
        u64_const(0),
    );
    let p = empty_program();
    assert!(!eval_dce_once(&mut body, &p));
    assert_eq!(body.stmts.len(), 1);
}

/// Inlining stays strict: a borrow names a reference writebacks may target.
#[test]
fn field_borrow_is_not_pure_total_for_inlining() {
    use crate::stage_06_let_inline::effects_predicate::{is_eval_dce_droppable, is_pure_total};
    let e = borrow(variant_field(0), var("s"));
    let p = empty_program();
    assert!(is_eval_dce_droppable(&e, &p));
    assert!(!is_pure_total(&e, &p));
}
