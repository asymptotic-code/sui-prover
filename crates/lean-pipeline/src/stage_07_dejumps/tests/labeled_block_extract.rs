//! Tests for `stage_07_dejumps::labeled_block_extract::run()`.
//!
//! Covers both labeled-block dispositions:
//!  - inlinable (degenerate, no `ReturnFromBlock`) -> stmts hoisted,
//!    no helper, and the inner bindings stay typeable for following
//!    statements.
//!  - non-inlinable (a nested `ReturnFromBlock` reaches the label) ->
//!    extracted into a `<parent>.labeled_N` helper that returns what each
//!    exit carries, with the names the statement binds kept as they are.

use crate::ir::{
    Block, BlockTail, Const, Effects, Expr, Function, FunctionKind, MatchArm, Module, Param,
    Program, Signature, SpecKind, Stmt, Type, VarId,
};
use ethnum::U256;

use crate::stage_07_dejumps::labeled_block_extract;
use crate::stage_07_dejumps::option_aborts::{
    ensure_aborts_types, OPTION_NONE_TAG, OPTION_SOME_TAG,
};

fn lit_u64(n: u64) -> Expr {
    Expr::Const(Const::UInt {
        bits: 64,
        value: U256::from(n),
    })
}

fn vid(s: &str) -> VarId {
    VarId::from(s)
}

/// A single `Source` function `f(x: u64) -> u64` with the given body.
fn one_fn_program(body: Block) -> Program {
    let f = Function {
        module: 0,
        name: "f".to_string(),
        signature: Signature {
            type_params: Vec::new(),
            params: vec![Param {
                name: "x".to_string(),
                var: vid("x"),
                ty: Type::UInt(64),
            }],
            return_type: Type::UInt(64),
        },
        body,
        kind: FunctionKind::Source,
        effects: Effects::CONSERVATIVE,
        explicit_pure: false,
    };
    let mut p = Program::default();
    p.modules.insert(
        0,
        Module {
            name: "m".to_string(),
            package_name: "p".to_string(),
            address: String::new(),
            required_imports: Vec::new(),
            is_native: false,
        },
    );
    p.functions.insert(0, f);
    p
}

fn labeled_helper(p: &Program) -> Option<(usize, &Function)> {
    p.functions
        .iter()
        .find(|(_, f)| f.name.starts_with("f.labeled_"))
        .map(|(id, f)| (*id, f))
}

#[test]
fn inlinable_block_inner_binding_typeable_for_following_let() {
    // Degenerate (no ReturnFromBlock) labeled block binds `y`, which a
    // FOLLOWING top-level `let c = y` consumes. Inlining hoists `let y`
    // ahead of the copy, so `y` must be in scope when the copy is
    // typed. (Regression guard for the single-pass scope build, which
    // asserts every let value is typeable.)
    let lb_body = Block {
        stmts: vec![Stmt::Let {
            pattern: vec![Some(vid("y"))],
            value: lit_u64(7),
        }],
        tail: BlockTail::Value(Expr::Unit),
    };
    let f_body = Block {
        stmts: vec![
            Stmt::Eval(Expr::LabeledBlock {
                body: Box::new(lb_body),
                result_ty: Type::Unit,
            }),
            Stmt::Let {
                pattern: vec![Some(vid("c"))],
                value: Expr::Var(vid("y")),
            },
        ],
        tail: BlockTail::Value(Expr::Var(vid("c"))),
    };
    let mut p = one_fn_program(f_body);

    labeled_block_extract::run(&mut p).expect("run");

    // No helper: the block was inlined, not extracted.
    assert!(
        labeled_helper(&p).is_none(),
        "inlinable block must not spawn a helper"
    );
    let stmts = &p.functions[&0].body.stmts;
    // `let y` is hoisted ahead of `let c = y`.
    assert!(
        matches!(&stmts[0], Stmt::Let { pattern, .. } if pattern == &vec![Some(vid("y"))]),
        "expected hoisted `let y`, got {:?}",
        stmts[0]
    );
    assert!(
        matches!(&stmts[1], Stmt::Let { pattern, value }
            if pattern == &vec![Some(vid("c"))] && matches!(value, Expr::Var(v) if *v == vid("y"))),
        "expected `let c = y` preserved, got {:?}",
        stmts[1]
    );
    // No labeled block survives.
    assert!(
        !stmts
            .iter()
            .any(|s| matches!(s, Stmt::Eval(Expr::LabeledBlock { .. }))),
        "no LabeledBlock should remain"
    );
}

#[test]
fn non_inlinable_block_becomes_a_call_returning_what_each_exit_carries() {
    // let (r, y) = 'l: { if true { let seen = 5; return 'l (1, x) }; let z = 2; (0, z) };
    // let c = y; c
    let carry = |r: u64, y: &str| Expr::Tuple(vec![lit_u64(r), Expr::Var(vid(y))]);
    let early = Expr::Const(Const::Bool(true));
    let lb_body = Block {
        stmts: vec![
            Stmt::Eval(Expr::If {
                cond: Box::new(early),
                then_branch: Box::new(Block {
                    // Bound last before the exit, and none of its business.
                    stmts: vec![Stmt::Let {
                        pattern: vec![Some(vid("seen"))],
                        value: lit_u64(5),
                    }],
                    tail: BlockTail::ReturnFromBlock {
                        level: 0,
                        value: Box::new(carry(1, "x")),
                    },
                }),
                else_branch: Box::new(Block {
                    stmts: vec![],
                    tail: BlockTail::Value(Expr::Unit),
                }),
            }),
            Stmt::Let {
                pattern: vec![Some(vid("z"))],
                value: lit_u64(2),
            },
        ],
        tail: BlockTail::Value(carry(0, "z")),
    };
    let pair = Type::Tuple(vec![Type::UInt(64), Type::UInt(64)]);
    let bound = vec![Some(vid("r")), Some(vid("y"))];
    let mut p = one_fn_program(Block {
        stmts: vec![
            Stmt::Let {
                pattern: bound.clone(),
                value: Expr::LabeledBlock {
                    body: Box::new(lb_body),
                    result_ty: pair.clone(),
                },
            },
            Stmt::Let {
                pattern: vec![Some(vid("c"))],
                value: Expr::Var(vid("y")),
            },
        ],
        tail: BlockTail::Value(Expr::Var(vid("c"))),
    });

    labeled_block_extract::run(&mut p).expect("run");

    let (helper_id, helper) = labeled_helper(&p).expect("labeled helper created");
    assert!(matches!(helper.kind, FunctionKind::Synthetic));
    assert_eq!(helper.signature.return_type, pair);
    assert_eq!(helper.body.tail, BlockTail::Value(carry(0, "z")));
    let Stmt::Eval(Expr::If { then_branch, .. }) = &helper.body.stmts[0] else {
        panic!("early exit lost its conditional: {:?}", helper.body);
    };
    assert_eq!(then_branch.tail, BlockTail::Return(Box::new(carry(1, "x"))));
    assert_eq!(then_branch.stmts.len(), 1, "the dead let is not the result");

    let stmts = &p.functions[&0].body.stmts;
    match &stmts[0] {
        Stmt::Let {
            pattern,
            value: Expr::Call { fun, args, .. },
        } => {
            assert_eq!(pattern, &bound);
            assert_eq!(*fun, helper_id);
            assert_eq!(args, &vec![Expr::Var(vid("x"))]);
        }
        other => panic!("expected `let (r, y) = helper(x)`, got {other:?}"),
    }
    assert!(matches!(&stmts[1], Stmt::Let { value: Expr::Var(v), .. } if *v == vid("y")));
}

fn leave_early(tail: BlockTail) -> Stmt {
    Stmt::Eval(Expr::If {
        cond: Box::new(Expr::Const(Const::Bool(true))),
        then_branch: Box::new(Block {
            stmts: vec![],
            tail,
        }),
        else_branch: Box::new(Block::just(Expr::Unit)),
    })
}

/// `let r = 'l: { <stmts>; <tail> }; r`
fn block_then_result(stmts: Vec<Stmt>, tail: Expr) -> Block {
    block_then(stmts, tail, Expr::Var(vid("r")))
}

/// `let r = 'l: { <stmts>; <tail> }; <result>`
fn block_then(stmts: Vec<Stmt>, tail: Expr, result: Expr) -> Block {
    Block {
        stmts: vec![Stmt::Let {
            pattern: vec![Some(vid("r"))],
            value: Expr::LabeledBlock {
                body: Box::new(Block {
                    stmts,
                    tail: BlockTail::Value(tail),
                }),
                result_ty: Type::UInt(64),
            },
        }],
        tail: BlockTail::Value(result),
    }
}

/// `'l: { if true { return 9 }; if true { return 'l 1 }; 0 }`
fn returns_9_or_leaves_with_1() -> Vec<Stmt> {
    vec![
        leave_early(BlockTail::Return(Box::new(lit_u64(9)))),
        leave_early(BlockTail::ReturnFromBlock {
            level: 0,
            value: Box::new(lit_u64(1)),
        }),
    ]
}

#[test]
fn a_return_from_the_block_the_function_returns_stays_in_its_helper() {
    let mut p = one_fn_program(block_then_result(returns_9_or_leaves_with_1(), lit_u64(0)));

    labeled_block_extract::run(&mut p).expect("run");

    assert!(p.unmodelled_functions.is_empty());
    let (_, helper) = labeled_helper(&p).expect("labeled helper created");
    assert_eq!(helper.signature.return_type, Type::UInt(64));
}

#[test]
fn a_return_that_would_leave_a_helper_only_leaves_the_function_unmodelled() {
    // The helper would typecheck and `f` carry on with 9 + 1 instead of
    // returning 9.
    let after = Expr::BinOp {
        op: crate::ir::BinOp::Add,
        lhs: Box::new(Expr::Var(vid("r"))),
        rhs: Box::new(lit_u64(1)),
    };
    let mut p = one_fn_program(block_then(returns_9_or_leaves_with_1(), lit_u64(0), after));
    let types = ensure_aborts_types(&mut p);
    let mut companion = p.functions[&0].clone();
    companion.name = "f.aborts".to_string();
    companion.kind = FunctionKind::Spec {
        kind: SpecKind::Aborts,
        target: 0,
    };
    companion.signature.return_type = types.option_abort_code_type();
    p.functions.insert(1, companion);

    labeled_block_extract::run(&mut p).expect("the rest of the package translates");

    assert!(p.unmodelled_functions.contains(&0));
    assert!(labeled_helper(&p).is_none());
    assert!(matches!(p.functions[&0].body.tail, BlockTail::Abort { .. }));
    assert_eq!(
        p.functions[&1].body,
        Block::just(types.make_some(lit_u64(0)))
    );
}

/// `let r = if true { <arm> } else { 2 }; <result>`
fn branch_then(arm: Block, result: Expr) -> Block {
    Block {
        stmts: vec![Stmt::Let {
            pattern: vec![Some(vid("r"))],
            value: Expr::If {
                cond: Box::new(Expr::Const(Const::Bool(true))),
                then_branch: Box::new(arm),
                else_branch: Box::new(Block::just(lit_u64(2))),
            },
        }],
        tail: BlockTail::Value(result),
    }
}

#[test]
fn a_return_after_a_loop_in_a_branch_needs_the_branch_to_be_the_result() {
    let idle_loop = || {
        Stmt::Eval(Expr::While {
            header: Box::new(Block::just(Expr::Unit)),
            cond: Box::new(Expr::Const(Const::Bool(false))),
            body: Box::new(Block::just(Expr::Unit)),
            iter_locals: vec![],
            header_exit_locals: vec![],
            live_out: vec![],
        })
    };
    let scan = Stmt::Eval(Expr::LabeledBlock {
        body: Box::new(Block {
            stmts: vec![
                idle_loop(),
                leave_early(BlockTail::ReturnFromBlock {
                    level: 0,
                    value: Box::new(Expr::Unit),
                }),
            ],
            tail: BlockTail::Value(Expr::Unit),
        }),
        result_ty: Type::Unit,
    });
    let return_9 = || leave_early(BlockTail::Return(Box::new(lit_u64(9))));
    let or_1 = |stmts| Block {
        stmts,
        tail: BlockTail::Value(lit_u64(1)),
    };
    let arm = || or_1(vec![idle_loop(), return_9()]);
    let r = || Expr::Var(vid("r"));
    let after = || Expr::BinOp {
        op: crate::ir::BinOp::Add,
        lhs: Box::new(r()),
        rhs: Box::new(lit_u64(1)),
    };
    // `let r = if true { <arm> } else { 2 }; let last = <value>; last`
    let inner = |value| {
        let mut block = branch_then(arm(), Expr::Var(vid("last")));
        block.stmts.push(Stmt::Let {
            pattern: vec![Some(vid("last"))],
            value,
        });
        block
    };
    for (case, body, unmodelled) in [
        ("the branch is the result", branch_then(arm(), r()), false),
        (
            "the branch is returned as a tuple of one",
            branch_then(arm(), Expr::Tuple(vec![r()])),
            true,
        ),
        ("code follows the branch", branch_then(arm(), after()), true),
        (
            "an inner branch's value is copied into the result",
            branch_then(inner(r()), r()),
            false,
        ),
        (
            "an inner branch's value is changed",
            branch_then(inner(after()), r()),
            true,
        ),
        (
            "an inner branch's value is dropped",
            branch_then(inner(Expr::Var(vid("x"))), r()),
            true,
        ),
        (
            "an inner branch's value is returned",
            branch_then(
                Block {
                    tail: BlockTail::Return(Box::new(r())),
                    ..branch_then(arm(), r())
                },
                after(),
            ),
            false,
        ),
        (
            "the return comes before the loop",
            branch_then(or_1(vec![return_9(), idle_loop()]), after()),
            false,
        ),
        (
            "the loop is in a labeled block's helper",
            branch_then(or_1(vec![scan, return_9()]), after()),
            false,
        ),
    ] {
        let mut p = one_fn_program(body);
        labeled_block_extract::run(&mut p).expect("run");
        assert_eq!(p.unmodelled_functions.contains(&0), unmodelled, "{case}");
    }
}

#[test]
fn a_callee_abort_at_the_end_of_an_aborts_block_delivers_no_value() {
    // let r = 'l: { if true { return 'l 1 };
    //               match check { NoAbort => 0, Aborted c => return Aborted c } }; r
    let mut p = one_fn_program(Block::just(Expr::Unit));
    let types = ensure_aborts_types(&mut p);
    let verdict = types.option_abort_code_type();
    let aborted = Expr::Pack {
        struct_id: types.option,
        type_args: vec![types.abort_code_type()],
        variant: Some(OPTION_SOME_TAG),
        fields: vec![Expr::Var(vid("c"))],
    };
    let arm = |variant, bindings, tail| MatchArm {
        variant,
        bindings,
        body: Box::new(Block {
            stmts: vec![],
            tail,
        }),
    };
    let check = Expr::Match {
        struct_id: types.option,
        selector: Box::new(Expr::Var(vid("check"))),
        cases: vec![
            arm(OPTION_NONE_TAG, vec![], BlockTail::Value(lit_u64(0))),
            arm(
                OPTION_SOME_TAG,
                vec![vid("c")],
                BlockTail::Return(Box::new(aborted)),
            ),
        ],
    };
    let exit = leave_early(BlockTail::ReturnFromBlock {
        level: 0,
        value: Box::new(lit_u64(1)),
    });
    let f = p.functions.get_mut(&0).unwrap();
    f.kind = FunctionKind::Spec {
        kind: SpecKind::Aborts,
        target: 0,
    };
    f.signature.params.push(Param {
        name: "check".to_string(),
        var: vid("check"),
        ty: verdict.clone(),
    });
    f.signature.return_type = verdict;
    f.body = block_then_result(vec![exit], check);

    labeled_block_extract::run(&mut p).expect("run");

    let (_, helper) = labeled_helper(&p).expect("labeled helper created");
    assert_eq!(helper.signature.return_type, Type::UInt(64));
    let BlockTail::Value(Expr::Match { cases, .. }) = &helper.body.tail else {
        panic!("the block ends in the check: {:?}", helper.body);
    };
    assert_eq!(cases[0].body.tail, BlockTail::Value(lit_u64(0)));
    assert_eq!(
        cases[1].body.tail,
        BlockTail::Abort {
            code: Box::new(Expr::Field {
                struct_id: types.abort_code,
                field_index: 0,
                base: Box::new(Expr::Var(vid("c"))),
            }),
        }
    );
}
