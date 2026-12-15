//! The phi of `Expr::LabeledBlock`: every exit hands on the versions current
//! where it leaves, and the statement binds one name per variable the rest of
//! the function reads.

use crate::ir::builder::labeled_block;
use crate::ir::{BinOp, Block, BlockTail, Expr, Program, Stmt, Type, VarId};
use crate::stage_05_ssa::{run, Stage5Error};

use super::fixtures::*;

const U64: Type = Type::UInt(64);

fn set(name: &str, value: Expr) -> Stmt {
    Stmt::Let {
        pattern: vec![Some(name.into())],
        value,
    }
}

fn read(name: &str) -> Expr {
    Expr::Var(name.into())
}

fn leave(stmts: Vec<Stmt>, level: u32) -> Block {
    Block {
        stmts,
        tail: BlockTail::ReturnFromBlock {
            level,
            value: Box::new(Expr::Unit),
        },
    }
}

/// `if c { <then> }`
fn when(then: Block) -> Stmt {
    Stmt::Eval(Expr::If {
        cond: Box::new(read("c")),
        then_branch: Box::new(then),
        else_branch: Box::new(body(vec![], Expr::Unit)),
    })
}

fn block(stmts: Vec<Stmt>) -> Stmt {
    Stmt::Eval(labeled_block(body(stmts, Expr::Unit), Type::Unit))
}

/// `f(c: bool, n: u64)` with `stmts`, returning `tail`.
fn program(stmts: Vec<Stmt>, tail: Expr) -> Program {
    let ret = match &tail {
        Expr::Tuple(items) => Type::Tuple(vec![U64; items.len()]),
        _ => U64,
    };
    one_fn_program(
        stmts,
        tail,
        vec![param("c", Type::Bool), param("n", U64)],
        ret,
    )
}

/// What each exit of the block hands on, as the literal or name each slot was
/// last bound to, in the order the exits appear; the natural exit last.
fn exits(stmt: &Stmt) -> (Vec<VarId>, Type, Vec<Vec<Expr>>) {
    let Stmt::Let {
        pattern,
        value: Expr::LabeledBlock { body, result_ty },
    } = stmt
    else {
        panic!("expected a bound labeled block, got {stmt:?}");
    };
    let mut out = Vec::new();
    collect(body, &mut Vec::new(), 0, &mut out);
    if let BlockTail::Value(value) = &body.tail {
        out.push(resolve(value, &all_lets(&body.stmts)));
    }
    let names = pattern.iter().map(|slot| slot.clone().unwrap()).collect();
    (names, result_ty.clone(), out)
}

type Lets = Vec<(VarId, Expr)>;

fn all_lets(stmts: &[Stmt]) -> Lets {
    stmts
        .iter()
        .filter_map(|stmt| match stmt {
            Stmt::Let { pattern, value } => Some((pattern[0].clone()?, value.clone())),
            Stmt::Eval(_) => None,
        })
        .collect()
}

fn resolve(value: &Expr, lets: &Lets) -> Vec<Expr> {
    let slots = match value {
        Expr::Tuple(items) => items.clone(),
        other => vec![other.clone()],
    };
    slots
        .into_iter()
        .map(|slot| match &slot {
            Expr::Var(name) => lets
                .iter()
                .find(|(bound, _)| bound == name)
                .map_or(slot.clone(), |(_, value)| value.clone()),
            _ => slot,
        })
        .collect()
}

fn collect(block: &Block, lets: &mut Lets, depth: u32, out: &mut Vec<Vec<Expr>>) {
    let mark = lets.len();
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let {
                value: Expr::LabeledBlock { body, .. },
                ..
            }
            | Stmt::Eval(Expr::LabeledBlock { body, .. }) => collect(body, lets, depth + 1, out),
            Stmt::Eval(Expr::If {
                then_branch,
                else_branch,
                ..
            })
            | Stmt::Let {
                value:
                    Expr::If {
                        then_branch,
                        else_branch,
                        ..
                    },
                ..
            } => {
                collect(then_branch, lets, depth, out);
                collect(else_branch, lets, depth, out);
            }
            Stmt::Eval(Expr::While { body, .. })
            | Stmt::Let {
                value: Expr::While { body, .. },
                ..
            } => collect(body, lets, depth, out),
            _ => {}
        }
        lets.extend(all_lets(std::slice::from_ref(stmt)));
    }
    if let BlockTail::ReturnFromBlock { level, value } = &block.tail {
        if *level == depth {
            out.push(resolve(value, lets));
        }
    }
    lets.truncate(mark);
}

#[test]
fn each_exit_hands_on_its_own_versions() {
    // 'l: { if (c) { n = 1; r = 10; return 'l }; n = 2; r = 20 }; (n, r)
    let mut p = program(
        vec![block(vec![
            when(leave(vec![set("n", lit_u64(1)), set("r", lit_u64(10))], 0)),
            set("n", lit_u64(2)),
            set("r", lit_u64(20)),
        ])],
        Expr::Tuple(vec![read("n"), read("r")]),
    );
    run(&mut p).unwrap();

    let (names, result_ty, exits) = exits(&body_of(&p).stmts[0]);
    assert_eq!(result_ty, Type::Tuple(vec![U64, U64]));
    assert_eq!(
        exits,
        vec![vec![lit_u64(1), lit_u64(10)], vec![lit_u64(2), lit_u64(20)],]
    );
    assert_eq!(
        body_of(&p).tail,
        BlockTail::Value(Expr::Tuple(
            names.into_iter().map(Expr::Var).collect::<Vec<_>>()
        ))
    );
}

#[test]
fn an_exit_that_leaves_a_name_alone_hands_on_the_entry_version() {
    // n = 0; 'l: { if (c) { seen = 5; return 'l }; n = 7 }; n
    let mut p = program(
        vec![
            set("n", lit_u64(0)),
            block(vec![
                when(leave(vec![set("seen", lit_u64(5))], 0)),
                set("n", lit_u64(7)),
            ]),
        ],
        read("n"),
    );
    run(&mut p).unwrap();

    let entry = match &body_of(&p).stmts[0] {
        Stmt::Let { pattern, .. } => pattern[0].clone().unwrap(),
        other => panic!("expected `let n`, got {other:?}"),
    };
    let (_, result_ty, exits) = exits(&body_of(&p).stmts[1]);
    assert_eq!(result_ty, U64);
    assert_eq!(exits, vec![vec![Expr::Var(entry)], vec![lit_u64(7)]]);
}

#[test]
fn a_block_nothing_reads_from_stays_a_statement() {
    // 'l: { if (c) { t = 1; return 'l }; t = 2; u = t }; n
    let mut p = program(
        vec![block(vec![
            when(leave(vec![set("t", lit_u64(1))], 0)),
            set("t", lit_u64(2)),
            set("u", read("t")),
        ])],
        read("n"),
    );
    run(&mut p).unwrap();
    match &body_of(&p).stmts[0] {
        Stmt::Eval(Expr::LabeledBlock { body, result_ty }) => {
            assert_eq!(*result_ty, Type::Unit);
            assert_eq!(body.tail, BlockTail::Value(Expr::Unit));
        }
        other => panic!("expected an unbound labeled block, got {other:?}"),
    }
}

#[test]
fn an_exit_of_an_outer_block_carries_that_blocks_names() {
    // 'out: { 'in: { if (c) { n = 1; return 'out }; if (c) { n = 2; return 'in }; n = 3 }; n = n + 4 }; n
    let mut p = program(
        vec![block(vec![
            block(vec![
                when(leave(vec![set("n", lit_u64(1))], 1)),
                when(leave(vec![set("n", lit_u64(2))], 0)),
                set("n", lit_u64(3)),
            ]),
            set(
                "n",
                Expr::BinOp {
                    op: BinOp::Add,
                    lhs: Box::new(read("n")),
                    rhs: Box::new(lit_u64(4)),
                },
            ),
        ])],
        read("n"),
    );
    run(&mut p).unwrap();

    let outer = &body_of(&p).stmts[0];
    let (_, _, outer_exits) = exits(outer);
    assert_eq!(outer_exits[0], vec![lit_u64(1)]);
    let Stmt::Let {
        value: Expr::LabeledBlock { body, .. },
        ..
    } = outer
    else {
        unreachable!()
    };
    let (inner_names, _, inner_exits) = exits(&body.stmts[0]);
    assert_eq!(inner_exits, vec![vec![lit_u64(2)], vec![lit_u64(3)]]);
    match &outer_exits[1][0] {
        Expr::BinOp { lhs, .. } => assert_eq!(**lhs, Expr::Var(inner_names[0].clone())),
        other => panic!("the natural exit adds to the inner block's n, got {other:?}"),
    }
}

#[test]
fn a_name_only_the_block_mentions_still_goes_round_the_loop() {
    // k = 0; while (c) { 'l: { k = k + 1; if (c) { return 'l }; k = k + 1 } }; n
    let bump = || {
        set(
            "k",
            Expr::BinOp {
                op: BinOp::Add,
                lhs: Box::new(read("k")),
                rhs: Box::new(lit_u64(1)),
            },
        )
    };
    let mut p = program(
        vec![
            set("k", lit_u64(0)),
            Stmt::Eval(Expr::While {
                header: Box::new(body(vec![], Expr::Unit)),
                cond: Box::new(read("c")),
                body: Box::new(Block {
                    stmts: vec![block(vec![bump(), when(leave(vec![], 0)), bump()])],
                    tail: BlockTail::Continue {
                        level: 0,
                        value: Box::new(Expr::Unit),
                    },
                }),
                iter_locals: vec![],
                header_exit_locals: vec![],
                live_out: vec![],
            }),
        ],
        read("n"),
    );
    run(&mut p).unwrap();

    let (Stmt::Let { value, .. } | Stmt::Eval(value)) = &body_of(&p).stmts[1];
    let Expr::While { body, .. } = value else {
        panic!("expected the loop, got {value:?}");
    };
    let (names, _, _) = exits(&body.stmts[0]);
    assert_eq!(
        body.tail,
        BlockTail::Value(Expr::Var(names[0].clone())),
        "the next iteration starts from the block's k"
    );
}

#[test]
fn a_name_one_exit_never_bound_is_not_in_scope_afterwards() {
    // 'l: { if (c) return 'l; r = 1 }; r
    let mut p = program(
        vec![block(vec![when(leave(vec![], 0)), set("r", lit_u64(1))])],
        read("r"),
    );
    assert_eq!(
        run(&mut p),
        Err(Stage5Error::UnboundReference {
            function: 0,
            var: "r".into(),
        })
    );
}

#[test]
fn a_block_inside_an_expression_is_rejected() {
    let nested = Expr::Tuple(vec![
        read("n"),
        labeled_block(body(vec![], lit_u64(1)), U64),
    ]);
    let mut p = program(vec![], nested);
    assert_eq!(
        run(&mut p),
        Err(Stage5Error::LabeledBlockInValuePosition { function: 0 })
    );
}
