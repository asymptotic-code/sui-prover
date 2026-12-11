//! Moves the rest of a body into the arms of a branch that holds a loop.
//!
//! `loop_extract` hands everything after an inner loop to that loop's
//! `LoopAfter` and reads its tail value as the next state of the enclosing
//! loop. That is right only when what follows the inner loop really runs to the
//! end of the enclosing body. A loop inside an arm of a non-tail `if` / `match`
//! ends at the arm instead:
//!
//! ```text
//! while (i < n) {
//!     let ok = if (c) { while (..) { .. }; count == 1 } else { false };
//!     if (!ok) return false;
//!     i = i + 1;
//! }
//! ```
//!
//! Here `count == 1` is the arm's value, not the outer loop's state. This pass
//! makes the branch the tail of the body, so each arm runs to its end:
//!
//! ```text
//! while (i < n) {
//!     if (c) { while (..) { .. }; let ok = count == 1; <rest> }
//!     else   { let ok = false; <rest> }
//! }
//! ```
//!
//! A branch whose value nothing reads is sunk into outside a loop as well: its
//! loops end at the arm, so an abort in them reached nothing:
//!
//! ```text
//! if (c) { while (..) { assert!(..) } } else { while (..) { .. } };
//! n + n
//! ```
//!
//! It runs before the `.aborts` bodies are cloned, so both variants take the
//! nested-loop path. A `LabeledBlock` becomes a function of its own, so a loop
//! in it is not in the enclosing loop's body.

use crate::ir::expr::{Block, BlockTail, Expr, Stmt};
use crate::ir::visit::{walk_expr_default, walk_expr_mut_default, MutVisitor, Visitor};
use crate::ir::{Program, VarId};

pub fn run(program: &mut Program) {
    for function in program.functions.values_mut() {
        let mut sinker = Sinker {
            in_loop: false,
            copies: 1,
        };
        sinker.visit_block_mut(&mut function.body);
    }
}

/// How often one statement may be copied: a body with more branches in a row is
/// left alone, and `loop_extract` refuses it.
const MAX_COPIES: usize = 16;

struct Sinker {
    in_loop: bool,
    copies: usize,
}

impl MutVisitor for Sinker {
    fn visit_block_mut(&mut self, block: &mut Block) {
        let outer = self.copies;
        self.copies *= sink(block, self.in_loop, MAX_COPIES / self.copies);
        for stmt in &mut block.stmts {
            self.visit_stmt_mut(stmt);
        }
        self.visit_tail_mut(&mut block.tail);
        self.copies = outer;
    }

    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        let outer = self.in_loop;
        match expr {
            Expr::While { header, body, .. } => {
                self.in_loop = false;
                self.visit_block_mut(header);
                self.in_loop = true;
                self.visit_block_mut(body);
            }
            Expr::LabeledBlock { .. } | Expr::Quantifier { .. } => {
                self.in_loop = false;
                walk_expr_mut_default(self, expr);
            }
            _ => walk_expr_mut_default(self, expr),
        }
        self.in_loop = outer;
    }
}

/// The number of copies it made of the rest of `block`.
fn sink(block: &mut Block, in_loop: bool, max_copies: usize) -> usize {
    let at = block
        .stmts
        .iter()
        .position(|stmt| is_branch_with_loop(stmt) && (in_loop || is_unused(stmt)));
    let Some(at) = at.filter(|at| arms(&block.stmts[*at]) <= max_copies) else {
        return 1;
    };
    let rest = block.stmts.split_off(at + 1);
    let (pattern, mut branch) = match block.stmts.pop() {
        Some(Stmt::Let { pattern, value }) => (Some(pattern), value),
        Some(Stmt::Eval(value)) => (None, value),
        None => unreachable!("position found a statement"),
    };
    let tail = std::mem::replace(&mut block.tail, BlockTail::Value(Expr::Unit));
    let arms = arms_mut(&mut branch);
    let copies = arms.len();
    for arm in arms {
        append(arm, pattern.as_deref(), &rest, &tail);
    }
    block.tail = BlockTail::Value(branch);
    copies
}

fn is_unused(stmt: &Stmt) -> bool {
    match stmt {
        Stmt::Let { pattern, .. } => pattern.iter().all(Option::is_none),
        Stmt::Eval(_) => true,
    }
}

fn arms(stmt: &Stmt) -> usize {
    let (Stmt::Let { value, .. } | Stmt::Eval(value)) = stmt;
    match value {
        Expr::Match { cases, .. } => cases.len(),
        _ => 2,
    }
}

fn append(arm: &mut Block, pattern: Option<&[Option<VarId>]>, rest: &[Stmt], tail: &BlockTail) {
    let BlockTail::Value(value) = &mut arm.tail else {
        return;
    };
    let value = std::mem::replace(value, Expr::Unit);
    match pattern {
        Some(pattern) => arm.stmts.push(Stmt::Let {
            pattern: pattern.to_vec(),
            value,
        }),
        None if value != Expr::Unit => arm.stmts.push(Stmt::Eval(value)),
        None => {}
    }
    arm.stmts.extend_from_slice(rest);
    arm.tail = tail.clone();
}

fn arms_mut(branch: &mut Expr) -> Vec<&mut Block> {
    match branch {
        Expr::If {
            then_branch,
            else_branch,
            ..
        } => vec![then_branch, else_branch],
        Expr::Match { cases, .. } => cases.iter_mut().map(|arm| &mut *arm.body).collect(),
        _ => unreachable!("only a branch is sunk into"),
    }
}

fn is_branch_with_loop(stmt: &Stmt) -> bool {
    let (Stmt::Let { value, .. } | Stmt::Eval(value)) = stmt;
    if !matches!(value, Expr::If { .. } | Expr::Match { .. }) {
        return false;
    }
    let mut finder = LoopFinder { found: false };
    finder.visit_expr(value);
    finder.found
}

struct LoopFinder {
    found: bool,
}

impl Visitor for LoopFinder {
    fn visit_expr(&mut self, expr: &Expr) {
        match expr {
            Expr::While { .. } => self.found = true,
            Expr::LabeledBlock { .. } | Expr::Quantifier { .. } => {}
            _ => walk_expr_default(self, expr),
        }
    }
}
