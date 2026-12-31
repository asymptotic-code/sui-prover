//! Sub-pass 2b -- single-use pure-and-total inlining.
//!
//! For every `Stmt::Let { pattern: [Some(v)], value: e }` where:
//! - `is_pure_total(e, program)` (no side effects, cannot abort), AND
//! - `use_count(v) == 1` (`v` is referenced exactly once), AND
//! - `v` is not the World argument of a call (see [`world_args`]),
//!
//! ...substitute `v -> e` at the unique use site and drop the Let.
//!
//! ## Count stability across inlines
//!
//! Inlining a single-use pure-and-total Let does NOT change the use
//! count of any other var. Proof sketch: before the inline, every
//! `Var(w)` reference in `e` contributes to `count(w)` (because `e`
//! is the value of `let v = e`, which the walker counts). After
//! substitution, `e` lives at `v`'s old use site -- the same
//! `Var(w)` references exist, contributing the same amount. Dropping
//! the Let removes `e` from its old position (no net effect; the
//! references moved, not duplicated). So `count(w)` is invariant.
//!
//! This means one `count_uses()` snapshot is valid for an entire
//! pass; we don't need to recompute between inlines.

use std::collections::BTreeSet;

use crate::ir::visit::{walk_block_mut_default, walk_expr_default, MutVisitor, Visitor};
use crate::ir::{Block, Expr, Program, Stmt, StructId, VarId};
use crate::stage_04_effects::common::is_world_type;

use super::effects_predicate::is_pure_total;
use super::substitute;
use super::tuple_simplify::find_world_struct_id;
use super::use_count::{count_uses, UseCount};

/// Apply single-use pure-and-total inlining over `body` once.
/// Returns `true` when any `Stmt::Let` was inlined and dropped.
pub fn single_use_inline_once(body: &mut Block, program: &Program) -> bool {
    let counts = count_uses(body);
    let world_args = world_args(body, program);
    let mut pass = SingleUse {
        counts: &counts,
        world_args: &world_args,
        program,
        changed: false,
    };
    pass.visit_block_mut(body);
    pass.changed
}

/// Variables that `body` passes as the World argument of a call.
///
/// Stage 4 passes World to every call as a variable, and its postcondition
/// still requires one at render time. After a branch whose World reads are all
/// `#[ext(pure)]`, the merge `let world_3 = if c { .. } else { .. }` is
/// pure-and-total, and folding it into `f(.., world_3)` would break that.
pub(super) fn world_args(body: &Block, program: &Program) -> BTreeSet<VarId> {
    struct WorldArgs<'a> {
        program: &'a Program,
        world_id: StructId,
        found: BTreeSet<VarId>,
    }

    impl Visitor for WorldArgs<'_> {
        fn visit_expr(&mut self, e: &Expr) {
            if let Expr::Call { fun, args, .. } = e {
                if let Some(callee) = self.program.lookup_callee(*fun) {
                    for (param, arg) in callee.signature().params.iter().zip(args) {
                        if let Expr::Var(v) = arg {
                            if is_world_type(&param.ty, self.world_id) {
                                self.found.insert(v.clone());
                            }
                        }
                    }
                }
            }
            walk_expr_default(self, e);
        }
    }

    let Some(world_id) = find_world_struct_id(program) else {
        return BTreeSet::new();
    };
    let mut walker = WorldArgs {
        program,
        world_id,
        found: BTreeSet::new(),
    };
    walker.visit_block(body);
    walker.found
}

struct SingleUse<'a> {
    counts: &'a UseCount,
    world_args: &'a BTreeSet<VarId>,
    program: &'a Program,
    changed: bool,
}

impl MutVisitor for SingleUse<'_> {
    fn visit_block_mut(&mut self, b: &mut Block) {
        // Phase 1: top-level inlines in this block. The substituter
        // descends into nested blocks, so the unique use site is
        // rewritten wherever it lives.
        let mut i = 0;
        while i < b.stmts.len() {
            if let Some((v, repl)) =
                inline_candidate(&b.stmts[i], self.counts, self.world_args, self.program)
            {
                for j in (i + 1)..b.stmts.len() {
                    substitute::substitute_var_in_stmt(&mut b.stmts[j], &v, &repl);
                }
                substitute::substitute_var_in_tail(&mut b.tail, &v, &repl);
                b.stmts.remove(i);
                self.changed = true;
                // i stays; next stmt slid into position.
            } else {
                i += 1;
            }
        }
        // Phase 2: recurse into nested blocks via the framework walk.
        walk_block_mut_default(self, b);
    }
}

/// The binding `s` makes and the value to put at its one use, if sub-pass 2b
/// inlines it. The stage-6 postcondition asks the same question.
pub(super) fn inline_candidate(
    s: &Stmt,
    counts: &UseCount,
    world_args: &BTreeSet<VarId>,
    program: &Program,
) -> Option<(VarId, Expr)> {
    let (pattern, value) = match s {
        Stmt::Let { pattern, value } if pattern.len() == 1 => (pattern, value),
        _ => return None,
    };
    let v = pattern[0].as_ref()?.clone();
    if counts.get(&v) != 1 || world_args.contains(&v) {
        return None;
    }
    // Refuse to inline if `v` is referenced in a non-substitutable
    // position (`BorrowLoc(v)` / `WriteBack { child: v, .. }`):
    // the substituter can't rewrite those slots, so dropping the
    // Let would leave the reference dangling. Stage 6's input
    // shouldn't contain these outside pattern-4b tails; this guards
    // a future stage-4 regression.
    if counts.has_borrow_use(&v) {
        return None;
    }
    if !is_pure_total(value, program) {
        return None;
    }
    // Defensive: skip Var/Const values -- those are sub-pass 2a's
    // job and may have multi-use. Single_use is for the cases 2a
    // doesn't cover (Field, Pack, pure-total Calls, ...).
    if matches!(value, Expr::Var(_) | Expr::Const(_)) {
        return None;
    }
    Some((v, value.clone()))
}
