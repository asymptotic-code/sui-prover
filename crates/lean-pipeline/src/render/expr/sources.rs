//! Borrow-source machinery (split from `expr/mod.rs`,
//! `plans/lean-pipeline/renderer-split.md`).

use super::{BorrowMutOrigin, ExprCtx, RuntimeBorrowSource};
use crate::ir::path::PathStep;
use crate::ir::visit::Visitor;
use crate::ir::{Block, BlockTail, BorrowNode, Const, Expr, FunId, Program, Stmt, Type, VarId};
use ethnum::U256;
use std::collections::{BTreeMap, BTreeSet};

/// Recurse ONLY into the nested-block-bearing sub-positions of `e`
/// (`If`/`Match`/`While`/`Quantifier`), exactly mirroring the
/// hand-rolled `collect_*_in_expr` partners these collectors used to
/// carry. This is deliberately NOT [`crate::ir::visit::walk_expr_default`]:
/// the borrow-source collectors must NOT descend into `Call`/`BinOp`/
/// `Borrow`/`Update`/`Field`/`ReadRef`/... operand sub-expressions,
/// because the only sites they inspect are `Stmt::Let`s, and a `Let`
/// can only live inside a `Block` reached through one of these four
/// control-flow variants. Descending into operand sub-expressions
/// would reach extra (operand-nested) blocks the original walks
/// skipped and record spurious entries -- a behavior change.
///
/// Observation is per-`Stmt` (done in the callers' `visit_block` /
/// `visit_stmt` overrides); this helper only threads the recursion, so
/// every family shares ONE copy of the "which positions hold nested
/// blocks" decision instead of re-listing it in a `_in_expr` partner.
fn walk_nested_blocks<V: Visitor + ?Sized>(v: &mut V, e: &Expr) {
    match e {
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            v.visit_expr(cond);
            v.visit_block(then_branch);
            v.visit_block(else_branch);
        }
        Expr::Match {
            selector, cases, ..
        } => {
            v.visit_expr(selector);
            for arm in cases {
                v.visit_block(&arm.body);
            }
        }
        Expr::While {
            header,
            cond,
            body,
            iter_locals,
            header_exit_locals: _,
            live_out: _,
        } => {
            for (_, init) in iter_locals {
                v.visit_expr(init);
            }
            v.visit_block(header);
            v.visit_expr(cond);
            v.visit_block(body);
        }
        Expr::Quantifier { body, .. } => v.visit_block(body),
        _ => {}
    }
}

/// Recurse a `Stmt`'s value expression for nested blocks, ignoring the
/// let-pattern binders (none of these collectors inspect binders via
/// the walk). Dispatches through `visit_expr` so the override's
/// per-stmt observation runs at each nested block.
fn walk_stmt_value<V: Visitor + ?Sized>(v: &mut V, s: &Stmt) {
    match s {
        Stmt::Let { value, .. } => v.visit_expr(value),
        Stmt::Eval(e) => v.visit_expr(e),
    }
}

/// Recurse a `BlockTail`'s carried expression for nested blocks. Every
/// tail variant carries one expression; `Abort` carries the abort
/// code. Mirrors the `_in_tail` partners (the family that skipped
/// `Abort` overrides `visit_tail` to short-circuit instead).
fn walk_tail_value<V: Visitor + ?Sized>(v: &mut V, t: &BlockTail) {
    let e = match t {
        BlockTail::Value(e) => e,
        BlockTail::Break { value, .. }
        | BlockTail::Continue { value, .. }
        | BlockTail::Return(value)
        | BlockTail::ReturnFromBlock { value, .. } => value,
        BlockTail::Abort { code } => code,
    };
    v.visit_expr(e);
}

/// Walk a function body and populate `out` with every
/// `Stmt::Let { pattern: [v], value: Expr::BorrowVecIndex | BorrowMapKey { .. } }`
/// site. Called by the function renderer before `render_function_body`
/// so the `WriteBack` arms can recover runtime indices / keys.
pub(in crate::render) fn collect_borrow_sources(
    block: &Block,
    out: &mut BTreeMap<VarId, RuntimeBorrowSource>,
) {
    struct W<'a> {
        out: &'a mut BTreeMap<VarId, RuntimeBorrowSource>,
    }
    impl Visitor for W<'_> {
        fn visit_block(&mut self, b: &Block) {
            for s in &b.stmts {
                if let Stmt::Let { pattern, value } = s {
                    if let [Some(v)] = pattern.as_slice() {
                        match value {
                            Expr::Borrow {
                                step: crate::ir::path::PathStep::VecIndex(index),
                                ..
                            } => {
                                self.out.insert(
                                    v.clone(),
                                    RuntimeBorrowSource::VecIndex {
                                        index: (**index).clone(),
                                    },
                                );
                            }
                            Expr::Borrow {
                                step: crate::ir::path::PathStep::MapKey { key, key_type, .. },
                                ..
                            } => {
                                self.out.insert(
                                    v.clone(),
                                    RuntimeBorrowSource::MapKey {
                                        key: (**key).clone(),
                                        key_type: key_type.clone(),
                                    },
                                );
                            }
                            // Inherit the parent's borrow source through
                            // `WriteBack { node: Reference(parent), .. }`
                            // chains: at the IR level these render as
                            // `let v := Mutation.set parent <inner>`,
                            // which preserves `parent.path`, so `v`
                            // shares the same borrow ancestry. Without
                            // this, lookups for `v` in `borrow_sources`
                            // return None and the writeback dispatch
                            // falls back to identity-insert.
                            Expr::WriteBack {
                                node: crate::ir::BorrowNode::Reference(parent_name),
                                ..
                            } => {
                                if let Some(src) = self.out.get(parent_name).cloned() {
                                    self.out.insert(v.clone(), src);
                                }
                            }
                            // Inherit the borrow source through `WriteRef`
                            // (`*r := v`) chains. This is the IR shape stage 3
                            // emits for `*stored = value` after a
                            // `dynamic_field::borrow_mut`: `stored` is bound by a
                            // `BorrowMapKey` (recorded above), then
                            // `let w := *stored := value` is an `Expr::WriteRef`
                            // whose result `w` feeds the enclosing
                            // `WriteBack { edge: MapKey }` into the owning struct.
                            // Without propagating `stored`'s key to `w`, the
                            // writeback can't recover the key in
                            // `apply_edge_inner_only` and degrades to the identity
                            // no-op `(fun m _ _ => m)` -- dropping the update
                            // (e.g. momentum `set_min_tick_range_factor`, whose
                            // first call hits the borrow_mut branch because pool
                            // init pre-adds the key with a default value).
                            Expr::WriteRef { reference, .. } => {
                                if let Expr::Var(ref_var) = reference.as_ref() {
                                    if let Some(src) = self.out.get(ref_var).cloned() {
                                        self.out.insert(v.clone(), src);
                                    }
                                }
                            }
                            // Inherit through the stage-4 lowered forms: a
                            // value-form Update chain rebinding the parent
                            // (`let p2 = Update{.., base: ..Var(p)..}`)
                            // preserves p's borrow ancestry the same way
                            // the WriteBack it replaced did.
                            Expr::Update { base, .. } => {
                                let mut root = base.as_ref();
                                while let Expr::Update { base, .. } | Expr::ReadRef(base) = root {
                                    root = base.as_ref();
                                }
                                if let Expr::Var(root_var) = root {
                                    if let Some(src) = self.out.get(root_var).cloned() {
                                        self.out.insert(v.clone(), src);
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                    // Recurse the value for nested blocks (matches the
                    // original `collect_borrow_sources_in_expr(value)`
                    // call) BEFORE the If/Match common-source step below.
                    self.visit_expr(value);
                    // If/Match common-source propagation. A
                    // `let v := if c then a else b` (or `match`) where EVERY
                    // branch tail resolves -- through the `out` map just
                    // populated by the recursion above -- to the SAME borrow
                    // source means `v` shares that source. Covers conditional
                    // borrow_mut threading, e.g. cetus factory
                    // `add_allowed_pair_config`: `let mgr := if !contains then
                    // <mgr with the freshly-added entry> else <mgr>`, where both
                    // arms trace back to the `dof::borrow_mut` source. Without
                    // this, the outer dof writeback can't recover the (non-
                    // concrete String) key and degrades to the identity no-op.
                    if let [Some(v)] = pattern.as_slice() {
                        if !self.out.contains_key(v) {
                            if let Some(src) = if_match_common_source(value, None, self.out) {
                                self.out.insert(v.clone(), src);
                            }
                        }
                    } else if pattern.len() > 1 {
                        // Multi-slot tuple-`if`/`match`:
                        // `let (v0, .., vn) := if c then (a0, .., an) else (b0, .., bn)`.
                        // Propagate per slot -- the i-th tuple element of every branch
                        // must trace to the same source. Covers register-style helpers
                        // that thread `(mgr, ctx) := if .. then (<mgr+entry>, ..) else
                        // (<mgr>, ..)`, where slot 0 (the borrowed manager) shares the
                        // dof::borrow_mut source but slot 1 (ctx) does not.
                        for (i, slot) in pattern.iter().enumerate() {
                            if let Some(v) = slot {
                                if !self.out.contains_key(v) {
                                    if let Some(src) =
                                        if_match_common_source(value, Some(i), self.out)
                                    {
                                        self.out.insert(v.clone(), src);
                                    }
                                }
                            }
                        }
                    }
                } else if let Stmt::Eval(e) = s {
                    self.visit_expr(e);
                }
            }
            walk_tail_value(self, &b.tail);
        }

        fn visit_expr(&mut self, e: &Expr) {
            walk_nested_blocks(self, e);
        }
    }
    let mut w = W { out };
    w.visit_block(block);
}

/// Program-aware companion to `collect_borrow_sources`: record the
/// borrowed VALUE produced by a witness-gated map `borrow_mut` -- scallop
/// `x::wit_table::borrow_mut(witness, &mut self, key)`, which lowers to
/// `(Mutation V, Mutation WitTable)` -- as a `MapKey` borrow source keyed
/// by the call's last argument. `collect_borrow_sources` only matches the
/// IR `BorrowMapKey` primitive, so a tuple-returning USER borrow_mut over
/// a `WitTable { table : Table K V, .. }` is otherwise invisible, and the
/// later writeback of the mutated value into the inner `.table` can't
/// recover the key -- it degrades to the identity `(fun m _ _ => m)` no-op
/// and the mutation is silently dropped (e.g. scallop reserve balance
/// sheet `cash` stays 0 -> spurious `reserve_not_enough`).
///
/// Must run BEFORE `collect_borrow_sources` so its WriteBack/WriteRef
/// inheritance propagates the recorded source through the borrowed
/// value's field-set chain to the eventual writeback child.
pub(in crate::render) fn collect_map_borrow_sources(
    program: &Program,
    block: &Block,
    out: &mut BTreeMap<VarId, RuntimeBorrowSource>,
) {
    struct W<'a> {
        program: &'a Program,
        out: &'a mut BTreeMap<VarId, RuntimeBorrowSource>,
    }
    impl Visitor for W<'_> {
        fn visit_stmt(&mut self, s: &Stmt) {
            if let Stmt::Let { pattern, value } = s {
                if let Expr::Call {
                    fun,
                    type_args,
                    args,
                } = value
                {
                    if is_witness_map_borrow_mut(self.program, *fun) {
                        // (witness, self: Mutation Map, key)
                        //   -> (Mutation V, Mutation Map).
                        // Slot 0 is the borrowed value; the key is the
                        // last positional arg; the container's key type
                        // is the map's 2nd type param (W, K, V).
                        if let Some(Some(v0)) = pattern.first() {
                            if let Some(key) = args.last() {
                                let key_type =
                                    type_args.get(1).cloned().unwrap_or(crate::ir::Type::Unit);
                                self.out
                                    .entry(v0.clone())
                                    .or_insert(RuntimeBorrowSource::MapKey {
                                        key: key.clone(),
                                        key_type,
                                    });
                            }
                        }
                    } else if is_option_borrow_mut(self.program, *fun) {
                        // `std::option::borrow_mut(&mut self) -> &mut T`
                        // lowers to `(Mutation T, Mutation MoveOption)`,
                        // borrowing the Some payload at vec index 0
                        // (MoveOption is modeled as a 0/1-element list).
                        // Record slot 0 as a `VecIndex { index: 0 }` source
                        // so a writeback whose child derives from it (e.g.
                        // `vec_set::insert` on the borrowed value, as in
                        // `wit_table::add`'s `.keys` update) can recover the
                        // index and emit `writeBackVecIndex .. 0 ..` instead
                        // of the path-less `writeBackVecIndex` no-op.
                        if let Some(Some(v0)) = pattern.first() {
                            self.out
                                .entry(v0.clone())
                                .or_insert(RuntimeBorrowSource::VecIndex {
                                    index: Expr::Const(Const::UInt {
                                        bits: 64,
                                        value: U256::from(0u64),
                                    }),
                                });
                        }
                    }
                }
            }
            walk_stmt_value(self, s);
        }

        fn visit_expr(&mut self, e: &Expr) {
            walk_nested_blocks(self, e);
        }

        fn visit_tail(&mut self, t: &BlockTail) {
            walk_tail_value(self, t);
        }
    }
    let mut w = W { program, out };
    w.visit_block(block);
}

/// True for the witness-gated map `borrow_mut` whose result slot 0 is a
/// borrowed map value: `x::wit_table::borrow_mut`. Matched by module +
/// function name (the package qualifier varies by client vendoring).
pub(in crate::render) fn is_witness_map_borrow_mut(
    program: &Program,
    fid: crate::ir::FunId,
) -> bool {
    program
        .functions
        .get(&fid)
        .and_then(|f| program.modules.get(&f.module).map(|m| (m, f)))
        .map(|(m, f)| m.name == "wit_table" && f.name == "borrow_mut")
        .unwrap_or(false)
}

/// True for `std::option::borrow_mut` -- borrows the Some payload, which
/// MoveOption models as vec index 0. Slot 0 of its `(Mutation T,
/// Mutation MoveOption)` return is the borrowed payload.
pub(in crate::render) fn is_option_borrow_mut(program: &Program, fid: crate::ir::FunId) -> bool {
    program
        .functions
        .get(&fid)
        .and_then(|f| program.modules.get(&f.module).map(|m| (m, f)))
        .map(|(m, f)| m.name == "option" && f.name == "borrow_mut")
        .unwrap_or(false)
}

/// For a `let v := if .. then a else b` / `match` value, return the
/// single borrow source shared by ALL branch tails (looked up in
/// `out`), or `None` if the branches disagree or any tail isn't a
/// recorded borrow var. Used by `collect_borrow_sources` to thread a
/// borrow source through conditional re-binding.
///
/// `slot` selects which value the branch tail contributes:
///   * `None` -- the tail itself is the bound var (single-slot let).
///   * `Some(i)` -- the tail is an `Expr::Tuple` and its `i`-th element
///     is the bound var (multi-slot destructuring let).
pub(in crate::render) fn if_match_common_source(
    value: &Expr,
    slot: Option<usize>,
    out: &BTreeMap<VarId, RuntimeBorrowSource>,
) -> Option<RuntimeBorrowSource> {
    let tails: Vec<&Expr> = match value {
        Expr::If {
            then_branch,
            else_branch,
            ..
        } => [then_branch, else_branch]
            .into_iter()
            .filter_map(|b| match &b.tail {
                BlockTail::Value(e) => Some(e),
                _ => None,
            })
            .collect(),
        Expr::Match { cases, .. } => cases
            .iter()
            .filter_map(|arm| match &arm.body.tail {
                BlockTail::Value(e) => Some(e),
                _ => None,
            })
            .collect(),
        _ => return None,
    };
    if tails.is_empty() {
        return None;
    }
    let mut found: Option<RuntimeBorrowSource> = None;
    for t in tails {
        // Project the slot: for a tuple branch, take the i-th element.
        let leaf = match slot {
            None => t,
            Some(i) => match t {
                Expr::Tuple(es) => es.get(i)?,
                _ => return None,
            },
        };
        let src = match leaf {
            Expr::Var(vv) => out.get(vv).cloned()?,
            _ => return None,
        };
        match &found {
            None => found = Some(src),
            Some(existing) if *existing == src => {}
            Some(_) => return None,
        }
    }
    found
}

/// Walk a function body and populate `out` with every
/// `Stmt::Let { pattern: [_, Some(parent_alias)], value: Expr::Call { args, .. } }`
/// site where the call returns a 2-tuple (the canonical Move borrow_mut shape
/// after stage 3 augmentation: `(value_mut, parent_pass_through)`).
///
/// The key is `args.last()` for the native `Dynamic_field.borrow_mut(parent,
/// key)` and for a Move wrapper that looks up nothing but its last parameter
/// (`looks_up_last_param`). It is the key of the reference the call lends, so
/// there is none for a call that lends nothing (`table::remove(t, k)`), nor for
/// a container that is borrowed from again in place. Recorded entries are read by
/// `apply_edge_inner_only`'s cross-type bridge branch via
/// `ExprCtx::borrow_mut_origins`.
///
/// Entries are recorded unconditionally on shape match. The actual gating on
/// "parent has a ghost `dynamic_fields[_N]` field matching the child's value
/// type" happened at use time in the (deleted) ghost writeback path. A 2-slot
/// let from a non-borrow_mut call simply never finds a matching ghost field
/// and falls through to the existing placeholder emission -- so this walker
/// is safe to be permissive.
pub(in crate::render) fn collect_borrow_mut_origins(
    program: &Program,
    block: &Block,
    out: &mut BTreeMap<VarId, BorrowMutOrigin>,
) {
    struct W<'a> {
        program: &'a Program,
        out: &'a mut BTreeMap<VarId, BorrowMutOrigin>,
    }
    impl Visitor for W<'_> {
        fn visit_stmt(&mut self, s: &Stmt) {
            if let Stmt::Let { pattern, value } = s {
                if pattern.len() == 2 {
                    if let Some(parent_alias) = &pattern[1] {
                        if let Expr::Call { fun, args, .. } = value {
                            if let Some(key) = args.last() {
                                let is_key = lends_mut_ref(self.program, *fun)
                                    && looks_up_last_param(
                                        self.program,
                                        *fun,
                                        &mut BTreeSet::new(),
                                    );
                                self.out.insert(
                                    parent_alias.clone(),
                                    BorrowMutOrigin {
                                        key: is_key.then(|| key.clone()),
                                    },
                                );
                            }
                        }
                    }
                }
            }
            walk_stmt_value(self, s);
        }

        fn visit_expr(&mut self, e: &Expr) {
            if let Expr::Borrow {
                step: PathStep::MapKey { .. },
                base,
            } = e
            {
                if let Some(origin) = plain_var(base).and_then(|v| self.out.get_mut(v)) {
                    origin.key = None;
                }
            }
            walk_nested_blocks(self, e);
        }

        fn visit_tail(&mut self, t: &BlockTail) {
            // `BlockTail::Abort` carries only the abort code, which the
            // original `collect_borrow_mut_origins_in_tail` skipped
            // outright (the OTHER families recursed into it). Preserve
            // that asymmetry: do not recurse into `code`.
            if matches!(t, BlockTail::Abort { .. }) {
                return;
            }
            walk_tail_value(self, t);
        }
    }
    let mut w = W { program, out };
    w.visit_block(block);
}

/// Whether `fun` looks a map up at nothing but its last parameter, itself or
/// through the helpers it calls: `fun entry(t: &mut Table<K, V>, k: K): &mut V`.
/// Where it takes the key earlier or computes it, the key of what it returns is
/// read from the reference's path instead.
fn looks_up_last_param(program: &Program, fun: FunId, seen: &mut BTreeSet<FunId>) -> bool {
    struct Lookups<'a> {
        program: &'a Program,
        /// The last parameter, `&` of it, and copies.
        last: BTreeSet<VarId>,
        seen: &'a mut BTreeSet<FunId>,
        elsewhere: bool,
    }
    impl Lookups<'_> {
        fn is_last(&self, e: &Expr) -> bool {
            matches!(e, Expr::Var(v) | Expr::BorrowLoc(v) if self.last.contains(v))
        }
    }
    impl Visitor for Lookups<'_> {
        fn visit_stmt(&mut self, s: &Stmt) {
            if let Stmt::Let { pattern, value } = s {
                if let ([Some(v)], true) = (pattern.as_slice(), self.is_last(value)) {
                    self.last.insert(v.clone());
                }
            }
            crate::ir::visit::walk_stmt_default(self, s);
        }

        fn visit_expr(&mut self, e: &Expr) {
            let key = match e {
                Expr::Borrow {
                    step: PathStep::MapKey { key, .. },
                    ..
                } => Some(&**key),
                Expr::Call { fun, args, .. } if lends_mut_ref(self.program, *fun) => {
                    self.elsewhere |= !looks_up_last_param(self.program, *fun, self.seen);
                    args.last()
                }
                _ => None,
            };
            self.elsewhere |= key.is_some_and(|key| !self.is_last(key));
            crate::ir::visit::walk_expr_default(self, e);
        }
    }
    let Some(f) = program.functions.get(&fun).filter(|_| seen.insert(fun)) else {
        return true;
    };
    let mut lookups = Lookups {
        program,
        last: f
            .signature
            .params
            .iter()
            .rev()
            .take(1)
            .map(|p| p.var.clone())
            .collect(),
        seen,
        elsewhere: false,
    };
    lookups.visit_block(&f.body);
    !lookups.elsewhere
}

/// Whether `fun` returns a `&mut` besides the arguments it hands back.
fn lends_mut_ref(program: &Program, fun: FunId) -> bool {
    program.lookup_callee(fun).is_some_and(|callee| {
        let signature = callee.signature();
        let taken = signature.params.iter();
        let taken = taken.filter(|p| mut_inner(&p.ty).is_some()).count();
        returned_mut_refs(&signature.return_type).len() > taken
    })
}

/// `&mut` variables whose runtime path a user-package borrow produced and
/// every later step kept. A struct map key over a type param rides that
/// path as `AnyKey.ofDyn` only when a user-package function wrapped it
/// (`render_anykey_wrap`); a lemma-package function has no encoding for it
/// and leaves the `AnyKey.unit` placeholder. The map-key writeback recovers
/// such a key with `AnyKey.toDyn?` only for a child found here, because on
/// any other path the recovery answers `none` and the write is dropped.
///
/// A variable carries when it is
///
/// - bound by a map-key borrow in this body;
/// - a `&mut` a user-package callee returns that is not one of its own
///   `&mut` params handed back (stage 3 appends those after the declared
///   returns, in param order);
/// - a carrier handed back by a call it was passed to as a `&mut` argument,
///   whatever package the callee is in: `Mutation.set` keeps the path;
/// - a `WriteBack` / `WriteRef` / `Update` rebinding of a carrier.
///
/// Anything else is left out: a `&mut` a lemma-package callee returns, a
/// native's result, a branch join.
pub(in crate::render) fn collect_user_borrow_carriers(
    program: &Program,
    block: &Block,
    out: &mut std::collections::BTreeSet<VarId>,
) {
    struct W<'a> {
        program: &'a Program,
        out: &'a mut std::collections::BTreeSet<VarId>,
    }
    impl W<'_> {
        fn record_call(&mut self, pattern: &[Option<VarId>], fun: crate::ir::FunId, args: &[Expr]) {
            let Some(callee) = self.program.functions.get(&fun) else {
                return;
            };
            let single;
            let returns: &[crate::ir::Type] = match &callee.signature.return_type {
                crate::ir::Type::Tuple(slots) => slots,
                other => {
                    single = [other.clone()];
                    &single
                }
            };
            let params = &callee.signature.params;
            if returns.len() != pattern.len() || args.len() != params.len() {
                return;
            }
            let is_mut = |ty: &crate::ir::Type| matches!(ty, crate::ir::Type::MutableRef { .. });
            let mut_slots: Vec<usize> = (0..returns.len())
                .filter(|slot| is_mut(&returns[*slot]))
                .collect();
            let mut_params: Vec<usize> = (0..params.len())
                .filter(|param| is_mut(&params[*param].ty))
                .collect();
            if mut_slots.len() < mut_params.len() {
                return;
            }
            let declared = mut_slots.len() - mut_params.len();
            let user_callee =
                self.program.modules.get(&callee.module).is_some_and(|m| {
                    !crate::render::function::name_is_lemma_package(&m.package_name)
                });
            for (n, &slot) in mut_slots.iter().enumerate() {
                let Some(Some(bound)) = pattern.get(slot) else {
                    continue;
                };
                let carries = if n < declared {
                    user_callee
                } else {
                    let param = mut_params[n - declared];
                    returns[slot] == params[param].ty
                        && matches!(&args[param], Expr::Var(arg) if self.out.contains(arg))
                };
                if carries {
                    self.out.insert(bound.clone());
                }
            }
        }
    }
    impl Visitor for W<'_> {
        fn visit_block(&mut self, b: &Block) {
            for s in &b.stmts {
                if let Stmt::Let { pattern, value } = s {
                    if let Expr::Call { fun, args, .. } = value {
                        self.record_call(pattern, *fun, args);
                    } else if let [Some(v)] = pattern.as_slice() {
                        let carries = match value {
                            Expr::Borrow {
                                step: crate::ir::path::PathStep::MapKey { .. },
                                ..
                            } => true,
                            Expr::WriteBack {
                                node: crate::ir::BorrowNode::Reference(parent),
                                ..
                            } => self.out.contains(parent),
                            Expr::WriteRef { reference, .. } => {
                                matches!(reference.as_ref(), Expr::Var(r) if self.out.contains(r))
                            }
                            Expr::Update { base, .. } => {
                                let mut root = base.as_ref();
                                while let Expr::Update { base, .. } | Expr::ReadRef(base) = root {
                                    root = base.as_ref();
                                }
                                matches!(root, Expr::Var(r) if self.out.contains(r))
                            }
                            _ => false,
                        };
                        if carries {
                            self.out.insert(v.clone());
                        }
                    }
                    self.visit_expr(value);
                } else if let Stmt::Eval(e) = s {
                    self.visit_expr(e);
                }
            }
            walk_tail_value(self, &b.tail);
        }

        fn visit_expr(&mut self, e: &Expr) {
            walk_nested_blocks(self, e);
        }
    }
    let mut w = W { program, out };
    w.visit_block(block);
}

fn mut_inner(ty: &Type) -> Option<&Type> {
    match ty {
        Type::MutableRef { inner, .. } => Some(inner),
        _ => None,
    }
}

/// `(slot, inner type)` of every `&mut` in a return type.
fn returned_mut_refs(return_type: &Type) -> Vec<(usize, &Type)> {
    let slots = match return_type {
        Type::Tuple(slots) => slots.as_slice(),
        ty => std::slice::from_ref(ty),
    };
    let refs = slots.iter().enumerate();
    refs.filter_map(|(slot, ty)| Some((slot, mut_inner(ty)?)))
        .collect()
}

/// Where a call hands back the new state of its `&mut` arguments, as
/// `(argument, result slot)`. Stage 3 (`augment_return_type`) appends one slot
/// per `&mut` parameter, in order, to what the callee returns itself:
/// `remove(v: &mut vector<T>, i): T` becomes `(T, &mut vector<T>)`.
fn threaded_mut_slots(program: &Program, fid: FunId) -> Vec<(usize, usize)> {
    let Some(callee) = program.lookup_callee(fid) else {
        return Vec::new();
    };
    let signature = callee.signature();
    let args = signature.params.iter().enumerate();
    let args: Vec<_> = args
        .filter_map(|(arg, p)| Some((arg, mut_inner(&p.ty)?)))
        .collect();
    let slots = returned_mut_refs(&signature.return_type);
    let Some(own_results) = slots.len().checked_sub(args.len()) else {
        return Vec::new();
    };
    args.into_iter()
        .zip(&slots[own_results..])
        .filter(|((_, arg_ty), (_, slot_ty))| arg_ty == slot_ty)
        .map(|((arg, _), (slot, _))| (arg, *slot))
        .collect()
}

/// Whether `child` is a reference exactly as the call that borrowed it returned
/// it, so writing it back changes nothing. A write rebinds the variable.
pub(in crate::render) fn returned_unwritten(child: &Expr, ctx: &ExprCtx<'_>) -> bool {
    struct W<'a> {
        program: &'a Program,
        child: &'a VarId,
        found: bool,
    }
    impl Visitor for W<'_> {
        fn visit_stmt(&mut self, s: &Stmt) {
            if let Stmt::Let {
                pattern,
                value: Expr::Call { fun, .. },
            } = s
            {
                let slot = pattern.iter().position(|v| v.as_ref() == Some(self.child));
                if let (Some(slot), Some(callee)) = (slot, self.program.lookup_callee(*fun)) {
                    let params = &callee.signature().params;
                    let muts = params.iter().filter(|p| mut_inner(&p.ty).is_some()).count();
                    let threaded = threaded_mut_slots(self.program, *fun);
                    self.found |=
                        threaded.len() == muts && threaded.iter().all(|(_, s)| *s != slot);
                }
            }
            crate::ir::visit::walk_stmt_default(self, s);
        }
    }
    let (Some(child), Some(function)) = (
        plain_var(child),
        ctx.program.functions.get(&ctx.current_fn_id),
    ) else {
        return false;
    };
    let mut w = W {
        program: ctx.program,
        child,
        found: false,
    };
    w.visit_block(&function.body);
    w.found
}

/// Which result slot of a call is the container passed as which argument.
///
/// For a translated function that is the first `&mut` of its first parameter's
/// type, which also covers a receiver it returns itself: `update_price(self:
/// &mut Feed, ..): &mut Feed` on a `Table<_, Feed>` entry. Inner types are
/// compared only: `root` differs between the parameter and the result.
fn threaded_container_slots(program: &Program, fid: FunId) -> Vec<(usize, usize)> {
    let Some(f) = program.functions.get(&fid) else {
        return threaded_mut_slots(program, fid);
    };
    let receiver = f.signature.params.first().and_then(|p| mut_inner(&p.ty));
    returned_mut_refs(&f.signature.return_type)
        .into_iter()
        .find(|(_, inner)| receiver == Some(*inner))
        .map(|(slot, _)| (0, slot))
        .into_iter()
        .collect()
}

/// The variable of a call argument or block-tail slot: `v` or `v.val`.
pub(in crate::render) fn plain_var(e: &Expr) -> Option<&VarId> {
    match e {
        Expr::Var(v) => Some(v),
        Expr::ReadRef(inner) => match &**inner {
            Expr::Var(v) => Some(v),
            _ => None,
        },
        _ => None,
    }
}

/// Trace `e` back to a source borrowed-mut variable, walking through
/// `.val` projections, prior recorded derivatives, and direct
/// borrow-source variables.
///
/// Returns `Some(src)` where `src` is the variable that names the
/// upstream borrowed Mutation (e.g. the `let t = BorrowMapKey ...`
/// binding, or the second-slot pass-through of a borrow_mut'd
/// destructuring). Returns `None` otherwise.
pub(in crate::render) fn trace_to_borrow_mut_source(
    e: &Expr,
    borrow_sources: &BTreeMap<VarId, RuntimeBorrowSource>,
    borrow_mut_origins: &BTreeMap<VarId, BorrowMutOrigin>,
    derivatives: &BTreeMap<VarId, VarId>,
) -> Option<VarId> {
    let v = plain_var(e)?.clone();
    // Direct match: `v` is itself a borrowed-mut source.
    if borrow_sources.contains_key(&v) || borrow_mut_origins.contains_key(&v) {
        return Some(v);
    }
    // Transitive match: `v` was derived from a prior mutating-native call.
    derivatives.get(&v).cloned()
}

/// Walk a function body and record, for each variable `v` bound by
/// `Stmt::Let { pattern: [v], value: Call(<mutating_native>, [<src>.val, ...]) }`,
/// the source borrowed-mut variable that `v` "logically replaces".
///
/// The renderer uses this map at writeback sites to thread the new
/// container value back through the borrowed mutation's path -- which
/// is the only way to recover the runtime `.mapKey k` edge that
/// `Prover.Mutation.Mutation.writeBackGhostMapKey` needs.
///
/// Without this, the renderer wraps the new value in
/// `Mutation.ofLocal AnyKey ...` (empty path), the writeback can't
/// find the key, and the parent struct is silently left unchanged.
///
/// Which slot is which argument: see `threaded_container_slots`.
/// Transitive: `let t1 := Bag.add src.val k v; let t2 := Bag.add t1 k2 v2`
/// records both `t1 -> src` and `t2 -> src`.
pub(in crate::render) fn collect_borrow_mut_derivatives(
    program: &Program,
    block: &Block,
    borrow_sources: &BTreeMap<VarId, RuntimeBorrowSource>,
    borrow_mut_origins: &BTreeMap<VarId, BorrowMutOrigin>,
    out: &mut BTreeMap<VarId, VarId>,
) {
    struct W<'a> {
        program: &'a Program,
        borrow_sources: &'a BTreeMap<VarId, RuntimeBorrowSource>,
        borrow_mut_origins: &'a BTreeMap<VarId, BorrowMutOrigin>,
        out: &'a mut BTreeMap<VarId, VarId>,
    }
    impl Visitor for W<'_> {
        fn visit_stmt(&mut self, s: &Stmt) {
            if let Stmt::Let { pattern, value } = s {
                if let Expr::Call { fun, args, .. } = value {
                    for (arg, slot) in threaded_container_slots(self.program, *fun) {
                        let src = args.get(arg).and_then(|arg| {
                            trace_to_borrow_mut_source(
                                arg,
                                self.borrow_sources,
                                self.borrow_mut_origins,
                                self.out,
                            )
                        });
                        if let (Some(src), Some(Some(derived))) = (src, pattern.get(slot)) {
                            self.out.insert(derived.clone(), src);
                        }
                    }
                }
            }
            walk_stmt_value(self, s);
        }

        fn visit_expr(&mut self, e: &Expr) {
            walk_nested_blocks(self, e);
        }

        fn visit_tail(&mut self, t: &BlockTail) {
            walk_tail_value(self, t);
        }
    }
    let mut w = W {
        program,
        borrow_sources,
        borrow_mut_origins,
        out,
    };
    w.visit_block(block);
}

/// The `Mutation` that the value `e` is the new state of, given the variables
/// already traced: `v.val`, or what a native returned for a `&mut` argument.
///
/// `None` when `e` is a value of its own, `Some(None)` when it comes from a
/// `&mut` that has no name to recover.
pub(in crate::render) fn mutref_rebind_origin(
    program: &Program,
    e: &Expr,
    sources: &BTreeMap<VarId, Option<VarId>>,
) -> Option<Option<VarId>> {
    if let Some(v) = plain_var(e) {
        return Some(sources.get(v).cloned().unwrap_or_else(|| Some(v.clone())));
    }
    match e {
        Expr::ReadRef(_) => Some(None),
        Expr::Call { fun, args, .. } if program.natives.decls.contains_key(fun) => {
            match threaded_mut_slots(program, *fun).as_slice() {
                [(arg, 0)] => mutref_rebind_origin(program, args.get(*arg)?, sources),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Record, for each variable holding the bare new value of a `&mut`, the
/// `Mutation` it replaces: `let (x, v1) = remove(v0.val, 0)` records
/// `v1 -> v0`, transitively (`v2 = push_back(v1, ..)` is `v2 -> v0`).
/// `render_in_form` puts the value back on that `Mutation`, which keeps the
/// borrow path a later writeback reads its key or index from.
///
/// Broader than `collect_borrow_mut_derivatives`: `src` need not be a
/// recognized container borrow (`get_table_mut(self)` returning `&mut Table`
/// is enough), and a variable an `If` / `Match` joins is recorded when every
/// arm leaves the same `&mut` in it:
///
/// ```move
/// if (c) { v.remove(0); } else { v[0] = x; v.pop_back(); }
/// ```
///
/// `None` marks a bare value whose `&mut` is not known: every arm leaves one,
/// of different borrows. Rendering it as a `Mutation` would drop the write, so
/// `render_in_form` refuses.
pub(in crate::render) fn collect_mutref_rebind_sources(
    program: &Program,
    block: &Block,
    out: &mut BTreeMap<VarId, Option<VarId>>,
) {
    /// How a `Mutation` became the next version of another, on the same path.
    #[derive(Clone, Copy, PartialEq)]
    enum By {
        /// A translated function handed its argument back.
        Call,
        /// `write_back(ref(p) ..)`, `write_ref(p, ..)`.
        Write,
    }
    struct W<'a> {
        program: &'a Program,
        out: &'a mut BTreeMap<VarId, Option<VarId>>,
        previous: BTreeMap<VarId, (VarId, By)>,
    }
    impl W<'_> {
        fn root(&self, v: &VarId) -> Option<VarId> {
            self.out.get(v).cloned().unwrap_or_else(|| Some(v.clone()))
        }

        /// The oldest version of `v`, through calls and, if asked, writes.
        fn first_version(&self, v: &VarId, through_writes: bool) -> Option<VarId> {
            let mut v = self.root(v)?;
            for _ in 0..=self.previous.len() {
                match self.previous.get(&v) {
                    Some((previous, by)) if through_writes || *by == By::Call => {
                        v = self.root(previous)?
                    }
                    _ => return Some(v),
                }
            }
            None
        }

        fn join(&mut self, pattern: &[Option<VarId>], arms: Vec<&Block>) {
            let arms: Vec<_> = arms
                .into_iter()
                .filter(|arm| !matches!(arm.tail, BlockTail::Abort { .. }))
                .map(|arm| (arm, tail_slot_vars(arm, pattern.len())))
                .collect();
            for (slot, joined) in pattern.iter().enumerate() {
                let Some(joined) = joined else { continue };
                let Some(vars) = arms
                    .iter()
                    .map(|(_, vars)| vars.get(slot).cloned().flatten())
                    .collect::<Option<Vec<_>>>()
                else {
                    continue;
                };
                let common = |through_writes| {
                    let mut sources = vars.iter().map(|v| self.first_version(v, through_writes));
                    let source = sources.next()??;
                    (sources.all(|other| other.as_ref() == Some(&source))
                        && !arms.iter().any(|(arm, _)| binds(arm, &source)))
                    .then_some(source)
                };
                if let Some(source) = common(false) {
                    self.out.insert(joined.clone(), Some(source));
                } else if let Some(source) = common(true) {
                    if vars.iter().any(|v| self.out.contains_key(v)) {
                        self.out.insert(joined.clone(), Some(source));
                    } else {
                        self.previous.insert(joined.clone(), (source, By::Write));
                    }
                } else if vars.iter().all(|v| self.out.contains_key(v)) {
                    self.out.insert(joined.clone(), None);
                }
            }
        }
    }
    impl Visitor for W<'_> {
        fn visit_stmt(&mut self, s: &Stmt) {
            // The arms of an `If` / `Match` first: the join reads what they record.
            walk_stmt_value(self, s);
            let Stmt::Let { pattern, value } = s else {
                return;
            };
            match value {
                Expr::Call { fun, args, .. } => {
                    let native = self.program.natives.decls.contains_key(fun);
                    for (arg, slot) in threaded_mut_slots(self.program, *fun) {
                        let (Some(arg), Some(Some(derived))) = (args.get(arg), pattern.get(slot))
                        else {
                            continue;
                        };
                        if native {
                            if let Some(source) = mutref_rebind_origin(self.program, arg, self.out)
                            {
                                self.out.insert(derived.clone(), source);
                            }
                        } else if let Some(v) = plain_var(arg) {
                            self.previous.insert(derived.clone(), (v.clone(), By::Call));
                        }
                    }
                }
                Expr::WriteBack {
                    node: BorrowNode::Reference(parent),
                    world: None,
                    ..
                } => {
                    if let [Some(v)] = pattern.as_slice() {
                        self.previous.insert(v.clone(), (parent.clone(), By::Write));
                    }
                }
                Expr::WriteRef { reference, .. } => {
                    if let ([Some(v)], Expr::Var(parent)) = (pattern.as_slice(), &**reference) {
                        self.previous.insert(v.clone(), (parent.clone(), By::Write));
                    }
                }
                Expr::If {
                    then_branch,
                    else_branch,
                    ..
                } => self.join(pattern, vec![then_branch, else_branch]),
                Expr::Match { cases, .. } => {
                    self.join(pattern, cases.iter().map(|arm| &*arm.body).collect())
                }
                _ => {}
            }
        }

        fn visit_expr(&mut self, e: &Expr) {
            walk_nested_blocks(self, e);
        }

        fn visit_tail(&mut self, t: &BlockTail) {
            walk_tail_value(self, t);
        }
    }
    let mut w = W {
        program,
        out,
        previous: BTreeMap::new(),
    };
    w.visit_block(block);
}

/// Does a `let` anywhere in `block` bind `var`?
fn binds(block: &Block, var: &VarId) -> bool {
    struct W<'a> {
        var: &'a VarId,
        found: bool,
    }
    impl Visitor for W<'_> {
        fn visit_stmt(&mut self, s: &Stmt) {
            if let Stmt::Let { pattern, .. } = s {
                self.found |= pattern.iter().flatten().any(|v| v == self.var);
            }
            walk_stmt_value(self, s);
        }

        fn visit_expr(&mut self, e: &Expr) {
            walk_nested_blocks(self, e);
        }

        fn visit_tail(&mut self, t: &BlockTail) {
            walk_tail_value(self, t);
        }
    }
    let mut w = W { var, found: false };
    w.visit_block(block);
    w.found
}

/// Per-slot variable of a block's tail value, aligned with a
/// destructuring pattern of `arity` slots: `Tuple(es)` yields each
/// slot's `Var` (peeling one `ReadRef`), a single non-tuple tail
/// yields slot 0 for `arity == 1`. Non-var slots are `None`.
fn tail_slot_vars(block: &Block, arity: usize) -> Vec<Option<VarId>> {
    let as_var = |e: &Expr| plain_var(e).cloned();
    match &block.tail {
        BlockTail::Value(Expr::Tuple(es)) => es.iter().map(as_var).collect(),
        BlockTail::Value(e) if arity == 1 => vec![as_var(e)],
        _ => vec![None; arity],
    }
}

/// Walk a function body and find let-bound `BorrowLoc(x)` temps
/// whose every use is a `ReadRef(Var(v))` (i.e. the renderer would
/// emit them as `v.val`). For such temps the wrap+unwrap is a pure
/// round-trip; we record `v -> x` so the body renderer can drop the
/// `let v := Mutation.ofLocal AnyKey ...` statement and emit the
/// bare source `x` wherever `v` would otherwise be unwrapped.
///
/// This is a renderer-only peephole: the IR remains unchanged, so
/// downstream stages still see the BorrowLoc/ReadRef pair. It
/// eliminates `AnyKey` references in lemma function bodies whose
/// signatures don't expose Mutation, which is what triggers Lean's
/// "can't synthesize implicit argument `__MutKey`" failure at every
/// caller (see the Ascii / MoveOption.destroy_some case in
/// `plans/lean-pipeline/lake-build-remaining-errors.md`).
pub(in crate::render) fn collect_redundant_borrowloc(
    program: &Program,
    block: &Block,
    out: &mut BTreeMap<VarId, VarId>,
) {
    // First pass: collect candidate `(v, x)` from
    // `let v := BorrowLoc(x)` in any block reachable from the body.
    let mut candidates: BTreeMap<VarId, VarId> = BTreeMap::new();
    gather_borrowloc_candidates_block(block, &mut candidates);

    // Second pass: scan every use of every candidate `v`. A use is
    // PERMITTED if it appears as `ReadRef(Var(v))` (explicit `.val`
    // unwrap) or as `Var(v)` in a `Call` arg slot where the renderer
    // would auto-unwrap (callee is native, or callee param is not
    // `MutableRef`). Otherwise the candidate is DISQUALIFIED.
    let mut disqualified: std::collections::BTreeSet<VarId> = std::collections::BTreeSet::new();
    check_uses_block(program, block, &candidates, &mut disqualified);

    for (v, x) in candidates {
        if !disqualified.contains(&v) {
            out.insert(v, x);
        }
    }
}

pub(in crate::render) fn gather_borrowloc_candidates_block(
    block: &Block,
    out: &mut BTreeMap<VarId, VarId>,
) {
    struct W<'a> {
        out: &'a mut BTreeMap<VarId, VarId>,
    }
    impl Visitor for W<'_> {
        fn visit_stmt(&mut self, s: &Stmt) {
            if let Stmt::Let { pattern, value } = s {
                if let [Some(v)] = pattern.as_slice() {
                    if let Expr::BorrowLoc(x) = value {
                        self.out.insert(v.clone(), x.clone());
                    }
                }
            }
            walk_stmt_value(self, s);
        }

        fn visit_expr(&mut self, e: &Expr) {
            walk_nested_blocks(self, e);
        }

        fn visit_tail(&mut self, t: &BlockTail) {
            walk_tail_value(self, t);
        }
    }
    let mut w = W { out };
    w.visit_block(block);
}

pub(in crate::render) fn check_uses_block(
    program: &Program,
    block: &Block,
    candidates: &BTreeMap<VarId, VarId>,
    disqualified: &mut std::collections::BTreeSet<VarId>,
) {
    for s in &block.stmts {
        match s {
            Stmt::Let { pattern: _, value } => {
                if let Expr::BorrowLoc(_) = value {
                    // Skip -- this is a candidate introduction site.
                } else {
                    check_uses_expr(program, value, candidates, disqualified);
                }
            }
            Stmt::Eval(e) => check_uses_expr(program, e, candidates, disqualified),
        }
    }
    let tail_e = match &block.tail {
        BlockTail::Value(e) => e,
        BlockTail::Break { value, .. }
        | BlockTail::Continue { value, .. }
        | BlockTail::Return(value)
        | BlockTail::ReturnFromBlock { value, .. } => value,
        BlockTail::Abort { code } => code,
    };
    check_uses_expr(program, tail_e, candidates, disqualified);
}

pub(in crate::render) fn check_uses_expr(
    program: &Program,
    e: &Expr,
    candidates: &BTreeMap<VarId, VarId>,
    disqualified: &mut std::collections::BTreeSet<VarId>,
) {
    match e {
        Expr::Borrow { step, base } => {
            for __pe in step.exprs() {
                check_uses_expr(program, __pe, candidates, disqualified);
            }
            check_uses_expr(program, base, candidates, disqualified);
        }
        Expr::Update { step, base, value } => {
            for __pe in step.exprs() {
                check_uses_expr(program, __pe, candidates, disqualified);
            }
            check_uses_expr(program, base, candidates, disqualified);
            check_uses_expr(program, value, candidates, disqualified);
        }
        Expr::Var(v) if candidates.contains_key(v) => {
            // Bare `Var(v)` outside a `ReadRef` or auto-unwrapping
            // Call arg -- disqualify.
            disqualified.insert(v.clone());
        }
        Expr::ReadRef(inner) => {
            match inner.as_ref() {
                Expr::Var(v) if candidates.contains_key(v) => {
                    // Permitted use -- do not recurse.
                }
                other => check_uses_expr(program, other, candidates, disqualified),
            }
        }
        // `Call` args: a candidate `Var(v)` is permitted if the
        // callee auto-unwraps (callee is native, or callee's param
        // at that position is not `MutableRef`). Other args recurse
        // normally.
        Expr::Call { fun, args, .. } => {
            let callee = program.functions.get(fun);
            for (i, a) in args.iter().enumerate() {
                if let Expr::Var(v) = a {
                    if candidates.contains_key(v) {
                        // A native callee is absent from `program.functions`
                        // (it lives in `natives.decls`), so `callee` is
                        // `None` and this yields `false` (auto-unwrap,
                        // permitted) -- the param-type check subsumes the
                        // native case directly.
                        let callee_expects_mut = callee
                            .and_then(|f| f.signature.params.get(i))
                            .map(|p| matches!(p.ty, crate::ir::Type::MutableRef { .. }))
                            .unwrap_or(false);
                        if !callee_expects_mut {
                            // Auto-unwrap at render time -- permitted.
                            continue;
                        }
                    }
                }
                check_uses_expr(program, a, candidates, disqualified);
            }
        }
        // Recurse into all sub-expressions of compound forms.
        Expr::BinOp { lhs, rhs, .. } => {
            check_uses_expr(program, lhs, candidates, disqualified);
            check_uses_expr(program, rhs, candidates, disqualified);
        }
        Expr::UnOp { operand, .. } => check_uses_expr(program, operand, candidates, disqualified),
        Expr::Tuple(items) | Expr::Pack { fields: items, .. } => {
            for i in items {
                check_uses_expr(program, i, candidates, disqualified);
            }
        }
        Expr::Unpack { value, .. } => check_uses_expr(program, value, candidates, disqualified),
        Expr::Field { base, .. } => check_uses_expr(program, base, candidates, disqualified),
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            check_uses_expr(program, cond, candidates, disqualified);
            check_uses_block(program, then_branch, candidates, disqualified);
            check_uses_block(program, else_branch, candidates, disqualified);
        }
        Expr::Match {
            selector, cases, ..
        } => {
            check_uses_expr(program, selector, candidates, disqualified);
            for arm in cases {
                check_uses_block(program, &arm.body, candidates, disqualified);
            }
        }
        Expr::While {
            header,
            cond,
            body,
            iter_locals,
            header_exit_locals: _,
            live_out: _,
        } => {
            for (_, init) in iter_locals {
                check_uses_expr(program, init, candidates, disqualified);
            }
            check_uses_block(program, header, candidates, disqualified);
            check_uses_expr(program, cond, candidates, disqualified);
            check_uses_block(program, body, candidates, disqualified);
        }
        Expr::WriteRef { reference, value } => {
            check_uses_expr(program, reference, candidates, disqualified);
            check_uses_expr(program, value, candidates, disqualified);
        }
        Expr::WriteBack { child, .. } => {
            if candidates.contains_key(child) {
                disqualified.insert(child.clone());
            }
        }
        Expr::IsParent { child, .. } => {
            if candidates.contains_key(child) {
                disqualified.insert(child.clone());
            }
        }
        Expr::ToProp(inner) | Expr::ToBool(inner) => {
            check_uses_expr(program, inner, candidates, disqualified);
        }
        Expr::Quantifier { body, .. } => check_uses_block(program, body, candidates, disqualified),
        Expr::BitOp(_)
        | Expr::Var(_)
        | Expr::Const(_)
        | Expr::Unit
        | Expr::BorrowLoc(_)
        | Expr::BorrowGlobal(_) => {}
        Expr::LabeledBlock { .. } => {
            unreachable!("Expr::LabeledBlock should be eliminated by stage 7 helper extraction")
        }
    }
}

// ---------------------------------------------------------------------
// Adversarial coverage battery for the Visitor conversions. The borrow-
// source collectors must NOT descend into non-control-flow operand
// sub-expressions (`Call` arg / `BinOp` operand / `Borrow`/`Update`
// operand / `Field` base / `ReadRef` / `Abort` code) -- only into
// `If`/`Match`/`While`/`Quantifier` nested blocks, where `Stmt::Let`s
// live. These fixtures plant a target-shaped `Stmt::Let` in exactly
// those operand positions and assert each collector records NOTHING
// from them (matching the original hand-rolled `_in_expr` walks, which
// stopped at `_ => {}`). A regression that swapped `walk_nested_blocks`
// for the full `walk_expr_default` would record spurious entries and
// trip these.
#[cfg(test)]
mod conversion_tests {
    use super::*;
    use crate::ir::builder::{
        block, borrow_loc, call, eval, field, if_expr, just, let_stmt, let_stmt_pat, read_ref,
        tail_abort, tail_value, var,
    };
    use crate::ir::ops::BinOp;
    use crate::ir::path::PathStep;
    use crate::ir::{BorrowEdge, BorrowNode};

    fn lit0() -> Expr {
        Expr::Const(Const::UInt {
            bits: 64,
            value: U256::from(0u64),
        })
    }

    fn borrow_vec_index(base: Expr, index: Expr) -> Expr {
        Expr::Borrow {
            step: PathStep::VecIndex(Box::new(index)),
            base: Box::new(base),
        }
    }

    fn binop(op: BinOp, lhs: Expr, rhs: Expr) -> Expr {
        Expr::BinOp {
            op,
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        }
    }

    fn write_back_ref(parent: &str, child: &str) -> Expr {
        Expr::WriteBack {
            node: BorrowNode::Reference(parent.into()),
            edge: BorrowEdge::Direct,
            child: child.into(),
            world: None,
        }
    }

    /// An `If` whose then-branch contains `let bv := &base[0]`.
    fn if_with_borrow_let(bound: &str, base: &str) -> Expr {
        if_expr(
            var("c"),
            block(
                vec![let_stmt(&[bound], borrow_vec_index(var(base), lit0()))],
                tail_value(var(bound)),
            ),
            just(var("e")),
        )
    }

    /// The borrow-let nested in non-control-flow operand positions
    /// (Call arg / BinOp operand / Borrow base / Field base / ReadRef /
    /// Abort code) must NOT be recorded -- the walk stops before them.
    #[test]
    fn borrow_sources_does_not_descend_into_operands() {
        let cases = [
            call(0, vec![if_with_borrow_let("bv", "base")]),
            binop(BinOp::Add, if_with_borrow_let("bv", "base"), var("z")),
            borrow_vec_index(if_with_borrow_let("bv", "base"), lit0()),
            field(0, 0, if_with_borrow_let("bv", "base")),
            read_ref(if_with_borrow_let("bv", "base")),
        ];
        for value in cases {
            let b = block(vec![eval(value)], tail_value(Expr::Unit));
            let mut out = BTreeMap::new();
            collect_borrow_sources(&b, &mut out);
            assert!(
                out.is_empty(),
                "recorded a borrow nested in an operand: {out:?}"
            );
        }
        // Abort tail carrying the If -- IS recorded (the original
        // `collect_borrow_sources_in_tail` recurses into Abort.code).
        let b = block(vec![], tail_abort(if_with_borrow_let("bv", "base")));
        let mut out = BTreeMap::new();
        collect_borrow_sources(&b, &mut out);
        assert!(
            out.contains_key(&VarId::from("bv")),
            "Abort-tail If should be walked"
        );
    }

    /// Control-flow positions the walk DOES descend into still record:
    /// a borrow-let directly in an If branch block, plus forward
    /// inheritance through a following WriteBack reading the accumulator
    /// in SOURCE ORDER.
    #[test]
    fn borrow_sources_records_in_blocks_and_inherits_in_order() {
        let inner = if_expr(
            var("c"),
            block(
                vec![let_stmt(&["bv"], borrow_vec_index(var("base"), lit0()))],
                tail_value(var("bv")),
            ),
            just(var("e")),
        );
        let b = block(vec![eval(inner)], tail_value(Expr::Unit));
        let mut out = BTreeMap::new();
        collect_borrow_sources(&b, &mut out);
        assert!(out.contains_key(&VarId::from("bv")));

        // Forward inheritance: `c` inherits `p`'s source via WriteBack.
        let b2 = block(
            vec![
                let_stmt(&["p"], borrow_vec_index(var("base"), lit0())),
                let_stmt(&["c"], write_back_ref("p", "inner")),
            ],
            tail_value(Expr::Unit),
        );
        let mut out2 = BTreeMap::new();
        collect_borrow_sources(&b2, &mut out2);
        assert!(out2.contains_key(&VarId::from("p")));
        assert!(out2.contains_key(&VarId::from("c")));
    }

    /// `collect_borrow_mut_origins`: a 2-slot borrow_mut-shaped let
    /// nested in a Call arg must NOT be recorded; and `Abort.code` is
    /// NOT walked (this family's `_in_tail` skipped Abort).
    #[test]
    fn borrow_mut_origins_operand_and_abort_skip() {
        let two_slot_if = if_expr(
            var("c"),
            block(
                vec![let_stmt_pat(
                    vec![Some("v"), Some("parent")],
                    call(0, vec![var("p"), var("key")]),
                )],
                tail_value(var("parent")),
            ),
            just(var("e")),
        );
        let b = block(
            vec![eval(call(0, vec![two_slot_if.clone()]))],
            tail_value(Expr::Unit),
        );
        let mut out = BTreeMap::new();
        collect_borrow_mut_origins(&Program::default(), &b, &mut out);
        assert!(
            out.is_empty(),
            "recorded a 2-slot let nested in a Call arg: {out:?}"
        );

        // Abort-tail If -- this family skips Abort.code entirely.
        let b2 = block(vec![], tail_abort(two_slot_if));
        let mut out2 = BTreeMap::new();
        collect_borrow_mut_origins(&Program::default(), &b2, &mut out2);
        assert!(
            out2.is_empty(),
            "Abort.code must NOT be walked by this family: {out2:?}"
        );
    }

    /// The last argument of a helper is the key only when the helper looks that
    /// parameter up. One that derives its key internally
    /// (`borrow_or_create(&mut map) -> &mut V`, current-lending xoracle) has the
    /// `&mut` container there, and `entry(t, key, other)` has another value of
    /// the key's own type: the write went to that value's entry. A call that
    /// lends no reference (`remove(t, key)`) has no key to give, and neither has
    /// a container that is borrowed from again in place.
    #[test]
    fn borrow_mut_origins_take_only_a_key_the_helper_looks_up() {
        use crate::ir::Type;
        let mut prog = Program::default();
        let map_ty = Type::Vector(Box::new(Type::UInt(64)));
        let mut_map = Type::MutableRef {
            inner: Box::new(map_ty.clone()),
            root: Box::new(map_ty),
        };
        let entry = Expr::Borrow {
            step: PathStep::MapKey {
                key: Box::new(var("key")),
                key_type: Type::UInt(64),
                value_type: Type::UInt(64),
                df_value: None,
            },
            base: Box::new(var("updates")),
        };
        let lent = Type::MutableRef {
            inner: Box::new(Type::UInt(64)),
            root: Box::new(Type::UInt(64)),
        };
        let helper = |returned: &Type, params: Vec<(&str, Type)>| crate::ir::Function {
            module: 0,
            name: "helper".to_string(),
            signature: crate::ir::Signature {
                type_params: Vec::new(),
                params: params
                    .into_iter()
                    .map(|(n, ty)| crate::ir::Param {
                        name: n.to_string(),
                        var: VarId::from(n),
                        ty,
                    })
                    .collect(),
                return_type: Type::Tuple(vec![returned.clone(), mut_map.clone()]),
            },
            body: block(
                vec![let_stmt_pat(vec![Some("entry")], entry.clone())],
                tail_value(Expr::Unit),
            ),
            kind: crate::ir::FunctionKind::Source,
            effects: crate::ir::Effects::CONSERVATIVE,
            explicit_pure: false,
        };
        let map = ("updates", mut_map.clone());
        let (key, other) = (("key", Type::UInt(64)), ("other", Type::UInt(64)));
        let by_key = vec![map.clone(), key.clone()];
        for (id, returned, params) in [
            (0, &lent, vec![map.clone()]),
            (1, &lent, by_key.clone()),
            (2, &lent, vec![map, key, other]),
            (3, &Type::UInt(64), by_key),
        ] {
            prog.functions.insert(id, helper(returned, params));
        }
        let b = block(
            vec![
                let_stmt_pat(vec![Some("v0"), Some("m1")], call(0, vec![var("m0")])),
                let_stmt_pat(
                    vec![Some("v1"), Some("m2")],
                    call(1, vec![var("m1"), var("k")]),
                ),
                let_stmt_pat(
                    vec![Some("v2"), Some("m3")],
                    call(2, vec![var("m2"), var("k"), var("l")]),
                ),
                let_stmt_pat(
                    vec![Some("old"), Some("m4")],
                    call(3, vec![var("m3"), var("k")]),
                ),
                let_stmt_pat(
                    vec![Some("v3"), Some("updates")],
                    call(1, vec![var("m4"), var("k")]),
                ),
                let_stmt_pat(vec![Some("again")], entry),
            ],
            tail_value(Expr::Unit),
        );
        let mut out = BTreeMap::new();
        collect_borrow_mut_origins(&prog, &b, &mut out);
        for parent in ["m1", "m3", "m4", "updates"] {
            assert!(
                out.get(&VarId::from(parent))
                    .is_some_and(|o| o.key.is_none()),
                "{parent}: took an argument that is not the key of what is written: {out:?}"
            );
        }
        assert_eq!(
            out.get(&VarId::from("m2")).and_then(|o| o.key.clone()),
            Some(var("k"))
        );
    }

    /// `collect_user_borrow_carriers`: a `&mut` a user-package callee
    /// returns carries, and stays a carrier through a lemma-package call
    /// that hands it back and through a `WriteRef`. A `&mut` a
    /// lemma-package callee returns does not carry, nor does anything
    /// derived from it, nor a callee's own `&mut` param handed back.
    #[test]
    fn user_borrow_carriers_stop_at_a_lemma_package_borrow() {
        use crate::ir::Type;
        let mut_of = |ty: Type| Type::MutableRef {
            inner: Box::new(ty.clone()),
            root: Box::new(ty),
        };
        let holder = mut_of(Type::Vector(Box::new(Type::UInt(64))));
        let entry = mut_of(Type::UInt(64));
        let part = mut_of(Type::UInt(8));
        let function = |module: usize, param: Type, returned: Type| crate::ir::Function {
            module,
            name: "f".to_string(),
            signature: crate::ir::Signature {
                type_params: Vec::new(),
                params: vec![crate::ir::Param {
                    name: "p".to_string(),
                    var: VarId::from("p"),
                    ty: param.clone(),
                }],
                return_type: Type::Tuple(vec![returned, param]),
            },
            body: block(vec![], tail_value(Expr::Unit)),
            kind: crate::ir::FunctionKind::Source,
            effects: crate::ir::Effects::CONSERVATIVE,
            explicit_pure: false,
        };
        let module = |package: &str| crate::ir::Module {
            name: "m".to_string(),
            package_name: package.to_string(),
            address: String::new(),
            required_imports: Vec::new(),
            is_native: false,
        };
        let mut prog = Program::default();
        prog.modules.insert(0, module("client"));
        prog.modules.insert(1, module("Sui"));
        // 0: user `entry_mut(&mut Holder): &mut Entry`
        prog.functions
            .insert(0, function(0, holder.clone(), entry.clone()));
        // 1: lemma-package `entry_mut(&mut Holder): &mut Entry`
        prog.functions.insert(1, function(1, holder, entry.clone()));
        // 2: lemma-package `part_mut(&mut Entry): &mut Part`
        prog.functions.insert(2, function(1, entry, part));
        let b = block(
            vec![
                let_stmt_pat(vec![Some("c0"), Some("h1")], call(0, vec![var("h0")])),
                let_stmt_pat(vec![Some("s0"), Some("c1")], call(2, vec![var("c0")])),
                let_stmt(
                    &["c2"],
                    Expr::WriteRef {
                        reference: Box::new(var("c1")),
                        value: Box::new(var("x")),
                    },
                ),
                let_stmt_pat(vec![Some("d0"), Some("h2")], call(1, vec![var("h1")])),
                let_stmt_pat(vec![Some("t0"), Some("d1")], call(2, vec![var("d0")])),
            ],
            tail_value(Expr::Unit),
        );
        let mut out = std::collections::BTreeSet::new();
        collect_user_borrow_carriers(&prog, &b, &mut out);
        let expected: std::collections::BTreeSet<VarId> =
            ["c0", "c1", "c2"].into_iter().map(VarId::from).collect();
        assert_eq!(out, expected);
    }

    /// `gather_borrowloc_candidates`: a `let v := BorrowLoc(x)` nested
    /// in operand positions must NOT become a candidate. Drives the
    /// full `collect_redundant_borrowloc` and confirms an empty result.
    #[test]
    fn redundant_borrowloc_skips_operand_nested_borrowloc() {
        let prog = Program::default();
        let bl_if = if_expr(
            var("c"),
            block(
                vec![let_stmt(&["v"], borrow_loc("x"))],
                tail_value(read_ref(var("v"))),
            ),
            just(var("e")),
        );
        for value in [
            call(0, vec![bl_if.clone()]),
            binop(BinOp::Add, bl_if.clone(), var("z")),
            field(0, 0, bl_if.clone()),
        ] {
            let b = block(vec![eval(value)], tail_value(Expr::Unit));
            let mut cand = BTreeMap::new();
            gather_borrowloc_candidates_block(&b, &mut cand);
            assert!(
                cand.is_empty(),
                "candidate from operand-nested BorrowLoc: {cand:?}"
            );
            let mut out = BTreeMap::new();
            collect_redundant_borrowloc(&prog, &b, &mut out);
            assert!(out.is_empty());
        }
    }

    /// The program-aware collectors that key off `Expr::Call` shape
    /// must likewise not descend into operands. With no native match
    /// (empty Program) nothing is recorded regardless; this guards the
    /// walk shape itself (no panic, empty result) on operand-nested
    /// control flow.
    #[test]
    fn program_aware_collectors_walk_shape() {
        let prog = Program::default();
        let inner_if = if_expr(
            var("c"),
            block(
                vec![let_stmt(&["t"], call(1, vec![var("src"), var("k")]))],
                tail_value(var("t")),
            ),
            just(var("e")),
        );
        let b = block(vec![eval(call(0, vec![inner_if]))], tail_value(Expr::Unit));

        let mut m1 = BTreeMap::new();
        collect_map_borrow_sources(&prog, &b, &mut m1);
        assert!(m1.is_empty());

        let bs = BTreeMap::new();
        let bo = BTreeMap::new();
        let mut m2 = BTreeMap::new();
        collect_borrow_mut_derivatives(&prog, &b, &bs, &bo, &mut m2);
        assert!(m2.is_empty());

        let mut m3 = BTreeMap::new();
        collect_mutref_rebind_sources(&prog, &b, &mut m3);
        assert!(m3.is_empty());
    }
}
