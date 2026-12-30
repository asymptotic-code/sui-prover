//! Stage 7 phase 3b.5c -- abort verdicts of value-typed loops.
//!
//! In an `.aborts` body a labeled block (`all!` / `any!` / `find_index!`) or a
//! loop that yields a value is a function returning that value. Phases 3a.5,
//! 3a.5b, 3b.5 and 3b.5b turn such a function into an `AbortResult` when its
//! one consumption stands at a function's own top level. Anywhere else the
//! value function shipped alone and every abort inside it was lost:
//!
//! ```text
//! v.length() <= 5 && v.all!(|x| 100 / *x == 1)      f.aborts = NoAbort
//! ```
//!
//! Here the value function stays and gains a verdict, the same loops delivering
//! `AbortResult`. Each consumption `let v = block(args)` then guards on
//! `verdict(args)` exactly as a call to any abortable function guards on its
//! `.aborts`, at any depth and any number of times.

use std::collections::{BTreeMap, BTreeSet};

use super::aborts_variant::{
    callee_can_abort, count_calls_to, next_abort_var_suffix, retype_loop_accumulator_leaves,
    splice_function, AbortsMap, AccumulatorLeaf,
};
use super::option_aborts::{ensure_aborts_types, AbortsTypeIds, OPTION_NONE_TAG};
use crate::ir::expr::{Block, BlockTail, Expr, Stmt};
use crate::ir::function::{Function, FunctionKind, SpecKind};
use crate::ir::names::{after_name, is_aborts_family_name, verdict_name, while_name};
use crate::ir::ops::BinOp;
use crate::ir::path::PathStep;
use crate::ir::visit::{
    walk_expr_default, walk_expr_mut_default, walk_stmt_default, MutVisitor, Visitor,
};
use crate::ir::{FunId, Program, StructId, Type, VarId};

/// Functions that call each other and nothing else does but their consumers: a
/// labeled block with its loops, or the loops of one nest.
struct Unit {
    /// The labeled block; `None` for loops the `.aborts` function owns.
    block: Option<FunId>,
    members: Vec<(FunId, Function)>,
}

/// The value-typed units of the `.aborts` family as `loop_extract` left them.
pub struct Units(Vec<Unit>);

/// The value functions that got a verdict, the verdict's loop bodies, and the
/// functions that still drop an abort: a call that can abort is read without
/// its guard, or a loop's next iteration is lost.
pub struct Verdicts {
    faces: BTreeSet<FunId>,
    pub loop_bodies: BTreeSet<FunId>,
    unguarded: BTreeSet<FunId>,
}

pub fn snapshot(program: &mut Program) -> Units {
    let abort_result = ensure_aborts_types(program).option_abort_code_type();
    let value_typed = |f: &Function| f.signature.return_type != abort_result;
    let mut units = Vec::new();
    for (fid, f) in &program.functions {
        if !is_aborts_family_name(&f.name) {
            continue;
        }
        let loops = loops_of(program, *fid);
        let copy = |fid: &FunId| (*fid, program.functions[fid].clone());
        match f.kind {
            FunctionKind::Synthetic if is_labeled_block_name(&f.name) && value_typed(f) => units
                .push(Unit {
                    block: Some(*fid),
                    members: std::iter::once(fid).chain(&loops).map(copy).collect(),
                }),
            FunctionKind::Spec {
                kind: SpecKind::Aborts,
                ..
            } => {
                let open: BTreeSet<FunId> = loops
                    .into_iter()
                    .filter(|fid| value_typed(&program.functions[fid]))
                    .collect();
                units.extend(nests(program, open).into_iter().map(|nest| Unit {
                    block: None,
                    members: nest.iter().map(copy).collect(),
                }));
            }
            _ => {}
        }
    }
    Units(units)
}

pub(super) fn loops_of(program: &Program, parent_fid: FunId) -> Vec<FunId> {
    program
        .functions
        .iter()
        .filter(|(_, f)| {
            matches!(f.kind, FunctionKind::LoopBody { parent, .. }
                | FunctionKind::LoopAfter { parent, .. } if parent == parent_fid)
        })
        .map(|(fid, _)| *fid)
        .collect()
}

/// `loops` grouped by who calls whom.
fn nests(program: &Program, loops: BTreeSet<FunId>) -> Vec<BTreeSet<FunId>> {
    let mut nests: Vec<BTreeSet<FunId>> = Vec::new();
    for fid in &loops {
        let mut nest: BTreeSet<FunId> = count_calls_to(&program.functions[fid].body, &loops)
            .into_keys()
            .chain([*fid])
            .collect();
        nests.retain(|other| {
            let joined = !other.is_disjoint(&nest);
            if joined {
                nest.extend(other);
            }
            !joined
        });
        nests.push(nest);
    }
    nests
}

fn is_labeled_block_name(name: &str) -> bool {
    name.rsplit('.')
        .next()
        .and_then(|last| last.strip_prefix("labeled_"))
        .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
}

pub fn run(
    program: &mut Program,
    aborts_map: &AbortsMap,
    in_loop_afters: &BTreeSet<FunId>,
    units: &Units,
) -> Verdicts {
    let types = ensure_aborts_types(program);
    let abort_result = types.option_abort_code_type();
    let open: Vec<&Unit> = units
        .0
        .iter()
        .filter(|unit| {
            unit.members.iter().all(|(fid, _)| {
                program
                    .functions
                    .get(fid)
                    .is_some_and(|f| f.signature.return_type != abort_result)
            })
        })
        .collect();

    let mut verdicts = AbortsMap::new();
    let mut made = Verdicts {
        faces: BTreeSet::new(),
        loop_bodies: BTreeSet::new(),
        unguarded: BTreeSet::new(),
    };
    for unit in inner_first(program, aborts_map, &types, &open) {
        let (renamed, lossy) =
            add_verdict(program, aborts_map, in_loop_afters, &types, &verdicts, unit);
        made.unguarded.extend(lossy);
        let mut callees = aborts_map.clone();
        callees.extend(verdicts.iter().map(|(k, v)| (*k, *v)));
        for (fid, member) in &unit.members {
            made.faces.insert(*fid);
            if matches!(member.kind, FunctionKind::LoopBody { .. }) {
                made.loop_bodies.insert(renamed[fid]);
            }
            if reads_unguarded(
                program,
                types.option,
                &callees,
                true,
                &program.functions[&renamed[fid]].body,
            ) {
                made.unguarded.insert(renamed[fid]);
            }
        }
        verdicts.extend(renamed);
    }

    let added: BTreeSet<FunId> = verdicts.values().copied().collect();
    let hosts: Vec<FunId> = program
        .functions
        .iter()
        .filter(|(fid, f)| {
            is_aborts_family_name(&f.name)
                && f.signature.return_type == abort_result
                && !added.contains(fid)
        })
        .map(|(fid, _)| *fid)
        .collect();
    for host in hosts {
        guard_units(program, host, &verdicts);
        if reads_unguarded(
            program,
            types.option,
            &verdicts,
            false,
            &program.functions[&host].body,
        ) {
            made.unguarded.insert(host);
        }
    }
    made
}

/// The units that can abort, each after the units it reads.
fn inner_first<'u>(
    program: &Program,
    aborts_map: &AbortsMap,
    types: &AbortsTypeIds,
    open: &[&'u Unit],
) -> Vec<&'u Unit> {
    let owner: BTreeMap<FunId, usize> = open
        .iter()
        .enumerate()
        .flat_map(|(i, unit)| unit.members.iter().map(move |(fid, _)| (*fid, i)))
        .collect();
    let ids: BTreeSet<FunId> = owner.keys().copied().collect();
    let reads: Vec<BTreeSet<usize>> = open
        .iter()
        .enumerate()
        .map(|(i, unit)| {
            unit.members
                .iter()
                .flat_map(|(_, f)| count_calls_to(&f.body, &ids).into_keys())
                .map(|fid| owner[&fid])
                .filter(|read| *read != i)
                .collect()
        })
        .collect();
    let mut order = Vec::new();
    let mut seen: BTreeSet<usize> = BTreeSet::new();
    let mut aborting: BTreeSet<usize> = BTreeSet::new();
    while let Some(next) =
        (0..open.len()).find(|i| !seen.contains(i) && reads[*i].iter().all(|r| seen.contains(r)))
    {
        seen.insert(next);
        let own = open[next]
            .members
            .iter()
            .any(|(_, f)| drops_an_abort(program, aborts_map, types, &f.body));
        if own || !reads[next].is_disjoint(&aborting) {
            aborting.insert(next);
            order.push(open[next]);
        }
    }
    order
}

/// Whether a value-typed body reaches something that can abort.
fn drops_an_abort(
    program: &Program,
    aborts_map: &AbortsMap,
    types: &AbortsTypeIds,
    body: &Block,
) -> bool {
    struct Find<'a> {
        program: &'a Program,
        aborts_map: &'a AbortsMap,
        types: &'a AbortsTypeIds,
        found: bool,
    }
    impl Visitor for Find<'_> {
        fn visit_expr(&mut self, e: &Expr) {
            self.found |= match e {
                Expr::Call { fun, .. } => {
                    self.aborts_map.contains_key(fun) && callee_can_abort(self.program, *fun)
                }
                Expr::Borrow { step, .. } => {
                    matches!(step, PathStep::VecIndex(..) | PathStep::MapKey { .. })
                }
                Expr::Match { struct_id, .. } => *struct_id == self.types.option,
                _ => false,
            };
            walk_expr_default(self, e);
        }
        fn visit_tail(&mut self, t: &BlockTail) {
            self.found |= matches!(t, BlockTail::Abort { .. });
            crate::ir::visit::walk_tail_default(self, t);
        }
    }
    let mut find = Find {
        program,
        aborts_map,
        types,
        found: false,
    };
    find.visit_block(body);
    find.found
}

fn add_verdict(
    program: &mut Program,
    aborts_map: &AbortsMap,
    in_loop_afters: &BTreeSet<FunId>,
    types: &AbortsTypeIds,
    verdicts: &AbortsMap,
    unit: &Unit,
) -> (AbortsMap, BTreeSet<FunId>) {
    let first = program.next_function_id();
    let renamed: AbortsMap = unit
        .members
        .iter()
        .zip(first..)
        .map(|((old, _), new)| (*old, new))
        .collect();
    let chain: BTreeSet<FunId> = renamed.values().copied().collect();
    let mut callees = aborts_map.clone();
    callees.extend(verdicts.iter().map(|(k, v)| (*k, *v)));
    let owner = match unit.block {
        Some(block) => block,
        None => match unit.members[0].1.kind {
            FunctionKind::LoopBody { parent, .. } | FunctionKind::LoopAfter { parent, .. } => {
                parent
            }
            _ => unreachable!("a unit without a block holds loops"),
        },
    };
    let owner_name = program.functions[&owner].name.clone();
    let base = match unit.block {
        Some(_) => verdict_name(&owner_name),
        None => owner_name,
    };
    // A block's loops keep their slots under the verdict; loops of the
    // `.aborts` function itself take the next ones beside the originals.
    let shift = match unit.block {
        Some(_) => 0,
        None => loops_of(program, owner)
            .iter()
            .filter_map(|fid| loop_slot(&program.functions[fid].kind))
            .max()
            .map_or(0, |last| last + 1),
    };

    let mut lossy = BTreeSet::new();
    for (old, member) in &unit.members {
        let mut function = member.clone();
        let parent_verdict = unit.block.map_or(owner, |block| renamed[&block]);
        match &mut function.kind {
            FunctionKind::LoopBody { parent, slot } => {
                (*parent, *slot) = (parent_verdict, *slot + shift);
                function.name = while_name(&base, *slot);
            }
            FunctionKind::LoopAfter { parent, slot } => {
                (*parent, *slot) = (parent_verdict, *slot + shift);
                function.name = after_name(&base, *slot);
            }
            _ => function.name = base.clone(),
        }
        function.signature.return_type = types.option_abort_code_type();
        Renamer(&renamed).visit_block_mut(&mut function.body);
        bind_calls(program, &mut function.body, &callees);
        let continuations: usize = count_calls_to(&function.body, &chain).values().sum();
        retype_loop_accumulator_leaves(
            &mut function.body,
            &chain,
            types,
            &callees,
            &AccumulatorLeaf::Deaden,
            &mut 0,
        );
        let fid = renamed[old];
        if tail_calls(&function.body, &chain) != continuations {
            lossy.insert(fid);
        }
        let in_loop =
            matches!(member.kind, FunctionKind::LoopBody { .. }) || in_loop_afters.contains(old);
        program.functions.insert(fid, function);
        // `materialise` guarded what stands outside a loop. It left a block
        // inside a loop and the tail of a block alone.
        if in_loop
            || reads_unguarded(
                program,
                types.option,
                &callees,
                true,
                &program.functions[&fid].body,
            )
        {
            let fresh = next_abort_var_suffix(&program.functions[&fid].body);
            splice_function(program, fid, &callees, None, fresh);
        }
    }
    (renamed, lossy)
}

/// The calls to `chain` that `b` delivers as its own result.
fn tail_calls(b: &Block, chain: &BTreeSet<FunId>) -> usize {
    fn of_expr(e: &Expr, chain: &BTreeSet<FunId>) -> usize {
        match e {
            Expr::Call { fun, .. } => usize::from(chain.contains(fun)),
            Expr::If {
                then_branch,
                else_branch,
                ..
            } => tail_calls(then_branch, chain) + tail_calls(else_branch, chain),
            Expr::Match { cases, .. } => cases.iter().map(|c| tail_calls(&c.body, chain)).sum(),
            _ => 0,
        }
    }
    match &b.tail {
        BlockTail::Value(e) => of_expr(e, chain),
        BlockTail::Return(e) => of_expr(e, chain),
        _ => 0,
    }
}

fn loop_slot(kind: &FunctionKind) -> Option<u32> {
    match kind {
        FunctionKind::LoopBody { slot, .. } | FunctionKind::LoopAfter { slot, .. } => Some(*slot),
        _ => None,
    }
}

fn guard_units(program: &mut Program, host: FunId, verdicts: &AbortsMap) {
    let faces: BTreeSet<FunId> = verdicts.keys().copied().collect();
    let read = count_calls_to(&program.functions[&host].body, &faces);
    if read.is_empty() {
        return;
    }
    let mut body = program.functions[&host].body.clone();
    bind_calls(program, &mut body, verdicts);
    program.functions.get_mut(&host).unwrap().body = body;
    for face in read.keys() {
        let fresh = next_abort_var_suffix(&program.functions[&host].body);
        splice_function(program, host, verdicts, Some(*face), fresh);
    }
}

struct Renamer<'a>(&'a AbortsMap);

impl MutVisitor for Renamer<'_> {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        if let Expr::Call { fun, .. } = e {
            if let Some(new) = self.0.get(fun) {
                *fun = *new;
            }
        }
        walk_expr_mut_default(self, e);
    }
}

/// Bind the calls to `callees` that stand inside an expression or at a tail to
/// a `let` of their own: the splice sees calls in statement position only.
fn bind_calls(program: &Program, b: &mut Block, callees: &AbortsMap) {
    struct Bind<'a> {
        program: &'a Program,
        callees: &'a AbortsMap,
        before: Vec<Stmt>,
        next: usize,
    }
    impl Bind<'_> {
        fn fresh(&mut self) -> VarId {
            self.next += 1;
            format!("__lv_{}", self.next - 1).into()
        }
        fn flush(&mut self, stmts: &mut Vec<Stmt>) {
            stmts.append(&mut self.before);
        }
        fn bind(&mut self, e: &mut Expr, return_type: &Type) {
            let (pattern, value) = match return_type {
                Type::Tuple(items) => {
                    let vars: Vec<VarId> = items.iter().map(|_| self.fresh()).collect();
                    let tuple = Expr::Tuple(vars.iter().cloned().map(Expr::Var).collect());
                    (vars.into_iter().map(Some).collect(), tuple)
                }
                _ => {
                    let var = self.fresh();
                    (vec![Some(var.clone())], Expr::Var(var))
                }
            };
            self.before.push(Stmt::Let {
                pattern,
                value: std::mem::replace(e, value),
            });
        }
    }
    impl MutVisitor for Bind<'_> {
        fn visit_block_mut(&mut self, b: &mut Block) {
            let outer = std::mem::take(&mut self.before);
            for mut stmt in std::mem::take(&mut b.stmts) {
                let (Stmt::Let { value, .. } | Stmt::Eval(value)) = &mut stmt;
                match value {
                    Expr::Call { .. } => walk_expr_mut_default(self, value),
                    _ => self.visit_expr_mut(value),
                }
                self.flush(&mut b.stmts);
                b.stmts.push(stmt);
            }
            self.visit_tail_mut(&mut b.tail);
            self.flush(&mut b.stmts);
            self.before = outer;
        }
        fn visit_expr_mut(&mut self, e: &mut Expr) {
            match e {
                // A predicate body evaluates totally and binds its own variable.
                Expr::Quantifier { .. } => return,
                // The right side of a connective may not be reached.
                Expr::BinOp {
                    op: BinOp::And | BinOp::Or,
                    lhs,
                    ..
                } => return self.visit_expr_mut(lhs),
                _ => walk_expr_mut_default(self, e),
            }
            let Expr::Call { fun, .. } = e else {
                return;
            };
            if !self.callees.contains_key(fun) {
                return;
            }
            let Some(callee) = self.program.lookup_callee(*fun) else {
                return;
            };
            let return_type = callee.signature().return_type.clone();
            self.bind(e, &return_type);
        }
    }
    Bind {
        program,
        callees,
        before: Vec::new(),
        next: 0,
    }
    .visit_block_mut(b);
}

/// Whether `b` reads a call of `callees` that can abort, or a vector or map
/// element, outside the `NoAbort` arm of a match on its abort check.
pub(super) fn reads_unguarded(
    program: &Program,
    option: StructId,
    callees: &AbortsMap,
    elements: bool,
    b: &Block,
) -> bool {
    struct Check<'a> {
        program: &'a Program,
        callees: &'a AbortsMap,
        option: StructId,
        elements: bool,
        /// What a variable holding an abort check was computed from.
        checks: BTreeMap<VarId, (FunId, Vec<Expr>)>,
        guarded: Vec<(FunId, Vec<Expr>)>,
        found: bool,
    }
    impl Check<'_> {
        fn check_of(&self, e: &Expr) -> Option<(FunId, Vec<Expr>)> {
            match e {
                Expr::Call { fun, args, .. } => Some((*fun, args.clone())),
                Expr::Var(v) => self.checks.get(v).cloned(),
                Expr::If { cond, .. } => self.check_of(cond),
                Expr::Match { selector, .. } => self.check_of(selector),
                _ => None,
            }
        }
        fn is_guarded(&self, fun: FunId, args: &[Expr]) -> bool {
            self.guarded.iter().any(|(f, a)| *f == fun && a == args)
        }
    }
    impl Visitor for Check<'_> {
        fn visit_stmt(&mut self, s: &Stmt) {
            walk_stmt_default(self, s);
            if let Stmt::Let { pattern, value } = s {
                if let ([Some(v)], Some(check)) = (pattern.as_slice(), self.check_of(value)) {
                    self.checks.insert(v.clone(), check);
                }
            }
        }
        fn visit_expr(&mut self, e: &Expr) {
            match e {
                Expr::Quantifier { .. } => return,
                Expr::Match {
                    struct_id,
                    selector,
                    cases,
                } if *struct_id == self.option => {
                    self.visit_expr(selector);
                    let check = self.check_of(selector);
                    for arm in cases {
                        let depth = self.guarded.len();
                        if arm.variant == OPTION_NONE_TAG {
                            self.guarded.extend(check.clone());
                        }
                        self.visit_block(&arm.body);
                        self.guarded.truncate(depth);
                    }
                    return;
                }
                Expr::Call { fun, args, .. } => {
                    if let Some(verdict) = self.callees.get(fun) {
                        self.found |= callee_can_abort(self.program, *fun)
                            && !self.is_guarded(*verdict, args);
                    }
                }
                Expr::Borrow { step, base } if self.elements => {
                    let key = match step {
                        PathStep::VecIndex(key) => Some(key),
                        PathStep::MapKey { key, .. } => Some(key),
                        _ => None,
                    };
                    if let Some(key) = key {
                        let read = [base.as_ref(), key.as_ref()];
                        self.found |= !self.guarded.iter().any(|(_, args)| args.iter().eq(read));
                    }
                }
                _ => {}
            }
            walk_expr_default(self, e);
        }
    }
    let mut check = Check {
        program,
        callees,
        option,
        elements,
        checks: BTreeMap::new(),
        guarded: Vec::new(),
        found: false,
    };
    check.visit_block(b);
    check.found
}

/// Render an `.aborts` body as unmodelled when a function it reaches still drops
/// an abort: a `sorry` proves nothing, a wrong `NoAbort` does.
pub fn mark_unfaithful(program: &mut Program, aborts_map: &AbortsMap, made: &Verdicts) {
    let types = ensure_aborts_types(program);
    let abort_result = types.option_abort_code_type();
    let roots: Vec<FunId> = program
        .functions
        .iter()
        .filter(|(_, f)| {
            matches!(
                f.kind,
                FunctionKind::Spec {
                    kind: SpecKind::Aborts,
                    ..
                }
            )
        })
        .map(|(fid, _)| *fid)
        .collect();
    for root in roots {
        let prefix = format!("{}.", program.functions[&root].name);
        let module = program.functions[&root].module;
        let mut seen = BTreeSet::from([root]);
        let mut todo = vec![root];
        let mut dropped = false;
        while let Some(fid) = todo.pop() {
            let f = &program.functions[&fid];
            dropped |= made.unguarded.contains(&fid);
            if f.signature.return_type != abort_result {
                dropped |= drops_an_abort(program, aborts_map, &types, &f.body);
            }
            for callee in super::postcondition::collect_callees(&f.body) {
                // A value whose verdict its readers guard on is done with here.
                if !made.faces.contains(&callee)
                    && program
                        .functions
                        .get(&callee)
                        .is_some_and(|c| c.module == module && c.name.starts_with(&prefix))
                    && seen.insert(callee)
                {
                    todo.push(callee);
                }
            }
        }
        if dropped {
            eprintln!(
                "lean: `{}` drops an abort inside a helper -- rendered as unmodelled",
                program.functions[&root].name
            );
            program.unmodelled_functions.insert(root);
        }
    }
}
