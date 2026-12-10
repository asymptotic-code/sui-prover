//! Stage 4g -- ghost-variable threading + op lowering (spec-only).
//!
//! A standalone stage, independent of world/effects: it threads the
//! per-function SPEC-ONLY ghost variables recorded in
//! [`crate::ir::Program::ghost_vars`] and lowers the ghost ops
//! (`global` / `borrow_mut` reads, `set` / `*borrow_mut()=` writes) onto
//! those threaded variables.
//!
//! The threading mirrors the world transforms
//! (`stage_04_effects::{signatures, call_augment, body_tail}`) but
//! appends the ghost slots *after* the trailing `world` slot in params,
//! return tuples, call args, and tails. So this stage runs AFTER stage 4
//! (world threading -- the `world` slot must already be in place) and
//! BEFORE stage 5 (SSA -- which then versions the rebinds the op-lowering
//! introduces, so a post-write `global` read resolves to the written
//! value).
//!
//! Ghost is spec-only: these variables are NEVER materialised in
//! `World`/`TyCode`. Each ghost var threads as a value of type `V` under a
//! local id derived from its slot.
//!
//! A slot is the whole `(K, V)` instantiation, the identity Boogie gives the
//! cell (`$global_var__'<K>_<V>'`). A callee's slots are in its own type
//! parameters, so a call site passes, in the callee's order, the caller's
//! binder for each slot instantiated at the call's type arguments. Names are
//! never matched across functions. The fixpoint instantiates every callee's
//! set into its callers, so the binder is always in scope.
//!
//! Raw natives (`NativeDecl`) are not in `ghost_vars` from the upstream
//! analysis (they have no bytecode to analyse). Stage 2's
//! `ProgramBuilder::derive_native_ghost_seed` instead reads each native's
//! `#[spec(target=...)]` spec from the Move model and records the markers
//! it declares in [`crate::ir::Program::ghost_native_seed`]; this stage
//! folds that into `ghost_vars`, and the callee->caller fixpoint
//! propagates the set to every (spec-shadowed) caller. Each writing
//! native's Lean def (`lemmas/natives/...`) threads + RETURNS the written
//! values as positional typed slots, so the static native files never
//! name a spec-package marker.

use std::collections::{BTreeMap, BTreeSet, HashMap};

mod audit;

use crate::ir::analysis::type_of::substitute_type_params;
use crate::ir::borrow::BorrowNode;
use crate::ir::visit::{walk_expr_default, walk_expr_mut_default, MutVisitor, Visitor};
use crate::ir::{
    Block, BlockTail, Expr, FunId, MatchArm, Param, Program, Signature, Stmt, StructId, Type, VarId,
};

/// Run the ghost stage end-to-end: seed the native writers, complete the
/// threading set (callee->caller fixpoint), thread the vars through
/// signatures / call sites / body tails (mirroring world), then lower the
/// ghost ops onto the threaded vars (`global`/`borrow_mut` call -> the
/// var; `set` / the `SpecGlobalRoot` writeback -> rebind the var).
pub fn run(program: &mut Program) -> Result<(), GhostSlotCollapse> {
    // Datatype name tags, resolved once. The stage mutates
    // `program.ghost_vars` while it needs the tags, so carrying a map
    // rather than re-reading `&Program` keeps the borrows disjoint.
    let tags = build_struct_tags(program);
    seed_native_ghost_vars(program, &tags);
    ghost_vars_fixpoint(program, &tags);
    let opaque_plan = plan_opaque_ghost_outputs(program, &tags);
    sort_sets_sharing_a_marker(program, &tags);
    if std::env::var_os(audit::AUDIT_ENV).is_some() {
        audit::report(program, &tags);
    }
    refuse_collapsed_calls(program)?;
    augment_signatures(program, &tags);
    augment_call_sites(program, &tags);
    materialize_opaque_ghost_outputs(program, opaque_plan, &tags);
    augment_body_tails(program, &tags);
    lower_ghost_ops(program, &tags);
    Ok(())
}

/// Calls whose type arguments map two of the callee's ghost slots onto one
/// `(K, V)`. Refused for the whole run: see [`CollapsedCall`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GhostSlotCollapse {
    pub calls: Vec<CollapsedCall>,
}

/// One call site `callee<.., X, .., X, ..>` where the callee keeps two cells
/// that become one at this instantiation, e.g. `(K, T0)` and `(K, T1)` at
/// `T0 = T1 = X`.
///
/// The callee's Lean model is generic, so it computes two separate cells and
/// knows nothing of the order its writes would have landed in one. No choice
/// of output at the caller is the Move semantics, and picking one can make a
/// false spec provable. Upstream rejects the same shape as E0015 whenever it
/// can see a write; it cannot see writes through functions whose analysis set
/// it zeroed, and it allows a read-only collapse. This refuses both, so a
/// read-only collapse is over-refused.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CollapsedCall {
    pub caller: String,
    pub callee: String,
    pub slot: String,
}

impl std::fmt::Display for GhostSlotCollapse {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        writeln!(
            f,
            "ghost slot collapse: {} call(s) instantiate two ghost slots of the callee at one \
             (K, V), which the generic Lean model cannot represent. Call the callee with \
             distinct type arguments.",
            self.calls.len()
        )?;
        for c in &self.calls {
            writeln!(f, "  {} calls {} at slot {}", c.caller, c.callee, c.slot)?;
        }
        Ok(())
    }
}

impl std::error::Error for GhostSlotCollapse {}

/// Every call site mapping two of the callee's slots onto one, as
/// `(caller, callee, collapsed pair)`, once per caller, callee and pair.
pub(super) fn collapsed_calls(program: &Program) -> Vec<(FunId, FunId, (Type, Type))> {
    let mut out: Vec<(FunId, FunId, (Type, Type))> = Vec::new();
    for (caller, func) in &program.functions {
        for (callee, type_args) in collect_call_sites(&func.body) {
            let Some(set) = program.ghost_vars.get(&callee) else {
                continue;
            };
            let mut instantiated: Vec<(Type, Type)> = Vec::new();
            for (k, v) in set {
                let pair = (
                    substitute_type_params(k, &type_args),
                    substitute_type_params(v, &type_args),
                );
                if !instantiated.contains(&pair) {
                    instantiated.push(pair);
                    continue;
                }
                let site = (*caller, callee, pair);
                if !out.contains(&site) {
                    out.push(site);
                }
            }
        }
    }
    out
}

fn refuse_collapsed_calls(program: &Program) -> Result<(), GhostSlotCollapse> {
    let name = |fid: FunId| {
        program
            .lookup_callee(fid)
            .map_or_else(|| format!("fid{fid}"), |c| c.name().to_string())
    };
    let calls: Vec<CollapsedCall> = collapsed_calls(program)
        .into_iter()
        .map(|(caller, callee, (k, v))| CollapsedCall {
            caller: name(caller),
            callee: name(callee),
            slot: format!(
                "({}, {})",
                crate::render::dyn_type_universe::mangle(&k, program),
                crate::render::dyn_type_universe::mangle(&v, program)
            ),
        })
        .collect();
    if calls.is_empty() {
        Ok(())
    } else {
        Err(GhostSlotCollapse { calls })
    }
}

/// Datatype `StructId` -> stable NAME tag, for every datatype in the
/// program. See [`crate::render::struct_idx`].
pub(crate) type StructTags = HashMap<StructId, String>;

fn build_struct_tags(program: &Program) -> StructTags {
    program
        .structs
        .keys()
        .map(|sid| {
            (
                *sid,
                crate::render::struct_idx::struct_tag_name(*sid, program),
            )
        })
        .collect()
}

/// The binder of slot `(k, v)` in a function whose ghost set is `set`.
///
/// Derived from the marker datatype's NAME, never its `StructId`. The id is
/// positional -- it is handed out the first time a walk references the
/// datatype -- so a `__ghost_<struct_id>` binder was renamed by any change to
/// that walk, which moved every obligation fingerprint that mentions it. See
/// `render::struct_idx`.
fn ghost_varid(k: &Type, v: &Type, set: &[(Type, Type)], tags: &StructTags) -> VarId {
    VarId::from(format!("__ghost_{}", ghost_slot_name(k, v, set, tags)).as_str())
}

/// Identifier-safe name of slot `(k, v)` within `set`.
///
/// `<tag(K)>` while it is the set's only slot of that marker, so a function
/// with one instantiation of a marker keeps the name it has always had and
/// its fingerprints do not move. `<K with args>__V_<V>` once two slots share
/// the marker. The set is a function's own, so the same slot may be spelled
/// differently in a caller and a callee: threading goes through
/// [`CallThreading::caller_binders`], never through equal names. An op naming a
/// pair outside `set` (upstream zeroes a spec-shadowed function's set) follows
/// the same rule, so it can never land on a member's binder.
fn ghost_slot_name(k: &Type, v: &Type, set: &[(Type, Type)], tags: &StructTags) -> String {
    let tag = ghost_marker_tag(k, tags);
    let shared = set
        .iter()
        .any(|(ok, ov)| ghost_marker_tag(ok, tags) == tag && (ok != k || ov != v));
    if shared {
        ghost_slot_instantiation(k, v, tags)
    } else {
        tag.to_string()
    }
}

/// `<K with args>__V_<V>`, spelled from datatype names only.
fn ghost_slot_instantiation(k: &Type, v: &Type, tags: &StructTags) -> String {
    let prefix = |sid: StructId| {
        Some(
            tags.get(&sid)
                .unwrap_or_else(|| panic!("ghost slot names unknown StructId {sid}"))
                .clone(),
        )
    };
    format!(
        "{}__V_{}",
        crate::render::dyn_type_universe::mangle_with(k, &prefix),
        crate::render::dyn_type_universe::mangle_with(v, &prefix)
    )
}

/// Identifier-safe tag for a ghost marker type. A marker is always a
/// datatype (the `K` of `ghost::global<K, V>`); anything else never had
/// a valid Lean spelling here (a `Debug`-formatted `Type` is not an
/// identifier), so it is a bug, not a case to fall back on.
fn ghost_marker_tag<'a>(k: &Type, tags: &'a StructTags) -> &'a str {
    match k {
        Type::Struct { struct_id, .. } => tags
            .get(struct_id)
            .unwrap_or_else(|| panic!("ghost marker names unknown StructId {struct_id}"))
            .as_str(),
        other => panic!("ghost marker is not a datatype: {other:?}"),
    }
}

/// Sort a ghost-var set by the marker's NAME tag, then by instantiation -- the
/// deterministic order used everywhere (`Type` isn't `Ord`). Name order rather
/// than `StructId` order because the slots are POSITIONAL in the generated
/// `<fn>__ghost` signature: sorting by the positional id let a module rename
/// permute the slots of an untouched function. The instantiation breaks ties
/// between slots of one marker, which otherwise keep their insertion order, and
/// that follows the call-site walk.
fn sort_ghost_set(set: &mut [(Type, Type)], tags: &StructTags) {
    set.sort_by(|(ak, av), (bk, bv)| {
        ghost_marker_tag(ak, tags)
            .cmp(ghost_marker_tag(bk, tags))
            .then_with(|| {
                ghost_slot_instantiation(ak, av, tags).cmp(&ghost_slot_instantiation(bk, bv, tags))
            })
    });
}

/// The fixpoint sorts only a set it added to, so a function holding nothing but
/// its own ops keeps upstream's order, which follows symbol interning. Slots of
/// one marker must not depend on that. Any other set keeps its order, because
/// its signature and fingerprints must not move.
fn sort_sets_sharing_a_marker(program: &mut Program, tags: &StructTags) {
    for set in program.ghost_vars.values_mut() {
        let shares_a_marker = set.iter().enumerate().any(|(i, (k, _))| {
            set[i + 1..]
                .iter()
                .any(|(o, _)| ghost_marker_tag(o, tags) == ghost_marker_tag(k, tags))
        });
        if shares_a_marker {
            sort_ghost_set(set, tags);
        }
    }
}

/// Seed `program.ghost_vars` for the ghost-writing natives from the
/// model-derived [`crate::ir::Program::ghost_native_seed`] (built in
/// stage 2 by `ProgramBuilder::derive_native_ghost_seed` from each
/// native's `#[spec(target=...)]` spec). Each seeded native's
/// `<name>__ghost` Lean def threads + RETURNS these markers as positional
/// typed slots, sorted by struct_id; the renderer routes a threaded call
/// to that variant (`render::expr::call`).
fn seed_native_ghost_vars(program: &mut Program, tags: &StructTags) {
    let seed = std::mem::take(&mut program.ghost_native_seed);
    for (native_fid, mut markers) in seed {
        sort_ghost_set(&mut markers, tags);
        program.ghost_vars.insert(native_fid, markers);
    }
}

/// Ensures-published ghosts (the `SpecBalanceValue` pattern): a TRUSTED
/// spec whose ensures constrain a ghost `(K, V)` that the target impl's
/// body never realises (`(K, V) ∈ ghost_vars[spec] \ ghost_vars[impl]`
/// after the native-seeded fixpoint). Boogie realises the value by
/// havoc-and-assume at the opaque call; threading it as a passthrough
/// instead makes the stage-12 trusted axiom quantify over a free input
/// and become INCONSISTENT (derivably false -- ghost-support.md Part 4).
///
/// Plan: for each such pair, add the `(K, V)` to `ghost_vars[impl]` (so
/// the normal augmentation threads it) and return the plan; after
/// signature/call augmentation, [`materialize_opaque_ghost_outputs`]
/// synthesises one OPAQUE native per `(impl, K, V)` and rebinds the
/// threaded var to it at the impl's entry, so the impl's ghost output is
/// an underspecified-but-fixed function of its inputs that the trusted
/// axiom then constrains -- exactly assume-callee-ensures.
///
/// Over-approximation note: `ghost_vars[spec]` doesn't distinguish
/// ensures-reads from pre-call reads (bytecode temp-binds everything), so
/// a trusted spec that only PRE-reads an unrealised ghost also gets an
/// opaque output. That direction is sound (a caller obligation may become
/// unprovable, never an inconsistent axiom); the precise trigger would
/// need a backward slice into the ensures args.
///
/// Prove pairs are never opacified: their ghost ensures must be PROVEN,
/// which requires a realised callee chain -- an unrealised published
/// ghost there is an honestly unprovable obligation, not a hole to paper
/// over.
///
/// A ghost the SPEC itself realises (see [`spec_realizes_after_impl`])
/// is not published by the impl at all, so it is not opacified either:
/// the impl's Lean model stays exactly what its body realises. Without
/// this, a client spec such as `ghost::set<SpecTransferredObject, T>(sent)`
/// after `sui::transfer::public_transfer` grew a third ghost slot on the
/// framework function and broke every hand-written lemma about it.
///
/// That skip depends on which callees thread `K`, and planning a slot
/// adds `K` to the impl and (by the fixpoint) to its callers, so the plan
/// is iterated: each round plans what is not skipped, threads it, and the
/// next round re-checks every skip against the grown sets. Sets only
/// grow, so skips only shrink and the loop terminates. The fixpoint has
/// run on return. `realized` stays the pre-plan snapshot, so planning
/// never turns another pair into a "realised" one.
fn plan_opaque_ghost_outputs(program: &mut Program, tags: &StructTags) -> Vec<(FunId, Type, Type)> {
    let ops = resolve_ghost_op_fids(program);
    let realized_before = program.ghost_vars.clone();
    let mut planned: Vec<(FunId, Type, Type)> = Vec::new();
    loop {
        let mut round: Vec<(FunId, Type, Type)> = Vec::new();
        for (&spec_fid, &(impl_fid, _)) in &program.trusted_spec_to_impl {
            // Native impls are handled by the native seed + hand-written
            // `<name>__ghost` variants; only translated impls need synthesis.
            if !program.functions.contains_key(&impl_fid) {
                continue;
            }
            let Some(spec_set) = program.ghost_vars.get(&spec_fid) else {
                continue;
            };
            let realized = realized_before.get(&impl_fid);
            for (k, v) in spec_set {
                if !matches!(k, Type::Struct { .. }) {
                    continue;
                }
                if realized.is_some_and(|r| r.contains(&(k.clone(), v.clone()))) {
                    continue;
                }
                if planned
                    .iter()
                    .chain(&round)
                    .any(|(f, pk, pv)| *f == impl_fid && pk == k && pv == v)
                {
                    continue;
                }
                if program.functions.get(&spec_fid).is_some_and(|spec| {
                    spec_realizes_after_impl(&spec.body, impl_fid, k, v, &ops, &program.ghost_vars)
                }) {
                    continue;
                }
                round.push((impl_fid, k.clone(), v.clone()));
            }
        }
        if round.is_empty() {
            return planned;
        }
        for (impl_fid, k, v) in &round {
            let entry = program.ghost_vars.entry(*impl_fid).or_default();
            if !entry.contains(&(k.clone(), v.clone())) {
                entry.push((k.clone(), v.clone()));
            }
            sort_ghost_set(entry, tags);
        }
        planned.extend(round);
        // Propagate the planned (K, V)s to every (transitive) caller so
        // call sites thread them, and so the next round sees them.
        ghost_vars_fixpoint(program, tags);
    }
}

/// Whether ghost `K` may be the marker `t` (a call's marker type, after
/// substitution). A non-datatype (an unresolved type parameter) may be
/// anything; datatypes are compared by `StructId`, ignoring type args.
fn may_be_marker(t: &Type, k: &Type) -> bool {
    match (t, k) {
        (Type::Struct { struct_id: a, .. }, Type::Struct { struct_id: b, .. }) => a == b,
        _ => true,
    }
}

/// Whether the spec body writes ghost `(K, V)` itself before anything can
/// observe the impl's: no `K` read happens from the FIRST call to the impl up
/// to and including the value of a top-level `ghost::set<K, V>`. Then every
/// read of the slot after the impl call sees the spec's own value (or, before
/// the call, the caller's input), never the impl's, and the trusted axiom stays
/// consistent with the slot passing through the impl untouched. Only a write to
/// this exact slot counts; any other instantiation of `K` in the span counts as
/// a possible read, because its type arguments may coincide with this one's.
///
/// Deliberately syntactic and conservative. In the span, only calls to
/// the impl itself, ghost ops on another marker, and callees whose
/// (current) ghost set provably cannot contain `K` are allowed; any other
/// ghost op on `K` (`global`, `borrow_mut`, a nested `set`, a
/// `SpecGlobalRoot` writeback), any callee that threads `K` (a `K` read
/// in its ghost inputs), an impl call in the tail, no top-level write, or
/// no impl call at all keeps the opaque output. A statement that holds
/// the first impl call is scanned whole, so a read of `K` before the call
/// in that statement also keeps it.
fn spec_realizes_after_impl(
    body: &Block,
    impl_fid: FunId,
    k: &Type,
    v: &Type,
    ops: &GhostOpFids,
    ghost_vars: &BTreeMap<FunId, Vec<(Type, Type)>>,
) -> bool {
    struct Scan<'a> {
        impl_fid: FunId,
        k: &'a Type,
        ops: &'a GhostOpFids,
        ghost_vars: &'a BTreeMap<FunId, Vec<(Type, Type)>>,
        calls_impl: bool,
        may_read_k: bool,
    }

    impl Visitor for Scan<'_> {
        fn visit_expr(&mut self, e: &Expr) {
            match e {
                Expr::Call { fun, type_args, .. } => {
                    if *fun == self.impl_fid {
                        self.calls_impl = true;
                    } else if self.ops.read.contains(fun) || self.ops.set.contains(fun) {
                        if type_args.first().is_none_or(|t| may_be_marker(t, self.k)) {
                            self.may_read_k = true;
                        }
                    } else if self.ghost_vars.get(fun).is_some_and(|set| {
                        set.iter().any(|(ck, _)| {
                            may_be_marker(&substitute_type_params(ck, type_args), self.k)
                        })
                    }) {
                        self.may_read_k = true;
                    }
                }
                Expr::WriteBack {
                    node: BorrowNode::SpecGlobalRoot { type_args },
                    ..
                } if type_args.first().is_none_or(|t| may_be_marker(t, self.k)) => {
                    self.may_read_k = true
                }
                _ => {}
            }
            walk_expr_default(self, e);
        }
    }

    let scan = |visit: &dyn Fn(&mut Scan)| {
        let mut s = Scan {
            impl_fid,
            k,
            ops,
            ghost_vars,
            calls_impl: false,
            may_read_k: false,
        };
        visit(&mut s);
        (s.calls_impl, s.may_read_k)
    };

    if ops.set.is_empty() || scan(&|s: &mut Scan| s.visit_tail(&body.tail)).0 {
        return false;
    }
    let Some(first_call) = body
        .stmts
        .iter()
        .position(|stmt| scan(&|s: &mut Scan| s.visit_stmt(stmt)).0)
    else {
        return false;
    };
    for stmt in &body.stmts[first_call..] {
        let set_args = match stmt {
            Stmt::Eval(Expr::Call {
                fun,
                type_args,
                args,
            })
            | Stmt::Let {
                value:
                    Expr::Call {
                        fun,
                        type_args,
                        args,
                    },
                ..
            } if ops.set.contains(fun)
                && type_args.first() == Some(k)
                && type_args.get(1) == Some(v) =>
            {
                Some(args)
            }
            _ => None,
        };
        if let Some(args) = set_args {
            return !scan(&|s: &mut Scan| {
                for e in args {
                    s.visit_expr(e);
                }
            })
            .1;
        }
        if scan(&|s: &mut Scan| s.visit_stmt(stmt)).1 {
            return false;
        }
    }
    false
}

/// Materialise the [`plan_opaque_ghost_outputs`] plan. Runs AFTER
/// `augment_signatures` / `augment_call_sites` so the impl's signature
/// already carries every ghost slot: the opaque symbol takes the FULL
/// augmented param list (originals + world + ghost inputs -- the ghost
/// inputs matter for relational publishes like `ghost' == ghost + x`) and
/// returns `V`. The impl's entry gains
/// `let <slot binder> := <impl>__ghost_out_<slot name>(params...)`,
/// shadowing the passthrough param; SSA later versions the rebind and the
/// existing tail augmentation returns the rebound value. The renderer
/// emits each recorded native as a generated Lean `opaque` declaration in
/// the impl's module.
fn materialize_opaque_ghost_outputs(
    program: &mut Program,
    plan: Vec<(FunId, Type, Type)>,
    tags: &StructTags,
) {
    use crate::ir::natives::NativeDecl;
    for (impl_fid, k, v) in plan {
        let func = program
            .functions
            .get(&impl_fid)
            .expect("opaque ghost plan targets a translated impl");
        // Stub bodies render as sorry -- nothing to rebind or constrain.
        let is_stub =
            func.body.stmts.is_empty() && matches!(&func.body.tail, BlockTail::Value(Expr::Unit));
        if is_stub {
            continue;
        }
        // NAME tag, not `StructId`: this declaration name is rendered
        // verbatim into the generated Lean, so a positional id here
        // reintroduced the rename hazard `render::struct_idx` removes.
        let set = program
            .ghost_vars
            .get(&impl_fid)
            .map_or(&[][..], Vec::as_slice);
        let slot_name = ghost_slot_name(&k, &v, set, tags);
        let binder = ghost_varid(&k, &v, set, tags);
        let name = format!("{}__ghost_out_{}", func.name, slot_name);
        // Native callees receive VALUE form regardless of the IR
        // signature (the renderer unwraps Mutation args with `.val` --
        // see `callee_expects_mut` in `render/expr/call.rs`), so the
        // opaque's params peel `MutableRef` to the inner value type.
        let params: Vec<Param> = func
            .signature
            .params
            .iter()
            .map(|p| {
                let ty = match &p.ty {
                    Type::MutableRef { inner, .. } => (**inner).clone(),
                    other => other.clone(),
                };
                Param {
                    name: p.name.clone(),
                    var: p.var.clone(),
                    ty,
                }
            })
            .collect();
        let signature = Signature {
            type_params: func.signature.type_params.clone(),
            params,
            return_type: v.clone(),
        };
        let type_args: Vec<Type> = (0..signature.type_params.len())
            .map(|i| Type::TypeParam(i as u16))
            .collect();
        let args: Vec<Expr> = signature
            .params
            .iter()
            .map(|p| Expr::Var(p.var.clone()))
            .collect();
        let module = func.module;
        let opaque_fid = program.next_function_id();
        program.natives.decls.insert(
            opaque_fid,
            NativeDecl {
                module,
                name,
                signature,
                effects: crate::ir::Effects::PURE,
                explicit_pure: true,
                is_framework: false,
                spec_target: None,
                user_native: None,
            },
        );
        let rebind = Stmt::Let {
            pattern: vec![Some(binder)],
            value: Expr::Call {
                fun: opaque_fid,
                type_args,
                args,
            },
        };
        let func = program
            .functions
            .get_mut(&impl_fid)
            .expect("impl fid just read");
        func.body.stmts.insert(0, rebind);
        program
            .ghost_opaque_outputs
            .entry(impl_fid)
            .or_default()
            .push((k, v, opaque_fid));
    }
}

/// Callee->caller fixpoint: a function threads every ghost var its callees
/// thread. `ghost_vars[caller] ∪= ghost_vars[callee]` over the call graph
/// (incl native callees), to fixpoint. Generic callee ghosts are
/// instantiated at each call site using that call's `type_args`, so a
/// native ghost like `public_receive<T>` threads `Coin<X>` in a caller that
/// receives `Coin<X>`. Fixes spec-shadowed impls whose own analysis set was
/// zeroed by the upstream `reachable` guard (e.g. `transfer_coin` getting
/// the transfer ghosts via `public_transfer`).
fn ghost_vars_fixpoint(program: &mut Program, tags: &StructTags) {
    loop {
        let mut changed = false;
        let fids: Vec<FunId> = program.functions.keys().copied().collect();
        for fid in fids {
            let call_sites = collect_call_sites(&program.functions[&fid].body);
            let mut additions: Vec<(Type, Type)> = Vec::new();
            for (callee, type_args) in call_sites {
                if let Some(cset) = program.ghost_vars.get(&callee) {
                    for (k, v) in cset {
                        additions.push((
                            substitute_type_params(k, &type_args),
                            substitute_type_params(v, &type_args),
                        ));
                    }
                }
            }
            if additions.is_empty() {
                continue;
            }
            let entry = program.ghost_vars.entry(fid).or_default();
            for kv in additions {
                if !entry.contains(&kv) {
                    entry.push(kv);
                    changed = true;
                }
            }
            sort_ghost_set(entry, tags);
        }
        if !changed {
            break;
        }
    }
}

fn collect_call_sites(block: &Block) -> Vec<(FunId, Vec<Type>)> {
    struct CallSiteCollector {
        sites: Vec<(FunId, Vec<Type>)>,
    }

    impl Visitor for CallSiteCollector {
        fn visit_expr(&mut self, e: &Expr) {
            if let Expr::Call { fun, type_args, .. } = e {
                self.sites.push((*fun, type_args.clone()));
            }
            walk_expr_default(self, e);
        }
    }

    let mut collector = CallSiteCollector { sites: Vec::new() };
    collector.visit_block(block);
    collector.sites
}

/// Append the ghost value types `vs` as trailing return-tuple slots.
fn augment_return_type_with_ghosts(ret: Type, vs: &[Type]) -> Type {
    if vs.is_empty() {
        return ret;
    }
    match ret {
        Type::Tuple(mut items) => {
            items.extend(vs.iter().cloned());
            Type::Tuple(items)
        }
        Type::Unit => Type::Tuple(vs.to_vec()),
        other => {
            let mut items = vec![other];
            items.extend(vs.iter().cloned());
            Type::Tuple(items)
        }
    }
}

/// Transform B (ghost): per lifted function in `program.ghost_vars`,
/// append a typed `V` param + a trailing return slot per ghost var.
fn augment_signatures(program: &mut Program, tags: &StructTags) {
    let all: Vec<(FunId, Vec<(Type, Type)>)> = program
        .ghost_vars
        .iter()
        .map(|(fid, v)| (*fid, v.clone()))
        .collect();
    for (fid, vars) in all {
        if let Some(func) = program.functions.get_mut(&fid) {
            augment_one_signature(&mut func.signature, &vars, tags);
        } else if let Some(decl) = program.natives.decls.get_mut(&fid) {
            augment_one_signature(&mut decl.signature, &vars, tags);
        }
    }
}

/// Append the ghost params + return slots to one signature (lifted fn or
/// native). Idempotent.
fn augment_one_signature(sig: &mut Signature, vars: &[(Type, Type)], tags: &StructTags) {
    if let Some((k0, v0)) = vars.first() {
        let first = ghost_varid(k0, v0, vars, tags);
        if sig.params.iter().any(|p| p.var == first) {
            return;
        }
    }
    let binders: BTreeSet<VarId> = vars
        .iter()
        .map(|(k, v)| ghost_varid(k, v, vars, tags))
        .collect();
    assert_eq!(
        binders.len(),
        vars.len(),
        "two ghost slots spell the same binder: {vars:?}"
    );
    for (k, v) in vars {
        let var = ghost_varid(k, v, vars, tags);
        sig.params.push(Param {
            name: var.as_ref().to_string(),
            var,
            ty: v.clone(),
        });
    }
    let vs: Vec<Type> = vars.iter().map(|(_, v)| v.clone()).collect();
    let ret = std::mem::replace(&mut sig.return_type, Type::Unit);
    sig.return_type = augment_return_type_with_ghosts(ret, &vs);
}

// ---- Transforms C + D (ghost): call-site threading ----

/// A ghost callee as call sites see it, read after `augment_signatures` so
/// `arity` counts the ghost return slots. `slots` is in the callee's type
/// parameters and in its positional order.
struct GhostCallee {
    arity: usize,
    slots: Vec<(Type, Type)>,
}

fn ghost_callees(program: &Program) -> BTreeMap<FunId, GhostCallee> {
    program
        .ghost_vars
        .iter()
        .filter_map(|(fid, slots)| {
            let ret = program
                .lookup_callee(*fid)
                .map(|callee| &callee.signature().return_type)?;
            let arity = match ret {
                Type::Tuple(items) => items.len(),
                Type::Unit => 0,
                _ => 1,
            };
            Some((
                *fid,
                GhostCallee {
                    arity,
                    slots: slots.clone(),
                },
            ))
        })
        .collect()
}

/// Thread ghost vars through the calls in one caller's body.
struct CallThreading<'a> {
    callees: &'a BTreeMap<FunId, GhostCallee>,
    caller_set: &'a [(Type, Type)],
    tags: &'a StructTags,
}

impl CallThreading<'_> {
    /// The caller's binder for each of the callee's slots, in the callee's
    /// slot order, at this call's type arguments. The fixpoint put every
    /// instantiated slot in the caller's set, and [`refuse_collapsed_calls`]
    /// has ruled out two slots landing on one binder.
    fn caller_binders(&self, callee: &GhostCallee, type_args: &[Type]) -> Vec<VarId> {
        callee
            .slots
            .iter()
            .map(|(k, v)| {
                let k = substitute_type_params(k, type_args);
                let v = substitute_type_params(v, type_args);
                assert!(
                    self.caller_set.iter().any(|(ck, cv)| *ck == k && *cv == v),
                    "call threads ghost slot ({k:?}, {v:?}) its caller's set lacks"
                );
                ghost_varid(&k, &v, self.caller_set, self.tags)
            })
            .collect()
    }
}

/// Transform C+D (ghost): thread ghost vars into Calls to ghost callees
/// inside every ghost-threading caller's body.
fn augment_call_sites(program: &mut Program, tags: &StructTags) {
    let callees = ghost_callees(program);
    let callers: Vec<(FunId, Vec<(Type, Type)>)> = program
        .ghost_vars
        .iter()
        .map(|(fid, set)| (*fid, set.clone()))
        .collect();
    for (fid, caller_set) in callers {
        if let Some(func) = program.functions.get_mut(&fid) {
            let threading = CallThreading {
                callees: &callees,
                caller_set: &caller_set,
                tags,
            };
            rewrite_block(&mut func.body, &threading);
        }
    }
}

fn rewrite_block(block: &mut Block, threading: &CallThreading) {
    let stmts = std::mem::take(&mut block.stmts);
    block.stmts = stmts
        .into_iter()
        .map(|s| rewrite_stmt(s, threading))
        .collect();
    rewrite_tail_subblocks(&mut block.tail, threading);
}

fn rewrite_stmt(stmt: Stmt, threading: &CallThreading) -> Stmt {
    match stmt {
        Stmt::Eval(Expr::Call {
            fun,
            type_args,
            args,
        }) if threading.callees.contains_key(&fun) => {
            let callee = &threading.callees[&fun];
            let gvids = threading.caller_binders(callee, &type_args);
            let mut new_args = args;
            extend_args(&mut new_args, &gvids);
            let head = callee.arity.saturating_sub(gvids.len());
            let mut pattern: Vec<Option<VarId>> = (0..head).map(|_| None).collect();
            for v in gvids {
                pattern.push(Some(v));
            }
            Stmt::Let {
                pattern,
                value: Expr::Call {
                    fun,
                    type_args,
                    args: new_args,
                },
            }
        }
        Stmt::Let {
            pattern,
            value:
                Expr::Call {
                    fun,
                    type_args,
                    args,
                },
        } if threading.callees.contains_key(&fun) => {
            let callee = &threading.callees[&fun];
            let gvids = threading.caller_binders(callee, &type_args);
            if args_already_ghost_threaded(&args, &gvids) {
                return Stmt::Let {
                    pattern,
                    value: Expr::Call {
                        fun,
                        type_args,
                        args,
                    },
                };
            }
            let mut new_args = args;
            extend_args(&mut new_args, &gvids);
            let mut new_pattern = pattern;
            let head = callee.arity.saturating_sub(gvids.len());
            while new_pattern.len() < head {
                new_pattern.push(None);
            }
            for v in gvids {
                new_pattern.push(Some(v));
            }
            Stmt::Let {
                pattern: new_pattern,
                value: Expr::Call {
                    fun,
                    type_args,
                    args: new_args,
                },
            }
        }
        Stmt::Eval(e) => Stmt::Eval(rewrite_expr_subblocks(e, threading)),
        Stmt::Let { pattern, value } => Stmt::Let {
            pattern,
            value: rewrite_expr_subblocks(value, threading),
        },
    }
}

fn extend_args(args: &mut Vec<Expr>, gvids: &[VarId]) {
    for v in gvids {
        args.push(Expr::Var(v.clone()));
    }
}

fn args_already_ghost_threaded(args: &[Expr], gvids: &[VarId]) -> bool {
    if gvids.is_empty() || args.len() < gvids.len() {
        return false;
    }
    let tail = &args[args.len() - gvids.len()..];
    tail.iter()
        .zip(gvids)
        .all(|(a, v)| matches!(a, Expr::Var(av) if av == v))
}

/// Recurse into block-containing exprs (ghost calls live at Stmt
/// position, so only these need descent).
fn rewrite_expr_subblocks(expr: Expr, threading: &CallThreading) -> Expr {
    match expr {
        Expr::If {
            cond,
            mut then_branch,
            mut else_branch,
        } => {
            rewrite_block(&mut then_branch, threading);
            rewrite_block(&mut else_branch, threading);
            Expr::If {
                cond,
                then_branch,
                else_branch,
            }
        }
        Expr::Match {
            struct_id,
            selector,
            cases,
        } => {
            let cases = cases
                .into_iter()
                .map(
                    |MatchArm {
                         variant,
                         bindings,
                         mut body,
                     }| {
                        rewrite_block(&mut body, threading);
                        MatchArm {
                            variant,
                            bindings,
                            body,
                        }
                    },
                )
                .collect();
            Expr::Match {
                struct_id,
                selector,
                cases,
            }
        }
        Expr::While {
            mut header,
            cond,
            mut body,
            iter_locals,
            header_exit_locals,
            live_out,
        } => {
            rewrite_block(&mut header, threading);
            rewrite_block(&mut body, threading);
            Expr::While {
                header,
                cond,
                body,
                iter_locals,
                header_exit_locals,
                live_out,
            }
        }
        Expr::LabeledBlock {
            mut body,
            result_ty,
        } => {
            rewrite_block(&mut body, threading);
            Expr::LabeledBlock { body, result_ty }
        }
        // Quantifier bodies are pure predicates; a ghost-threaded call
        // inside one would need value-projection hoisting (cf. the world
        // pass). Not expected in v1 -- left as a documented gap.
        other => other,
    }
}

fn rewrite_tail_subblocks(tail: &mut BlockTail, threading: &CallThreading) {
    match tail {
        BlockTail::Value(e) => {
            let t = std::mem::replace(e, Expr::Unit);
            *e = rewrite_expr_subblocks(t, threading);
        }
        BlockTail::Break { value, .. }
        | BlockTail::Continue { value, .. }
        | BlockTail::Return(value)
        | BlockTail::ReturnFromBlock { value, .. } => {
            let t = std::mem::replace(&mut **value, Expr::Unit);
            **value = rewrite_expr_subblocks(t, threading);
        }
        BlockTail::Abort { code } => {
            let t = std::mem::replace(&mut **code, Expr::Unit);
            **code = rewrite_expr_subblocks(t, threading);
        }
    }
}

// ---- Transform E (ghost): body-tail augmentation ----

/// Append the threaded ghost vars to every `Return` / fall-off tail of
/// each ghost-threading function (after the world slot the world pass
/// already added).
fn augment_body_tails(program: &mut Program, tags: &StructTags) {
    let all: Vec<(FunId, Vec<VarId>)> = program
        .ghost_vars
        .iter()
        .map(|(fid, vars)| {
            (
                *fid,
                vars.iter()
                    .map(|(k, v)| ghost_varid(k, v, vars, tags))
                    .collect(),
            )
        })
        .collect();
    for (fid, gvids) in all {
        if gvids.is_empty() {
            continue;
        }
        if let Some(func) = program.functions.get_mut(&fid) {
            // Skip stub bodies (`[], Value(Unit)`) -- renderer emits sorry.
            let is_stub = func.body.stmts.is_empty()
                && matches!(&func.body.tail, BlockTail::Value(Expr::Unit));
            if is_stub {
                continue;
            }
            tail_in_block(&mut func.body, &gvids, /* top_level= */ true);
        }
    }
}

fn tail_in_block(block: &mut Block, gvids: &[VarId], top_level: bool) {
    for stmt in block.stmts.iter_mut() {
        let v = match stmt {
            Stmt::Let { value, .. } => value,
            Stmt::Eval(e) => e,
        };
        tail_recurse_expr(v, gvids);
    }
    match &mut block.tail {
        BlockTail::Return(value) => {
            tail_recurse_expr(value, gvids);
            if !value_already_ghost_augmented(value, gvids) {
                let t = std::mem::replace(&mut **value, Expr::Unit);
                **value = append_ghosts_to_value(t, gvids);
            }
        }
        BlockTail::Value(e) if top_level => {
            tail_recurse_expr(e, gvids);
            if !value_already_ghost_augmented(e, gvids) {
                let t = std::mem::replace(e, Expr::Unit);
                *e = append_ghosts_to_value(t, gvids);
            }
        }
        BlockTail::Value(e) => tail_recurse_expr(e, gvids),
        BlockTail::Break { value, .. } | BlockTail::Continue { value, .. } => {
            tail_recurse_expr(value, gvids)
        }
        BlockTail::Abort { code } => tail_recurse_expr(code, gvids),
        BlockTail::ReturnFromBlock { value, .. } => tail_recurse_expr(value, gvids),
    }
}

fn tail_recurse_expr(expr: &mut Expr, gvids: &[VarId]) {
    match expr {
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            tail_recurse_expr(cond, gvids);
            tail_in_block(then_branch, gvids, false);
            tail_in_block(else_branch, gvids, false);
        }
        Expr::Match {
            selector, cases, ..
        } => {
            tail_recurse_expr(selector, gvids);
            for MatchArm { body, .. } in cases.iter_mut() {
                tail_in_block(body, gvids, false);
            }
        }
        Expr::While {
            header, cond, body, ..
        } => {
            tail_in_block(header, gvids, false);
            tail_recurse_expr(cond, gvids);
            tail_in_block(body, gvids, false);
        }
        Expr::Quantifier { body, .. } => tail_in_block(body, gvids, false),
        Expr::LabeledBlock { body, .. } => tail_in_block(body, gvids, false),
        _ => {}
    }
}

/// Append the ghost vars as trailing tuple slots. `Unit` -> drop (a
/// unit return becomes just the threaded slots, matching the world tail
/// wrapping).
fn append_ghosts_to_value(value: Expr, gvids: &[VarId]) -> Expr {
    let mut items = match value {
        Expr::Tuple(items) => items,
        Expr::Unit => Vec::new(),
        other => vec![other],
    };
    for v in gvids {
        items.push(Expr::Var(v.clone()));
    }
    Expr::Tuple(items)
}

fn value_already_ghost_augmented(value: &Expr, gvids: &[VarId]) -> bool {
    if let Expr::Tuple(items) = value {
        if items.len() >= gvids.len() && !gvids.is_empty() {
            let tail = &items[items.len() - gvids.len()..];
            return tail
                .iter()
                .zip(gvids)
                .all(|(it, v)| matches!(it, Expr::Var(av) if av == v));
        }
    }
    false
}

// ---- Phase 2: op lowering ----
//
// A simple mechanical translation: after threading, rewrite each spec
// ghost op onto the threaded variable of its `(K, V)` slot so the
// `.ensures` read/write the REAL threaded value instead of the `Ghost.*`
// render stubs. One fixed replacement per op, no dataflow tracking:
//
//   ghost::global<K,V>()  /  ghost::borrow_mut<K,V>()  -> <slot binder>     (read the value)
//   ghost::set<K,V>(e)                                 -> let <slot binder> := e
//   write_back(SpecGlobalRoot<K,V> <- c)               -> let <slot binder> := c
//
// Reads are wholesale `Call -> Var` substitutions wherever the walk finds
// them. Writes rebind the threaded var: `set` from its value arg, the
// `SpecGlobalRoot` writeback from its committed child temp. The
// intervening `*r := e` WriteRef of a `*borrow_mut() = e` write is left
// UNTOUCHED -- with `r` now the threaded var it renders through the
// existing `Mutation` machinery and the writeback rebind commits the
// result. We deliberately do NOT collapse it to a clean `__ghost := e`:
// the mechanical translation is the point. `declare_global(_mut)` /
// `havoc_global` never reach this stage (eliminated upstream), so they
// need no handling.
//
// Runs pre-SSA, so SSA versions the rebinds: a `global` read AFTER the
// impl call resolves to the native's written value, one before a write to
// the prior value.

/// Resolved ghost-op native `FunId`s. A ghost op is a `Call` whose `fun`
/// is one of these.
struct GhostOpFids {
    /// `global` / `borrow_mut` -- read the ghost's current value.
    read: Vec<FunId>,
    /// `set` -- the value arg becomes the new threaded value.
    set: Vec<FunId>,
}

impl GhostOpFids {
    fn is_empty(&self) -> bool {
        self.read.is_empty() && self.set.is_empty()
    }
}

fn resolve_ghost_op_fids(program: &Program) -> GhostOpFids {
    let f = |name: &str| program.native_id_by_name("Prover", "ghost", name);
    let mut read = Vec::new();
    for n in ["global", "borrow_mut"] {
        read.extend(f(n));
    }
    let set: Vec<FunId> = f("set").into_iter().collect();
    GhostOpFids { read, set }
}

/// Lower the spec ghost ops in every ghost-threading function onto the
/// threaded slot variables (see the section comment above).
fn lower_ghost_ops(program: &mut Program, tags: &StructTags) {
    let fids = resolve_ghost_op_fids(program);
    if fids.is_empty() {
        return;
    }
    let targets: Vec<FunId> = program
        .ghost_vars
        .keys()
        .copied()
        .filter(|f| program.functions.contains_key(f))
        .collect();
    for fid in targets {
        let func = program
            .functions
            .get_mut(&fid)
            .expect("ghost target is a function");
        let set = program.ghost_vars.get(&fid).map_or(&[][..], Vec::as_slice);
        let value_aliases = set
            .iter()
            .map(|(k, v)| ghost_varid(k, v, set, tags))
            .collect();
        GhostOpLowering {
            fids: &fids,
            set,
            tags,
            value_aliases,
        }
        .visit_block_mut(&mut func.body);
    }
}

/// The slot a ghost op names: `type_args` is `[K, V]`.
fn op_binder(type_args: &[Type], set: &[(Type, Type)], tags: &StructTags) -> VarId {
    ghost_varid(&type_args[0], &type_args[1], set, tags)
}

/// `set<K,V>(value)` / writeback -> rebind the threaded var.
fn ghost_set_rebind(
    type_args: &[Type],
    mut args: Vec<Expr>,
    set: &[(Type, Type)],
    tags: &StructTags,
) -> Stmt {
    let value = if args.is_empty() {
        Expr::Unit
    } else {
        args.remove(0)
    };
    Stmt::Let {
        pattern: vec![Some(op_binder(type_args, set, tags))],
        value,
    }
}

fn spec_global_writeback_rebind(
    type_args: &[Type],
    child: &VarId,
    set: &[(Type, Type)],
    tags: &StructTags,
) -> Stmt {
    Stmt::Let {
        pattern: vec![Some(op_binder(type_args, set, tags))],
        value: Expr::Var(child.clone()),
    }
}

/// In-place op-lowering pass. Reads (`global`/`borrow_mut`) become the
/// threaded var via `visit_expr_mut` (wholesale replacement, any position);
/// writes (`set` / the `SpecGlobalRoot` writeback) become a rebind at the
/// statement level. The shared [`MutVisitor`] walk handles all nested-block
/// recursion.
struct GhostOpLowering<'a> {
    fids: &'a GhostOpFids,
    set: &'a [(Type, Type)],
    tags: &'a StructTags,
    value_aliases: BTreeSet<VarId>,
}

impl GhostOpLowering<'_> {
    fn lower_stmt(&mut self, stmt: Stmt) -> Stmt {
        match stmt {
            // set<K,V>(e) -> rebind the slot's binder := e.
            Stmt::Eval(Expr::Call {
                fun,
                type_args,
                args,
            })
            | Stmt::Let {
                value:
                    Expr::Call {
                        fun,
                        type_args,
                        args,
                    },
                ..
            } if self.fids.set.contains(&fun) => {
                ghost_set_rebind(&type_args, args, self.set, self.tags)
            }

            // write_back(SpecGlobalRoot<K,V> <- c) -> rebind the slot's binder := c.
            Stmt::Eval(Expr::WriteBack {
                node: BorrowNode::SpecGlobalRoot { type_args },
                child,
                ..
            })
            | Stmt::Let {
                value:
                    Expr::WriteBack {
                        node: BorrowNode::SpecGlobalRoot { type_args },
                        child,
                        ..
                    },
                ..
            } => spec_global_writeback_rebind(&type_args, &child, self.set, self.tags),

            // Default: recurse; `visit_expr_mut` replaces ghost reads in place.
            Stmt::Eval(mut e) => {
                self.visit_expr_mut(&mut e);
                Stmt::Eval(e)
            }
            Stmt::Let { pattern, mut value } => {
                self.visit_expr_mut(&mut value);
                self.record_value_aliases(&pattern, &value);
                Stmt::Let { pattern, value }
            }
        }
    }

    fn record_value_aliases(&mut self, pattern: &[Option<VarId>], value: &Expr) {
        if pattern.len() != 1 {
            return;
        }
        let Some(alias) = &pattern[0] else {
            return;
        };
        let Expr::Var(source) = value else {
            return;
        };
        if self.value_aliases.contains(source) {
            self.value_aliases.insert(alias.clone());
        }
    }
}

impl MutVisitor for GhostOpLowering<'_> {
    fn visit_block_mut(&mut self, b: &mut Block) {
        let aliases_at_entry = self.value_aliases.clone();
        let stmts = std::mem::take(&mut b.stmts);
        b.stmts = stmts.into_iter().map(|s| self.lower_stmt(s)).collect();
        self.visit_tail_mut(&mut b.tail);
        self.value_aliases = aliases_at_entry;
    }

    fn visit_expr_mut(&mut self, e: &mut Expr) {
        if let Expr::Call { fun, type_args, .. } = e {
            if self.fids.read.contains(fun) {
                *e = Expr::Var(op_binder(type_args, self.set, self.tags));
                return;
            }
        }
        if let Expr::ReadRef(inner) = e {
            self.visit_expr_mut(inner);
            if let Expr::Var(v) = inner.as_ref() {
                if self.value_aliases.contains(v) {
                    *e = Expr::Var(v.clone());
                }
            }
            return;
        }
        walk_expr_mut_default(self, e);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{BinOp, Const, Effects, Function, FunctionKind};

    fn empty_sig() -> Signature {
        Signature {
            type_params: Vec::new(),
            params: Vec::new(),
            return_type: Type::Unit,
        }
    }

    fn source_function(name: &str, body: Block) -> Function {
        Function {
            module: 0,
            name: name.to_string(),
            signature: empty_sig(),
            body,
            kind: FunctionKind::Source,
            effects: Effects::PURE,
            explicit_pure: false,
        }
    }

    fn vid(name: &str) -> VarId {
        VarId::from(name)
    }

    fn binder(marker: &Type, tags: &StructTags) -> VarId {
        ghost_varid(marker, &Type::Bool, &[(marker.clone(), Type::Bool)], tags)
    }

    /// Register a datatype so `build_struct_tags` can name it. Ghost
    /// binders are derived from the datatype NAME, so a fixture that
    /// leaves `program.structs` empty has no name to derive from.
    fn register_struct(program: &mut Program, sid: crate::ir::StructId, name: &str) -> Type {
        program
            .modules
            .entry(0)
            .or_insert_with(|| crate::ir::Module {
                name: "m".to_string(),
                package_name: String::new(),
                address: String::new(),
                required_imports: Vec::new(),
                is_native: false,
            });
        program.structs.insert(
            sid,
            crate::ir::Struct {
                module_id: 0,
                name: name.to_string(),
                qualified_name: format!("m::{name}"),
                type_params: Vec::new(),
                fields: Vec::new(),
                variants: None,
                is_native: false,
            },
        );
        Type::Struct {
            struct_id: sid,
            type_args: Vec::new(),
        }
    }

    #[test]
    fn fixpoint_instantiates_generic_callee_ghost_at_call_site() {
        let callee = 10;
        let caller = 20;
        let marker = Type::Struct {
            struct_id: 7,
            type_args: Vec::new(),
        };
        let received_coin = Type::Struct {
            struct_id: 42,
            type_args: vec![Type::TypeParam(0)],
        };

        let mut program = Program::default();
        register_struct(&mut program, 7, "Marker");
        register_struct(&mut program, 42, "Coin");
        program
            .ghost_vars
            .insert(callee, vec![(marker.clone(), Type::TypeParam(0))]);
        program.functions.insert(
            caller,
            source_function(
                "caller",
                Block {
                    stmts: vec![Stmt::Eval(Expr::Call {
                        fun: callee,
                        type_args: vec![received_coin.clone()],
                        args: Vec::new(),
                    })],
                    tail: BlockTail::Value(Expr::Unit),
                },
            ),
        );

        let tags = build_struct_tags(&program);
        ghost_vars_fixpoint(&mut program, &tags);

        assert_eq!(
            program.ghost_vars.get(&caller),
            Some(&vec![(marker, received_coin)])
        );
    }

    #[test]
    fn trusted_unrealized_published_ghost_gets_opaque_output() {
        let spec_fid = 1;
        let impl_fid = 2;
        let marker = Type::Struct {
            struct_id: 9,
            type_args: Vec::new(),
        };

        let mut program = Program::default();
        register_struct(&mut program, 9, "Marker");
        program
            .trusted_spec_to_impl
            .insert(spec_fid, (impl_fid, crate::ir::TrustReason::NonProve));
        program
            .ghost_vars
            .insert(spec_fid, vec![(marker.clone(), Type::Bool)]);
        program.functions.insert(
            spec_fid,
            source_function(
                "impl_spec",
                Block {
                    stmts: vec![Stmt::Eval(Expr::Call {
                        fun: impl_fid,
                        type_args: Vec::new(),
                        args: Vec::new(),
                    })],
                    tail: BlockTail::Value(Expr::Unit),
                },
            ),
        );
        program.functions.insert(
            impl_fid,
            source_function(
                "impl",
                Block {
                    stmts: Vec::new(),
                    tail: BlockTail::Value(Expr::Const(Const::Bool(true))),
                },
            ),
        );

        let tags = build_struct_tags(&program);
        run(&mut program).unwrap();

        let outputs = program
            .ghost_opaque_outputs
            .get(&impl_fid)
            .expect("impl gets an opaque ghost output");
        assert_eq!(outputs.len(), 1);
        let (k, v, opaque_fid) = &outputs[0];
        assert_eq!(k, &marker);
        assert_eq!(v, &Type::Bool);
        let decl = &program.natives.decls[opaque_fid];
        assert_eq!(decl.name, "impl__ghost_out_m__Marker");
        assert_eq!(decl.signature.return_type, Type::Bool);
        // The impl threads the ghost and its entry rebinds it to the
        // opaque call (shadowing the passthrough param).
        assert_eq!(
            program.ghost_vars.get(&impl_fid),
            Some(&vec![(marker.clone(), Type::Bool)])
        );
        let impl_fn = &program.functions[&impl_fid];
        match &impl_fn.body.stmts[0] {
            Stmt::Let { pattern, value } => {
                assert_eq!(pattern, &vec![Some(binder(&marker, &tags))]);
                assert!(
                    matches!(value, Expr::Call { fun, .. } if fun == opaque_fid),
                    "entry rebind must call the opaque, got {value:?}"
                );
            }
            other => panic!("expected entry rebind, got {other:?}"),
        }
        // Signature threads the ghost param.
        assert!(impl_fn
            .signature
            .params
            .iter()
            .any(|p| p.var == binder(&marker, &tags)));
    }

    const GHOST_SET: FunId = 50;

    fn marker() -> Type {
        Type::Struct {
            struct_id: 9,
            type_args: Vec::new(),
        }
    }
    const GHOST_GLOBAL: FunId = 51;

    fn ghost_call(fun: FunId, marker: &Type, args: Vec<Expr>) -> Expr {
        Expr::Call {
            fun,
            type_args: vec![marker.clone(), Type::Bool],
            args,
        }
    }

    /// A trusted spec over `impl` declaring ghost `Marker: bool` that the
    /// impl never realises, with the given spec body. Returns the program
    /// after the full stage.
    fn run_trusted_spec_with_body(stmts: Vec<Stmt>) -> (Program, FunId, Type) {
        run_trusted_spec_with_body_and(stmts, |_| {})
    }

    fn run_trusted_spec_with_body_and(
        stmts: Vec<Stmt>,
        extra: impl FnOnce(&mut Program),
    ) -> (Program, FunId, Type) {
        use crate::ir::natives::NativeDecl;
        let spec_fid = 1;
        let impl_fid = 2;
        let mut program = Program::default();
        let marker = register_struct(&mut program, 9, "Marker");
        program.modules.insert(
            1,
            crate::ir::Module {
                name: "ghost".to_string(),
                package_name: "Prover".to_string(),
                address: String::new(),
                required_imports: Vec::new(),
                is_native: true,
            },
        );
        for (fid, name) in [(GHOST_SET, "set"), (GHOST_GLOBAL, "global")] {
            program.natives.decls.insert(
                fid,
                NativeDecl {
                    module: 1,
                    name: name.to_string(),
                    signature: empty_sig(),
                    effects: Effects::PURE,
                    explicit_pure: true,
                    is_framework: true,
                    spec_target: None,
                    user_native: None,
                },
            );
        }
        program
            .trusted_spec_to_impl
            .insert(spec_fid, (impl_fid, crate::ir::TrustReason::NonProve));
        program
            .ghost_vars
            .insert(spec_fid, vec![(marker.clone(), Type::Bool)]);
        program.functions.insert(
            spec_fid,
            source_function(
                "impl_spec",
                Block {
                    stmts,
                    tail: BlockTail::Value(Expr::Unit),
                },
            ),
        );
        program.functions.insert(
            impl_fid,
            source_function(
                "impl",
                Block {
                    stmts: Vec::new(),
                    tail: BlockTail::Value(Expr::Const(Const::Bool(true))),
                },
            ),
        );
        extra(&mut program);
        run(&mut program).unwrap();
        (program, impl_fid, marker)
    }

    fn call_impl() -> Stmt {
        Stmt::Eval(Expr::Call {
            fun: 2,
            type_args: Vec::new(),
            args: Vec::new(),
        })
    }

    /// yetiswap `transfer_ghost_specs::public_transfer_spec`: a trusted
    /// spec that WRITES its own ghost after the target call publishes
    /// nothing about the target, so the target's Lean signature (and every
    /// hand-written lemma over it) must not grow an opaque ghost slot.
    #[test]
    fn ghost_written_by_spec_after_impl_call_is_not_opacified() {
        let (program, impl_fid, _) = run_trusted_spec_with_body(vec![
            call_impl(),
            Stmt::Eval(ghost_call(
                GHOST_SET,
                &marker(),
                vec![Expr::Const(Const::Bool(true))],
            )),
        ]);
        assert!(program.ghost_opaque_outputs.is_empty());
        assert!(!program.ghost_vars.contains_key(&impl_fid));
        let impl_fn = &program.functions[&impl_fid];
        assert!(impl_fn.signature.params.is_empty());
        assert!(impl_fn.body.stmts.is_empty());
    }

    #[test]
    fn ghost_written_by_spec_before_impl_call_is_still_opacified() {
        let marker = marker();
        let (program, impl_fid, _) = run_trusted_spec_with_body(vec![
            Stmt::Eval(ghost_call(
                GHOST_SET,
                &marker,
                vec![Expr::Const(Const::Bool(true))],
            )),
            call_impl(),
        ]);
        assert_eq!(program.ghost_opaque_outputs[&impl_fid].len(), 1);
    }

    #[test]
    fn ghost_read_between_impl_call_and_spec_write_is_still_opacified() {
        let marker = marker();
        let (program, impl_fid, _) = run_trusted_spec_with_body(vec![
            call_impl(),
            Stmt::Let {
                pattern: vec![Some(vid("$t1"))],
                value: ghost_call(GHOST_GLOBAL, &marker, Vec::new()),
            },
            Stmt::Eval(ghost_call(
                GHOST_SET,
                &marker,
                vec![Expr::Const(Const::Bool(true))],
            )),
        ]);
        assert_eq!(program.ghost_opaque_outputs[&impl_fid].len(), 1);
    }

    #[test]
    fn spec_write_reading_the_impl_ghost_is_still_opacified() {
        let marker = marker();
        let (program, impl_fid, _) = run_trusted_spec_with_body(vec![
            call_impl(),
            Stmt::Eval(ghost_call(
                GHOST_SET,
                &marker,
                vec![ghost_call(GHOST_GLOBAL, &marker, Vec::new())],
            )),
        ]);
        assert_eq!(program.ghost_opaque_outputs[&impl_fid].len(), 1);
    }

    fn set_marker() -> Stmt {
        Stmt::Eval(ghost_call(
            GHOST_SET,
            &marker(),
            vec![Expr::Const(Const::Bool(true))],
        ))
    }

    fn call_fn(fun: FunId) -> Stmt {
        Stmt::Eval(Expr::Call {
            fun,
            type_args: Vec::new(),
            args: Vec::new(),
        })
    }

    /// `call impl; read K; call impl; set K`: the read sees the FIRST
    /// call's K, so the span starts at the first impl call, not the last.
    #[test]
    fn ghost_read_between_two_impl_calls_is_still_opacified() {
        let (program, impl_fid, _) = run_trusted_spec_with_body(vec![
            call_impl(),
            Stmt::Let {
                pattern: vec![Some(vid("$t1"))],
                value: ghost_call(GHOST_GLOBAL, &marker(), Vec::new()),
            },
            call_impl(),
            set_marker(),
        ]);
        assert_eq!(program.ghost_opaque_outputs[&impl_fid].len(), 1);
    }

    /// A callee that threads K, called between the impl call and the
    /// spec's write, reads the impl's K without any direct ghost op.
    #[test]
    fn k_threading_callee_between_impl_call_and_spec_write_is_still_opacified() {
        let helper = 3;
        let (program, impl_fid, _) =
            run_trusted_spec_with_body_and(vec![call_impl(), call_fn(helper), set_marker()], |p| {
                p.functions.insert(
                    helper,
                    source_function(
                        "helper",
                        Block {
                            stmts: vec![Stmt::Let {
                                pattern: vec![Some(vid("$t1"))],
                                value: ghost_call(GHOST_GLOBAL, &marker(), Vec::new()),
                            }],
                            tail: BlockTail::Value(Expr::Unit),
                        },
                    ),
                );
                p.ghost_vars.insert(helper, vec![(marker(), Type::Bool)]);
            });
        assert_eq!(program.ghost_opaque_outputs[&impl_fid].len(), 1);
    }

    /// A callee whose ghost set cannot contain K is proven not to read it.
    #[test]
    fn k_free_callee_between_impl_call_and_spec_write_is_not_opacified() {
        let helper = 3;
        let (program, _, _) =
            run_trusted_spec_with_body_and(vec![call_impl(), call_fn(helper), set_marker()], |p| {
                p.functions.insert(
                    helper,
                    source_function(
                        "helper",
                        Block {
                            stmts: Vec::new(),
                            tail: BlockTail::Value(Expr::Unit),
                        },
                    ),
                );
            });
        assert!(program.ghost_opaque_outputs.is_empty());
    }

    /// The callee only gains K when ANOTHER trusted spec plans an opaque
    /// K slot on it (here: helper is that spec's target, with no K of its
    /// own). The skip must be re-checked after that plan threads K.
    #[test]
    fn callee_gaining_k_from_another_plan_is_still_opacified() {
        let helper = 3;
        let other_spec = 4;
        let (program, impl_fid, _) =
            run_trusted_spec_with_body_and(vec![call_impl(), call_fn(helper), set_marker()], |p| {
                p.functions.insert(
                    helper,
                    source_function(
                        "helper",
                        Block {
                            stmts: Vec::new(),
                            tail: BlockTail::Value(Expr::Const(Const::Bool(true))),
                        },
                    ),
                );
                p.functions.insert(
                    other_spec,
                    source_function(
                        "helper_spec",
                        Block {
                            stmts: vec![call_fn(helper)],
                            tail: BlockTail::Value(Expr::Unit),
                        },
                    ),
                );
                p.trusted_spec_to_impl
                    .insert(other_spec, (helper, crate::ir::TrustReason::NonProve));
                p.ghost_vars
                    .insert(other_spec, vec![(marker(), Type::Bool)]);
            });
        assert_eq!(program.ghost_opaque_outputs[&helper].len(), 1);
        assert_eq!(program.ghost_opaque_outputs[&impl_fid].len(), 1);
    }

    const TAG: crate::ir::StructId = 11;
    const BOX: crate::ir::StructId = 12;

    fn tag(arg: Type) -> Type {
        Type::Struct {
            struct_id: TAG,
            type_args: vec![arg],
        }
    }

    fn boxed(arg: Type) -> Type {
        Type::Struct {
            struct_id: BOX,
            type_args: vec![arg],
        }
    }

    fn p(i: u16) -> Type {
        Type::TypeParam(i)
    }

    /// `callee<T0, T1>` holding `slots`, called by `caller` once per entry of
    /// `calls`. Both get a body with no ghost op of their own.
    fn caller_and_callee(
        slots: Vec<(Type, Type)>,
        calls: Vec<Vec<Type>>,
    ) -> (Program, FunId, FunId) {
        let (callee, caller) = (1, 2);
        let mut program = Program::default();
        register_struct(&mut program, TAG, "Tag");
        register_struct(&mut program, BOX, "Box");
        program.functions.insert(
            callee,
            source_function(
                "callee",
                Block {
                    stmts: Vec::new(),
                    tail: BlockTail::Value(Expr::Const(Const::Bool(true))),
                },
            ),
        );
        program.functions.insert(
            caller,
            source_function(
                "caller",
                Block {
                    stmts: calls
                        .into_iter()
                        .map(|type_args| {
                            Stmt::Eval(Expr::Call {
                                fun: callee,
                                type_args,
                                args: Vec::new(),
                            })
                        })
                        .collect(),
                    tail: BlockTail::Value(Expr::Unit),
                },
            ),
        );
        program.ghost_vars.insert(callee, slots);
        (program, caller, callee)
    }

    fn call_stmt(program: &Program, fid: FunId, at: usize) -> (Vec<Option<VarId>>, Vec<Expr>) {
        match &program.functions[&fid].body.stmts[at] {
            Stmt::Let {
                pattern,
                value: Expr::Call { args, .. },
            } => (pattern.clone(), args.clone()),
            other => panic!("expected a threaded call, got {other:?}"),
        }
    }

    fn param_names(program: &Program, fid: FunId) -> Vec<String> {
        program.functions[&fid]
            .signature
            .params
            .iter()
            .map(|p| p.name.clone())
            .collect()
    }

    /// One instantiation of a marker keeps the binder it always had, whatever
    /// the instantiation: fingerprints of existing obligations must not move.
    #[test]
    fn a_single_instantiation_keeps_the_bare_binder() {
        for pair in [
            (tag(p(0)), Type::UInt(64)),
            (
                Type::Struct {
                    struct_id: BOX,
                    type_args: Vec::new(),
                },
                boxed(p(0)),
            ),
        ] {
            let bare = format!(
                "__ghost_m__{}",
                if pair.0 == tag(p(0)) { "Tag" } else { "Box" }
            );
            let (mut program, caller, callee) =
                caller_and_callee(vec![pair], vec![vec![p(0), p(1)]]);
            run(&mut program).unwrap();
            assert_eq!(param_names(&program, callee), vec![bare.clone()]);
            assert_eq!(param_names(&program, caller), vec![bare]);
        }
    }

    /// `(K<T0>, V)` and `(K<T1>, V)` type-check as one binder, so nothing but
    /// the key keeps them apart.
    #[test]
    fn two_instantiations_of_a_marker_get_two_binders() {
        let (mut program, caller, callee) = caller_and_callee(
            vec![(tag(p(0)), Type::UInt(64)), (tag(p(1)), Type::UInt(64))],
            vec![vec![p(0), p(1)]],
        );
        run(&mut program).unwrap();
        let expected = vec![
            "__ghost_m__Tag_X_tp0__V_u64".to_string(),
            "__ghost_m__Tag_X_tp1__V_u64".to_string(),
        ];
        assert_eq!(param_names(&program, callee), expected);
        assert_eq!(param_names(&program, caller), expected);
    }

    /// The marker alone cannot separate these.
    #[test]
    fn two_value_types_of_a_plain_marker_get_two_binders() {
        let plain = Type::Struct {
            struct_id: TAG,
            type_args: Vec::new(),
        };
        let (mut program, _, callee) = caller_and_callee(
            vec![(plain.clone(), boxed(p(0))), (plain, boxed(p(1)))],
            vec![vec![p(0), p(1)]],
        );
        run(&mut program).unwrap();
        assert_eq!(
            param_names(&program, callee),
            vec![
                "__ghost_m__Tag__V_m__Box_X_tp0".to_string(),
                "__ghost_m__Tag__V_m__Box_X_tp1".to_string(),
            ]
        );
    }

    /// A callee's slots are in ITS type parameters. At `callee<T1, T0>` its
    /// first slot is the caller's second cell, in the arguments and in the
    /// bindings alike.
    #[test]
    fn a_generic_callee_threads_the_cells_its_type_arguments_name() {
        let (mut program, caller, _) = caller_and_callee(
            vec![(tag(p(0)), Type::UInt(64)), (tag(p(1)), Type::UInt(64))],
            vec![vec![p(1), p(0)]],
        );
        run(&mut program).unwrap();
        let (pattern, args) = call_stmt(&program, caller, 0);
        let t0 = vid("__ghost_m__Tag_X_tp0__V_u64");
        let t1 = vid("__ghost_m__Tag_X_tp1__V_u64");
        assert_eq!(args, vec![Expr::Var(t1.clone()), Expr::Var(t0.clone())]);
        assert_eq!(pattern, vec![Some(t1), Some(t0)]);
    }

    #[test]
    fn a_generic_callee_at_concrete_arguments_threads_concrete_cells() {
        let (mut program, caller, _) = caller_and_callee(
            vec![(tag(p(0)), Type::UInt(64)), (tag(p(1)), Type::UInt(64))],
            vec![vec![Type::Bool, Type::Address]],
        );
        run(&mut program).unwrap();
        let (_, args) = call_stmt(&program, caller, 0);
        assert_eq!(
            args,
            vec![
                Expr::Var(vid("__ghost_m__Tag_X_bool__V_u64")),
                Expr::Var(vid("__ghost_m__Tag_X_address__V_u64")),
            ]
        );
    }

    /// One instantiation reached by two calls stays one cell, so the second
    /// call reads what the first wrote. The callee keeps its bare binder and
    /// the caller its own, which is why threading cannot match on names.
    #[test]
    fn one_instantiation_reached_twice_is_one_slot() {
        let (mut program, caller, _) = caller_and_callee(
            vec![(tag(p(0)), Type::UInt(64))],
            vec![vec![p(0)], vec![p(0)], vec![p(1)]],
        );
        run(&mut program).unwrap();
        assert_eq!(program.ghost_vars[&caller].len(), 2);
        let (first_pattern, first_args) = call_stmt(&program, caller, 0);
        let (_, second_args) = call_stmt(&program, caller, 1);
        let (_, third_args) = call_stmt(&program, caller, 2);
        let t0 = vid("__ghost_m__Tag_X_tp0__V_u64");
        assert_eq!(first_args, vec![Expr::Var(t0.clone())]);
        assert_eq!(first_pattern, vec![Some(t0.clone())]);
        assert_eq!(second_args, vec![Expr::Var(t0)]);
        assert_eq!(
            third_args,
            vec![Expr::Var(vid("__ghost_m__Tag_X_tp1__V_u64"))]
        );
    }

    /// The tie between slots of one marker must not follow insertion order,
    /// which is the call-site walk.
    #[test]
    fn slots_of_one_marker_sort_the_same_from_any_insertion_order() {
        let mut program = Program::default();
        register_struct(&mut program, TAG, "Tag");
        register_struct(&mut program, BOX, "Box");
        let tags = build_struct_tags(&program);
        let a = (tag(p(0)), Type::UInt(64));
        let b = (tag(p(1)), Type::UInt(64));
        let c = (tag(Type::Bool), Type::UInt(64));
        let mut one = vec![a.clone(), b.clone(), c.clone()];
        let mut two = vec![c, b, a];
        sort_ghost_set(&mut one, &tags);
        sort_ghost_set(&mut two, &tags);
        assert_eq!(one, two);
    }

    /// `T0 = T1` puts both slots of a generic callee on one cell. Picking
    /// either output can make a false spec provable, so the run is refused.
    #[test]
    fn a_collapsed_call_is_refused() {
        let (mut program, _, _) = caller_and_callee(
            vec![(tag(p(0)), Type::UInt(64)), (tag(p(1)), Type::UInt(64))],
            vec![vec![p(0), p(0)]],
        );
        let refusal = run(&mut program).expect_err("collapse must be refused");
        assert_eq!(
            refusal.calls,
            vec![CollapsedCall {
                caller: "caller".to_string(),
                callee: "callee".to_string(),
                slot: "(m__Tag_X_tp0, u64)".to_string(),
            }]
        );
    }

    #[test]
    fn distinct_arguments_of_one_type_shape_are_not_a_collapse() {
        let (mut program, _, _) = caller_and_callee(
            vec![(tag(p(0)), Type::UInt(64)), (tag(p(1)), Type::UInt(64))],
            vec![vec![p(0), p(1)], vec![Type::Bool, Type::Address]],
        );
        run(&mut program).unwrap();
    }

    /// `ghost::set<K, Box<T1>>` after the impl call says nothing of the
    /// `(K, Box<T0>)` cell: that one is still published by the impl.
    #[test]
    fn a_spec_write_to_another_value_type_does_not_realize_this_slot() {
        let plain = Type::Struct {
            struct_id: TAG,
            type_args: Vec::new(),
        };
        let mut program = Program::default();
        register_struct(&mut program, TAG, "Tag");
        register_struct(&mut program, BOX, "Box");
        let body = Block {
            stmts: vec![
                call_impl(),
                Stmt::Eval(Expr::Call {
                    fun: GHOST_SET,
                    type_args: vec![plain.clone(), boxed(p(1))],
                    args: vec![Expr::Unit],
                }),
            ],
            tail: BlockTail::Value(Expr::Unit),
        };
        let ops = GhostOpFids {
            read: vec![GHOST_GLOBAL],
            set: vec![GHOST_SET],
        };
        let vars = BTreeMap::new();
        assert!(!spec_realizes_after_impl(
            &body,
            2,
            &plain,
            &boxed(p(0)),
            &ops,
            &vars
        ));
        assert!(spec_realizes_after_impl(
            &body,
            2,
            &plain,
            &boxed(p(1)),
            &ops,
            &vars
        ));
    }

    /// Each published cell of an impl needs its own opaque output, or the two
    /// declarations collide and the trusted axiom constrains one symbol twice.
    #[test]
    fn two_published_slots_of_one_marker_get_two_opaque_outputs() {
        let (spec_fid, impl_fid) = (1, 2);
        let plain = Type::Struct {
            struct_id: TAG,
            type_args: Vec::new(),
        };
        let mut program = Program::default();
        register_struct(&mut program, TAG, "Tag");
        register_struct(&mut program, BOX, "Box");
        program
            .trusted_spec_to_impl
            .insert(spec_fid, (impl_fid, crate::ir::TrustReason::Boogie));
        program.ghost_vars.insert(
            spec_fid,
            vec![(plain.clone(), boxed(p(0))), (plain, boxed(p(1)))],
        );
        program.functions.insert(
            spec_fid,
            source_function(
                "impl_spec",
                Block {
                    stmts: vec![Stmt::Eval(Expr::Call {
                        fun: impl_fid,
                        type_args: vec![p(0), p(1)],
                        args: Vec::new(),
                    })],
                    tail: BlockTail::Value(Expr::Unit),
                },
            ),
        );
        program.functions.insert(
            impl_fid,
            source_function(
                "impl",
                Block {
                    stmts: Vec::new(),
                    tail: BlockTail::Value(Expr::Const(Const::Bool(true))),
                },
            ),
        );
        run(&mut program).unwrap();
        let names: BTreeSet<&str> = program.ghost_opaque_outputs[&impl_fid]
            .iter()
            .map(|(_, _, fid)| program.natives.decls[fid].name.as_str())
            .collect();
        assert_eq!(
            names,
            BTreeSet::from([
                "impl__ghost_out_m__Tag__V_m__Box_X_tp0",
                "impl__ghost_out_m__Tag__V_m__Box_X_tp1",
            ])
        );
    }

    #[test]
    fn realized_ghost_is_not_opacified() {
        let spec_fid = 1;
        let impl_fid = 2;
        let marker = Type::Struct {
            struct_id: 9,
            type_args: Vec::new(),
        };

        let mut program = Program::default();
        register_struct(&mut program, 9, "Marker");
        program
            .trusted_spec_to_impl
            .insert(spec_fid, (impl_fid, crate::ir::TrustReason::NonProve));
        program
            .ghost_vars
            .insert(spec_fid, vec![(marker.clone(), Type::Bool)]);
        // The impl already realises the ghost (e.g. via a seeded
        // writing native in its body).
        program
            .ghost_vars
            .insert(impl_fid, vec![(marker.clone(), Type::Bool)]);
        program.functions.insert(
            spec_fid,
            source_function(
                "impl_spec",
                Block {
                    stmts: vec![Stmt::Eval(Expr::Call {
                        fun: impl_fid,
                        type_args: Vec::new(),
                        args: Vec::new(),
                    })],
                    tail: BlockTail::Value(Expr::Unit),
                },
            ),
        );
        program.functions.insert(
            impl_fid,
            source_function(
                "impl",
                Block {
                    stmts: Vec::new(),
                    tail: BlockTail::Value(Expr::Const(Const::Bool(true))),
                },
            ),
        );

        run(&mut program).unwrap();

        assert!(program.ghost_opaque_outputs.is_empty());
        let impl_fn = &program.functions[&impl_fid];
        assert!(
            impl_fn.body.stmts.is_empty(),
            "no entry rebind for a realised ghost"
        );
    }

    #[test]
    fn lowering_strips_stale_readref_from_ghost_read_alias() {
        let read_fun = 77;
        let marker = Type::Struct {
            struct_id: 7,
            type_args: Vec::new(),
        };
        let tmp = vid("$t4");
        let result = vid("$t6");

        let mut block = Block {
            stmts: vec![
                Stmt::Let {
                    pattern: vec![Some(tmp.clone())],
                    value: Expr::Call {
                        fun: read_fun,
                        type_args: vec![marker.clone(), Type::Bool],
                        args: Vec::new(),
                    },
                },
                Stmt::Let {
                    pattern: vec![Some(result)],
                    value: Expr::BinOp {
                        op: BinOp::Eq,
                        lhs: Box::new(Expr::ReadRef(Box::new(Expr::Var(tmp.clone())))),
                        rhs: Box::new(Expr::Const(Const::Bool(true))),
                    },
                },
            ],
            tail: BlockTail::Value(Expr::ReadRef(Box::new(Expr::Call {
                fun: read_fun,
                type_args: vec![marker.clone(), Type::Bool],
                args: Vec::new(),
            }))),
        };
        let fids = GhostOpFids {
            read: vec![read_fun],
            set: Vec::new(),
        };
        let mut program = Program::default();
        register_struct(&mut program, 7, "Marker");
        let tags = build_struct_tags(&program);
        let set = [(marker.clone(), Type::Bool)];
        let ghost_var = ghost_varid(&marker, &Type::Bool, &set, &tags);
        let mut lowering = GhostOpLowering {
            fids: &fids,
            set: &set,
            tags: &tags,
            value_aliases: [ghost_var.clone()].into_iter().collect(),
        };

        lowering.visit_block_mut(&mut block);

        match &block.stmts[0] {
            Stmt::Let { value, .. } => assert_eq!(value, &Expr::Var(ghost_var.clone())),
            other => panic!("expected let, got {other:?}"),
        }
        match &block.stmts[1] {
            Stmt::Let {
                value: Expr::BinOp { lhs, .. },
                ..
            } => assert_eq!(lhs.as_ref(), &Expr::Var(tmp)),
            other => panic!("expected binop let, got {other:?}"),
        }
        assert_eq!(block.tail, BlockTail::Value(Expr::Var(ghost_var)));
    }

    /// What this pass emits for `*ghost::borrow_mut<K, V>() = e` must
    /// TYPE-CHECK, because every later stage walks the body with
    /// [`crate::ir::analysis::type_of`] (the post-SSA operand
    /// normalization walk is the first). Lowering rewrites the borrow to
    /// the threaded ghost var and deliberately leaves the `*r := e` in
    /// place, so the WriteRef operand carries the ghost's VALUE type --
    /// a rule requiring a `MutableRef` operand rejects the whole
    /// function. This pins the composition, not one body's spelling.
    #[test]
    fn lowered_ghost_write_type_checks() {
        let read_fun = 77;
        let marker = Type::Struct {
            struct_id: 7,
            type_args: Vec::new(),
        };
        let value = vid("$t13");
        let borrow = vid("$t14");
        let written = vid("$t15");

        let mut block = Block {
            stmts: vec![
                Stmt::Let {
                    pattern: vec![Some(value.clone())],
                    value: Expr::Const(Const::Bool(false)),
                },
                // `ghost::borrow_mut<Marker, Bool>()` -- typed `&mut Bool`
                // here, rewritten to the threaded ghost var by lowering.
                Stmt::Let {
                    pattern: vec![Some(borrow.clone())],
                    value: Expr::Call {
                        fun: read_fun,
                        type_args: vec![marker.clone(), Type::Bool],
                        args: Vec::new(),
                    },
                },
                Stmt::Let {
                    pattern: vec![Some(written.clone())],
                    value: Expr::WriteRef {
                        reference: Box::new(Expr::Var(borrow)),
                        value: Box::new(Expr::Var(value)),
                    },
                },
                Stmt::Eval(Expr::WriteBack {
                    node: BorrowNode::SpecGlobalRoot {
                        type_args: vec![marker.clone(), Type::Bool],
                    },
                    edge: crate::ir::BorrowEdge::Direct,
                    child: written,
                    world: None,
                }),
            ],
            tail: BlockTail::Value(Expr::Unit),
        };
        let fids = GhostOpFids {
            read: vec![read_fun],
            set: Vec::new(),
        };
        let mut program = Program::default();
        register_struct(&mut program, 7, "Marker");
        let tags = build_struct_tags(&program);
        let set = [(marker.clone(), Type::Bool)];
        let ghost_var = ghost_varid(&marker, &Type::Bool, &set, &tags);
        GhostOpLowering {
            fids: &fids,
            set: &set,
            tags: &tags,
            value_aliases: [ghost_var.clone()].into_iter().collect(),
        }
        .visit_block_mut(&mut block);

        let scope = [(ghost_var.clone(), Type::Bool)].into_iter().collect();
        assert_eq!(
            crate::ir::analysis::type_of::block_value_type(&block, &scope, &program),
            Ok(Type::Unit)
        );
        // The rebind is what commits the write; without it the lowered
        // body would type-check while dropping the ghost update.
        assert_eq!(
            block.stmts.last(),
            Some(&Stmt::Let {
                pattern: vec![Some(ghost_var)],
                value: Expr::Var(vid("$t15")),
            })
        );
    }
}
