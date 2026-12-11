//! Ghost-slot audit: which functions touch several `(K, V)` pairs of one
//! marker datatype `K`, and which calls map two of a callee's pairs onto one.
//!
//! Set `SUI_LEAN_GHOST_SLOT_AUDIT` to print the result to stderr. It runs
//! after the threading sets are complete and before anything derives a binder
//! from them, so it reads the pairs themselves. Every pair of a set is a
//! separate Boogie global (`boogie_spec_global_var_name` keys on `[K, V]`).
//!
//! Classes of a marker's pairs within one function's set:
//! - `a`: two of the pairs have different `V`.
//! - `b`: two of the pairs have the same `V`, so `K`'s type arguments differ.
//!
//! A function touches its threading set and the pairs its own ghost ops name.
//! Those can differ: upstream zeroes the analysis set of a spec-shadowed
//! function, so a pair named only by its own op is not threaded. `op_outside_set`
//! lists them.
//!
//! The `summary` line always prints, so a run that reached this stage and
//! found nothing differs from a run that never got here.

use std::collections::{BTreeMap, BTreeSet};

use crate::ir::{FunId, Program, Type};

use crate::ir::borrow::BorrowNode;
use crate::ir::visit::{walk_expr_default, Visitor};
use crate::ir::Expr;

use super::{collapsed_calls, collect_call_sites, resolve_ghost_op_fids, StructTags};

pub(super) const AUDIT_ENV: &str = "SUI_LEAN_GHOST_SLOT_AUDIT";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Class {
    pub differing_v: bool,
    pub same_v: bool,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct SharedMarker {
    pub function: FunId,
    pub marker: crate::ir::StructId,
    pub pairs: usize,
    pub class: Class,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Collapse {
    pub caller: FunId,
    pub callee: FunId,
    pub marker: crate::ir::StructId,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct SpecReach {
    pub spec: FunId,
    pub class: Class,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct OpOutsideSet {
    pub function: FunId,
    pub marker: crate::ir::StructId,
}

#[derive(Debug, Default, PartialEq, Eq)]
pub(super) struct Audit {
    pub functions_with_ghost: usize,
    pub shared: Vec<SharedMarker>,
    pub ops_outside_set: Vec<OpOutsideSet>,
    pub collapses: Vec<Collapse>,
    pub lean_specs_reaching: Vec<SpecReach>,
}

fn marker_id(k: &Type) -> Option<crate::ir::StructId> {
    match k {
        Type::Struct { struct_id, .. } => Some(*struct_id),
        _ => None,
    }
}

fn classify(pairs: &[&(Type, Type)]) -> Class {
    let mut class = Class {
        differing_v: false,
        same_v: false,
    };
    for (i, (_, a)) in pairs.iter().enumerate() {
        for (_, b) in &pairs[i + 1..] {
            if a == b {
                class.same_v = true;
            } else {
                class.differing_v = true;
            }
        }
    }
    class
}

/// The `(K, V)` each ghost op in `func`'s body names, before lowering.
fn own_op_pairs(program: &Program, func: &crate::ir::Function) -> Vec<(Type, Type)> {
    struct Ops<'a> {
        ops: &'a super::GhostOpFids,
        pairs: Vec<(Type, Type)>,
    }
    impl Ops<'_> {
        fn add(&mut self, type_args: &[Type]) {
            if let [k, v] = type_args {
                let pair = (k.clone(), v.clone());
                if !self.pairs.contains(&pair) {
                    self.pairs.push(pair);
                }
            }
        }
    }
    impl Visitor for Ops<'_> {
        fn visit_expr(&mut self, e: &Expr) {
            match e {
                Expr::Call { fun, type_args, .. }
                    if self.ops.read.contains(fun) || self.ops.set.contains(fun) =>
                {
                    self.add(type_args)
                }
                Expr::WriteBack {
                    node: BorrowNode::SpecGlobalRoot { type_args },
                    ..
                } => self.add(type_args),
                _ => {}
            }
            walk_expr_default(self, e);
        }
    }
    let ops = resolve_ghost_op_fids(program);
    let mut visitor = Ops {
        ops: &ops,
        pairs: Vec::new(),
    };
    visitor.visit_block(&func.body);
    visitor.pairs
}

fn ops_outside_set(program: &Program) -> Vec<OpOutsideSet> {
    let mut out = Vec::new();
    for (fid, func) in &program.functions {
        let set = program.ghost_vars.get(fid).map_or(&[][..], Vec::as_slice);
        for pair in own_op_pairs(program, func) {
            if let (false, Some(marker)) = (set.contains(&pair), marker_id(&pair.0)) {
                out.push(OpOutsideSet {
                    function: *fid,
                    marker,
                });
            }
        }
    }
    out
}

fn shared_markers(program: &Program) -> Vec<SharedMarker> {
    let mut out = Vec::new();
    let mut fids: BTreeSet<FunId> = program.ghost_vars.keys().copied().collect();
    fids.extend(program.functions.keys().copied());
    for fid in fids {
        let mut pairs: Vec<(Type, Type)> =
            program.ghost_vars.get(&fid).cloned().unwrap_or_default();
        if let Some(func) = program.functions.get(&fid) {
            for pair in own_op_pairs(program, func) {
                if !pairs.contains(&pair) {
                    pairs.push(pair);
                }
            }
        }
        let mut by_marker: BTreeMap<crate::ir::StructId, Vec<&(Type, Type)>> = BTreeMap::new();
        for pair in &pairs {
            if let Some(marker) = marker_id(&pair.0) {
                by_marker.entry(marker).or_default().push(pair);
            }
        }
        for (marker, pairs) in by_marker {
            if pairs.len() > 1 {
                out.push(SharedMarker {
                    function: fid,
                    marker,
                    pairs: pairs.len(),
                    class: classify(&pairs),
                });
            }
        }
    }
    out
}

fn collapses(program: &Program) -> Vec<Collapse> {
    let mut seen: BTreeSet<(FunId, FunId, crate::ir::StructId)> = BTreeSet::new();
    collapsed_calls(program)
        .into_iter()
        .filter_map(|(caller, callee, (k, _))| {
            let marker = marker_id(&k)?;
            seen.insert((caller, callee, marker)).then_some(Collapse {
                caller,
                callee,
                marker,
            })
        })
        .collect()
}

fn call_edges(program: &Program) -> BTreeMap<FunId, BTreeSet<FunId>> {
    let mut edges: BTreeMap<FunId, BTreeSet<FunId>> = BTreeMap::new();
    for (fid, func) in &program.functions {
        edges.entry(*fid).or_default().extend(
            collect_call_sites(&func.body)
                .into_iter()
                .map(|(callee, _)| callee),
        );
    }
    // A proof about a caller of `impl` may use the `_holds` axiom of any
    // trusted spec over `impl`, so that wrapper's slots count as reached even
    // though no call edge names it.
    for (spec, (target, _)) in &program.trusted_spec_to_impl {
        edges.entry(*target).or_default().insert(*spec);
    }
    edges
}

fn lean_specs_reaching(program: &Program, shared: &[SharedMarker]) -> Vec<SpecReach> {
    let mut flagged: BTreeMap<FunId, Class> = BTreeMap::new();
    for s in shared {
        let entry = flagged.entry(s.function).or_insert(Class {
            differing_v: false,
            same_v: false,
        });
        entry.differing_v |= s.class.differing_v;
        entry.same_v |= s.class.same_v;
    }
    let edges = call_edges(program);
    let mut out = Vec::new();
    let specs = program
        .spec_to_impl
        .keys()
        .chain(&program.targetless_prove_specs);
    for spec in specs.copied().collect::<BTreeSet<_>>() {
        let mut class = Class {
            differing_v: false,
            same_v: false,
        };
        let mut seen = BTreeSet::from([spec]);
        let mut stack = vec![spec];
        while let Some(fid) = stack.pop() {
            if let Some(c) = flagged.get(&fid) {
                class.differing_v |= c.differing_v;
                class.same_v |= c.same_v;
            }
            for next in edges.get(&fid).into_iter().flatten() {
                if seen.insert(*next) {
                    stack.push(*next);
                }
            }
        }
        if class.differing_v || class.same_v {
            out.push(SpecReach { spec, class });
        }
    }
    out
}

pub(super) fn scan(program: &Program) -> Audit {
    let shared = shared_markers(program);
    Audit {
        functions_with_ghost: program.ghost_vars.len(),
        ops_outside_set: ops_outside_set(program),
        collapses: collapses(program),
        lean_specs_reaching: lean_specs_reaching(program, &shared),
        shared,
    }
}

fn qualified(program: &Program, fid: FunId) -> String {
    let Some(callee) = program.lookup_callee(fid) else {
        return format!("fid{fid}");
    };
    match program.modules.get(&callee.module()) {
        Some(m) => format!("{}::{}::{}", m.package_name, m.name, callee.name()),
        None => callee.name().to_string(),
    }
}

fn kind(program: &Program, fid: FunId) -> String {
    if program.targetless_prove_specs.contains(&fid) {
        "lean_prove_targetless".to_string()
    } else if program.spec_to_impl.contains_key(&fid) {
        "lean_prove".to_string()
    } else if let Some((_, reason)) = program.trusted_spec_to_impl.get(&fid) {
        format!("trusted_{reason:?}")
    } else if program.natives.decls.contains_key(&fid) {
        "native".to_string()
    } else {
        "plain".to_string()
    }
}

fn class_name(class: Class) -> &'static str {
    match (class.differing_v, class.same_v) {
        (true, true) => "ab",
        (true, false) => "a",
        (false, true) => "b",
        (false, false) => "none",
    }
}

pub(super) fn report(program: &Program, tags: &StructTags) {
    let audit = scan(program);
    let tag = |sid: crate::ir::StructId| tags.get(&sid).map_or("?", String::as_str);
    for s in &audit.shared {
        eprintln!(
            "ghost-slot-audit: shared fn={} kind={} class={} marker={} pairs={}",
            qualified(program, s.function),
            kind(program, s.function),
            class_name(s.class),
            tag(s.marker),
            s.pairs,
        );
    }
    for o in &audit.ops_outside_set {
        eprintln!(
            "ghost-slot-audit: op_outside_set fn={} kind={} marker={}",
            qualified(program, o.function),
            kind(program, o.function),
            tag(o.marker),
        );
    }
    for c in &audit.collapses {
        eprintln!(
            "ghost-slot-audit: collapse caller={} caller_kind={} callee={} marker={}",
            qualified(program, c.caller),
            kind(program, c.caller),
            qualified(program, c.callee),
            tag(c.marker),
        );
    }
    for r in &audit.lean_specs_reaching {
        eprintln!(
            "ghost-slot-audit: lean_spec_reaches spec={} kind={} class={}",
            qualified(program, r.spec),
            kind(program, r.spec),
            class_name(r.class),
        );
    }
    let count = |pick: fn(&Class) -> bool| audit.shared.iter().filter(|s| pick(&s.class)).count();
    eprintln!(
        "ghost-slot-audit: summary functions_with_ghost={} shared={} class_a={} class_b={} \
         ops_outside_set={} collapses={} lean_specs_reaching={}",
        audit.functions_with_ghost,
        audit.shared.len(),
        count(|c| c.differing_v),
        count(|c| c.same_v),
        audit.ops_outside_set.len(),
        audit.collapses.len(),
        audit.lean_specs_reaching.len(),
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{Block, BlockTail, Effects, Expr, Function, FunctionKind, Signature, Stmt};

    const MARKER: crate::ir::StructId = 7;

    fn marker(args: Vec<Type>) -> Type {
        Type::Struct {
            struct_id: MARKER,
            type_args: args,
        }
    }

    fn function(calls: Vec<(FunId, Vec<Type>)>) -> Function {
        Function {
            module: 0,
            name: "f".to_string(),
            signature: Signature {
                type_params: Vec::new(),
                params: Vec::new(),
                return_type: Type::Unit,
            },
            body: Block {
                stmts: calls
                    .into_iter()
                    .map(|(fun, type_args)| {
                        Stmt::Eval(Expr::Call {
                            fun,
                            type_args,
                            args: Vec::new(),
                        })
                    })
                    .collect(),
                tail: BlockTail::Value(Expr::Unit),
            },
            kind: FunctionKind::Source,
            effects: Effects::PURE,
            explicit_pure: false,
        }
    }

    #[test]
    fn different_values_are_class_a_and_same_value_is_class_b() {
        let mut program = Program::default();
        program.ghost_vars.insert(
            1,
            vec![
                (marker(vec![]), Type::TypeParam(0)),
                (marker(vec![]), Type::TypeParam(1)),
            ],
        );
        program.ghost_vars.insert(
            2,
            vec![
                (marker(vec![Type::TypeParam(0)]), Type::Bool),
                (marker(vec![Type::TypeParam(1)]), Type::Bool),
            ],
        );
        program
            .ghost_vars
            .insert(3, vec![(marker(vec![]), Type::Bool)]);
        let audit = scan(&program);
        assert_eq!(audit.functions_with_ghost, 3);
        assert_eq!(
            audit.shared,
            vec![
                SharedMarker {
                    function: 1,
                    marker: MARKER,
                    pairs: 2,
                    class: Class {
                        differing_v: true,
                        same_v: false,
                    },
                },
                SharedMarker {
                    function: 2,
                    marker: MARKER,
                    pairs: 2,
                    class: Class {
                        differing_v: false,
                        same_v: true,
                    },
                },
            ]
        );
    }

    /// A spec-shadowed function has an empty upstream set, so a pair named
    /// only by its own op is still touched, though not threaded.
    #[test]
    fn an_op_outside_the_set_counts_as_touched() {
        let (read, fid) = (50, 1);
        let mut program = Program::default();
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
        program.natives.decls.insert(
            read,
            crate::ir::natives::NativeDecl {
                module: 1,
                name: "global".to_string(),
                signature: Signature {
                    type_params: Vec::new(),
                    params: Vec::new(),
                    return_type: Type::Unit,
                },
                effects: Effects::PURE,
                explicit_pure: true,
                is_framework: true,
                spec_target: None,
                user_native: None,
            },
        );
        program
            .ghost_vars
            .insert(fid, vec![(marker(vec![]), Type::Bool)]);
        program.functions.insert(
            fid,
            function(vec![(read, vec![marker(vec![]), Type::Address])]),
        );
        let audit = scan(&program);
        assert_eq!(
            audit.ops_outside_set,
            vec![OpOutsideSet {
                function: fid,
                marker: MARKER,
            }]
        );
        assert_eq!(audit.shared.len(), 1);
        assert!(audit.shared[0].class.differing_v);
    }

    #[test]
    fn one_type_argument_at_both_parameters_is_a_collapse() {
        let callee = 1;
        let distinct = 2;
        let same = 3;
        let mut program = Program::default();
        program.ghost_vars.insert(
            callee,
            vec![
                (marker(vec![Type::TypeParam(0)]), Type::Bool),
                (marker(vec![Type::TypeParam(1)]), Type::Bool),
            ],
        );
        program.functions.insert(
            distinct,
            function(vec![(callee, vec![Type::Bool, Type::Address])]),
        );
        program
            .functions
            .insert(same, function(vec![(callee, vec![Type::Bool, Type::Bool])]));
        assert_eq!(
            scan(&program).collapses,
            vec![Collapse {
                caller: same,
                callee,
                marker: MARKER,
            }]
        );
    }

    #[test]
    fn a_lean_spec_reaches_a_shared_marker_through_a_trusted_spec_on_its_callee() {
        let lean_spec = 1;
        let implementation = 2;
        let trusted_spec = 3;
        let mut program = Program::default();
        program.spec_to_impl.insert(lean_spec, 99);
        program
            .functions
            .insert(lean_spec, function(vec![(implementation, vec![])]));
        program.functions.insert(implementation, function(vec![]));
        program.functions.insert(trusted_spec, function(vec![]));
        program.trusted_spec_to_impl.insert(
            trusted_spec,
            (implementation, crate::ir::TrustReason::Boogie),
        );
        program.ghost_vars.insert(
            trusted_spec,
            vec![
                (marker(vec![Type::TypeParam(0)]), Type::Bool),
                (marker(vec![Type::TypeParam(1)]), Type::Bool),
            ],
        );
        assert_eq!(
            scan(&program).lean_specs_reaching,
            vec![SpecReach {
                spec: lean_spec,
                class: Class {
                    differing_v: false,
                    same_v: true,
                },
            }]
        );
    }
}
