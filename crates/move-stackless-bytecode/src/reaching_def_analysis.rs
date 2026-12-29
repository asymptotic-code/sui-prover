// Copyright (c) The Diem Core Contributors
// Copyright (c) The Move Contributors
// SPDX-License-Identifier: Apache-2.0

// Reaching definition analysis with subsequent copy propagation.
//
// This analysis and transformation only propagates definitions, leaving dead assignments
// in the code. The subsequent livevar_analysis takes care of removing those.

use std::collections::{BTreeMap, BTreeSet};

use itertools::Itertools;

use move_binary_format::file_format::CodeOffset;
use move_model::model::FunctionEnv;

use crate::{
    ast::TempIndex,
    dataflow_analysis::{DataflowAnalysis, TransferFunctions},
    dataflow_domains::{AbstractDomain, JoinResult},
    function_data_builder::{FunctionDataBuilder, FunctionDataBuilderOptions},
    function_target::{FunctionData, FunctionTarget},
    function_target_pipeline::{FunctionTargetProcessor, FunctionTargetsHolder},
    livevar_analysis::LiveVarAnalysisProcessor,
    stackless_bytecode::{AssignKind, BorrowNode, Bytecode, Operation},
    stackless_control_flow_graph::StacklessControlFlowGraph,
};

// The map stores transitive alias chains: x -> {y, z} means x = y and y = z
type DefMap = BTreeMap<TempIndex, BTreeSet<TempIndex>>;

#[derive(Debug, Clone, Eq, PartialEq, PartialOrd, Default)]
pub struct ReachingDefState {
    pub map: DefMap,
    /// The assignments of each mutable reference which may reach here.
    assigned_at: BTreeMap<TempIndex, BTreeSet<CodeOffset>>,
}

/// The annotation for reaching definitions. For each code position, we have a map of local
/// indices to the set of definitions reaching the code position.
#[derive(Default)]
pub struct ReachingDefAnnotation(BTreeMap<CodeOffset, ReachingDefState>);

pub struct ReachingDefProcessor {}

impl ReachingDefProcessor {
    pub fn new() -> Box<Self> {
        Box::new(ReachingDefProcessor {})
    }

    /// Gets the propagated local resolving aliases using the reaching definitions.
    /// For x -> {y, z, ...}, pick one that maps to empty set (is a root).
    /// If multiple roots, pick the one with lowest temp index.
    fn get_propagated_local(temp: TempIndex, state: &ReachingDefState) -> TempIndex {
        state
            .map
            .get(&temp)
            .and_then(|aliases| {
                aliases
                    .iter()
                    .filter(|a| !state.map.contains_key(a))
                    .min()
                    .copied()
            })
            .unwrap_or(temp)
    }

    /// Perform copy propagation based on reaching definitions analysis results.
    pub fn copy_propagation(
        target: &FunctionTarget<'_>,
        code: Vec<Bytecode>,
        defs: &ReachingDefAnnotation,
    ) -> Vec<Bytecode> {
        let default_state = ReachingDefState::default();

        let mut res = vec![];
        for (pc, bytecode) in code.into_iter().enumerate() {
            let state = defs.0.get(&(pc as CodeOffset)).unwrap_or(&default_state);
            let mut propagate = |local| Self::get_propagated_local(local, state);
            res.push(bytecode.remap_src_vars(target.global_env(), &mut propagate));
        }
        res
    }

    /// Finds the assignments of mutable references to make again in front of a join, like
    /// `r = x` in front of the last statement here:
    /// ```move
    /// let mut r = x; r.a = 1; if (c) r = y; r.b = 2;
    /// ```
    /// Up to the join every use of `r` becomes a use of `x`, so `x` has the first write and `r`
    /// does not. After it `r` stands for itself. Assigned again there, it has the write too.
    /// Where the code can also go elsewhere from there, this changes nothing.
    ///
    /// Only an assignment the code already has is made again: each one which may reach the join
    /// must take the same source. `s = r; q = s` becomes `q = r`, so `q = s` would be new where
    /// only `s` is left to stand for `q`. It could take an old value from `s`. And a write still
    /// waiting in `s` would be lost on a path where `q` is not taken from it. So `q` keeps its
    /// own value there, which lacks what was written through `s`.
    ///
    /// Where nothing is written through `x`, `r` has lost nothing and is left alone.
    ///
    /// `r = x` copies the value `x` has at the join, and writing `r` back later puts that value
    /// in place of what was written through another reference taken from `x`, like `p` here:
    /// ```move
    /// let mut r = x; r.a = 1; let p = &mut r.a; *p = 2; if (c) r = y; let v = *p; r.b = 2;
    /// ```
    /// So if the code takes another reference from `x` or its copies anywhere, nothing is assigned
    /// again in the whole function, as the write-backs of one reference also depend on what the
    /// others were assigned. A second borrow of the place `x` names does not count.
    fn lost_at_joins(
        target: &FunctionTarget<'_>,
        defs: &ReachingDefAnnotation,
    ) -> BTreeMap<CodeOffset, BTreeSet<(TempIndex, TempIndex)>> {
        let code = target.get_bytecode();
        let labels = Bytecode::label_offsets(code);
        let analyzer = ReachingDefAnalysis {
            target: target.clone(),
            borrowed_locals: Self::borrowed_locals(code),
        };
        let live = LiveVarAnalysisProcessor::analyze(target, code);
        let mut lost: BTreeMap<_, BTreeSet<_>> = BTreeMap::new();
        // After propagation, does the assignment at `offset` take its value from `source`?
        let assigns = |offset: &CodeOffset, source: TempIndex| {
            matches!(&code[*offset as usize], Bytecode::Assign(_, _, src, AssignKind::Store)
                if Self::get_propagated_local(*src, &defs.0[offset]) == source)
        };
        // Is anything written, borrowed or passed to a call through `source`?
        let changed_through = |source: TempIndex| {
            use Operation::*;
            defs.0.iter().any(|(offset, state)| {
                matches!(&code[*offset as usize], Bytecode::Call(
                    _, _, WriteRef | BorrowField(..) | UnpackVariant(..) | Function(..), srcs, _,
                ) if srcs.iter().any(|src| Self::get_propagated_local(*src, state) == source))
            })
        };
        let no_aliases = BTreeMap::new();
        for (pc, before) in &defs.0 {
            let bytecode = &code[*pc as usize];
            let mut after = before.clone();
            analyzer.execute(&mut after, bytecode, *pc);
            for succ in Bytecode::get_successors(*pc, code, &labels) {
                if !matches!(code[succ as usize], Bytecode::Label(..)) {
                    continue;
                }
                // The code for a loop invariant can stand between a branch and the loop's label. The
                // branch jumps over it, but the control flow graph does not end the block at the
                // branch, so the analysis may never visit its other target. Nothing is propagated
                // there, see `copy_propagation`.
                let joined = defs.0.get(&succ).map_or(&no_aliases, |state| &state.map);
                for (local, aliases) in &after.map {
                    // Propagation uses `local` in place of these after the join.
                    let replaced = |other: &TempIndex| {
                        joined.get(other).is_some_and(|names| names.contains(local))
                    };
                    if !target.get_local_type(*local).is_mutable_reference()
                        || joined.contains_key(local)
                        || !live[&succ]
                            .before
                            .iter()
                            .any(|used| used == local || replaced(used))
                    {
                        continue;
                    }
                    let source = Self::get_propagated_local(*local, &after);
                    let assigned_at = &after.assigned_at[local];
                    if !assigned_at.iter().all(|at| assigns(at, source)) || !changed_through(source)
                    {
                        continue;
                    }
                    if Self::taken_from(target, source)
                        .iter()
                        .any(|other| other != local && !aliases.contains(other) && !replaced(other))
                    {
                        return BTreeMap::new();
                    }
                    lost.entry(*pc).or_default().insert((*local, source));
                }
            }
        }
        lost
    }

    /// The locals which may hold a reference taken from `source` anywhere in the code: a copy, a
    /// part or what a call returned for it, also through others. A temporary like the one for
    /// `r.a` in `r.a = 1` is not stored in a local and does not count, only what is taken from it.
    fn taken_from(target: &FunctionTarget<'_>, source: TempIndex) -> BTreeSet<TempIndex> {
        let code = target.get_bytecode();
        let mut taken = BTreeSet::from([source]);
        let mut size = 0;
        while size < taken.len() {
            size = taken.len();
            for bytecode in code {
                if bytecode.srcs().any(|src| taken.contains(&src)) {
                    taken.extend(
                        bytecode
                            .dests()
                            .filter(|dest| target.get_local_type(*dest).is_mutable_reference()),
                    );
                }
            }
        }
        code.iter()
            .filter(|bytecode| matches!(bytecode, Bytecode::Assign(_, _, _, AssignKind::Store)))
            .flat_map(|bytecode| bytecode.dests())
            .filter(|dest| taken.contains(dest))
            .collect()
    }

    /// Assigns the given references in front of the joins.
    fn assign_at_joins(
        func_env: &FunctionEnv,
        data: FunctionData,
        mut lost: BTreeMap<CodeOffset, BTreeSet<(TempIndex, TempIndex)>>,
    ) -> FunctionData {
        let mut builder = FunctionDataBuilder::new_with_options(
            func_env,
            data,
            FunctionDataBuilderOptions {
                no_fallthrough_jump_removal: true,
            },
        );
        for (pc, bytecode) in std::mem::take(&mut builder.data.code)
            .into_iter()
            .enumerate()
        {
            let copies = lost.remove(&(pc as CodeOffset)).unwrap_or_default();
            let assign = |builder: &mut FunctionDataBuilder| {
                for (local, source) in copies {
                    builder.emit_with(|id| Bytecode::Assign(id, local, source, AssignKind::Store));
                }
            };
            builder.set_loc_from_attr(bytecode.get_attr_id());
            if bytecode.is_branch() {
                assign(&mut builder);
                builder.emit(bytecode);
            } else {
                builder.emit(bytecode);
                assign(&mut builder);
            }
        }
        builder.data
    }

    /// Compute the set of locals which are borrowed from or which are otherwise used to refer to.
    /// We can't alias such locals to other locals because of reference semantics.
    fn borrowed_locals(code: &[Bytecode]) -> BTreeSet<TempIndex> {
        use Bytecode::*;
        code.iter()
            .filter_map(|bc| match bc {
                Call(_, _, Operation::BorrowLoc, srcs, _) => Some(srcs[0]),
                Call(_, _, Operation::WriteBack(BorrowNode::LocalRoot(src), ..), ..)
                | Call(_, _, Operation::IsParent(BorrowNode::LocalRoot(src), ..), ..) => Some(*src),
                Call(_, _, Operation::WriteBack(BorrowNode::Reference(src), ..), ..)
                | Call(_, _, Operation::IsParent(BorrowNode::Reference(src), ..), ..) => Some(*src),
                _ => None,
            })
            .collect()
    }

    /// Performs reaching definition analysis and returns the state per instruction.
    pub fn analyze_reaching_definitions(
        func_env: &FunctionEnv,
        data: &FunctionData,
    ) -> BTreeMap<CodeOffset, ReachingDefState> {
        let cfg = StacklessControlFlowGraph::new_forward(&data.code);
        let analyzer = ReachingDefAnalysis {
            target: FunctionTarget::new(func_env, &data),
            borrowed_locals: Self::borrowed_locals(&data.code),
        };
        let block_state_map = analyzer.analyze_function(
            ReachingDefState {
                map: BTreeMap::new(),
                assigned_at: BTreeMap::new(),
            },
            &data.code,
            &cfg,
        );
        analyzer.state_per_instruction(block_state_map, &data.code, &cfg, |before, _| {
            before.clone()
        })
    }

    pub fn all_aliases(state: &ReachingDefState, temp_idx: &TempIndex) -> BTreeSet<TempIndex> {
        state.map.get(temp_idx).cloned().unwrap_or_default()
    }
}

impl FunctionTargetProcessor for ReachingDefProcessor {
    fn process(
        &self,
        _targets: &mut FunctionTargetsHolder,
        func_env: &FunctionEnv,
        mut data: FunctionData,
        _scc_opt: Option<&[FunctionEnv]>,
    ) -> FunctionData {
        if !func_env.is_native() {
            let per_bytecode_state = Self::analyze_reaching_definitions(func_env, &data);

            // Run copy propagation transformation.
            let annotations = ReachingDefAnnotation(per_bytecode_state);
            let lost = Self::lost_at_joins(&FunctionTarget::new(func_env, &data), &annotations);
            let code = std::mem::take(&mut data.code);
            let target = FunctionTarget::new(func_env, &data);
            let new_code = Self::copy_propagation(&target, code, &annotations);
            data.code = new_code;
            if !lost.is_empty() {
                data = Self::assign_at_joins(func_env, data, lost);
            }

            // Currently we do not need reaching defs after this phase. If so in the future, we
            // need to uncomment this statement.
            //data.annotations.set(annotations);
        }

        data
    }

    fn name(&self) -> String {
        "reaching_def_analysis".to_string()
    }
}

struct ReachingDefAnalysis<'a> {
    target: FunctionTarget<'a>,
    borrowed_locals: BTreeSet<TempIndex>,
}

impl ReachingDefAnalysis<'_> {}

impl TransferFunctions for ReachingDefAnalysis<'_> {
    type State = ReachingDefState;
    const BACKWARD: bool = false;

    fn execute(&self, state: &mut ReachingDefState, instr: &Bytecode, offset: CodeOffset) {
        use Bytecode::*;

        for dest in instr.dests() {
            state.kill(dest);
        }

        match instr {
            Assign(_, dest, src, _) => {
                if self.target.get_local_type(*dest).is_mutable_reference() {
                    state.assigned_at.insert(*dest, BTreeSet::from([offset]));
                }
                if !self.borrowed_locals.contains(dest) && !self.borrowed_locals.contains(src) {
                    state.def_alias(*dest, *src);
                }
            }
            Call(_, _, Operation::WriteBack(BorrowNode::LocalRoot(local), ..), _, _) => {
                state.kill(*local);
            }
            _ => {}
        }
    }
}

impl DataflowAnalysis for ReachingDefAnalysis<'_> {}

impl AbstractDomain for ReachingDefState {
    fn join(&mut self, other: &Self) -> JoinResult {
        let mut result = JoinResult::Unchanged;
        // intersection: only keep keys that exist in both, with intersected values
        for idx in self.map.keys().cloned().collect_vec() {
            if let Some(other_aliases) = other.map.get(&idx) {
                let self_aliases = self.map.get_mut(&idx).unwrap();
                let intersection: BTreeSet<TempIndex> =
                    self_aliases.intersection(other_aliases).copied().collect();
                if intersection != *self_aliases {
                    if intersection.is_empty() {
                        self.map.remove(&idx);
                    } else {
                        *self_aliases = intersection;
                    }
                    result = JoinResult::Changed;
                }
            } else {
                self.map.remove(&idx);
                result = JoinResult::Changed;
            }
        }
        self.assigned_at
            .retain(|local, _| self.map.contains_key(local));
        for (local, offsets) in &mut self.assigned_at {
            let before = offsets.len();
            offsets.extend(&other.assigned_at[local]);
            if offsets.len() != before {
                result = JoinResult::Changed;
            }
        }

        result
    }
}

impl ReachingDefState {
    // def_alias(dest, src): insert dest -> {src} union map[src]
    fn def_alias(&mut self, dest: TempIndex, src: TempIndex) {
        let mut aliases = BTreeSet::new();
        aliases.insert(src);
        if let Some(src_aliases) = self.map.get(&src) {
            aliases.extend(src_aliases.iter().copied());
        }
        self.map.insert(dest, aliases);
    }

    // kill(dest): remove entry for dest and remove dest from all entries
    fn kill(&mut self, dest: TempIndex) {
        self.map.remove(&dest);
        self.assigned_at.remove(&dest);
        self.map.retain(|_, aliases| {
            aliases.remove(&dest);
            !aliases.is_empty()
        });
    }
}

// =================================================================================================
// Formatting

/// Format a reaching definition annotation.
pub fn format_reaching_def_annotation(
    target: &FunctionTarget<'_>,
    code_offset: CodeOffset,
) -> Option<String> {
    if let Some(ReachingDefAnnotation(map)) =
        target.get_annotations().get::<ReachingDefAnnotation>()
    {
        if let Some(map_at) = map.get(&code_offset) {
            let mut res = map_at
                .map
                .iter()
                .map(|(idx, aliases)| {
                    let name = target.get_local_name(*idx);
                    format!(
                        "{} -> {{{}}}",
                        name.display(target.symbol_pool()),
                        aliases
                            .iter()
                            .map(|a| {
                                format!(
                                    "{}",
                                    target.get_local_name(*a).display(target.symbol_pool())
                                )
                            })
                            .join(", ")
                    )
                })
                .join(", ");
            res.insert_str(0, "reach: ");
            return Some(res);
        }
    }
    None
}
