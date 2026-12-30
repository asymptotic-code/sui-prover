// Copyright (c) The Diem Core Contributors
// Copyright (c) The Move Contributors
// SPDX-License-Identifier: Apache-2.0

// Final phase of cleanup and optimization.

use std::collections::BTreeSet;

use move_binary_format::file_format::CodeOffset;
use move_model::{
    model::FunctionEnv,
    well_known::{EVENT_EMIT_EVENT, VECTOR_BORROW_MUT},
};

use crate::{
    dataflow_analysis::{DataflowAnalysis, TransferFunctions},
    dataflow_domains::{AbstractDomain, JoinResult},
    function_target::{FunctionData, FunctionTarget},
    function_target_pipeline::{FunctionTargetProcessor, FunctionTargetsHolder},
    options::ProverOptions,
    stackless_bytecode::{BorrowNode, Bytecode, Operation},
    stackless_control_flow_graph::StacklessControlFlowGraph,
};

pub struct CleanAndOptimizeProcessor();

impl CleanAndOptimizeProcessor {
    pub fn new() -> Box<Self> {
        Box::new(Self())
    }
}

impl FunctionTargetProcessor for CleanAndOptimizeProcessor {
    fn process(
        &self,
        targets: &mut FunctionTargetsHolder,
        func_env: &FunctionEnv,
        mut data: FunctionData,
        _scc_opt: Option<&[FunctionEnv]>,
    ) -> FunctionData {
        if func_env.is_native() {
            // Nothing to do
            return data;
        }

        // Run optimizer
        let options = targets.prover_options();
        let instrs = std::mem::take(&mut data.code);
        let new_instrs = Optimizer {
            options: &options,
            target: &FunctionTarget::new(func_env, &data),
        }
        .run(instrs);
        data.code = new_instrs;
        data
    }

    fn name(&self) -> String {
        "clean_and_optimize".to_string()
    }
}

// Analysis
// ========

/// A data flow analysis state used for optimization analysis.
#[derive(Debug, Clone, Default, Eq, PartialEq, PartialOrd)]
struct AnalysisState {
    /// Nodes updated on some path, whether or not they were written back since.
    unwritten: BTreeSet<BorrowNode>,
    /// Nodes updated and not written back since on some path.
    pending: BTreeSet<BorrowNode>,
}

impl AbstractDomain for AnalysisState {
    fn join(&mut self, other: &Self) -> JoinResult {
        let n = self.unwritten.len() + self.pending.len();
        self.unwritten.extend(other.unwritten.iter().cloned());
        self.pending.extend(other.pending.iter().cloned());
        if self.unwritten.len() + self.pending.len() == n {
            JoinResult::Unchanged
        } else {
            JoinResult::Changed
        }
    }
}

struct Optimizer<'a> {
    options: &'a ProverOptions,
    target: &'a FunctionTarget<'a>,
}

impl TransferFunctions for Optimizer<'_> {
    type State = AnalysisState;
    const BACKWARD: bool = false;

    fn execute(&self, state: &mut AnalysisState, instr: &Bytecode, _offset: CodeOffset) {
        use BorrowNode::*;
        use Bytecode::*;
        use Operation::*;
        if let Call(_, _, oper, srcs, _) = instr {
            match oper {
                WriteRef => {
                    state.unwritten.insert(Reference(srcs[0]));
                    state.pending.insert(Reference(srcs[0]));
                }
                WriteBack(dest, ..) => {
                    let was_pending = state.pending.remove(&Reference(srcs[0]));
                    if matches!(dest, Reference(..)) {
                        if state.unwritten.contains(&Reference(srcs[0])) {
                            state.unwritten.insert(dest.clone());
                        }
                        if was_pending {
                            state.pending.insert(dest.clone());
                        }
                    }
                }
                Function(mid, fid, _) => {
                    let callee_env = &self
                        .target
                        .global_env()
                        .get_function_qid(mid.qualified(*fid));
                    let has_effect = if !self.options.for_interpretation && callee_env.is_native() {
                        // Exploit knowledge about builtin functions
                        !(callee_env.is_well_known(VECTOR_BORROW_MUT)
                            || callee_env.is_well_known(EVENT_EMIT_EVENT)
                            || is_custom_borrow(callee_env, &self.options.borrow_natives))
                    } else {
                        true
                    };

                    // Mark &mut parameters to functions as unwritten.
                    if has_effect {
                        for src in srcs {
                            if self.target.get_local_type(*src).is_mutable_reference() {
                                state.unwritten.insert(Reference(*src));
                                state.pending.insert(Reference(*src));
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
}

/// Check if fun_env matches one of the functions implementing custom mutable borrow semantics.
fn is_custom_borrow(fun_env: &FunctionEnv, borrow_natives: &Vec<String>) -> bool {
    for name in borrow_natives {
        if &fun_env.get_full_name_str() == name {
            return true;
        }
    }
    false
}

impl DataflowAnalysis for Optimizer<'_> {}

// Transformation
// ==============

impl Optimizer<'_> {
    fn run(&mut self, instrs: Vec<Bytecode>) -> Vec<Bytecode> {
        // Rum Analysis
        let cfg = StacklessControlFlowGraph::new_forward(&instrs);
        let state = self.analyze_function(AnalysisState::default(), &instrs, &cfg);
        let data = self.state_per_instruction(state, &instrs, &cfg, |before, _| before.clone());

        // Transform code.
        let labels = Bytecode::label_offsets(&instrs);
        let mut new_instrs = vec![];
        let mut should_skip = BTreeSet::new();
        for (code_offset, instr) in instrs.iter().enumerate() {
            use BorrowNode::*;
            use Bytecode::*;
            use Operation::*;

            let is_unwritten = |code_offset: CodeOffset, node: &BorrowNode| {
                if let Some(unwritten) = data.get(&code_offset).map(|d| &d.unwritten) {
                    unwritten.contains(node)
                } else {
                    // No data for this node, so assume it is unwritten.
                    true
                }
            };

            // Perform peephole optimization
            match (new_instrs.last(), instr) {
                (None, _) => {}
                (Some(Call(_, _, UnpackRef, srcs1, _)), Call(_, _, PackRef, srcs2, _))
                    if srcs1[0] == srcs2[0] =>
                {
                    // skip this redundant unpack/pack pair.
                    new_instrs.pop();
                    continue;
                }
                // The liveness rerun can put a `Destroy` block between the branch and
                // the block it guards. That block says nothing about the write-backs, so
                // the check stays: without it they run for the wrong parent, or never.
                (Some(Call(_, dests, IsParent(..), srcs, _)), Branch(_, guarded, _, tmp))
                    if dests[0] == *tmp
                        && matches!(&instrs[code_offset + 1], Label(_, next) if next == guarded)
                        && !is_unwritten(code_offset as CodeOffset, &Reference(srcs[0])) =>
                {
                    assert!(matches!(instrs[code_offset + 1], Label(..)));
                    // skip this obsolete IsParent check when all WriteBacks in this block are redundant
                    let mut block_cursor = code_offset + 2;
                    let mut skip_branch = true;
                    loop {
                        match &instrs[block_cursor] {
                            Call(_, _, WriteBack(_, _), srcs, _) => {
                                if is_unwritten(block_cursor as CodeOffset, &Reference(srcs[0])) {
                                    skip_branch = false;
                                    break;
                                }
                                // skip redundant write-backs
                                should_skip.insert(block_cursor);
                            }
                            Call(_, _, TraceLocal(_), _, _) => {
                                // since the previous write-back is skipped, this trace local is redundant as well
                                should_skip.insert(block_cursor);
                            }
                            _ => {
                                break;
                            }
                        }
                        block_cursor += 1;
                    }
                    if skip_branch {
                        // get rid of the label as well
                        should_skip.insert(code_offset + 1);
                        new_instrs.pop();
                        continue;
                    }
                }
                // Here the check stays. It also matches a parent which was written back
                // before the same place was changed and borrowed again. If no write-back in
                // the block has an update to pass on, the block could only restore an old
                // value, so it is emptied.
                (Some(Call(_, dests, IsParent(..), srcs, _)), Branch(_, guarded, _, tmp))
                    if dests[0] == *tmp
                        && !is_unwritten(code_offset as CodeOffset, &Reference(srcs[0])) =>
                {
                    let pending = &data[&(code_offset as CodeOffset)].pending;
                    let start = labels[guarded] as usize + 1;
                    let len = instrs[start..]
                        .iter()
                        .take_while(|instr| {
                            matches!(instr, Call(_, _, WriteBack(..) | TraceLocal(_), ..))
                        })
                        .count();
                    let is_pending = |instr: &Bytecode| {
                        matches!(instr, Call(_, _, WriteBack(..), srcs, _)
                            if pending.contains(&Reference(srcs[0])))
                    };
                    if !instrs[start..start + len].iter().any(is_pending) {
                        should_skip.extend(start..start + len);
                    }
                }
                (Some(_), _) => {}
            }

            // Do not include this instruction if it is marked as skipped
            if should_skip.contains(&code_offset) {
                continue;
            }

            // Other cases for skipping the instruction
            match instr {
                // Remove unnecessary WriteBack
                Call(_, _, WriteBack(..), srcs, _)
                    if !is_unwritten(code_offset as CodeOffset, &Reference(srcs[0])) =>
                {
                    continue;
                }
                _ => {}
            }

            // This instruction should be included
            new_instrs.push(instr.clone());
        }
        new_instrs
    }
}
