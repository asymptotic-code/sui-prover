//! Loop fixtures.

use super::super::Termination;
use super::root_of;
use super::BytecodeBuilder;
use super::Region;
use super::Stage1Error;

/// Simple `while (cond) { nop }; ret`. Header carries `label + load`,
/// cond_at points at the deciding Branch, body is a Basic for the body
/// content. The implicit innermost-continue (back-edge into the header)
/// is recorded as the natural tail -- no `Term(Continue)` emitted.
#[test]
fn simple_while() {
    // PC 0: label "head"
    // PC 1: load_bool 0, true
    // PC 2: branch 0 -> "body" / "exit"
    // PC 3: label "body"
    // PC 4: nop
    // PC 5: jump "head"
    // PC 6: label "exit"
    // PC 7: ret []
    let r = root_of(
        BytecodeBuilder::new()
            .label("head")
            .load_bool(0, true)
            .branch(0, "body", "exit")
            .label("body")
            .nop()
            .jump("head")
            .label("exit")
            .ret(&[]),
    );
    let parts = match r {
        Region::Seq(parts) => parts,
        other => panic!("expected Seq, got {other:?}"),
    };
    assert_eq!(parts.len(), 3);
    let (header, cond_at, body) = match &parts[0] {
        Region::While {
            header,
            cond_at,
            body,
            ..
        } => (header.as_ref(), *cond_at, body.as_ref()),
        other => panic!("expected While, got {other:?}"),
    };
    assert_eq!(cond_at, 2);
    assert!(matches!(*header, Region::Basic { lower: 0, upper: 1 }));
    assert!(matches!(*body, Region::Basic { lower: 3, upper: 4 }));
    // Tail: Basic for the exit label + the Ret.
    assert!(matches!(parts[1], Region::Basic { lower: 6, upper: 6 }));
    assert!(matches!(
        parts[2],
        Region::Term(Termination::Return { ref temps }) if temps.is_empty()
    ));
}

/// `while (cond) {}; ret` -- header-only loop. Body collapses to
/// `Seq(vec![])`, the canonical empty region.
#[test]
fn header_only_while() {
    // PC 0: label "head"
    // PC 1: load_bool 0, true
    // PC 2: branch 0 -> "head" / "exit"
    // PC 3: label "exit"
    // PC 4: ret []
    let r = root_of(
        BytecodeBuilder::new()
            .label("head")
            .load_bool(0, true)
            .branch(0, "head", "exit")
            .label("exit")
            .ret(&[]),
    );
    let parts = match r {
        Region::Seq(parts) => parts,
        other => panic!("expected Seq, got {other:?}"),
    };
    assert_eq!(parts.len(), 3);
    let body = match &parts[0] {
        Region::While { body, .. } => body.as_ref(),
        other => panic!("expected While, got {other:?}"),
    };
    assert!(matches!(body, Region::Seq(v) if v.is_empty()));
}

/// `while (true) { nop }` -- the deciding Branch always takes the body
/// arm, but our structurer doesn't constant-fold; as long as one arm
/// stays in `loop_body` and the other leaves, it's a well-formed loop.
/// This fixture confirms the structurer doesn't trip when the exit-arm
/// label goes straight to the function exit (DUMMY).
#[test]
fn while_with_immediate_return_after_loop() {
    // PC 0: label "head"
    // PC 1: load_bool 0, true
    // PC 2: branch 0 -> "body" / "exit"
    // PC 3: label "body"
    // PC 4: nop
    // PC 5: jump "head"
    // PC 6: label "exit"
    // PC 7: ret []
    //
    // (Identical structurally to `simple_while`; this fixture is a
    // sanity check that the exit Basic + Term(Return) appear.)
    let r = root_of(
        BytecodeBuilder::new()
            .label("head")
            .load_bool(0, true)
            .branch(0, "body", "exit")
            .label("body")
            .nop()
            .jump("head")
            .label("exit")
            .ret(&[]),
    );
    let parts = match r {
        Region::Seq(parts) => parts,
        other => panic!("expected Seq, got {other:?}"),
    };
    assert!(matches!(parts[0], Region::While { .. }));
}

/// **Complex while-header** -- the deciding `Branch` (`cond_at`) is
/// deeper than the loop_header block. Move-source equivalent:
/// `while ({ if a then c1 else c2 }) body`. The header field of the
/// emitted `Region::While` becomes a Seq containing the cond-evaluation
/// scaffold (initial Basic + inner If + the merge label's Basic);
/// `cond_at` points at the deciding Branch's PC, not at the loop_header
/// block. Exercises `find_cond_at`'s post-dom walk and the
/// "starting at the new loop's header" first-iteration skip in
/// `structure`.
#[test]
fn while_with_complex_header() {
    // PC  0: label "head"
    // PC  1: load_bool 0, true              (a)
    // PC  2: branch 0 -> "left" / "right"
    // PC  3: label "left"
    // PC  4: load_bool 1, true              (left's c)
    // PC  5: jump "merge"
    // PC  6: label "right"
    // PC  7: load_bool 1, false             (right's c)
    // PC  8: jump "merge"
    // PC  9: label "merge"
    // PC 10: branch 1 -> "body" / "exit"    (deciding Branch = cond_at)
    // PC 11: label "body"
    // PC 12: nop
    // PC 13: jump "head"
    // PC 14: label "exit"
    // PC 15: ret []
    let r = root_of(
        BytecodeBuilder::new()
            .label("head")
            .load_bool(0, true)
            .branch(0, "left", "right")
            .label("left")
            .load_bool(1, true)
            .jump("merge")
            .label("right")
            .load_bool(1, false)
            .jump("merge")
            .label("merge")
            .branch(1, "body", "exit")
            .label("body")
            .nop()
            .jump("head")
            .label("exit")
            .ret(&[]),
    );
    let parts = match r {
        Region::Seq(parts) => parts,
        other => panic!("expected Seq, got {other:?}"),
    };
    assert_eq!(parts.len(), 3, "parts: {parts:?}");
    let (header, cond_at, body) = match &parts[0] {
        Region::While {
            header,
            cond_at,
            body,
            ..
        } => (header.as_ref(), *cond_at, body.as_ref()),
        other => panic!("expected While, got {other:?}"),
    };
    // cond_at points at the deciding Branch, NOT the loop_header.
    assert_eq!(cond_at, 10);
    // Header shape: Seq([Basic{head+load}, If{cond_eval}, Basic{merge label}]).
    let header_parts = match header {
        Region::Seq(v) => v,
        other => panic!("expected complex header = Seq, got {other:?}"),
    };
    assert_eq!(header_parts.len(), 3, "header parts: {header_parts:?}");
    assert!(matches!(
        header_parts[0],
        Region::Basic { lower: 0, upper: 1 }
    ));
    let (inner_cond_at, then_b, else_b) = match &header_parts[1] {
        Region::If {
            cond_at,
            then_branch,
            else_branch,
        } => (*cond_at, then_branch.as_ref(), else_branch.as_ref()),
        other => panic!("expected inner If in header, got {other:?}"),
    };
    assert_eq!(inner_cond_at, 2);
    assert!(matches!(*then_b, Region::Basic { lower: 3, upper: 4 }));
    assert!(matches!(*else_b, Region::Basic { lower: 6, upper: 7 }));
    assert!(matches!(
        header_parts[2],
        Region::Basic { lower: 9, upper: 9 }
    ));
    // Body: just the body label + nop (jump dropped).
    assert!(matches!(
        *body,
        Region::Basic {
            lower: 11,
            upper: 12
        }
    ));
    // Trailing tail: exit label + Term(Return).
    assert!(matches!(
        parts[1],
        Region::Basic {
            lower: 14,
            upper: 14
        }
    ));
    assert!(matches!(
        parts[2],
        Region::Term(Termination::Return { ref temps }) if temps.is_empty()
    ));
}

/// Regression: `while` loop containing an aborting Call (e.g. `Mul` / `Mod`
/// / narrowing `Cast` -- represented in upstream stackless bytecode with
/// `Some(AbortAction::Check)`) must still be recognized as a loop. The
/// loop-detection CFG (`ignore_return_abort=false`) and the forward CFG
/// (`ignore_return_abort=true`) partition basic blocks differently
/// around aborting Calls -- the same code lands under different
/// `BlockId`s in the two graphs. Before the `loops::translate_loops` PC
/// translation was added, `LoopIndex` was keyed on loop-detection-CFG
/// BlockIds while the structurer queried with forward-CFG BlockIds:
/// `header_at(forward_id)` always missed, the loop went unrecognized,
/// and the structurer recursed through the back-edge as if it were a
/// plain Branch -- 10K+ frame stack overflow on real Move code
/// (`decimal::pow` in scallop-lending was the first repro).
#[test]
fn while_with_aborting_call_in_body_is_recognized_as_loop() {
    use move_stackless_bytecode::stackless_bytecode::Operation;
    // PC 0: label "head"
    // PC 1: load_bool 0, true
    // PC 2: branch 0 -> "body" / "exit"
    // PC 3: label "body"
    // PC 4: Call(Mul, [1], [1, 1], Some(AbortAction::Check))   -- aborting
    // PC 5: jump "head"
    // PC 6: label "exit"
    // PC 7: ret []
    let r = root_of(
        BytecodeBuilder::new()
            .label("head")
            .load_bool(0, true)
            .branch(0, "body", "exit")
            .label("body")
            .call_aborting(&[1], Operation::Mul, &[1, 1])
            .jump("head")
            .label("exit")
            .ret(&[]),
    );
    let parts = match r {
        Region::Seq(parts) => parts,
        other => panic!("expected Seq, got {other:?}"),
    };
    let (cond_at, body) = match &parts[0] {
        Region::While { cond_at, body, .. } => (*cond_at, body.as_ref()),
        other => panic!("expected While, got {other:?}"),
    };
    // The aborting Call at PC 4 sits inside the body. With the
    // `translate_loops` fix the structurer recognizes the loop and
    // emits a `While`; without the fix it would either stack-overflow
    // or shape the back-edge as a plain Branch.
    assert_eq!(cond_at, 2);
    assert!(matches!(body, Region::Basic { lower: 3, upper: 4 }));
    assert!(matches!(
        parts[2],
        Region::Term(Termination::Return { ref temps }) if temps.is_empty()
    ));
}

/// **Regression**: a `while (cond) { if (x) { A; continue } else { B; B'; B''; continue } }`
/// loop has TWO back-edges to the same header — one from each arm's
/// `continue`. `find_natural_loops` returns two `NaturalLoop` entries
/// with the same `loop_header`, each carrying only the body blocks
/// along its own back-edge path. `LoopIndex::build` must UNION their
/// `loop_body` sets; otherwise `is_break` misclassifies any merge
/// label on the path-not-registered as a loop exit and the structurer
/// emits a spurious `Term(Break)`.
///
/// Without the union fix, the structurer collapses the ELSE arm into
/// a `Break` (because the merge points in the descent aren't in the
/// first-registered loop's body), and the descent disappears. Real
/// failure mode: `move_stl::skip_list::remove`'s inner `while
/// (is_some_and_lte) { if (next_score == score) { write } else {
/// borrow_mut_node + descend } }` loses the descent and `test_remove`
/// fuel-exhausts.
///
/// The ELSE arm carries an additional inner `if/then` (one with no
/// `else`) before its `continue`. That inner if produces a merge
/// label inside the loop body — the label whose membership the bug
/// got wrong. Without the inner if, both back-edges'  bodies happen
/// to coincide structurally and the bug doesn't surface.
#[test]
fn while_with_inner_if_continue_in_both_arms_preserves_else_body() {
    // PC  0: label "head"
    // PC  1: load_bool 0, true
    // PC  2: branch 0 -> "body" / "exit"
    // PC  3: label "body"
    // PC  4: branch 1 -> "then_arm" / "else_arm"
    // PC  5: label "then_arm"
    // PC  6: nop                     -- THEN side-effect (back-edge #1)
    // PC  7: jump "head"
    // PC  8: label "else_arm"
    // PC  9: branch 2 -> "guard_t" / "guard_join"
    // PC 10: label "guard_t"
    // PC 11: nop                     -- guarded side-effect
    // PC 12: label "guard_join"      -- merge point INSIDE the loop body
    // PC 13: nop                     -- ELSE side-effect
    // PC 14: jump "head"             -- continue (back-edge #2)
    // PC 15: label "exit"
    // PC 16: ret []
    let r = root_of(
        BytecodeBuilder::new()
            .label("head")
            .load_bool(0, true)
            .branch(0, "body", "exit")
            .label("body")
            .branch(1, "then_arm", "else_arm")
            .label("then_arm")
            .nop()
            .jump("head")
            .label("else_arm")
            .branch(2, "guard_t", "guard_join")
            .label("guard_t")
            .nop()
            .label("guard_join")
            .nop()
            .jump("head")
            .label("exit")
            .ret(&[]),
    );
    let parts = match r {
        Region::Seq(parts) => parts,
        other => panic!("expected Seq, got {other:?}"),
    };
    let (cond_at, body) = match &parts[0] {
        Region::While { cond_at, body, .. } => (*cond_at, body.as_ref()),
        other => panic!("expected While, got {other:?}"),
    };
    assert_eq!(cond_at, 2);
    // The body wraps the inner If in a Seq (the body label + the If).
    // Find the If inside the body and check both arms.
    let inner_if = match body {
        Region::If { .. } => body,
        Region::Seq(parts) => parts
            .iter()
            .find(|p| matches!(p, Region::If { .. }))
            .unwrap_or_else(|| panic!("no If found in body Seq: {body:?}")),
        other => panic!("expected If or Seq, got {other:?}"),
    };
    let (then_arm, else_arm) = match inner_if {
        Region::If {
            then_branch,
            else_branch,
            ..
        } => (then_branch.as_ref(), else_branch.as_ref()),
        _ => unreachable!(),
    };
    // Neither arm may contain a `Term(Break)`. Before the LoopIndex
    // union fix, the ELSE arm collapsed to `Basic + Term(Break level=0)`
    // because the second-registered loop's larger body (containing the
    // ELSE-path's continue) was discarded.
    fn contains_break(r: &Region) -> bool {
        match r {
            Region::Term(Termination::Break { .. }) => true,
            Region::Seq(parts) => parts.iter().any(contains_break),
            Region::If {
                then_branch,
                else_branch,
                ..
            } => contains_break(then_branch) || contains_break(else_branch),
            Region::While { header, body, .. } => contains_break(header) || contains_break(body),
            Region::Switch { branches, .. } => branches.iter().any(contains_break),
            _ => false,
        }
    }
    assert!(
        !contains_break(then_arm),
        "THEN arm contains a spurious Break: {then_arm:?}"
    );
    assert!(
        !contains_break(else_arm),
        "ELSE arm contains a spurious Break: {else_arm:?}"
    );
}

#[test]
fn loop_with_return_only_exits_structures_as_while() {
    // `loop { if c1 { return a }; if c2 { return b }; nop }` with the
    // unreachable tail dropped by the Move compiler -- the back-edge
    // Jump is the LAST pc (cetus_dlmm::bin::prev_score_in_group shape).
    // Stage 1 normalizes the structuring view (final Jump -> Ret +
    // explicit header boundary) and must produce a While whose exits
    // are the two returns, with NO spurious Break.
    let r = root_of(
        BytecodeBuilder::new()
            .label("head")
            .load_bool(0, true)
            .branch(0, "ret_a", "next")
            .label("ret_a")
            .ret(&[1])
            .label("next")
            .load_bool(2, false)
            .branch(2, "ret_b", "cont")
            .label("ret_b")
            .ret(&[3])
            .label("cont")
            .nop()
            .jump("head"),
    );
    let Region::Seq(top) = &r else {
        panic!("expected top-level Seq, got {r:?}")
    };
    let Region::While {
        cond_at,
        negate_cond,
        body,
        ..
    } = &top[0]
    else {
        panic!("expected While first, got {:?}", top[0])
    };
    assert_eq!(*cond_at, 2);
    assert!(*negate_cond, "loop continues on cond == false");
    // Body: the second return stays inside; no Break/Continue terms.
    let Region::Seq(body_items) = body.as_ref() else {
        panic!("expected Seq body, got {body:?}")
    };
    assert!(
        body_items.iter().any(|x| matches!(
            x,
            Region::If { then_branch, .. }
                if matches!(then_branch.as_ref(), Region::Seq(arm)
                    if arm.iter().any(|y| matches!(y, Region::Term(Termination::Return { .. }))))
        )),
        "in-loop return missing: {body_items:?}"
    );
    assert!(
        !body_items
            .iter()
            .any(|x| matches!(x, Region::Term(Termination::Break { .. }))),
        "latch must be implicit continue, not Break: {body_items:?}"
    );
    // After the loop: the cond_at exit arm = `return a`.
    assert!(
        top.iter()
            .any(|x| matches!(x, Region::Term(Termination::Return { temps }) if temps == &vec![1])),
        "after-loop return missing: {top:?}"
    );
}

#[test]
fn if_nested_loop_with_two_returns_structures() {
    // `if (c) { loop { if c1 { return a }; if c2 { return b }; nop } };
    // rest` -- the back-edge is MID-code (rest reachable via !c), so the
    // loop component would be exit-free in the structuring CFG; the
    // generalized back-edge exit anchor makes post-doms well-defined.
    let r = super::cfg_from(
        BytecodeBuilder::new()
            .load_bool(4, true)
            .branch(4, "head", "rest")
            .label("head")
            .load_bool(0, true)
            .branch(0, "ret_a", "cont")
            .label("ret_a")
            .ret(&[1])
            .label("cont")
            .load_bool(5, false)
            .branch(5, "ret_b", "cont2")
            .label("ret_b")
            .ret(&[3])
            .label("cont2")
            .nop()
            .jump("head")
            .label("rest")
            .nop()
            .ret(&[2]),
    )
    .expect("nested return-only loop must structure");
    fn count_terms(r: &Region, f: &mut dyn FnMut(&Termination)) {
        match r {
            Region::Seq(xs) => xs.iter().for_each(|x| count_terms(x, f)),
            Region::If {
                then_branch,
                else_branch,
                ..
            } => {
                count_terms(then_branch, f);
                count_terms(else_branch, f);
            }
            Region::Switch { branches, .. } => branches.iter().for_each(|x| count_terms(x, f)),
            Region::While { header, body, .. } => {
                count_terms(header, f);
                count_terms(body, f);
            }
            Region::LabeledBlock { body } => count_terms(body, f),
            Region::Term(t) => f(t),
            Region::Basic { .. } => {}
        }
    }
    let mut whiles = 0;
    fn count_whiles(r: &Region, n: &mut u32) {
        match r {
            Region::Seq(xs) => xs.iter().for_each(|x| count_whiles(x, n)),
            Region::If {
                then_branch,
                else_branch,
                ..
            } => {
                count_whiles(then_branch, n);
                count_whiles(else_branch, n);
            }
            Region::Switch { branches, .. } => branches.iter().for_each(|x| count_whiles(x, n)),
            Region::While { header, body, .. } => {
                *n += 1;
                count_whiles(header, n);
                count_whiles(body, n);
            }
            Region::LabeledBlock { body } => count_whiles(body, n),
            _ => {}
        }
    }
    count_whiles(&r.root, &mut whiles);
    assert_eq!(whiles, 1, "exactly one While: {:?}", r.root);
    let (mut returns, mut breaks) = (0u32, 0u32);
    count_terms(&r.root, &mut |t| match t {
        Termination::Return { .. } => returns += 1,
        Termination::Break { .. } => breaks += 1,
        _ => {}
    });
    assert_eq!(returns, 3, "three returns (a, b, rest): {:?}", r.root);
    assert_eq!(breaks, 0, "no spurious breaks: {:?}", r.root);
    // The return-only loop falls through like an early return, so `rest`
    // is the outer if's JOIN: its return sits at top level and the else
    // arm stays empty (not `rest` nested into the else).
    let Region::Seq(top) = &r.root else {
        panic!("expected top-level Seq, got {:?}", r.root)
    };
    assert!(
        matches!(top.last(), Some(Region::Term(Termination::Return { temps })) if temps == &vec![2]),
        "rest's return must close the top-level Seq: {top:?}"
    );
    let else_arm = top
        .iter()
        .find_map(|x| match x {
            Region::If { else_branch, .. } => Some(else_branch),
            _ => None,
        })
        .expect("outer if present");
    assert!(
        matches!(else_arm.as_ref(), Region::Seq(v) if v.is_empty()),
        "else arm must be empty -- rest is the join: {else_arm:?}"
    );
}

#[test]
fn nested_return_only_loop_with_continue() {
    // `if (c) { loop { if a { return x }; if b { continue }; nop } };
    // rest` -- a return-only loop with TWO latches. Only the exiting
    // latch (textual successor outside the loop) falls through; the
    // mid-body continue latch gets nothing.
    let r = super::cfg_from(
        BytecodeBuilder::new()
            .load_bool(6, true)
            .branch(6, "head", "rest")
            .label("head")
            .load_bool(0, true)
            .branch(0, "ret_x", "n1")
            .label("ret_x")
            .ret(&[1])
            .label("n1")
            .load_bool(2, false)
            .branch(2, "do_cont", "after")
            .label("do_cont")
            .jump("head")
            .label("after")
            .nop()
            .jump("head")
            .label("rest")
            .nop()
            .ret(&[2]),
    )
    .expect("multi-latch return-only loop must structure");
    let Region::Seq(top) = &r.root else {
        panic!("expected top-level Seq, got {:?}", r.root)
    };
    assert!(
        matches!(top.last(), Some(Region::Term(Termination::Return { temps })) if temps == &vec![2]),
        "rest's return must close the top-level Seq: {top:?}"
    );
    let (mut returns, mut continues, mut breaks) = (0u32, 0u32, 0u32);
    fn walk(r: &Region, f: &mut dyn FnMut(&Termination)) {
        match r {
            Region::Seq(xs) => xs.iter().for_each(|x| walk(x, f)),
            Region::If {
                then_branch,
                else_branch,
                ..
            } => {
                walk(then_branch, f);
                walk(else_branch, f);
            }
            Region::Switch { branches, .. } => branches.iter().for_each(|x| walk(x, f)),
            Region::While { header, body, .. } => {
                walk(header, f);
                walk(body, f);
            }
            Region::LabeledBlock { body } => walk(body, f),
            Region::Term(t) => f(t),
            Region::Basic { .. } => {}
        }
    }
    walk(&r.root, &mut |t| match t {
        Termination::Return { .. } => returns += 1,
        Termination::Continue { .. } => continues += 1,
        Termination::Break { .. } => breaks += 1,
        _ => {}
    });
    assert_eq!(returns, 2, "ret_x + rest: {top:?}");
    assert_eq!(continues, 1, "the explicit mid-body continue: {top:?}");
    assert_eq!(breaks, 0, "no spurious breaks: {top:?}");
}

#[test]
fn one_return_loop_with_non_header_decision_structures() {
    // `loop { if a { nop }; if r { return x }; nop }` -- function-final,
    // ONE return, but the r-decision sits one post-dom step below the
    // header block, so find_loop_decision's walk itself needs an
    // immediate post-dominator on an exit-free loop. Covered by the
    // back-edge exit anchor; without it this errored UnsupportedLoop.
    let r = super::cfg_from(
        BytecodeBuilder::new()
            .label("head")
            .load_bool(0, true)
            .branch(0, "a_then", "merge")
            .label("a_then")
            .nop()
            .jump("merge")
            .label("merge")
            .load_bool(2, true)
            .branch(2, "ret_x", "cont")
            .label("ret_x")
            .ret(&[1])
            .label("cont")
            .nop()
            .jump("head"),
    )
    .expect("walk-variant return-only loop must structure");
    let mut whiles = 0u32;
    fn count_whiles(r: &Region, n: &mut u32) {
        match r {
            Region::Seq(xs) => xs.iter().for_each(|x| count_whiles(x, n)),
            Region::If {
                then_branch,
                else_branch,
                ..
            } => {
                count_whiles(then_branch, n);
                count_whiles(else_branch, n);
            }
            Region::Switch { branches, .. } => branches.iter().for_each(|x| count_whiles(x, n)),
            Region::While { header, body, .. } => {
                *n += 1;
                count_whiles(header, n);
                count_whiles(body, n);
            }
            Region::LabeledBlock { body } => count_whiles(body, n),
            _ => {}
        }
    }
    count_whiles(&r.root, &mut whiles);
    assert_eq!(whiles, 1, "expected one While: {:?}", r.root);
}

#[test]
fn loop_without_every_iteration_decision_errors_cleanly() {
    // `loop { if a { if b { return x } }; nop }` -- the return decision
    // runs only when `a`, so NO block on the header's post-dom chain
    // carries an in/out branch: this is `while true` with a conditional
    // early return, which the cond_at-based While model cannot express.
    // Pre-existing limitation, orthogonal to the exit-anchor work; the
    // expected behavior is the clean per-function UnsupportedLoop stub
    // (zero corpus instances today). If while-true support lands, update
    // this test deliberately.
    let r = super::cfg_from(
        BytecodeBuilder::new()
            .label("head")
            .load_bool(0, true)
            .branch(0, "outer_then", "cont")
            .label("outer_then")
            .load_bool(2, true)
            .branch(2, "ret_x", "cont")
            .label("ret_x")
            .ret(&[1])
            .label("cont")
            .nop()
            .jump("head"),
    );
    assert!(
        matches!(
            r,
            Err(super::Stage1Error::UnsupportedLoop { loop_header_pc: 0 })
        ),
        "expected UnsupportedLoop, got {r:?}"
    );
}

fn walk_terms(r: &Region, f: &mut dyn FnMut(&Termination)) {
    match r {
        Region::Term(t) => f(t),
        Region::Seq(v) => v.iter().for_each(|x| walk_terms(x, f)),
        Region::If {
            then_branch,
            else_branch,
            ..
        } => {
            walk_terms(then_branch, f);
            walk_terms(else_branch, f);
        }
        Region::Switch { branches, .. } => branches.iter().for_each(|x| walk_terms(x, f)),
        Region::While { header, body, .. } => {
            walk_terms(header, f);
            walk_terms(body, f);
        }
        Region::LabeledBlock { body } => walk_terms(body, f),
        Region::Basic { .. } => {}
    }
}

/// `sui::bcs::peel_vec_length`:
/// `loop { assert!(len <= 4, E); ...; if (byte & 0x80 == 0) break; shift += 7 }; total`.
/// Two branches on the header's post-dom chain qualify as the loop
/// decision: the `assert!` (exit = abort block) and the `break` (exit =
/// the return). The assert's abort block falls through (the
/// `ignore_return_abort` CFG) into the rest of the body, so the break
/// branch's post-dominator is the out-of-loop break target. Taking the
/// assert as the loop exit left that break unrepresentable: the break
/// arm became the implicit continue and `return total` vanished, so the
/// model looped until the guard aborted on every input. The decision
/// must be the break, with the assert kept in the header as an
/// aborting `if`.
#[test]
fn assert_guarded_loop_keeps_its_break_as_the_exit() {
    // PC  0: label "head"
    // PC  1: load_bool 0              (len <= 4)
    // PC  2: branch 0 -> "ok" / "fail"
    // PC  3: label "ok"
    // PC  4: jump "body"
    // PC  5: label "fail"
    // PC  6: abort 9
    // PC  7: label "body"
    // PC  8: load_bool 1              (byte & 0x80 == 0)
    // PC  9: branch 1 -> "brk" / "latch"
    // PC 10: label "brk"
    // PC 11: jump "done"
    // PC 12: label "latch"
    // PC 13: nop                      (shift += 7)
    // PC 14: jump "head"
    // PC 15: label "done"
    // PC 16: ret [4]                  (total)
    let r = root_of(
        BytecodeBuilder::new()
            .label("head")
            .load_bool(0, true)
            .branch(0, "ok", "fail")
            .label("ok")
            .jump("body")
            .label("fail")
            .abort(9)
            .label("body")
            .load_bool(1, true)
            .branch(1, "brk", "latch")
            .label("brk")
            .jump("done")
            .label("latch")
            .nop()
            .jump("head")
            .label("done")
            .ret(&[4]),
    );
    let Region::Seq(top) = &r else {
        panic!("expected top-level Seq, got {r:?}")
    };
    let Region::While {
        header,
        cond_at,
        body,
        negate_cond,
    } = &top[0]
    else {
        panic!("expected While first, got {:?}", top[0])
    };
    assert_eq!(*cond_at, 9, "the break branch decides the loop: {r:?}");
    assert!(*negate_cond, "TRUE target (brk) is the exit: {r:?}");
    let mut header_aborts = 0;
    walk_terms(header, &mut |t| {
        if matches!(t, Termination::Abort { code_temp: Some(9) }) {
            header_aborts += 1;
        }
    });
    assert_eq!(header_aborts, 1, "assert stays in the header: {header:?}");
    let mut body_terms = Vec::new();
    walk_terms(body, &mut |t| body_terms.push(t.clone()));
    assert!(
        body_terms.is_empty(),
        "latch is the implicit continue: {body:?}"
    );
    assert!(
        top.iter()
            .any(|x| matches!(x, Region::Term(Termination::Return { temps }) if temps == &vec![4])),
        "`return total` must follow the loop: {top:?}"
    );
    assert!(
        !top.iter()
            .any(|x| matches!(x, Region::Term(Termination::Abort { .. }))),
        "the assert abort is not the post-loop code: {top:?}"
    );
}

/// Same shape guarded by an early `return` instead of `assert!`:
/// `loop { if (c) return x; ...; if (d) break; ... }; return y`.
#[test]
fn return_guarded_loop_keeps_its_break_as_the_exit() {
    let r = root_of(
        BytecodeBuilder::new()
            .label("head")
            .load_bool(0, true)
            .branch(0, "early", "body")
            .label("early")
            .ret(&[7])
            .label("body")
            .load_bool(1, true)
            .branch(1, "brk", "latch")
            .label("brk")
            .jump("done")
            .label("latch")
            .nop()
            .jump("head")
            .label("done")
            .ret(&[4]),
    );
    let Region::Seq(top) = &r else {
        panic!("expected top-level Seq, got {r:?}")
    };
    let Region::While {
        header,
        cond_at,
        body,
        ..
    } = &top[0]
    else {
        panic!("expected While first, got {:?}", top[0])
    };
    assert_eq!(*cond_at, 7, "the break branch decides the loop: {r:?}");
    let mut header_returns = 0;
    walk_terms(header, &mut |t| {
        if matches!(t, Termination::Return { temps } if temps == &vec![7]) {
            header_returns += 1;
        }
    });
    assert_eq!(
        header_returns, 1,
        "early return stays in the header: {header:?}"
    );
    let mut body_terms = Vec::new();
    walk_terms(body, &mut |t| body_terms.push(t.clone()));
    assert!(
        body_terms.is_empty(),
        "latch is the implicit continue: {body:?}"
    );
    assert!(
        top.iter()
            .any(|x| matches!(x, Region::Term(Termination::Return { temps }) if temps == &vec![4])),
        "`return y` must follow the loop: {top:?}"
    );
}

/// A loop with two exits that both CONTINUE (neither is a Ret/Abort).
/// The single-exit `Region::While` carries one; the other must survive
/// as a labeled-block return, never fall through to the implicit
/// continue (`close_arms_leaving_loop` rejects the shapes the labeled
/// block analysis does not claim).
#[test]
fn loop_with_second_continuing_exit_keeps_both_exits() {
    let r = root_of(
        BytecodeBuilder::new()
            .label("head")
            .load_bool(0, true)
            .branch(0, "body", "exit1")
            .label("body")
            .load_bool(1, true)
            .branch(1, "exit2", "latch")
            .label("latch")
            .nop()
            .jump("head")
            .label("exit1")
            .jump("fin1")
            .label("fin1")
            .ret(&[2])
            .label("exit2")
            .jump("fin2")
            .label("fin2")
            .ret(&[3]),
    );
    let mut returns = Vec::new();
    let mut block_returns = 0;
    walk_terms(&r, &mut |t| match t {
        Termination::Return { temps } => returns.push(temps.clone()),
        Termination::ReturnFromBlock { .. } => block_returns += 1,
        _ => {}
    });
    returns.sort();
    assert_eq!(returns, vec![vec![2], vec![3]], "both exits survive: {r:?}");
    assert_eq!(
        block_returns, 1,
        "second exit leaves via the labeled block: {r:?}"
    );
}

fn covers_pc(r: &Region, pc: u16) -> bool {
    match r {
        Region::Basic { lower, upper } => (*lower..=*upper).contains(&pc),
        Region::Term(_) => false,
        Region::Seq(v) => v.iter().any(|x| covers_pc(x, pc)),
        Region::If {
            then_branch,
            else_branch,
            ..
        } => covers_pc(then_branch, pc) || covers_pc(else_branch, pc),
        Region::Switch { branches, .. } => branches.iter().any(|x| covers_pc(x, pc)),
        Region::While { header, body, .. } => covers_pc(header, pc) || covers_pc(body, pc),
        Region::LabeledBlock { body } => covers_pc(body, pc),
    }
}

fn terms_of(r: &Region) -> Vec<Termination> {
    let mut out = Vec::new();
    walk_terms(r, &mut |t| out.push(t.clone()));
    out
}

/// `loop { if (c) { jump L; L: return 7 } ...; if (d) break; ... }; return 4`.
/// The guard's arm is a jump chain, so one-block lookahead takes it as the
/// loop's exit (`label_analysis::block_terminates`); the real break is then
/// a jump out of the loop to a block that is not its exit. It must be
/// inlined (a private chain to `ret`), never lowered as `Break` -- a
/// `Break` would resume at the guard's exit and return 7 for the break
/// path.
#[test]
fn jump_chained_early_return_keeps_both_returns() {
    // PC  0 head  1 load  2 branch early/body
    // PC  3 early 4 jump fin_early  5 fin_early 6 ret [7]
    // PC  7 body  8 load  9 branch brk/latch
    // PC 10 brk  11 jump done  12 latch 13 nop 14 jump head
    // PC 15 done 16 ret [4]
    let r = root_of(
        BytecodeBuilder::new()
            .label("head")
            .load_bool(0, true)
            .branch(0, "early", "body")
            .label("early")
            .jump("fin_early")
            .label("fin_early")
            .ret(&[7])
            .label("body")
            .load_bool(1, true)
            .branch(1, "brk", "latch")
            .label("brk")
            .jump("done")
            .label("latch")
            .nop()
            .jump("head")
            .label("done")
            .ret(&[4]),
    );
    let terms = terms_of(&r);
    assert!(
        !terms.iter().any(|t| matches!(t, Termination::Break { .. })),
        "no jump out of this loop is its exit's Break: {r:?}"
    );
    let mut returns: Vec<_> = terms
        .iter()
        .filter_map(|t| match t {
            Termination::Return { temps } => Some(temps.clone()),
            _ => None,
        })
        .collect();
    returns.sort();
    assert_eq!(
        returns,
        vec![vec![4], vec![7]],
        "both returns survive: {r:?}"
    );
    let Region::Seq(top) = &r else {
        panic!("expected top-level Seq, got {r:?}")
    };
    let Region::While { body, .. } = &top[0] else {
        panic!("expected While first, got {:?}", top[0])
    };
    assert!(
        terms_of(body)
            .iter()
            .any(|t| matches!(t, Termination::Return { temps } if temps == &vec![4])),
        "`return 4` is inlined on the break path inside the loop: {body:?}"
    );
}

/// `loop { assert!(c, 9) /* jump L; L: abort 9 */; ...; if (d) break; }; return 4`.
/// The abort must stay an abort. Before `structurer::leave_loop_by_jump`,
/// any jump leaving the loop became `Break`, so a guard reached through a
/// jump chain could fall through to the post-loop code instead of
/// aborting.
#[test]
fn jump_chained_assert_keeps_its_abort() {
    let r = root_of(
        BytecodeBuilder::new()
            .label("head")
            .load_bool(0, true)
            .branch(0, "ok", "fail")
            .label("ok")
            .jump("body")
            .label("fail")
            .jump("fail2")
            .label("fail2")
            .abort(9)
            .label("body")
            .load_bool(1, true)
            .branch(1, "brk", "latch")
            .label("brk")
            .jump("done")
            .label("latch")
            .nop()
            .jump("head")
            .label("done")
            .ret(&[4]),
    );
    let terms = terms_of(&r);
    assert!(
        terms
            .iter()
            .any(|t| matches!(t, Termination::Abort { code_temp: Some(9) })),
        "the guard still aborts: {r:?}"
    );
    assert!(
        terms
            .iter()
            .any(|t| matches!(t, Termination::Return { temps } if temps == &vec![4])),
        "`return 4` survives: {r:?}"
    );
    assert!(
        !terms.iter().any(|t| matches!(t, Termination::Break { .. })),
        "nothing here is a Break to the loop's exit: {r:?}"
    );
}

/// A break that jumps to an empty bridge (`bridge: jump tail`) instead of
/// the loop's own exit label is the same program point: it stays a clean
/// exit and no code is lost.
#[test]
fn break_through_an_empty_bridge_is_the_loop_exit() {
    let r = root_of(
        BytecodeBuilder::new()
            .label("head")
            .load_bool(0, true)
            .branch(0, "body", "exit")
            .label("body")
            .load_bool(1, true)
            .branch(1, "brk", "latch")
            .label("brk")
            .jump("bridge")
            .label("latch")
            .nop()
            .jump("head")
            .label("exit")
            .jump("tail")
            .label("bridge")
            .jump("tail")
            .label("tail")
            .ret(&[4]),
    );
    let terms = terms_of(&r);
    assert_eq!(
        terms
            .iter()
            .filter(|t| matches!(t, Termination::Return { .. }))
            .count(),
        1,
        "one return, after the loop: {r:?}"
    );
}

/// A break into a landing pad that carries code (`pad: <assign>; jump
/// tail`). The labeled-block classifier used to take the pad as a
/// trampoline to `tail` and emit `ReturnFromBlock`, which resumes at
/// `tail` and SKIPS the pad's code. Both that and a bare `Break` would
/// drop it; the structurer must reject the shape instead.
#[test]
fn break_into_a_landing_pad_with_code_is_rejected_not_dropped() {
    // PC 13 label pad, 14 load_bool (the pad's code), 15 jump tail.
    let r = super::cfg_from(
        BytecodeBuilder::new()
            .label("head")
            .load_bool(0, true)
            .branch(0, "body", "exit")
            .label("body")
            .load_bool(1, true)
            .branch(1, "brk", "latch")
            .label("brk")
            .jump("pad")
            .label("latch")
            .nop()
            .jump("head")
            .label("exit")
            .jump("tail")
            .label("pad")
            .load_bool(5, true)
            .jump("tail")
            .label("tail")
            .ret(&[4]),
    );
    match r {
        Err(Stage1Error::UnsupportedGoto { .. }) => {}
        Ok(cfg) => assert!(
            covers_pc(&cfg.root, 14),
            "the pad's code must not vanish: {:?}",
            cfg.root
        ),
        Err(e) => panic!("unexpected error {e:?}"),
    }
}

/// `loop { if (c) { jump fin } ...; if (d) break; }; jump fin; fin: ret`:
/// the guard and the post-loop code share one return block through empty
/// bridges, so both exits are the same program point and the loop leaves
/// by its one `Break` (this used to be carried by a labeled block, which
/// a loop whose exits differ still needs:
/// `loop_with_second_continuing_exit_keeps_both_exits`).
#[test]
fn guard_sharing_the_return_block_is_the_loop_exit() {
    let r = root_of(
        BytecodeBuilder::new()
            .label("head")
            .load_bool(0, true)
            .branch(0, "early", "body")
            .label("early")
            .jump("fin")
            .label("body")
            .load_bool(1, true)
            .branch(1, "brk", "latch")
            .label("brk")
            .jump("done")
            .label("latch")
            .nop()
            .jump("head")
            .label("done")
            .jump("fin")
            .label("fin")
            .ret(&[4]),
    );
    assert_two_breaks_leave_by_break(&r);
}

/// `while (c) { if (!ok) { <write back a live &mut if it is a parent>; abort 11 }; ... }`.
/// The stackless bytecode puts `IsParent` write-back diamonds on an
/// `assert!`'s failure path when a `&mut` borrow is live
/// (`deepbook::clob_v2::clean_up_expired_orders`), so the guard's failure
/// arm is a REGION with branches, not one `abort` block. Structured with
/// the loop stack, the diamond's post-dominator lies outside the loop: on
/// origin/main one diamond arm became a `Break` and the other fell back
/// into the loop body, and the abort vanished; with only the exit-choice
/// fix the shape was rejected. It must stay a guard that aborts.
#[test]
fn assert_with_write_back_diamond_in_loop_keeps_its_abort() {
    // PC  0 head 1 load 2 branch body/exit
    // PC  3 body 4 load 5 branch ok/fail
    // PC  6 fail 7 load 8 branch wb/skip
    // PC  9 wb  10 nop (falls through)
    // PC 11 skip 12 abort 11
    // PC 13 ok  14 nop 15 jump head
    // PC 16 exit 17 ret [4]
    let r = root_of(
        BytecodeBuilder::new()
            .label("head")
            .load_bool(0, true)
            .branch(0, "body", "exit")
            .label("body")
            .load_bool(1, true)
            .branch(1, "ok", "fail")
            .label("fail")
            .load_bool(2, true)
            .branch(2, "wb", "skip")
            .label("wb")
            .nop()
            .label("skip")
            .abort(11)
            .label("ok")
            .nop()
            .jump("head")
            .label("exit")
            .ret(&[4]),
    );
    let terms = terms_of(&r);
    assert!(
        terms.iter().any(|t| matches!(
            t,
            Termination::Abort {
                code_temp: Some(11)
            }
        )),
        "the guard still aborts: {r:?}"
    );
    assert!(
        !terms.iter().any(|t| matches!(t, Termination::Break { .. })),
        "no write-back arm leaves the loop as a Break: {r:?}"
    );
    assert!(covers_pc(&r, 10), "the write-back arm is kept: {r:?}");
    let Region::Seq(top) = &r else {
        panic!("expected top-level Seq, got {r:?}")
    };
    let Region::While { body, .. } = &top[0] else {
        panic!("expected While first, got {:?}", top[0])
    };
    assert!(
        terms_of(body).iter().any(|t| matches!(
            t,
            Termination::Abort {
                code_temp: Some(11)
            }
        )),
        "the abort is inside the loop body: {body:?}"
    );
}

fn has_labeled_block(r: &Region) -> bool {
    match r {
        Region::LabeledBlock { .. } => true,
        Region::Basic { .. } | Region::Term(_) => false,
        Region::Seq(v) => v.iter().any(has_labeled_block),
        Region::If {
            then_branch,
            else_branch,
            ..
        } => has_labeled_block(then_branch) || has_labeled_block(else_branch),
        Region::Switch { branches, .. } => branches.iter().any(has_labeled_block),
        Region::While { header, body, .. } => has_labeled_block(header) || has_labeled_block(body),
    }
}

/// Both exits of a two-`break` loop are the loop's one `Break`, with no
/// labeled block, and the post-loop `return` is reached once.
fn assert_two_breaks_leave_by_break(r: &Region) {
    assert!(!has_labeled_block(r), "no labeled block: {r:?}");
    let terms = terms_of(r);
    assert!(
        !terms
            .iter()
            .any(|t| matches!(t, Termination::ReturnFromBlock { .. })),
        "{r:?}"
    );
    assert!(
        terms
            .iter()
            .any(|t| matches!(t, Termination::Break { level: 0 })),
        "the second break is a Break: {r:?}"
    );
    let returns: Vec<_> = terms
        .iter()
        .filter(|t| matches!(t, Termination::Return { .. }))
        .collect();
    assert_eq!(returns.len(), 1, "one return, after the loop: {r:?}");
    let Region::Seq(top) = r else {
        panic!("expected top-level Seq, got {r:?}")
    };
    assert!(
        matches!(top[0], Region::While { .. }),
        "the loop is not wrapped: {r:?}"
    );
}

/// `loop { if (c) break; if (d) { ...; continue }; break }; i` (the
/// `two_breaks` repro). The loop's exit is the first break's empty pad
/// (`exit: jump tail`); the second break is a branch arm straight to
/// `tail`. That is the same program point, so it is a `Break`. Before,
/// the edge classifier took `tail` for a labeled-block exit, the loop was
/// wrapped in a labeled block and the second break returned from it,
/// which lost the loop's live-out value at render.
#[test]
fn second_break_straight_to_the_post_loop_code_is_a_break() {
    let r = root_of(
        BytecodeBuilder::new()
            .label("head")
            .load_bool(0, true)
            .branch(0, "exit", "body")
            .label("exit")
            .jump("tail")
            .label("body")
            .load_bool(1, true)
            .branch(1, "latch", "tail")
            .label("latch")
            .nop()
            .jump("head")
            .label("tail")
            .ret(&[2]),
    );
    assert_two_breaks_leave_by_break(&r);
}

/// `vault::resolve_fun_receipts`: each `break` lands on its own pad that
/// `destroy`s the live references and jumps to the post-loop code.
/// `Destroy` and `Trace*` translate to no IR, so the pads are the same
/// program point; before, the second break was rejected as
/// `UnsupportedGoto` and the function rendered as `sorry`.
#[test]
fn breaks_through_destroy_only_pads_are_one_exit() {
    use move_stackless_bytecode::stackless_bytecode::Operation;
    let r = root_of(
        BytecodeBuilder::new()
            .label("head")
            .load_bool(0, true)
            .branch(0, "body", "exit")
            .label("exit")
            .call(&[], Operation::Destroy, &[5])
            .call(&[], Operation::Destroy, &[6])
            .jump("tail")
            .label("body")
            .load_bool(1, true)
            .branch(1, "latch", "brk")
            .label("latch")
            .nop()
            .jump("head")
            .label("brk")
            .call(&[], Operation::Destroy, &[5])
            .call(&[], Operation::TraceLocal(2), &[2])
            .jump("tail")
            .label("tail")
            .ret(&[2]),
    );
    assert_two_breaks_leave_by_break(&r);
}

/// Same, with the second pad falling through to the post-loop code
/// instead of jumping there (a `Destroy` tail; the `drain` shape).
#[test]
fn break_through_a_destroy_pad_falling_through_is_the_loop_exit() {
    use move_stackless_bytecode::stackless_bytecode::Operation;
    let r = root_of(
        BytecodeBuilder::new()
            .label("head")
            .load_bool(0, true)
            .branch(0, "body", "exit")
            .label("exit")
            .call(&[], Operation::Destroy, &[5])
            .jump("tail")
            .label("body")
            .load_bool(1, true)
            .branch(1, "latch", "brk")
            .label("latch")
            .nop()
            .jump("head")
            .label("brk")
            .call(&[], Operation::Destroy, &[5])
            .label("tail")
            .ret(&[2]),
    );
    assert_two_breaks_leave_by_break(&r);
}
