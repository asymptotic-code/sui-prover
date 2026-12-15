//! Phase 3a-pre: extract `Expr::LabeledBlock` into helper functions.
//!
//! Stage 5 made every exit of a labeled block, early
//! (`ReturnFromBlock`) or natural, carry what the block hands on, and bound it
//! with the `Stmt::Let` around the block. So for each labeled block this pass:
//!
//! 1. Rewrites each `ReturnFromBlock { level: 0, value }` to `Return(value)`.
//! 2. Allocates a helper function (`<parent>.labeled_<N>`) that takes the
//!    body's free vars as params and returns the block's `result_ty`.
//! 3. Replaces the block with a call to the helper. The surrounding statement
//!    stays as it is.
//!
//! A `return` inside such a helper leaves the helper, not the function. Only
//! the block the function's result is ([`tail_block`]) may hold one; any other
//! function that does is rendered as unmodelled, and the rest of the package
//! translates as usual.
//!
//! Runs BEFORE `loop_extract` so any `Expr::While` inside a
//! LabeledBlock body lands inside the helper, where `loop_extract`
//! then extracts it normally (with the helper's return type now being
//! the block's, not the parent's).

use std::collections::{BTreeMap, BTreeSet};

use super::option_aborts::{ensure_aborts_types, AbortsTypeIds, OPTION_SOME_TAG};
use super::Stage7Error;
use crate::ir::analysis::free_vars::free_vars;
use crate::ir::analysis::type_of::type_of;
use crate::ir::builder::tuple_or_single;
use crate::ir::expr::{Block, BlockTail, Expr, Stmt};
use crate::ir::function::{
    AbortBit, DetBit, Effects, Function, FunctionKind, MutLevel, Param, Signature, SpecKind,
};
use crate::ir::ty::{Const, Type};
use crate::ir::visit::{walk_expr_default, walk_tail_default, Visitor};
use crate::ir::{FunId, ModId, Program, VarId};

struct ExtractCtx<'p> {
    program: &'p mut Program,
    parent_fid: FunId,
    parent_module: ModId,
    parent_name: String,
    parent_type_params: Vec<String>,
    /// The abort-verdict types, when the parent is an `.aborts` companion.
    verdict: Option<AbortsTypeIds>,
    next_fid: FunId,
    slot_counters: BTreeMap<FunId, u32>,
}

pub fn run(program: &mut Program) -> Result<(), Stage7Error> {
    // Allocate above BOTH functions and natives.decls -- stage 10 (which
    // runs before stage 7) registers synthetic `BoundedU*` natives that
    // share the FunId space; maxing over functions alone could collide
    // with one and overwrite its decl. Every other helper-allocating
    // pass uses the shared function-id namespace; this one must too.
    leave_unmodelled_what_returns_through_a_helper(program);
    let mut next_fid: FunId = program.next_function_id();
    let mut slot_counters: BTreeMap<FunId, u32> = BTreeMap::new();

    let fids: Vec<FunId> = program.functions.keys().copied().collect();
    for fid in fids {
        let kind = program.functions[&fid].kind.clone();
        // Spec and `.aborts` companions carry labeled blocks of their own.
        if matches!(
            kind,
            FunctionKind::LoopBody { .. } | FunctionKind::LoopAfter { .. }
        ) {
            continue;
        }
        let parent_module = program.functions[&fid].module;
        let parent_name = program.functions[&fid].name.clone();
        let parent_type_params = program.functions[&fid].signature.type_params.clone();
        let scope: BTreeMap<VarId, Type> = program.functions[&fid]
            .signature
            .params
            .iter()
            .map(|p| (p.var.clone(), p.ty.clone()))
            .collect();

        let mut body = std::mem::replace(
            &mut program.functions.get_mut(&fid).unwrap().body,
            Block {
                stmts: vec![],
                tail: BlockTail::Value(Expr::Unit),
            },
        );
        let verdict = matches!(
            kind,
            FunctionKind::Spec {
                kind: SpecKind::Aborts,
                ..
            }
        )
        .then(|| ensure_aborts_types(program));
        let mut ctx = ExtractCtx {
            program,
            parent_fid: fid,
            parent_module,
            parent_name,
            parent_type_params,
            verdict,
            next_fid,
            slot_counters,
        };
        process_block(&mut body, &mut ctx, scope)?;
        next_fid = ctx.next_fid;
        slot_counters = ctx.slot_counters;
        ctx.program.functions.get_mut(&fid).unwrap().body = body;
    }
    Ok(())
}

/// Render as unmodelled every function with a `return` that would leave a
/// helper only, with the body of a stub (`lift_function_stub`), and its
/// `.aborts` companion with the verdict that body has.
fn leave_unmodelled_what_returns_through_a_helper(program: &mut Program) {
    let stray: Vec<FunId> = program
        .functions
        .iter()
        .filter(|(_, f)| {
            !matches!(
                f.kind,
                FunctionKind::LoopBody { .. }
                    | FunctionKind::LoopAfter { .. }
                    | FunctionKind::Spec {
                        kind: SpecKind::Aborts,
                        ..
                    }
            ) && returns_through_a_helper(&f.body)
        })
        .map(|(fid, _)| *fid)
        .collect();
    let code = || {
        Expr::Const(Const::UInt {
            bits: 64,
            value: ethnum::U256::ZERO,
        })
    };
    for fid in stray {
        eprintln!(
            "lean: `{}` returns from inside a labeled block -- rendered as unmodelled",
            program.functions[&fid].name
        );
        program.functions.get_mut(&fid).unwrap().body = Block {
            stmts: Vec::new(),
            tail: BlockTail::Abort {
                code: Box::new(code()),
            },
        };
        let companions: Vec<FunId> = program
            .functions
            .iter()
            .filter(|(_, f)| {
                matches!(
                    f.kind,
                    FunctionKind::Spec { kind: SpecKind::Aborts, target } if target == fid
                )
            })
            .map(|(companion, _)| *companion)
            .collect();
        for companion in companions {
            let aborted = ensure_aborts_types(program).make_some(code());
            program.functions.get_mut(&companion).unwrap().body = Block::just(aborted);
        }
        program.unmodelled_functions.insert(fid);
    }
}

/// Whether a `return` sits in a labeled block that becomes a helper, other
/// than the function's [`tail_block`]. Read before inner blocks are extracted,
/// a block can look like a helper that `lower_labeled_block` then inlines,
/// never the other way round.
fn returns_through_a_helper(body: &Block) -> bool {
    struct Find {
        tail_block: Option<*const Block>,
        found: bool,
    }
    impl Visitor for Find {
        fn visit_expr(&mut self, e: &Expr) {
            if let Expr::LabeledBlock { body, .. } = e {
                let tail = self.tail_block == Some(&**body as *const Block);
                self.found |= !tail && becomes_a_helper(body) && returns_from_function(body);
            }
            walk_expr_default(self, e);
        }
    }
    let mut find = Find {
        tail_block: tail_block(body).map(|b| b as *const Block),
        found: false,
    };
    find.visit_block(body);
    find.found
}

/// The labeled block that is the function's last statement, when the function
/// returns exactly what the block hands on. Its helper's `return` is the
/// function's.
fn tail_block(body: &Block) -> Option<&Block> {
    let (handed_on, block) = match body.stmts.last()? {
        Stmt::Let {
            pattern,
            value: Expr::LabeledBlock { body, .. },
        } => (
            pattern
                .iter()
                .map(|v| v.clone().map(Expr::Var))
                .collect::<Option<Vec<_>>>()?,
            body,
        ),
        Stmt::Eval(Expr::LabeledBlock { body, .. }) => (Vec::new(), body),
        _ => return None,
    };
    let result = match &body.tail {
        BlockTail::Value(result) => result,
        BlockTail::Return(result) => result.as_ref(),
        _ => return None,
    };
    let handed_on = match handed_on.len() {
        0 => Expr::Unit,
        _ => tuple_or_single(handed_on),
    };
    (*result == handed_on).then_some(block.as_ref())
}

/// Extend `scope` with a `Stmt::Let`'s binding(s). `len()==1` binds the
/// slot to the value's type; a tuple pattern binds each slot to its
/// COMPONENT type (a `&mut`-augmented call returns `(orig, threaded_refs..)`,
/// and without per-slot typing a captured first slot is mistyped as the
/// whole tuple, as in an `any!` loop). Shared by `process_block`'s stmt walk
/// and the `While`-header scope fold so they stay in lockstep.
fn extend_scope_with_let(
    scope: &mut BTreeMap<VarId, Type>,
    pattern: &[Option<VarId>],
    value: &Expr,
    program: &Program,
    parent_name: &str,
) {
    // Every let value is typeable against the scope built so far, so a
    // `type_of` failure signals real malformedness. The enclosing
    // function name is in the message because the usual culprit is a malformed `ReadRef` over a value type reaching here
    // from an upstream stage (see the `NormalizeMode::Early` guard).
    let value_ty = type_of(value, scope, program).unwrap_or_else(|e| {
        panic!(
            "stage-7 scope build in `{parent_name}`: let value must be typeable ({e:?}): {value:?}"
        )
    });
    if pattern.len() == 1 {
        if let Some(v) = &pattern[0] {
            scope.insert(v.clone(), value_ty);
        }
    } else if let Type::Tuple(elem_types) = &value_ty {
        for (slot, ty) in pattern.iter().zip(elem_types.iter()) {
            if let Some(v) = slot {
                scope.insert(v.clone(), ty.clone());
            }
        }
    }
}

fn process_block(
    b: &mut Block,
    ctx: &mut ExtractCtx,
    mut scope: BTreeMap<VarId, Type>,
) -> Result<(), Stage7Error> {
    // Single forward pass: build `scope` from the spine, recurse into nested
    // constructs (so inner LabeledBlocks extract first), and replace each
    // labeled block on the spine by a call before the next statement is typed.
    let mut new_stmts: Vec<Stmt> = Vec::with_capacity(b.stmts.len());
    for mut s in std::mem::take(&mut b.stmts) {
        process_stmt(&mut s, ctx, &scope)?;
        let first_new = new_stmts.len();
        match s {
            Stmt::Let {
                pattern,
                value: Expr::LabeledBlock { body, result_ty },
            } => {
                let value = lower_labeled_block(*body, result_ty, &mut new_stmts, ctx, &scope)?;
                new_stmts.push(Stmt::Let { pattern, value });
            }
            Stmt::Eval(Expr::LabeledBlock { body, result_ty }) => {
                let value = lower_labeled_block(*body, result_ty, &mut new_stmts, ctx, &scope)?;
                if !matches!(value, Expr::Unit) {
                    new_stmts.push(Stmt::Eval(value));
                }
            }
            other => new_stmts.push(other),
        }
        for new in &new_stmts[first_new..] {
            if let Stmt::Let { pattern, value } = new {
                extend_scope_with_let(&mut scope, pattern, value, ctx.program, &ctx.parent_name);
            }
        }
    }
    process_tail(&mut b.tail, ctx, &scope)?;
    b.stmts = new_stmts;
    Ok(())
}

/// The value of a labeled block. One whose only exit is its own tail is a
/// plain statement sequence: its statements move to `stmts`, in front of the
/// value. Any other becomes a helper function, and its value a call.
fn lower_labeled_block(
    body: Block,
    result_ty: Type,
    stmts: &mut Vec<Stmt>,
    ctx: &mut ExtractCtx,
    scope: &BTreeMap<VarId, Type>,
) -> Result<Expr, Stage7Error> {
    if becomes_a_helper(&body) {
        return extract_one(body, result_ty, ctx, scope);
    }
    let value = match body.tail {
        BlockTail::Value(value) => value,
        BlockTail::ReturnFromBlock { level: 0, value } => *value,
        _ => unreachable!("a block with another tail becomes a helper"),
    };
    stmts.extend(body.stmts);
    Ok(value)
}

/// Whether a block leaves other than through its own tail.
fn becomes_a_helper(body: &Block) -> bool {
    body.stmts.iter().any(stmt_contains_rfb)
        || tail_contains_nested_rfb(&body.tail)
        || !matches!(
            body.tail,
            BlockTail::Value(_) | BlockTail::ReturnFromBlock { level: 0, .. }
        )
}

fn process_stmt(
    s: &mut Stmt,
    ctx: &mut ExtractCtx,
    scope: &BTreeMap<VarId, Type>,
) -> Result<(), Stage7Error> {
    match s {
        Stmt::Let { value, .. } | Stmt::Eval(value) => process_expr(value, ctx, scope),
    }
}

fn process_tail(
    t: &mut BlockTail,
    ctx: &mut ExtractCtx,
    scope: &BTreeMap<VarId, Type>,
) -> Result<(), Stage7Error> {
    match t {
        BlockTail::Value(e) => process_expr(e, ctx, scope),
        BlockTail::Return(value) => process_expr(value, ctx, scope),
        BlockTail::Break { value, .. } | BlockTail::Continue { value, .. } => {
            process_expr(value, ctx, scope)
        }
        BlockTail::ReturnFromBlock { value, .. } => process_expr(value, ctx, scope),
        BlockTail::Abort { code } => process_expr(code, ctx, scope),
    }
}

fn process_expr(
    e: &mut Expr,
    ctx: &mut ExtractCtx,
    scope: &BTreeMap<VarId, Type>,
) -> Result<(), Stage7Error> {
    match e {
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            process_expr(cond, ctx, scope)?;
            process_block(then_branch, ctx, scope.clone())?;
            process_block(else_branch, ctx, scope.clone())?;
        }
        Expr::Match {
            selector, cases, ..
        } => {
            process_expr(selector, ctx, scope)?;
            for arm in cases.iter_mut() {
                process_block(&mut arm.body, ctx, scope.clone())?;
            }
        }
        Expr::While {
            header,
            cond,
            body,
            iter_locals,
            ..
        } => {
            // The iter-local binders AND the header's lets are in scope
            // for `cond` and `body` (the header runs each iteration
            // before them). Build that loop-interior scope so an inner
            // LabeledBlock that reads an iter-local / header local types
            // correctly and isn't mis-classified as live-out. Mirrors
            // `loop_extract::extract_while`. (Was a header-isolation bug:
            // each of header/cond/body got a fresh `scope.clone()`, so
            // iter-locals and header locals looked free.)
            let mut loop_scope = scope.clone();
            for (binder, init) in iter_locals.iter() {
                let ty = type_of(init, scope, ctx.program)
                    .expect("value must be typeable to size the synthetic helper signature");
                loop_scope.insert(binder.clone(), ty);
            }
            process_block(header, ctx, loop_scope.clone())?;
            for s in &header.stmts {
                if let Stmt::Let { pattern, value } = s {
                    extend_scope_with_let(
                        &mut loop_scope,
                        pattern,
                        value,
                        ctx.program,
                        &ctx.parent_name,
                    );
                }
            }
            process_expr(cond, ctx, &loop_scope)?;
            process_block(body, ctx, loop_scope)?;
        }
        Expr::Quantifier { body, .. } => {
            process_block(body, ctx, scope.clone())?;
        }
        Expr::LabeledBlock { body, .. } => {
            // Nested LabeledBlock in Expr position (not Stmt::Eval).
            // Recurse for inner LabeledBlocks; this outer one is left
            // alone (no result-temp extraction at expr position for
            // now -- the IR-level rewrite at Stmt::Eval is enough for
            // the find_index! shape).
            process_block(body, ctx, scope.clone())?;
        }
        Expr::Call { args, .. } | Expr::Tuple(args) | Expr::Pack { fields: args, .. } => {
            for a in args.iter_mut() {
                process_expr(a, ctx, scope)?;
            }
        }
        Expr::Unpack { value, .. }
        | Expr::Field { base: value, .. }
        | Expr::ReadRef(value)
        | Expr::ToProp(value)
        | Expr::ToBool(value)
        | Expr::UnOp { operand: value, .. } => {
            process_expr(value, ctx, scope)?;
        }
        Expr::BinOp { lhs, rhs, .. } => {
            process_expr(lhs, ctx, scope)?;
            process_expr(rhs, ctx, scope)?;
        }
        Expr::WriteRef { reference, value } => {
            process_expr(reference, ctx, scope)?;
            process_expr(value, ctx, scope)?;
        }
        _ => {}
    }
    Ok(())
}

/// True if any `BlockTail::ReturnFromBlock` appears anywhere in `b`,
/// including its own tail and every nested block.
fn block_contains_rfb(b: &Block) -> bool {
    b.stmts.iter().any(stmt_contains_rfb) || tail_contains_rfb_full(&b.tail)
}

fn stmt_contains_rfb(s: &Stmt) -> bool {
    match s {
        Stmt::Let { value, .. } | Stmt::Eval(value) => expr_contains_rfb(value),
    }
}

fn tail_contains_rfb_full(t: &BlockTail) -> bool {
    match t {
        BlockTail::ReturnFromBlock { .. } => true,
        BlockTail::Value(e) => expr_contains_rfb(e),
        BlockTail::Return(e)
        | BlockTail::Break { value: e, .. }
        | BlockTail::Continue { value: e, .. }
        | BlockTail::Abort { code: e } => expr_contains_rfb(e),
    }
}

/// Like `tail_contains_rfb_full`, but a top-level
/// `ReturnFromBlock` tail does NOT count -- only nested ones inside
/// its carried value. Used on a labeled block's OWN tail: the
/// trailing `return_from_block` is the expected single exit, not an
/// early one.
fn tail_contains_nested_rfb(t: &BlockTail) -> bool {
    match t {
        BlockTail::ReturnFromBlock { value, .. } => expr_contains_rfb(value),
        BlockTail::Value(e) => expr_contains_rfb(e),
        BlockTail::Return(e)
        | BlockTail::Break { value: e, .. }
        | BlockTail::Continue { value: e, .. }
        | BlockTail::Abort { code: e } => expr_contains_rfb(e),
    }
}

fn expr_contains_rfb(e: &Expr) -> bool {
    use Expr::*;
    match e {
        Expr::Borrow { step, base } => {
            step.exprs().any(expr_contains_rfb) || expr_contains_rfb(base)
        }
        Expr::Update { step, base, value } => {
            step.exprs().any(expr_contains_rfb)
                || expr_contains_rfb(base)
                || expr_contains_rfb(value)
        }
        Var(_)
        | Const(_)
        | Unit
        | BorrowLoc(_)
        | BorrowGlobal(_)
        | WriteBack { .. }
        | IsParent { .. } => false,
        BinOp { lhs, rhs, .. } => expr_contains_rfb(lhs) || expr_contains_rfb(rhs),
        UnOp { operand, .. } => expr_contains_rfb(operand),
        BitOp(op) => match op {
            crate::ir::ops::BitOp::Extract { operand, .. }
            | crate::ir::ops::BitOp::ZeroExtend { operand, .. }
            | crate::ir::ops::BitOp::SignExtend { operand, .. } => expr_contains_rfb(operand),
            crate::ir::ops::BitOp::Concat { high, low } => {
                expr_contains_rfb(high) || expr_contains_rfb(low)
            }
        },
        Call { args, .. } | Tuple(args) | Pack { fields: args, .. } => {
            args.iter().any(expr_contains_rfb)
        }
        Unpack { value, .. }
        | Field { base: value, .. }
        | ReadRef(value)
        | ToProp(value)
        | ToBool(value) => expr_contains_rfb(value),
        WriteRef { reference, value } => expr_contains_rfb(reference) || expr_contains_rfb(value),
        If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_contains_rfb(cond)
                || block_contains_rfb(then_branch)
                || block_contains_rfb(else_branch)
        }
        Match {
            selector, cases, ..
        } => expr_contains_rfb(selector) || cases.iter().any(|a| block_contains_rfb(&a.body)),
        While {
            header, cond, body, ..
        } => block_contains_rfb(header) || expr_contains_rfb(cond) || block_contains_rfb(body),
        Quantifier { domain, body, .. } => {
            let d = match domain {
                crate::ir::QuantDomain::Unbounded => false,
                crate::ir::QuantDomain::Range { start, end } => {
                    expr_contains_rfb(start) || expr_contains_rfb(end)
                }
                crate::ir::QuantDomain::VecRange { vec, start, end } => {
                    expr_contains_rfb(vec) || expr_contains_rfb(start) || expr_contains_rfb(end)
                }
                crate::ir::QuantDomain::Collection(c) => expr_contains_rfb(c),
            };
            d || block_contains_rfb(body)
        }
        LabeledBlock { body, .. } => block_contains_rfb(body),
    }
}

fn extract_one(
    mut body: Block,
    result_ty: Type,
    ctx: &mut ExtractCtx,
    scope: &BTreeMap<VarId, Type>,
) -> Result<Expr, Stage7Error> {
    if let Some(types) = ctx.verdict {
        drop_callee_aborts(&mut body, types);
    }
    rewrite_returns_in_block(&mut body);

    // Compute body's free vars → helper params. Filter to only
    // vars that are actually in the outer scope; free_vars's
    // walk_block snapshot/restore can incorrectly include header-
    // bound cond temps (mirroring loop_extract's pattern).
    let raw_free: BTreeSet<VarId> = free_vars(&body);
    let body_free: BTreeSet<VarId> = raw_free
        .into_iter()
        .filter(|v| scope.contains_key(v))
        .collect();
    if std::env::var_os("FOXY_DEBUG_LABELED").is_some() {
        eprintln!("[labeled_block_extract] body_free={:?}", body_free);
    }
    let mut params: Vec<Param> = Vec::new();
    let mut args: Vec<Expr> = Vec::new();
    for v in &body_free {
        let ty = scope
            .get(v)
            .cloned()
            .expect("labeled-block capture var is in scope (filtered by scope.contains_key)");
        params.push(Param {
            name: v.to_string(),
            var: v.clone(),
            ty: ty.clone(),
        });
        args.push(Expr::Var(v.clone()));
    }

    // Allocate helper FunId.
    let slot = *ctx.slot_counters.entry(ctx.parent_fid).or_insert(0);
    ctx.slot_counters.insert(ctx.parent_fid, slot + 1);
    let helper_fid = ctx.next_fid;
    ctx.next_fid += 1;

    // Build helper Function.
    let helper_name = crate::ir::names::labeled_name(&ctx.parent_name, slot);
    let helper_fn = Function {
        module: ctx.parent_module,
        name: helper_name,
        signature: Signature {
            type_params: ctx.parent_type_params.to_vec(),
            params,
            return_type: result_ty,
        },
        body,
        kind: FunctionKind::Synthetic,
        // Provisional; stage 8 closes world_writes over synthetic helpers.
        effects: Effects {
            aborts: AbortBit::Partial,
            det: DetBit::Det,
            mutation: MutLevel::NoMut,
            world_writes: false,
        },
        explicit_pure: false,
    };
    ctx.program.functions.insert(helper_fid, helper_fn);

    let type_args: Vec<Type> = ctx
        .parent_type_params
        .iter()
        .enumerate()
        .map(|(i, _)| Type::TypeParam(i as u16))
        .collect();
    Ok(Expr::Call {
        fun: helper_fid,
        type_args,
        args,
    })
}

fn returns_from_function(b: &Block) -> bool {
    struct Find(bool);
    impl Visitor for Find {
        fn visit_tail(&mut self, t: &BlockTail) {
            self.0 |= matches!(t, BlockTail::Return(_));
            walk_tail_default(self, t);
        }
    }
    let mut find = Find(false);
    find.visit_block(b);
    find.0
}

/// An `.aborts` body leaves with the verdict of a callee that aborts, which a
/// helper returning the block's value cannot express. The helper aborts there
/// with the callee's code and delivers no value: whoever reads it guards on the
/// block's own verdict first, which `aborts_labeled_verdict` and the passes
/// before it build, replacing this arm by the callee's. They do so for a match
/// the block ends in; one further up keeps its `Return` and is rejected by
/// type.
fn drop_callee_aborts(b: &mut Block, types: AbortsTypeIds) {
    match &mut b.tail {
        BlockTail::Value(Expr::If {
            then_branch,
            else_branch,
            ..
        }) => {
            drop_callee_aborts(then_branch, types);
            drop_callee_aborts(else_branch, types);
        }
        BlockTail::Value(Expr::Match {
            struct_id, cases, ..
        }) => {
            for arm in cases {
                let aborted = *struct_id == types.option && arm.variant == OPTION_SOME_TAG;
                match (aborted, &arm.bindings[..], &arm.body.tail) {
                    (true, [code], BlockTail::Return(_)) => {
                        arm.body.tail = BlockTail::Abort {
                            code: Box::new(Expr::Field {
                                struct_id: types.abort_code,
                                field_index: 0,
                                base: Box::new(Expr::Var(code.clone())),
                            }),
                        };
                    }
                    _ => drop_callee_aborts(&mut arm.body, types),
                }
            }
        }
        _ => {}
    }
}

/// Walk `b` and convert `BlockTail::ReturnFromBlock{level:0}` to
/// `BlockTail::Return`. For `level > 0`, decrement by 1 (we just popped
/// one labeled-scope frame).
fn rewrite_returns_in_block(b: &mut Block) {
    for s in b.stmts.iter_mut() {
        match s {
            Stmt::Let { value, .. } | Stmt::Eval(value) => rewrite_returns_in_expr(value),
        }
    }
    rewrite_returns_in_tail(&mut b.tail);
}

fn rewrite_returns_in_tail(t: &mut BlockTail) {
    match t {
        BlockTail::ReturnFromBlock { level: 0, value } => {
            *t = BlockTail::Return(Box::new(std::mem::replace(value.as_mut(), Expr::Unit)));
        }
        BlockTail::ReturnFromBlock { level, value } => {
            *level -= 1;
            rewrite_returns_in_expr(value);
        }
        BlockTail::Value(e) => rewrite_returns_in_expr(e),
        BlockTail::Return(e) => rewrite_returns_in_expr(e),
        BlockTail::Break { value, .. } | BlockTail::Continue { value, .. } => {
            rewrite_returns_in_expr(value)
        }
        BlockTail::Abort { code } => rewrite_returns_in_expr(code),
    }
}

fn rewrite_returns_in_expr(e: &mut Expr) {
    match e {
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            rewrite_returns_in_expr(cond);
            rewrite_returns_in_block(then_branch);
            rewrite_returns_in_block(else_branch);
        }
        Expr::Match {
            selector, cases, ..
        } => {
            rewrite_returns_in_expr(selector);
            for arm in cases.iter_mut() {
                rewrite_returns_in_block(&mut arm.body);
            }
        }
        Expr::While {
            header, cond, body, ..
        } => {
            rewrite_returns_in_block(header);
            rewrite_returns_in_expr(cond);
            rewrite_returns_in_block(body);
        }
        Expr::Quantifier { body, .. } => rewrite_returns_in_block(body),
        Expr::LabeledBlock { .. } => {
            // None is left: inner blocks are lowered first, and stage 5
            // admits none in value position.
        }
        Expr::Call { args, .. } | Expr::Tuple(args) | Expr::Pack { fields: args, .. } => {
            for a in args.iter_mut() {
                rewrite_returns_in_expr(a);
            }
        }
        Expr::Unpack { value, .. }
        | Expr::Field { base: value, .. }
        | Expr::ReadRef(value)
        | Expr::ToProp(value)
        | Expr::ToBool(value)
        | Expr::UnOp { operand: value, .. } => rewrite_returns_in_expr(value),
        Expr::BinOp { lhs, rhs, .. } => {
            rewrite_returns_in_expr(lhs);
            rewrite_returns_in_expr(rhs);
        }
        Expr::WriteRef { reference, value } => {
            rewrite_returns_in_expr(reference);
            rewrite_returns_in_expr(value);
        }
        _ => {}
    }
}
