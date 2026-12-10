//! A defunctionalized abort loop may carry a slot that is `&T` on entry and
//! `T` on its back edge.
//!
//! Upstream's `EliminateImmRefsProcessor` turns `let mut p = *r` into a plain
//! copy of the `&T` parameter `r`, so the loop helper's parameter for `p` is
//! typed `&T` while the recursive call passes the updated `T`. Calls accept
//! both (the renderer erases `&T` to `T`), but the `cont` variant of the
//! `_Step` inductive is a struct, and a `Pack` field is checked against its
//! declared type: a `&T` field rejected the updated value and failed the
//! render contract for the whole package (blast-v2
//! `state::reduction_matches_capacity.aborts.while_0.cont_0`).

use ethnum::U256;

use crate::ir::invariants::baseline::PackFieldValueTypesMatchStructDefinition;
use crate::ir::invariants::Invariant;
use crate::ir::program::{Field, Struct};
use crate::ir::{
    Block, BlockTail, Const, Effects, Expr, Function, FunctionKind, Module, Param, Program,
    Signature, Type, VarId,
};
use crate::stage_07_dejumps::aborts_defunctionalize::{self, is_loop_step_struct};

const POS: usize = 0;
const PARENT: usize = 0;
const LOOP: usize = 1;

fn pos() -> Type {
    Type::Struct {
        struct_id: POS,
        type_args: Vec::new(),
    }
}

fn param(name: &str, ty: Type) -> Param {
    Param {
        name: name.to_string(),
        var: VarId::from(name),
        ty,
    }
}

fn value(e: Expr) -> Block {
    Block {
        stmts: Vec::new(),
        tail: BlockTail::Value(e),
    }
}

/// `f.aborts.while_0(p: &Pos, go: bool) := if go { f.aborts.while_0(Pos { 1 }, false) } else { true }`
fn fixture() -> Program {
    let mut p = Program::default();
    p.modules.insert(
        0,
        Module {
            name: "state".to_string(),
            package_name: "client".to_string(),
            address: String::new(),
            required_imports: Vec::new(),
            is_native: false,
        },
    );
    p.structs.insert(
        POS,
        Struct {
            module_id: 0,
            name: "Pos".to_string(),
            qualified_name: "state::Pos".to_string(),
            type_params: Vec::new(),
            fields: vec![Field {
                name: "equity".to_string(),
                field_type: Type::UInt(64),
            }],
            variants: None,
            is_native: false,
        },
    );
    let signature = |params| Signature {
        type_params: Vec::new(),
        params,
        return_type: Type::Bool,
    };
    p.functions.insert(
        PARENT,
        Function {
            module: 0,
            name: "f.aborts".to_string(),
            signature: signature(vec![param("r", Type::Reference(Box::new(pos())))]),
            body: value(Expr::Const(Const::Bool(true))),
            kind: FunctionKind::Synthetic,
            effects: Effects::CONSERVATIVE,
            explicit_pure: false,
        },
    );
    let updated = Expr::Pack {
        struct_id: POS,
        type_args: Vec::new(),
        variant: None,
        fields: vec![Expr::Const(Const::UInt {
            bits: 64,
            value: U256::from(1u64),
        })],
    };
    p.functions.insert(
        LOOP,
        Function {
            module: 0,
            name: "f.aborts.while_0".to_string(),
            signature: signature(vec![
                param("p", Type::Reference(Box::new(pos()))),
                param("go", Type::Bool),
            ]),
            body: value(Expr::If {
                cond: Box::new(Expr::Var(VarId::from("go"))),
                then_branch: Box::new(value(Expr::Call {
                    fun: LOOP,
                    type_args: Vec::new(),
                    args: vec![updated, Expr::Const(Const::Bool(false))],
                })),
                else_branch: Box::new(value(Expr::Const(Const::Bool(true)))),
            }),
            kind: FunctionKind::LoopBody {
                parent: PARENT,
                slot: 0,
            },
            effects: Effects::CONSERVATIVE,
            explicit_pure: false,
        },
    );
    p
}

#[test]
fn cont_carries_the_value_of_an_immutable_reference_slot() {
    let mut program = fixture();
    PackFieldValueTypesMatchStructDefinition
        .check(&program)
        .expect("fixture is well formed before stage 7");

    aborts_defunctionalize::run(&mut program);

    let step = program
        .structs
        .values()
        .find(|s| is_loop_step_struct(s))
        .expect("the abort loop is defunctionalized");
    let cont = &step.variants.as_ref().unwrap()[0];
    assert_eq!(cont.fields[0].field_type, pos());
    assert_eq!(cont.fields[1].field_type, Type::Bool);
    PackFieldValueTypesMatchStructDefinition
        .check(&program)
        .expect("the updated Pos packs into the cont field");
}
