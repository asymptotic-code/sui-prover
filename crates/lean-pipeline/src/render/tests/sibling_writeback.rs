//! Sibling nested `&mut` borrows through one `&mut` parameter.
//!
//! Move source being modelled (the `close_position_bin` shape):
//!
//! ```move
//! public struct Info has copy, drop, store { a: u64, b: u64, c: u64 }
//! public struct Cert has drop { id: u64, info: Info }
//! fun settle(a: &mut u64, b: &mut u64, c: &mut u64) { *a = 1; *b = 2; *c = 3 }
//! fun f(cert: &mut Cert) {
//!     settle(&mut cert.info.a, &mut cert.info.b, &mut cert.info.c);
//! }
//! ```
//!
//! All three `cert.info` borrows are taken from the ORIGINAL `cert`,
//! before any writeback. Each writeback of a `cert.info` copy into the
//! latest `cert` must keep the earlier siblings' updates.

use crate::ir::path::PathStep;
use crate::ir::{BorrowEdge, BorrowNode, Expr, Field, Stmt, Type, VarId};
use crate::render::render_program;

use super::fixtures::*;

const INFO: usize = 5;
const CERT: usize = 6;
const OUTER: usize = 7;

fn st(id: usize) -> Type {
    Type::Struct {
        struct_id: id,
        type_args: vec![],
    }
}

fn mut_of(ty: Type) -> Type {
    Type::MutableRef {
        inner: Box::new(ty.clone()),
        root: Box::new(ty),
    }
}

fn borrow(name: &str, struct_id: usize, field_index: usize, base: &str) -> Stmt {
    let_(
        name,
        Expr::Borrow {
            step: PathStep::Field {
                struct_id,
                field_index,
            },
            base: Box::new(var(base)),
        },
    )
}

fn write_ref(name: &str, reference: &str, value: u64) -> Stmt {
    let_(
        name,
        Expr::WriteRef {
            reference: Box::new(var(reference)),
            value: Box::new(lit_u64(value)),
        },
    )
}

fn write_back(name: &str, parent: &str, struct_id: usize, field_index: usize, child: &str) -> Stmt {
    let_(
        name,
        Expr::WriteBack {
            node: BorrowNode::Reference(VarId::from(parent)),
            edge: BorrowEdge::StructField {
                struct_id,
                field_index,
            },
            child: VarId::from(child),
            world: None,
        },
    )
}

fn field(name: &str) -> Field {
    Field {
        name: name.to_string(),
        field_type: Type::UInt(64),
    }
}

fn program() -> crate::ir::Program {
    program_with(vec![
        borrow("t23_0", CERT, 1, "cert"),
        borrow("t24_0", INFO, 0, "t23_0"),
        borrow("t25_0", CERT, 1, "cert"),
        borrow("t26_0", INFO, 1, "t25_0"),
        borrow("t27_0", CERT, 1, "cert"),
        borrow("t28_0", INFO, 2, "t27_0"),
        write_ref("t24_1", "t24_0", 1),
        write_ref("t26_1", "t26_0", 2),
        write_ref("t28_1", "t28_0", 3),
        write_back("t23_1", "t23_0", INFO, 0, "t24_1"),
        write_back("cert_1", "cert", CERT, 1, "t23_1"),
        write_back("t25_1", "t25_0", INFO, 1, "t26_1"),
        write_back("cert_2", "cert_1", CERT, 1, "t25_1"),
        write_back("t27_1", "t27_0", INFO, 2, "t28_1"),
        write_back("cert_3", "cert_2", CERT, 1, "t27_1"),
    ])
}

fn program_with(stmts: Vec<Stmt>) -> crate::ir::Program {
    program_fn(
        vec![param("cert", mut_of(st(CERT)))],
        st(CERT),
        stmts,
        "cert_3",
    )
}

fn program_fn(
    params: Vec<crate::ir::Param>,
    root: Type,
    stmts: Vec<Stmt>,
    tail: &str,
) -> crate::ir::Program {
    let mut prog = empty_program();
    let mut info = simple_struct(0, "Info", vec![]);
    info.fields = vec![field("a"), field("b"), field("c")];
    add_struct(&mut prog, INFO, info);
    let mut cert = simple_struct(0, "Cert", vec![]);
    cert.fields = vec![
        field("id"),
        Field {
            name: "info".to_string(),
            field_type: st(INFO),
        },
        Field {
            name: "v".to_string(),
            field_type: Type::Vector(Box::new(Type::UInt(64))),
        },
    ];
    add_struct(&mut prog, CERT, cert);
    let mut outer = simple_struct(0, "Outer", vec![]);
    outer.fields = vec![
        Field {
            name: "cert".to_string(),
            field_type: st(CERT),
        },
        field("z"),
    ];
    add_struct(&mut prog, OUTER, outer);
    let f = func("f", sig(params, mut_of(root)), body(stmts, var(tail)), 0);
    add_function(&mut prog, 0, f);
    prog
}

fn hyper(edges: Vec<BorrowEdge>, name: &str, parent: &str, child: &str) -> Stmt {
    let_(
        name,
        Expr::WriteBack {
            node: BorrowNode::Reference(VarId::from(parent)),
            edge: BorrowEdge::Hyper(edges),
            child: VarId::from(child),
            world: None,
        },
    )
}

fn field_edge(struct_id: usize, field_index: usize) -> BorrowEdge {
    BorrowEdge::StructField {
        struct_id,
        field_index,
    }
}

fn line_of(out: &str, needle: &str) -> String {
    out.lines()
        .find(|l| l.contains(needle))
        .unwrap_or_else(|| panic!("no line with {needle}: {out}"))
        .to_string()
}

fn rendered() -> String {
    let mut prog = program();
    crate::stage_04_writeback::run(&mut prog);
    render_program(&prog).expect("render")
}

#[test]
fn sibling_field_writebacks_keep_every_earlier_update() {
    let out = rendered();
    let line = |name: &str| {
        out.lines()
            .find(|l| l.contains(&format!("let {name} :=")))
            .unwrap_or_else(|| panic!("no binding for {name}: {out}"))
            .to_string()
    };
    assert!(
        line("cert_1").contains("t23_1.val"),
        "first sibling writes the intermediate back into cert: {out}"
    );
    let second = line("cert_2");
    assert!(
        second.contains("(cert_1.val).info with b :="),
        "second sibling must update the info already carrying the first update: {second}"
    );
    assert!(
        !second.contains("info := t25_1.val"),
        "second sibling must not write the stale intermediate over cert_1: {second}"
    );
    let third = out
        .lines()
        .find(|l| l.contains("cert_2 ("))
        .unwrap_or_else(|| panic!("no third writeback: {out}"))
        .to_string();
    assert!(
        third.contains("(cert_2.val).info with c :="),
        "third sibling must update the info already carrying the first two: {third}"
    );
    assert!(
        !third.contains("info := t27_1.val"),
        "third sibling must not write the stale intermediate over cert_2: {third}"
    );
}

#[test]
#[should_panic(expected = "`cert_1` has since been written on or inside that path")]
fn a_stale_sibling_that_cannot_be_rebuilt_panics() {
    // The second sibling's intermediate is written with a value that
    // uses the reference itself, not a read of it: nothing can replay
    // that over cert_1, and writing it back as is would drop the first
    // sibling's update.
    let mut prog = program_with(vec![
        borrow("t23_0", CERT, 1, "cert"),
        borrow("t24_0", INFO, 0, "t23_0"),
        borrow("t25_0", CERT, 1, "cert"),
        write_ref("t24_1", "t24_0", 1),
        write_back("t23_1", "t23_0", INFO, 0, "t24_1"),
        write_back("cert_1", "cert", CERT, 1, "t23_1"),
        let_(
            "t25_1",
            Expr::WriteRef {
                reference: Box::new(var("t25_0")),
                value: Box::new(var("t25_0")),
            },
        ),
        write_back("cert_3", "cert_1", CERT, 1, "t25_1"),
    ]);
    crate::stage_04_writeback::run(&mut prog);
}

#[test]
fn a_hyper_leaf_after_a_disjoint_sibling_keeps_both_updates() {
    // let x = &mut cert.id; let a = &mut cert.info.a; *x = 7; *a = 1;
    // with `a` written back straight into the latest cert through a
    // two-field Hyper edge.
    let mut prog = program_with(vec![
        borrow("x0", CERT, 0, "cert"),
        borrow("t23_0", CERT, 1, "cert"),
        borrow("t24_0", INFO, 0, "t23_0"),
        write_ref("x1", "x0", 7),
        write_ref("t24_1", "t24_0", 1),
        write_back("cert_1", "cert", CERT, 0, "x1"),
        hyper(
            vec![field_edge(CERT, 1), field_edge(INFO, 0)],
            "cert_3",
            "cert_1",
            "t24_1",
        ),
    ]);
    crate::stage_04_writeback::run(&mut prog);
    let out = render_program(&prog).expect("render");
    let last = line_of(&out, "cert_1 (");
    assert!(
        last.contains("{ cert_1.val with info := { (cert_1.val).info with a :="),
        "the leaf lands in the info of the latest cert: {last}"
    );
}

#[test]
fn a_stale_two_field_intermediate_is_rebuilt_over_the_latest_parent() {
    // settle(&mut o.cert.info.a, &mut o.cert.info.b): the second
    // sibling's `info` goes back into the latest `o` through a two-field
    // Hyper edge and must keep the first sibling's update.
    let mut prog = program_fn(
        vec![param("o", mut_of(st(OUTER)))],
        st(OUTER),
        vec![
            borrow("c0", OUTER, 0, "o"),
            borrow("i0", CERT, 1, "c0"),
            borrow("a0", INFO, 0, "i0"),
            borrow("c1", OUTER, 0, "o"),
            borrow("j0", CERT, 1, "c1"),
            borrow("b0", INFO, 1, "j0"),
            write_ref("a1", "a0", 1),
            write_ref("b1", "b0", 2),
            write_back("i1", "i0", INFO, 0, "a1"),
            write_back("c0_1", "c0", CERT, 1, "i1"),
            write_back("o_1", "o", OUTER, 0, "c0_1"),
            write_back("j1", "j0", INFO, 1, "b1"),
            hyper(
                vec![field_edge(OUTER, 0), field_edge(CERT, 1)],
                "o_3",
                "o_1",
                "j1",
            ),
        ],
        "o_3",
    );
    crate::stage_04_writeback::run(&mut prog);
    let out = render_program(&prog).expect("render");
    let last = line_of(&out, "o_1 (");
    assert!(
        last.contains("info := { (o_1.val).cert.info with b := b1.val }"),
        "the second sibling updates the info already carrying the first: {last}"
    );
    assert!(
        !last.contains("j1.val"),
        "the stale intermediate must not be written over o_1: {last}"
    );
}

#[test]
fn a_vector_element_after_a_disjoint_sibling_keeps_its_own_value() {
    // let x = &mut cert.id; let e = &mut cert.v[i]; *x = 7; *e = 9;
    let mut prog = program_fn(
        vec![param("cert", mut_of(st(CERT))), param("i", Type::UInt(64))],
        st(CERT),
        vec![
            borrow("x0", CERT, 0, "cert"),
            borrow("m0", CERT, 2, "cert"),
            let_(
                "e0",
                Expr::Borrow {
                    step: PathStep::VecIndex(Box::new(var("i"))),
                    base: Box::new(var("m0")),
                },
            ),
            write_ref("x1", "x0", 7),
            write_ref("e1", "e0", 9),
            write_back("cert_1", "cert", CERT, 0, "x1"),
            hyper(
                vec![field_edge(CERT, 2), BorrowEdge::VecIndex],
                "cert_3",
                "cert_1",
                "e1",
            ),
        ],
        "cert_3",
    );
    crate::stage_04_writeback::run(&mut prog);
    let out = render_program(&prog).expect("render");
    let last = line_of(&out, "AnyKey _ cert_1 ");
    assert!(
        last.contains("{ cert_1.val with v := ((cert_1.val.v).set (i).val (e1).val) }"),
        "the element is written into the latest cert's vector: {last}"
    );
}

#[test]
fn a_child_no_later_write_touched_keeps_its_own_value() {
    // let x = &mut cert.id; let i = &mut cert.info; *x = 7; i.a = 1;
    // cert_1 only changed `id`, so `info` as borrowed is still current.
    let mut prog = program_with(vec![
        borrow("x0", CERT, 0, "cert"),
        borrow("t23_0", CERT, 1, "cert"),
        borrow("t24_0", INFO, 0, "t23_0"),
        write_ref("x1", "x0", 7),
        write_ref("t24_1", "t24_0", 1),
        write_back("t23_1", "t23_0", INFO, 0, "t24_1"),
        write_back("cert_1", "cert", CERT, 0, "x1"),
        write_back("cert_3", "cert_1", CERT, 1, "t23_1"),
    ]);
    crate::stage_04_writeback::run(&mut prog);
    let out = render_program(&prog).expect("render");
    let last = line_of(&out, "cert_1 (");
    assert!(
        last.contains("{ cert_1.val with info := t23_1.val }"),
        "nothing to rebuild: the child's own value is written back: {last}"
    );
}

#[test]
fn a_parent_not_reached_by_traced_writes_keeps_the_child_value() {
    // `cert_1` is a rebind the walk cannot follow back to `cert` (as a
    // branch merge is): no rebuild, and no panic.
    let mut prog = program_with(vec![
        borrow("t23_0", CERT, 1, "cert"),
        borrow("t24_0", INFO, 0, "t23_0"),
        write_ref("t24_1", "t24_0", 1),
        write_back("t23_1", "t23_0", INFO, 0, "t24_1"),
        let_("cert_1", var("cert")),
        write_back("cert_3", "cert_1", CERT, 1, "t23_1"),
    ]);
    crate::stage_04_writeback::run(&mut prog);
    let out = render_program(&prog).expect("render");
    let last = line_of(&out, "cert_1 (");
    assert!(
        last.contains("{ cert_1.val with info := t23_1.val }"),
        "the child's own value is written back: {last}"
    );
}

#[test]
fn many_rounds_inside_a_child_stay_linear_beside_a_disjoint_sibling() {
    // let x = &mut o.cert; let z = &mut o.z; *z = 9; then ten rounds of
    // `x.info.a = ..` before `x` goes back into `o`.
    let mut stmts = vec![
        borrow("x0", OUTER, 0, "o"),
        borrow("z0", OUTER, 1, "o"),
        write_ref("z1", "z0", 9),
    ];
    for k in 0..10 {
        let (x, i, a) = (format!("x{k}"), format!("i{k}"), format!("a{k}"));
        stmts.push(borrow(&i, CERT, 1, &x));
        stmts.push(borrow(&a, INFO, 0, &i));
        stmts.push(write_ref(&format!("{a}_1"), &a, k as u64));
        stmts.push(write_back(
            &format!("{i}_1"),
            &i,
            INFO,
            0,
            &format!("{a}_1"),
        ));
        stmts.push(write_back(
            &format!("x{}", k + 1),
            &x,
            CERT,
            1,
            &format!("{i}_1"),
        ));
    }
    stmts.push(write_back("o_1", "o", OUTER, 1, "z1"));
    stmts.push(write_back("o_3", "o_1", OUTER, 0, "x10"));
    let mut prog = program_fn(vec![param("o", mut_of(st(OUTER)))], st(OUTER), stmts, "o_3");
    crate::stage_04_writeback::run(&mut prog);
    let out = render_program(&prog).expect("render");
    let last = line_of(&out, "o_1 (");
    assert!(
        last.contains("{ o_1.val with cert := x10.val }"),
        "the disjoint sibling leaves `cert` alone: {last}"
    );
    let longest = out.lines().map(str::len).max().unwrap_or(0);
    assert!(longest < 400, "a line grew to {longest} characters: {out}");
}

fn round(stmts: &mut Vec<Stmt>, k: usize, x: &str, field_index: usize, out: &str) {
    let (i, a) = (format!("i{k}"), format!("a{k}"));
    stmts.push(borrow(&i, CERT, 1, x));
    stmts.push(borrow(&a, INFO, field_index, &i));
    stmts.push(write_ref(&format!("{a}_1"), &a, k as u64));
    stmts.push(write_back(
        &format!("{i}_1"),
        &i,
        INFO,
        field_index,
        &format!("{a}_1"),
    ));
    stmts.push(write_back(out, x, CERT, 1, &format!("{i}_1")));
}

#[test]
fn a_parent_holding_the_childs_earlier_version_is_not_rebuilt() {
    // let x = &mut o.cert; ten rounds of `x.info.a = ..`; the last round's
    // first sibling puts `x` into `o` before the second one goes back:
    // `o_2` holds x's own earlier version, nothing anyone else wrote.
    let mut stmts = vec![
        borrow("x0", OUTER, 0, "o"),
        borrow("z0", OUTER, 1, "o"),
        write_ref("z1", "z0", 9),
        write_back("o_1", "o", OUTER, 1, "z1"),
    ];
    for k in 0..10 {
        round(&mut stmts, k, &format!("x{k}"), 0, &format!("x{}", k + 1));
    }
    stmts.push(write_back("o_2", "o_1", OUTER, 0, "x10"));
    round(&mut stmts, 10, "x10", 1, "x11");
    stmts.push(write_back("o_3", "o_2", OUTER, 0, "x11"));
    let mut prog = program_fn(vec![param("o", mut_of(st(OUTER)))], st(OUTER), stmts, "o_3");
    crate::stage_04_writeback::run(&mut prog);
    let out = render_program(&prog).expect("render");
    let last = line_of(&out, "o_2 (");
    assert!(
        last.contains("{ o_2.val with cert := x11.val }"),
        "x11 already carries everything o_2 holds at cert: {last}"
    );
    let longest = out.lines().map(str::len).max().unwrap_or(0);
    assert!(longest < 400, "a line grew to {longest} characters: {out}");
}

#[test]
fn after_a_held_version_only_the_childs_later_writes_are_replayed() {
    // `x` goes into `o`, a sibling `y` then writes `o.cert.id`, and `x`
    // writes again: its last value is rebuilt over `o_2` from the write
    // after the version `o` held, keeping `y`'s update.
    let mut stmts = vec![
        borrow("x0", OUTER, 0, "o"),
        borrow("y0", OUTER, 0, "o"),
        borrow("yi0", CERT, 0, "y0"),
    ];
    round(&mut stmts, 0, "x0", 0, "x1");
    stmts.push(write_back("o_1", "o", OUTER, 0, "x1"));
    stmts.push(write_ref("yi1", "yi0", 5));
    stmts.push(write_back("y1", "y0", CERT, 0, "yi1"));
    stmts.push(write_back("o_2", "o_1", OUTER, 0, "y1"));
    round(&mut stmts, 1, "x1", 1, "x2");
    stmts.push(write_back("o_3", "o_2", OUTER, 0, "x2"));
    let mut prog = program_fn(vec![param("o", mut_of(st(OUTER)))], st(OUTER), stmts, "o_3");
    crate::stage_04_writeback::run(&mut prog);
    let out = render_program(&prog).expect("render");
    let last = line_of(&out, "o_2 (");
    assert!(
        last.contains("{ o_2.val with cert := { (o_2.val).cert with info := i1_1.val } }"),
        "x's write after x1 lands on the cert o_2 holds: {last}"
    );
}
