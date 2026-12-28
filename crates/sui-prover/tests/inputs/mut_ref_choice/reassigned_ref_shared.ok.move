module 0x42::foo;

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

public struct Slot has copy, drop, store { due: u64, paid: u64 }

public struct Page has copy, drop, store { slot: Slot }

// `s` is `x` too where the last branches meet, and `s.paid = 14` is not in `x` yet.
fun copied_in_one_branch(x: &mut Slot, y: &mut Slot, w: &mut Slot, c: bool, d: bool) {
    x.paid = 14;
    let mut r = x;
    let mut s = w;
    if (c) { s = r; s.paid = 12 };
    s.paid = 14;
    if (d) { r = y };
    s.due = 5;
    r.due = 17;
}

#[mode(spec), ext(spec(prove))]
fun copied_in_one_branch_spec(x: &mut Slot, y: &mut Slot, w: &mut Slot, c: bool, d: bool) {
    let old_x = *x;
    let old_y = *y;
    let old_w = *w;
    copied_in_one_branch(x, y, w, c, d);
    ensures(x.paid == 14);
    ensures(x.due == if (!d) 17 else if (c) 5 else old_x.due);
    ensures(y.paid == old_y.paid);
    ensures(y.due == if (d) 17 else old_y.due);
    ensures(w.paid == if (c) old_w.paid else 14);
    ensures(w.due == if (c) old_w.due else 5);
}

// `x` is written while `p`, a part of `r`, is in use. `r` goes back into `x` as a whole after that.
fun source_written_later(x: &mut Slot, y: &mut Slot, c: bool) {
    let old_due = x.due;
    let old_paid = x.paid;
    let mut r = x;
    r.paid = 1;
    if (c) { r = y };
    let p = &mut r.due;
    x.paid = old_paid;
    *p = old_due;
}

#[mode(spec), ext(spec(prove))]
fun source_written_later_spec(x: &mut Slot, y: &mut Slot, c: bool) {
    let old_x = *x;
    let old_y = *y;
    source_written_later(x, y, c);
    ensures(*x == old_x);
    ensures(y.due == if (c) old_x.due else old_y.due);
    ensures(y.paid == old_y.paid);
}

// `p` is taken from `r` after the branches meet, and written after `r` is `x` again.
fun part_borrowed_later(x: &mut Slot, y: &mut Slot, c: bool) {
    let old_paid = x.paid;
    let mut r = x;
    r.paid = 1;
    if (c) { r = y };
    let p = &mut r.due;
    r = x;
    r.paid = old_paid;
    *p = 5;
}

#[mode(spec), ext(spec(prove))]
fun part_borrowed_later_spec(x: &mut Slot, y: &mut Slot, c: bool) {
    let old_x = *x;
    let old_y = *y;
    part_borrowed_later(x, y, c);
    ensures(x.due == if (c) old_x.due else 5);
    ensures(x.paid == old_x.paid);
    ensures(y.due == if (c) 5 else old_y.due);
    ensures(y.paid == old_y.paid);
}

// `p` and `q` are the same place. `a` and `k` are borrowed again while both are in use.
fun source_borrowed_again(g: &mut Page, y: &mut Slot, b: bool, c: bool, d: bool): u64 {
    let old_due = g.slot.due;
    let mut k;
    let mut a;
    if (b) { k = &mut g.slot; a = k } else { k = &mut g.slot; a = k };
    let q = &mut a.due;
    let p = &mut a.due;
    if (d) { k = &mut g.slot; a = k } else { k = &mut g.slot; a = k };
    let mut r = a;
    *q = 0;
    *p = old_due;
    if (c) { r = y };
    let due = *p;
    r.paid = 8;
    due
}

#[mode(spec), ext(spec(prove))]
fun source_borrowed_again_spec(g: &mut Page, y: &mut Slot, b: bool, c: bool, d: bool): u64 {
    let old_g = *g;
    let old_y = *y;
    let due = source_borrowed_again(g, y, b, c, d);
    ensures(due == old_g.slot.due);
    ensures(g.slot.due == old_g.slot.due);
    ensures(g.slot.paid == if (c) old_g.slot.paid else 8);
    ensures(y.due == old_y.due);
    ensures(y.paid == if (c) 8 else old_y.paid);
    due
}

// With `c` false, `p` is a part of the first `r`, which nothing else is written through.
fun part_chosen(g: &mut Page, c: bool) {
    let mut r = &mut g.slot;
    let mut p = &mut r.due;
    r = &mut g.slot;
    if (c) { p = &mut r.due };
    *p = 2;
    r.paid = 1;
}

#[mode(spec), ext(spec(prove))]
fun part_chosen_spec(g: &mut Page, c: bool) {
    part_chosen(g, c);
    ensures(g.slot == Slot { due: 2, paid: 1 });
}
