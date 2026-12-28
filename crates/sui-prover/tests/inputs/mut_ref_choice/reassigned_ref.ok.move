module 0x42::foo;

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

public struct Slot has copy, drop, store { due: u64, paid: u64 }

// A write before `r` is assigned again stays, whether or not the branch is taken.
fun reassigned(c: bool): (Slot, Slot) {
    let mut x = Slot { due: 1, paid: 0 };
    let mut y = Slot { due: 2, paid: 0 };
    let mut r = &mut x;
    r.due = 7;
    if (c) {
        r = &mut y;
    };
    r.paid = 8;
    (x, y)
}

#[mode(spec), ext(spec(prove))]
fun reassigned_spec(c: bool): (Slot, Slot) {
    let (x, y) = reassigned(c);
    ensures(x == if (c) Slot { due: 7, paid: 0 } else Slot { due: 7, paid: 8 });
    ensures(y == if (c) Slot { due: 2, paid: 8 } else Slot { due: 2, paid: 0 });
    (x, y)
}

// A part of `x` borrowed through `r` stays a part of `x`.
fun borrowed_before(c: bool): (Slot, Slot, Slot) {
    let mut x = Slot { due: 1, paid: 0 };
    let mut y = Slot { due: 2, paid: 0 };
    let mut z = Slot { due: 3, paid: 0 };
    let mut r = &mut x;
    r.paid = 1;
    let p = &mut r.due;
    if (c) { r = &mut y } else { r = &mut z };
    *p = 7;
    r.paid = 8;
    (x, y, z)
}

#[mode(spec), ext(spec(prove))]
fun borrowed_before_spec(c: bool): (Slot, Slot, Slot) {
    let (x, y, z) = borrowed_before(c);
    ensures(x == Slot { due: 7, paid: 1 });
    ensures(y == if (c) Slot { due: 2, paid: 8 } else Slot { due: 2, paid: 0 });
    ensures(z == if (c) Slot { due: 3, paid: 0 } else Slot { due: 3, paid: 8 });
    (x, y, z)
}

// So does a copy of `r`.
fun copied_before(c: bool): (Slot, Slot, Slot) {
    let mut x = Slot { due: 1, paid: 0 };
    let mut y = Slot { due: 2, paid: 0 };
    let mut z = Slot { due: 3, paid: 0 };
    let mut r = &mut x;
    r.due = 5;
    let s = r;
    s.due = 6;
    if (c) { r = &mut y } else { r = &mut z };
    r.due = 9;
    s.paid = 4;
    (x, y, z)
}

#[mode(spec), ext(spec(prove))]
fun copied_before_spec(c: bool): (Slot, Slot, Slot) {
    let (x, y, z) = copied_before(c);
    ensures(x == Slot { due: 6, paid: 4 });
    ensures(y == if (c) Slot { due: 9, paid: 0 } else Slot { due: 2, paid: 0 });
    ensures(z == if (c) Slot { due: 3, paid: 0 } else Slot { due: 9, paid: 0 });
    (x, y, z)
}

fun swapped(x: &mut Slot, y: &mut Slot) {
    let mut lo = x;
    let mut hi = y;
    if (lo.due > hi.due) {
        let t = lo;
        lo = hi;
        hi = t;
    };
    lo.paid = 1;
    hi.paid = 2;
}

#[mode(spec), ext(spec(prove))]
fun swapped_spec(x: &mut Slot, y: &mut Slot) {
    let a = x.due;
    let b = y.due;
    swapped(x, y);
    ensures(x.due == a);
    ensures(y.due == b);
    ensures(x.paid == if (a > b) 2 else 1);
    ensures(y.paid == if (a > b) 1 else 2);
}

// `best` stands for `cur` after the inner `if` and loses it at the outer one. The code assigns it
// from `a` or from `b`, so `best = cur` would be new and is not added. `best` is right without it.
fun taken_from_another(
    a: &mut Slot, b: &mut Slot, w: &mut Slot, n: &mut u64, c: bool, d: bool,
) {
    let cur;
    let mut best = w;
    if (c) {
        if (d) { cur = a; cur.due = 7; best = cur } else { cur = b; cur.due = 9; best = cur };
        *n = 1;
    };
    best.paid = 8;
}

#[mode(spec), ext(spec(prove))]
fun taken_from_another_spec(
    a: &mut Slot, b: &mut Slot, w: &mut Slot, n: &mut u64, c: bool, d: bool,
) {
    let old_a = *a;
    let old_b = *b;
    let old_w = *w;
    taken_from_another(a, b, w, n, c, d);
    ensures(a.due == if (c && d) 7 else old_a.due);
    ensures(a.paid == if (c && d) 8 else old_a.paid);
    ensures(b.due == if (c && !d) 9 else old_b.due);
    ensures(b.paid == if (c && !d) 8 else old_b.paid);
    ensures(w.due == old_w.due);
    ensures(w.paid == if (c) old_w.paid else 8);
}

// `r` is taken from `s`, which is `x` or `y`. The first write stays here too.
fun reassigned_with_its_source(x: &mut Slot, y: &mut Slot, c: bool) {
    let r;
    let s;
    if (c) { s = x; s.due = 7; r = s } else { s = y; r = s };
    r.paid = 8;
}

#[mode(spec), ext(spec(prove))]
fun reassigned_with_its_source_spec(x: &mut Slot, y: &mut Slot, c: bool) {
    let old_x = *x;
    let old_y = *y;
    reassigned_with_its_source(x, y, c);
    ensures(x.due == if (c) 7 else old_x.due);
    ensures(x.paid == if (c) 8 else old_x.paid);
    ensures(y.due == old_y.due);
    ensures(y.paid == if (c) old_y.paid else 8);
}

// The write through `p` is not in `x` yet where the branches meet. `r = x` made again there would
// take the 0, and `r` would put it back into `x` after the last use of `p`.
fun part_put_back(x: &mut Slot, y: &mut Slot, c: bool): u64 {
    let old_due = x.due;
    let mut r = x;
    r.due = 0;
    let p = &mut r.due;
    *p = old_due;
    if (c) { r = y };
    let due = *p;
    r.paid = 8;
    due
}

#[mode(spec), ext(spec(prove))]
fun part_put_back_spec(x: &mut Slot, y: &mut Slot, c: bool): u64 {
    let old_x = *x;
    let old_y = *y;
    let due = part_put_back(x, y, c);
    ensures(due == old_x.due);
    ensures(x.due == old_x.due);
    ensures(x.paid == if (c) old_x.paid else 8);
    ensures(y.due == old_y.due);
    ensures(y.paid == if (c) 8 else old_y.paid);
    due
}

// After `r = w` only `s` is left to stand for `q`, which the code assigns from `r`. So `q = s`
// would be new too.
#[allow(unused_mut_parameter)]
fun source_not_taken_back(
    x: &mut Slot, y: &mut Slot, z: &mut Slot, w: &mut Slot, n: &mut u64, c: bool, d: bool, e: bool,
): u64 {
    let mut r = x;
    if (e) { r = y };
    let mut q = z;
    let s;
    if (c) {
        if (d) { s = r; s.due = 7; q = s; r = w; r.paid = 5 } else { s = w; s.paid = 6; q = s };
        *n = 1;
    };
    q.due
}

#[mode(spec), ext(spec(prove))]
fun source_not_taken_back_spec(
    x: &mut Slot, y: &mut Slot, z: &mut Slot, w: &mut Slot, n: &mut u64, c: bool, d: bool, e: bool,
): u64 {
    let old_x = *x;
    let old_z = *z;
    let old_w = *w;
    let due = source_not_taken_back(x, y, z, w, n, c, d, e);
    ensures(due == if (!c) old_z.due else if (d) 7 else old_w.due);
    ensures(x.due == if (c && d && !e) 7 else old_x.due);
    due
}

// Nor is `u = s` added. If `u` might have been taken from `s`, the write to `s.due` would wait
// for `u` where `u` is `x`, and be lost. `s = s` keeps `s` in use up to there.
#[allow(unused_assignment)]
fun not_taken_from_another(
    x: &mut Slot, y: &mut Slot, z: &mut Slot, w: &mut Slot, n: &mut u64, c: bool, d: bool,
) {
    let mut u = x;
    let mut s;
    if (c) {
        if (d) { s = y; u = s } else { s = w; u = s };
        *n = 1;
    } else {
        if (d) { s = z } else { s = w };
        s.due = 7;
    };
    s = s;
    u.paid = 8;
}

#[mode(spec), ext(spec(prove))]
fun not_taken_from_another_spec(
    x: &mut Slot, y: &mut Slot, z: &mut Slot, w: &mut Slot, n: &mut u64, c: bool, d: bool,
) {
    let old_x = *x;
    let old_z = *z;
    let old_w = *w;
    not_taken_from_another(x, y, z, w, n, c, d);
    ensures(z.due == if (!c && d) 7 else old_z.due);
    ensures(w.due == if (!c && !d) 7 else old_w.due);
    ensures(x.paid == if (c) old_x.paid else 8);
}

// `best = cur` is repeated in front of `best.paid = 8`. What `best` is assigned from later does not
// matter there.
fun assigned_again_later(
    x: &mut Slot, y: &mut Slot, z: &mut Slot, w: &mut Slot, c: bool, d: bool,
) {
    let mut cur;
    if (c) { cur = x } else { cur = y };
    let mut best = w;
    if (d) { best = cur; best.due = 7 };
    best.paid = 8;
    cur = z;
    cur.paid = 3;
    best = cur;
    best.due = 1;
}

#[mode(spec), ext(spec(prove))]
fun assigned_again_later_spec(
    x: &mut Slot, y: &mut Slot, z: &mut Slot, w: &mut Slot, c: bool, d: bool,
) {
    let old_x = *x;
    let old_y = *y;
    let old_w = *w;
    assigned_again_later(x, y, z, w, c, d);
    ensures(x.due == if (c && d) 7 else old_x.due);
    ensures(x.paid == if (c && d) 8 else old_x.paid);
    ensures(y.due == if (!c && d) 7 else old_y.due);
    ensures(y.paid == if (!c && d) 8 else old_y.paid);
    ensures(z.due == 1);
    ensures(z.paid == 3);
    ensures(w.due == old_w.due);
    ensures(w.paid == if (d) old_w.paid else 8);
}
