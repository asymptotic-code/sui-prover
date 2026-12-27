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
