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
