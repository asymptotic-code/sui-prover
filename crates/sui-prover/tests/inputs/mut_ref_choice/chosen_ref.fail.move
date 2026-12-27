module 0x42::foo;

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

public struct Slot has copy, drop, store { due: u64, paid: u64 }

fun two_locals(c: bool): (u64, u64) {
    let mut x = Slot { due: 1, paid: 0 };
    let mut y = Slot { due: 2, paid: 0 };
    let r = if (c) &mut x else &mut y;
    r.due = 7;
    (x.due, y.due)
}

// False: with `c` false only `y` is written and `x` stays 1.
#[mode(spec), ext(spec(prove))]
fun two_locals_spec(c: bool): (u64, u64) {
    let (x, y) = two_locals(c);
    ensures(x == 7);
    (x, y)
}
