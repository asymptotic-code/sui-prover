#[allow(unused_mut_ref)]
module 0x42::foo;

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

public struct Slot has copy, drop, store { due: u64, paid: u64 }

fun reborrowed(c: bool): (u64, u64) {
    let mut x = Slot { due: 1, paid: 0 };
    let mut r = &mut x;
    if (c) {
        r.due = 7;
        x.due = 2;
        r = &mut x;
    };
    let p = r.paid;
    (x.due, p)
}

// False: with `c` true the 7 is replaced by 2 before `x` is borrowed again.
#[mode(spec), ext(spec(prove))]
fun reborrowed_spec(c: bool): (u64, u64) {
    let (x, p) = reborrowed(c);
    ensures(x == if (c) 7 else 1);
    (x, p)
}
