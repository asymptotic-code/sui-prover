module 0x42::foo;

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

public struct Slot has copy, drop, store { due: u64, paid: u64 }

fun borrowed_before(x: &mut Slot, y: &mut Slot, z: &mut Slot, c: bool) {
    let mut r = x;
    r.paid = 1;
    let p = &mut r.due;
    if (c) { r = y } else { r = z };
    *p = 7;
    r.paid = 8;
}

// False: `p` is a part of `x`, whatever `r` names later.
#[mode(spec), ext(spec(prove))]
fun borrowed_before_spec(x: &mut Slot, y: &mut Slot, z: &mut Slot, c: bool) {
    borrowed_before(x, y, z, c);
    ensures(!c || y.due == 7);
}
