module 0x42::foo;

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

public struct Slot has copy, drop, store { due: u64, paid: u64 }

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

// False: `*p = old_due` stays in `x`.
#[mode(spec), ext(spec(prove))]
fun part_put_back_spec(x: &mut Slot, y: &mut Slot, c: bool): u64 {
    let due = part_put_back(x, y, c);
    ensures(c || x.due == 0);
    due
}
