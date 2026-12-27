module 0x42::foo;

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

public struct Slot has copy, drop, store { due: u64, paid: u64 }

fun part_read_later(x: &mut Slot, y: &mut Slot, c: bool): u64 {
    let p = &mut x.due;
    *p = 7;
    let mut r = x;
    let due = *p;
    if (c) { r = y };
    r.paid = 8;
    due
}

// False: with `c` false, `*p = 7` stays in `x`.
#[mode(spec), ext(spec(prove))]
fun part_read_later_spec(x: &mut Slot, y: &mut Slot, c: bool): u64 {
    let old_due = x.due;
    let due = part_read_later(x, y, c);
    ensures(c || x.due == old_due);
    due
}
