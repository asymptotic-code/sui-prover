module 0x42::foo;

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

public struct Slot has copy, drop, store { due: u64, paid: u64 }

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

// False: with `c` and `d` true, `cur.due = 7` stays in `a`.
#[mode(spec), ext(spec(prove))]
fun taken_from_another_spec(a: &mut Slot, b: &mut Slot, w: &mut Slot, n: &mut u64, c: bool, d: bool) {
    let old_due = a.due;
    taken_from_another(a, b, w, n, c, d);
    ensures(a.due == old_due);
}
