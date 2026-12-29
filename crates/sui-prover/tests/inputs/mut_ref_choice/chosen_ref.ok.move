module 0x42::foo;

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

public struct Slot has copy, drop, store { due: u64, paid: u64 }

public struct Pair has copy, drop, store { first: Slot, second: Slot }

fun pick(x: &mut Slot, y: &mut Slot, c: bool): &mut Slot { if (c) x else y }

// Only the chosen place changes, wherever the two references come from.

fun two_locals(c: bool): (u64, u64) {
    let mut x = Slot { due: 1, paid: 0 };
    let mut y = Slot { due: 2, paid: 0 };
    let r = if (c) &mut x else &mut y;
    r.due = 7;
    (x.due, y.due)
}

fun two_fields(p: &mut Pair, c: bool) {
    pick(&mut p.first, &mut p.second, c).due = 7;
}

fun two_objects(p: &mut Pair, q: &mut Pair, c: bool) {
    pick(&mut p.first, &mut q.first, c).due = 7;
}

#[mode(spec), ext(spec(prove))]
fun two_locals_spec(c: bool): (u64, u64) {
    let (x, y) = two_locals(c);
    ensures(x == if (c) 7 else 1);
    ensures(y == if (c) 2 else 7);
    (x, y)
}

#[mode(spec), ext(spec(prove))]
fun two_fields_spec(p: &mut Pair, c: bool) {
    let old = *p;
    two_fields(p, c);
    ensures(p.first.due == if (c) 7 else old.first.due);
    ensures(p.second.due == if (c) old.second.due else 7);
}

#[mode(spec), ext(spec(prove))]
fun two_objects_spec(p: &mut Pair, q: &mut Pair, c: bool) {
    let old_p = *p;
    let old_q = *q;
    two_objects(p, q, c);
    ensures(p.first.due == if (c) 7 else old_p.first.due);
    ensures(q.first.due == if (c) old_q.first.due else 7);
}
