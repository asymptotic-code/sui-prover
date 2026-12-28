#[allow(unused_mut_ref)]
module 0x42::foo;

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

public struct Slot has copy, drop, store { due: u64, paid: u64 }

public struct Pair has copy, drop, store { first: Slot, second: Slot }

fun pair(): Pair { Pair { first: Slot { due: 1, paid: 0 }, second: Slot { due: 2, paid: 0 } } }

// A reference which is finished says nothing about a place that was changed since.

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

fun other_field(c: bool): (u64, u64, u64) {
    let mut p = pair();
    let mut r = &mut p.first;
    if (c) { r.due = 7 } else { r = &mut p.second; p.first.paid = 3 };
    let a = r.paid;
    (p.first.due, p.first.paid, a)
}

fun chosen_twice(c: bool, d: bool): (u64, u64, u64) {
    let mut p = pair();
    let mut r = &mut p.first;
    if (c) { r.due = 7 } else { r = &mut p.first };
    let a = r.paid;
    if (d) { r = &mut p.first } else { r = &mut p.second; p.first.due = 8 };
    let b = r.paid;
    (p.first.due, a, b)
}

#[mode(spec), ext(spec(prove))]
fun reborrowed_spec(c: bool): (u64, u64) {
    let (x, p) = reborrowed(c);
    ensures(x == if (c) 2 else 1);
    ensures(p == 0);
    (x, p)
}

#[mode(spec), ext(spec(prove))]
fun other_field_spec(c: bool): (u64, u64, u64) {
    let (due, paid, a) = other_field(c);
    ensures(due == if (c) 7 else 1);
    ensures(paid == if (c) 0 else 3);
    (due, paid, a)
}

#[mode(spec), ext(spec(prove))]
fun chosen_twice_spec(c: bool, d: bool): (u64, u64, u64) {
    let (due, a, b) = chosen_twice(c, d);
    ensures(due == if (!d) 8 else if (c) 7 else 1);
    (due, a, b)
}
