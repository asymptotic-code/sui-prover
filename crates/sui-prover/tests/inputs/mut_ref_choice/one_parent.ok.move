module 0x42::foo;

use sui::table::Table;

#[mode(spec), ext(spec_only)]
use prover::prover::{ensures, requires};

public struct Slot has copy, drop, store { due: u64, paid: u64 }

public struct Pair has copy, drop, store { first: Slot, second: Slot }

public struct Shelf has key { id: UID, slots: Table<u32, Slot> }

// Both choices lie below one reference, or below one parameter in each branch.

fun side(s: &mut Slot, c: bool): &mut u64 { if (c) &mut s.due else &mut s.paid }

fun first_mut(p: &mut Pair): &mut Slot { &mut p.first }

fun second_mut(p: &mut Pair): &mut Slot { &mut p.second }

fun fields(s: &mut Slot, c: bool) {
    let w = if (c) &mut s.due else &mut s.paid;
    *w = 7;
}

fun fields_by_helper(s: &mut Slot, c: bool) {
    *side(s, c) = 7;
}

fun one_call_each(p: &mut Pair, c: bool) {
    let m = if (c) first_mut(p) else second_mut(p);
    m.due = 7;
}

fun one_parameter_each(x: &mut Slot, y: &mut Slot, c: bool) {
    let m = if (c) x else y;
    m.due = 7;
}

fun elements(v: &mut vector<u64>, c: bool) {
    let m = if (c) &mut v[0] else &mut v[1];
    *m = 7;
}

fun fields_of_an_entry(s: &mut Shelf, k: u32, c: bool) {
    let t = s.slots.borrow_mut(k);
    let w = if (c) &mut t.due else &mut t.paid;
    *w = 7;
}

#[mode(spec), ext(spec(prove))]
fun fields_spec(s: &mut Slot, c: bool) {
    let old = *s;
    fields(s, c);
    ensures(s.due == if (c) 7 else old.due);
    ensures(s.paid == if (c) old.paid else 7);
}

#[mode(spec), ext(spec(prove))]
fun fields_by_helper_spec(s: &mut Slot, c: bool) {
    let old = *s;
    fields_by_helper(s, c);
    ensures(s.due == if (c) 7 else old.due);
    ensures(s.paid == if (c) old.paid else 7);
}

#[mode(spec), ext(spec(prove))]
fun one_call_each_spec(p: &mut Pair, c: bool) {
    let old = *p;
    one_call_each(p, c);
    ensures(p.first.due == if (c) 7 else old.first.due);
    ensures(p.second.due == if (c) old.second.due else 7);
}

#[mode(spec), ext(spec(prove))]
fun one_parameter_each_spec(x: &mut Slot, y: &mut Slot, c: bool) {
    let old_x = *x;
    let old_y = *y;
    one_parameter_each(x, y, c);
    ensures(x.due == if (c) 7 else old_x.due);
    ensures(y.due == if (c) old_y.due else 7);
}

#[mode(spec), ext(spec(prove))]
fun elements_spec(v: &mut vector<u64>, c: bool) {
    requires(v.length() == 2);
    let old = *v;
    elements(v, c);
    ensures(v.length() == 2);
    if (v.length() == 2) {
        ensures(v[0] == if (c) 7 else old[0]);
        ensures(v[1] == if (c) old[1] else 7);
    }
}

#[mode(spec), ext(spec(prove))]
fun fields_of_an_entry_spec(s: &mut Shelf, k: u32, c: bool) {
    requires(s.slots.contains(k));
    let old = *s.slots.borrow(k);
    fields_of_an_entry(s, k, c);
    ensures(s.slots.contains(k));
    if (s.slots.contains(k)) {
        ensures(s.slots.borrow(k).due == if (c) 7 else old.due);
        ensures(s.slots.borrow(k).paid == if (c) old.paid else 7);
    }
}
