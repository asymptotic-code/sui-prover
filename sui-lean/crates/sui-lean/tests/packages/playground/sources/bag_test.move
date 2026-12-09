module playground::bag_test;

use sui::bag::{Self, Bag};
use prover::prover::ensures;

// Read a u64 value out of a heterogeneous Bag. Exercises the closed-universe
// model: `&Bag` renders as `Bag TyCode`, `bag::borrow<u64, u64>` routes to
// `_root_.Bag.borrow (BoundedNat (2^64)) (BoundedNat (2^64)) b k`, and the
// `u64` leaf populates the per-project `TyCode` with a `HasCode` instance.
public fun get(b: &Bag, k: u64): u64 {
    *bag::borrow(b, k)
}

#[spec(prove, target = playground::bag_test::get, ignore_abort)]
public fun get_spec(b: &Bag, k: u64): u64 {
    let r = get(b, k);
    ensures(r == get(b, k));
    r
}

// Mutation path: add then read back. Exercises `bag::add` through mutable
// threading (the `&mut Bag` is rebound to `Bag.add ... b k v`) plus the
// add-then-borrow law `borrow(add(b,k,v), k) == v`.
public fun add_then_get(b: &mut Bag, k: u64, v: u64): u64 {
    bag::add(b, k, v);
    *bag::borrow(b, k)
}

#[spec(prove, target = playground::bag_test::add_then_get, ignore_abort)]
public fun add_then_get_spec(b: &mut Bag, k: u64, v: u64): u64 {
    let r = add_then_get(b, k, v);
    ensures(r == v);
    r
}
