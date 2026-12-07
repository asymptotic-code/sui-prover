module playground::math;

use prover::prover::{asserts, ensures};

public fun add(a: u64, b: u64): u64 {
    a + b
}

// Simplest single-level loop -- exercises stage 7 extraction into
// LoopBody/LoopAfter and stage 8's final effect propagation without
// mut-struct field access, breaks, or nesting.
public fun count_up(n: u64): u64 {
    let mut i = 0;
    while (i < n) {
        i = i + 1;
    };
    i
}

// Without a spec, upstream verification-analysis prunes count_up from
// the targets holder and stage 2 sees only an empty stub. The spec
// makes it a verification target so stages 1-2 produce real bytecode
// for it; stages 7 + 8 then exercise loop extraction and finalization.
#[spec(prove, target = playground::math::count_up, ignore_abort)]
public fun count_up_spec(n: u64): u64 {
    count_up(n)
}

#[spec(prove, target = playground::math::add)]
public fun add_spec(a: u64, b: u64): u64 {
    asserts((a as u128) + (b as u128) <= 18446744073709551615);
    let r = add(a, b);
    ensures(r == a + b);
    r
}

// Nested-loop coverage: exercises `build_while`'s absorption path
// (and the expansion-of-backedge logic that subsumes the old
// `expand_loop_ranges` pre-pass) on something with two levels of
// nesting and a break that may fuse with the outer iteration tail.
public fun nested_first_match(rows: u64, cols: u64, target: u64): u64 {
    let mut found = 0;
    let mut i = 0;
    while (i < rows) {
        let mut j = 0;
        while (j < cols) {
            if (i + j == target) {
                found = i * 1000 + j;
                break;
            };
            j = j + 1;
        };
        if (found != 0) {
            break;
        };
        i = i + 1;
    };
    found
}
