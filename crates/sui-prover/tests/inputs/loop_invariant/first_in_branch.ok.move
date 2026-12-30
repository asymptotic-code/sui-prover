// The loop is the first thing in its branch, so the branch goes straight to the loop's label.
// The code after the `if` is reached only from the other side of that branch.
module 0x42::loop_invariant_first_in_branch;

use prover::prover::ensures;

public fun clear_or_push(v: &mut vector<u64>, clear: bool) {
    if (clear) {
        while (!v.is_empty()) {
            v.pop_back();
        };
        return
    };
    v.push_back(1);
}

#[mode(spec), ext(spec_only(loop_inv(target = clear_or_push)), pure)]
#[allow(unused_function)]
fun clear_or_push_inv(clear: bool): bool {
    clear
}

#[mode(spec), ext(spec(prove))]
fun clear_or_push_spec(v: &mut vector<u64>, clear: bool) {
    clear_or_push(v, clear);
    ensures(!clear || v.is_empty());
}
