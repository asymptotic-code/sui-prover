module playground::sort_midfn;

// Repro for the render-contract failure on sui-system's
// `process_pending_removals`: a `vector::insertion_sort_by!` call in the
// MIDDLE of a function (the macro body carries an early `return`, which
// desugars to a labeled-block exit), followed by a second loop draining
// the sorted vector. At the time this fixture was added the new pipeline
// failed with `rendered-branch-value-types-compatible` on `.while_0` /
// `.aborts.while_0` and `ReturnMissingWorld` on `.while_1.after`.

public struct Holder has drop {
    items: vector<u64>,
    processed: u64,
}

public fun sort_then_drain(self: &mut Holder) {
    self.items.insertion_sort_by!(|a, b| *a <= *b);
    self.items.length().do!(|_| {
        let _popped = self.items.pop_back();
        self.processed = self.processed + 1;
    });
}

#[spec(prove, target = playground::sort_midfn::sort_then_drain, ignore_abort)]
public fun sort_then_drain_spec(self: &mut Holder) {
    sort_then_drain(self)
}

// The macro's shape, hand-desugared: a Unit-valued labeled block whose
// early exit skips the nested sort loops, with the drain loop following
// in the same function. This is the dev-loop diagnostic twin of
// `sort_then_drain` -- if both fail the same way, the macro is not the
// point, the early-exit-over-loops-then-continue shape is.
public fun labeled_sort_then_drain(self: &mut Holder) {
    'sort: {
        let n = self.items.length();
        if (n < 2) return 'sort;
        let mut i = 1;
        while (i < n) {
            let mut j = i;
            while (j > 0 && !(self.items[j - 1] <= self.items[j])) {
                self.items.swap(j, j - 1);
                j = j - 1;
            };
            i = i + 1;
        }
    };
    self.items.length().do!(|_| {
        let _popped = self.items.pop_back();
        self.processed = self.processed + 1;
    });
}

#[spec(prove, target = playground::sort_midfn::labeled_sort_then_drain, ignore_abort)]
public fun labeled_sort_then_drain_spec(self: &mut Holder) {
    labeled_sort_then_drain(self)
}

// Control: the same nested loops inside a labeled block but with NO
// early exit, then the same drain loop. Renders fine today (matches the
// working `find_validator_from_table_vec` class) and pins that the early
// exit, not the labeled block or nesting, is the trigger.
public fun labeled_sort_no_exit_then_drain(self: &mut Holder) {
    'sort: {
        let n = self.items.length();
        let mut i = 1;
        while (i < n) {
            let mut j = i;
            while (j > 0 && !(self.items[j - 1] <= self.items[j])) {
                self.items.swap(j, j - 1);
                j = j - 1;
            };
            i = i + 1;
        }
    };
    self.items.length().do!(|_| {
        let _popped = self.items.pop_back();
        self.processed = self.processed + 1;
    });
}

#[spec(prove, target = playground::sort_midfn::labeled_sort_no_exit_then_drain, ignore_abort)]
public fun labeled_sort_no_exit_then_drain_spec(self: &mut Holder) {
    labeled_sort_no_exit_then_drain(self)
}
