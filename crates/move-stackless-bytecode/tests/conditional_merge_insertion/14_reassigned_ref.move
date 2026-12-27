module 0x42::reassigned_ref {
    public struct Slot has copy, drop { due: u64, paid: u64 }

    // Where the branch is not taken, `r` is taken from `x` again, which has the first write.
    fun reassigned(x: &mut Slot, y: &mut Slot, c: bool) {
        let mut r = x;
        r.due = 7;
        if (c) r = y;
        r.paid = 8;
    }

    // `r` names `x` everywhere, so there is nothing to take back.
    fun assigned_once(x: &mut Slot, c: bool) {
        let r = x;
        r.due = 7;
        if (c) r.due = 9;
        r.paid = 8;
    }

    // `r` loses its source where the loop starts over.
    fun in_a_loop(x: &mut Slot, y: &mut Slot, n: u64) {
        let mut r = x;
        r.due = 7;
        let mut i = 0;
        while (i < n) {
            r.paid = i;
            if (i == 1) { r = y };
            i = i + 1;
        };
        r.paid = 8;
    }

    // `best` stands for `cur` after the inner `if` and loses it at the outer one. `best = cur` is not
    // repeated there: `cur` does not have its own write, and `best` has the value it needs.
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

    // The write through `p` is in `x` only after the last use of `p`, which comes after `r = x`.
    fun part_read_later(x: &mut Slot, y: &mut Slot, c: bool): u64 {
        let p = &mut x.due;
        *p = 7;
        let mut r = x;
        let due = *p;
        if (c) { r = y };
        r.paid = 8;
        due
    }

    // The same with `s`, for which nothing stands after `r = w`.
    fun source_not_taken_back(
        x: &mut Slot, y: &mut Slot, z: &mut Slot, w: &mut Slot, n: &mut u64, c: bool, d: bool, e: bool,
    ): u64 {
        let mut r = x;
        if (e) { r = y };
        let mut q = z;
        let mut s;
        if (c) {
            if (d) { s = r; s.due = 7; q = s; r = w; r.paid = 5 } else { s = w; s.paid = 6; q = s };
            *n = 1;
        };
        q.due
    }

    // Nor is `u = s` repeated. If `u` might have been taken from `s`, the write to `s.due` would wait
    // for `u` where `u` is `x`, and be lost. `s = s` keeps `s` in use up to there.
    #[allow(unused_assignment)]
    fun not_taken_from_another(
        x: &mut Slot, y: &mut Slot, z: &mut Slot, w: &mut Slot, n: &mut u64, c: bool, d: bool,
    ) {
        let mut u = x;
        let mut s;
        if (c) {
            if (d) { s = y; u = s } else { s = w; u = s };
            *n = 1;
        } else {
            if (d) { s = z } else { s = w };
            s.due = 7;
        };
        s = s;
        u.paid = 8;
    }
}
