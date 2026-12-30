module 0x42::reassigned_ref {
    public struct Slot has copy, drop { due: u64, paid: u64 }

    // `x` is used for `r` up to the branch, so `r` is taken from `x` again where the branch is
    // not taken.
    fun reassigned(x: &mut Slot, y: &mut Slot, c: bool) {
        let mut r = x;
        r.due = 7;
        if (c) r = y;
        r.paid = 8;
    }

    fun reassigned_local(c: bool): (Slot, Slot) {
        let mut x = Slot { due: 1, paid: 0 };
        let mut y = Slot { due: 2, paid: 0 };
        let mut r = &mut x;
        r.due = 7;
        if (c) r = &mut y;
        r.paid = 8;
        (x, y)
    }

    // `p` stays a part of `x`.
    fun borrowed_before(x: &mut Slot, y: &mut Slot, z: &mut Slot, c: bool) {
        let mut r = x;
        r.paid = 1;
        let p = &mut r.due;
        if (c) { r = y } else { r = z };
        *p = 7;
        r.paid = 8;
    }

    // `s` stays `x`.
    fun copied_before(x: &mut Slot, y: &mut Slot, z: &mut Slot, c: bool) {
        let mut r = x;
        r.due = 1;
        let s = r;
        s.due = 2;
        if (c) r = y else r = z;
        r.due = 3;
        s.paid = 4;
    }

    fun swapped(x: &mut Slot, y: &mut Slot) {
        let mut lo = x;
        let mut hi = y;
        lo.paid = 0;
        if (lo.due > hi.due) { let t = lo; lo = hi; hi = t; };
        lo.paid = 1;
        hi.paid = 2;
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

    // Once `r` is `w`, no local stands for what `s` names but `s` itself.
    fun source_reassigned(
        x: &mut Slot, y: &mut Slot, z: &mut Slot, w: &mut Slot, c: bool, d: bool,
    ): u64 {
        let mut r = x;
        if (c) r = y;
        let mut s = z;
        if (d) { s = r; r = w; };
        r.due + s.due
    }

    // `best` stands for `cur` after the inner `if` and loses it at the outer one. The code assigns it
    // from `a` or from `b`, so `best = cur` would be new and is not added. `best` is right without it.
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

    // `p` is taken from `x` too, so nothing is repeated. With `c` false, `*p = 7` is still lost.
    fun part_read_later(x: &mut Slot, y: &mut Slot, c: bool): u64 {
        let p = &mut x.due;
        *p = 7;
        let mut r = x;
        let due = *p;
        if (c) { r = y };
        r.paid = 8;
        due
    }

    // After `r = w` only `s` is left to stand for `q`, which the code assigns from `r`. So `q = s`
    // would be new too.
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

    // Nor is `u = s` added. If `u` might have been taken from `s`, the write to `s.due` would wait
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

    // `best = cur` is repeated in front of `best.paid = 8`. What `best` is assigned from later does not
    // matter there.
    fun assigned_again_later(
        x: &mut Slot, y: &mut Slot, z: &mut Slot, w: &mut Slot, c: bool, d: bool,
    ) {
        let mut cur;
        if (c) { cur = x } else { cur = y };
        let mut best = w;
        if (d) { best = cur; best.due = 7 };
        best.paid = 8;
        cur = z;
        cur.paid = 3;
        best = cur;
        best.due = 1;
    }
}
