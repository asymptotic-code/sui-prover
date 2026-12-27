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

    fun in_a_loop(x: &mut Slot, y: &mut Slot, n: u64) {
        let mut r = x;
        r.due = 7;
        let mut i = 0;
        while (i < n) {
            r.paid = i;
            if (i == 3) { r = y };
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
}
