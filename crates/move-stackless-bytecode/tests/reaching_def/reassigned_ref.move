module 0x42::reassigned_ref {
    public struct Slot has copy, drop { due: u64, paid: u64 }

    // `r` names `x` only until the branch, so the write through it must leave
    // its value in `r` itself.
    fun reassigned(x: &mut Slot, y: &mut Slot, c: bool) {
        let mut r = x;
        r.due = 7;
        if (c) r = y;
        r.paid = 8;
    }

    // `r` names `x` everywhere, so `x` is used in its place.
    fun assigned_once(x: &mut Slot) {
        let r = x;
        r.due = 7;
        r.paid = 8;
    }

    // `s` is a copy of `r`. Only once `r` keeps its own name does that copy lose its source
    // where `r` is assigned again, so it is found in a second round.
    fun through_another(x: &mut Slot, y: &mut Slot, z: &mut Slot, c: bool) {
        let mut r = x;
        r.due = 1;
        let s = r;
        s.due = 2;
        if (c) r = y else r = z;
        r.due = 3;
        s.paid = 4;
    }
}
