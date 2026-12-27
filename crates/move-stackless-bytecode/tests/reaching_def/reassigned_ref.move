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
}
