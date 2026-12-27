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
}
