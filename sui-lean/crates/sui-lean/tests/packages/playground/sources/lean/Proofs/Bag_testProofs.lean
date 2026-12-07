import playground.Bag_test

set_option maxRecDepth 4096
set_option maxHeartbeats 400000

namespace Bag_test_proofs

open _root_.Bag_test

-- `bag::borrow` never aborts in the closed-universe model, so the composed
-- abort condition reduces to `false`.
theorem get_spec_aborts (b : (_root_.Bag.Bag _root_.TyCode)) (k : BoundedNat (2^64)) :
    get_spec.aborts b k = false := by
  rfl

-- The (trivial) read law: obligations over `Bag TyCode` reduce and discharge
-- like any other type.
theorem get_spec_ensures (b : (_root_.Bag.Bag _root_.TyCode)) (k : BoundedNat (2^64)) :
    get_spec.ensures b k := by
  unfold get_spec.ensures
  exact beq_self_eq_true _

theorem add_then_get_spec_aborts (b : (_root_.Bag.Bag _root_.TyCode)) (k : BoundedNat (2^64)) (v : BoundedNat (2^64)) :
    add_then_get_spec.aborts b k v = false := by
  rfl

-- The add-then-borrow law: reading back the key just written returns the
-- written value. `Bag.borrow` finds the freshly-prepended entry first; its
-- key/value codes match by construction (HasCode TyCode u64 has proof rfl), so
-- the dependent transports collapse and `k == k` / the value read is `v`.
theorem add_then_get_spec_ensures (b : (_root_.Bag.Bag _root_.TyCode)) (k : BoundedNat (2^64)) (v : BoundedNat (2^64)) :
    add_then_get_spec.ensures b k v := by
  unfold add_then_get_spec.ensures add_then_get
  simp only [Bag.add, Bag.borrow, Bag.Entry.keyMatches, List.findSome?,
    beq_self_eq_true, if_true, dif_pos]
  exact beq_self_eq_true _

end Bag_test_proofs
