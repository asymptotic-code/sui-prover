-- sui-lean:proof-source v1
import BackendComparison.Basic

-- sui-lean:obligation-fingerprint v1 name=increment_correct sha256=b795670d1c223a8f34d7e6c44a45a2ace78cb1928182f92b0086e2d4f7c21bc3
namespace BackendComparison.Basic_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem increment_correct (value : BoundedNat (2^64)) : BackendComparison.Basic.increment_correct value :=
  by
  unfold BackendComparison.Basic.increment_correct BackendComparison.Basic.increment_spec.asserts
    BackendComparison.Basic.increment_spec.ensures BackendComparison.Basic.increment
  simp only [eq_iff_iff, iff_true]
  intro h
  have hl := BackendComparison.Basic.large_uint_u64_18446744073709551615_val
  have hlt : value.val < 18446744073709551615 := by
    have := (bn_lt_iff _ _).1 h
    rwa [hl] at this
  have hadd : (BoundedNat.add value 1).val = value.val + 1 :=
    BoundedNat.add_val_of_no_overflow value 1 (by show value.val + 1 < 2^64; omega)
  rw [Bool.and_eq_true]
  exact ⟨bn_eq_refl _, (bn_gt_iff _ _).2 (by rw [hadd]; omega)⟩

end BackendComparison.Basic_Proofs
export BackendComparison.Basic_Proofs (increment_correct)

