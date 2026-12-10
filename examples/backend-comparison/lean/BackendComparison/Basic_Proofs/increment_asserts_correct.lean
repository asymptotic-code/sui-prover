-- sui-lean:proof-source v1
import BackendComparison.Basic

-- sui-lean:obligation-fingerprint v1 name=increment_asserts_correct sha256=300baa0a22a50d66100291a9334b7cf78981929d4e702d24e2ef4fa7de08597b
namespace BackendComparison.Basic_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem increment_asserts_correct (value : BoundedNat (2^64)) : BackendComparison.Basic.increment_asserts_correct value :=
  by
  unfold BackendComparison.Basic.increment_asserts_correct
    BackendComparison.Basic.increment_spec.asserts BackendComparison.Basic.increment.aborts
  have hl := BackendComparison.Basic.large_uint_u64_18446744073709551615_val
  have hv : value.val < 2^64 := value.property
  by_cases hlt : value.val < 18446744073709551615
  · have hab : BoundedNat.add_aborts value (1 : BoundedNat (2^64)) = false := by
      show (!(Nat.blt (value.val + 1) (2^64))) = false
      rw [Bool.not_eq_false', Nat.blt_eq]; omega
    have hlt' : BoundedNat.lt value BackendComparison.Basic.large_uint_u64_18446744073709551615 = true := by
      rw [bn_lt_iff, hl]; exact hlt
    simp only [hab, hlt']
    simp
  · have hab : BoundedNat.add_aborts value (1 : BoundedNat (2^64)) = true := by
      show (!(Nat.blt (value.val + 1) (2^64))) = true
      rw [Bool.not_eq_true', nat_blt_eq_false_iff_le]; omega
    have hlt' : BoundedNat.lt value BackendComparison.Basic.large_uint_u64_18446744073709551615 = false := by
      rw [bn_lt_decide, hl]; simp [hlt]
    simp only [hab, hlt']
    simp

end BackendComparison.Basic_Proofs
export BackendComparison.Basic_Proofs (increment_asserts_correct)

