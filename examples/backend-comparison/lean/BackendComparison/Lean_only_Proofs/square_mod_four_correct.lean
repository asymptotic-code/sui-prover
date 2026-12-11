-- sui-lean:proof-source v1
import BackendComparison.Lean_only

-- sui-lean:obligation-fingerprint v1 name=square_mod_four_correct sha256=34ac66f84c11a386ac209831bf6edb863c3601a6533372c647fce864a0b83c05
namespace BackendComparison.Lean_only_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem square_mod_four_correct (value : BoundedNat (2^8)) : BackendComparison.Lean_only.square_mod_four_correct value :=
  by
  unfold BackendComparison.Lean_only.square_mod_four_correct
    BackendComparison.Lean_only.square_mod_four_spec.ensures
    BackendComparison.Lean_only.square_mod_four
  simp only [eq_iff_iff, iff_true]
  have hv : value.val < 2^8 := value.property
  have hsq : value.val * value.val < 2^64 := by
    have := Nat.mul_le_mul (Nat.le_of_lt_succ hv) (Nat.le_of_lt_succ hv)
    omega
  have hmulv : (BoundedNat.mul (BoundedNat.convert value : BoundedNat (2^64))
      (BoundedNat.convert value)).val = value.val * value.val :=
    BoundedNat.mul_converted_val_of_bound_le value value (by decide) (by decide) hsq
  have hsqmod : (value.val * value.val) % 4 ≠ 2 := by
    rw [Nat.mul_mod]
    have : value.val % 4 < 4 := Nat.mod_lt _ (by decide)
    generalize value.val % 4 = r at *
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with h | h | h | h <;> subst h <;> decide
  rw [bn_neq_iff]
  show (BoundedNat.mul (BoundedNat.convert value : BoundedNat (2^64))
      (BoundedNat.convert value)).val % (4 : BoundedNat (2^64)).val ≠ (2 : BoundedNat (2^64)).val
  rw [hmulv]
  exact hsqmod

end BackendComparison.Lean_only_Proofs
export BackendComparison.Lean_only_Proofs (square_mod_four_correct)

