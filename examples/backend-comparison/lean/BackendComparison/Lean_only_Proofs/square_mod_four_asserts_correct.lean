-- sui-lean:proof-source v1
import BackendComparison.Lean_only

-- sui-lean:obligation-fingerprint v1 name=square_mod_four_asserts_correct sha256=8757018ace95f1a7d451c9faa87ecf7d8faf7ce117b299b7e2862cb5546c69ca
namespace BackendComparison.Lean_only_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem square_mod_four_asserts_correct (value : BoundedNat (2^8)) : BackendComparison.Lean_only.square_mod_four_asserts_correct value :=
  by
  unfold BackendComparison.Lean_only.square_mod_four_asserts_correct
    BackendComparison.Lean_only.square_mod_four.aborts
  have hv : value.val < 2^8 := value.property
  have hcv : (BoundedNat.convert value : BoundedNat (2^64)).val = value.val :=
    BoundedNat.convert_val_of_bound_le value (by decide)
  have hsq : value.val * value.val < 2^64 := by
    have := Nat.mul_le_mul (Nat.le_of_lt_succ hv) (Nat.le_of_lt_succ hv)
    omega
  have hmul : BoundedNat.mul_aborts (BoundedNat.convert value : BoundedNat (2^64))
      (BoundedNat.convert value) = false :=
    BoundedNat.mul_aborts_eq_false_of_lt _ _ (by rw [hcv]; exact hsq)
  have hmod : ∀ x : BoundedNat (2^64), BoundedNat.mod_aborts x (4 : BoundedNat (2^64)) = false :=
    fun _ => rfl
  simp only [hmul, hmod]
  simp

end BackendComparison.Lean_only_Proofs
export BackendComparison.Lean_only_Proofs (square_mod_four_asserts_correct)

