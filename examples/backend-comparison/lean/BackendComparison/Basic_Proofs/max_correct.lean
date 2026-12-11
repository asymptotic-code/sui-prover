-- sui-lean:proof-source v1
import BackendComparison.Basic

-- sui-lean:obligation-fingerprint v1 name=max_correct sha256=5fbf491f57e9388a233b4c24b3db38830b19c8a38b7e7bf1392416d5c757ba94
namespace BackendComparison.Basic_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem max_correct (a : BoundedNat (2^64)) (b : BoundedNat (2^64)) : BackendComparison.Basic.max_correct a b :=
  by
  unfold BackendComparison.Basic.max_correct BackendComparison.Basic.max_spec.ensures
    BackendComparison.Basic.max
  simp only [eq_iff_iff, iff_true]
  by_cases h : b.val ≤ a.val
  · have hc : BoundedNat.ge a b = true := (bn_ge_iff a b).2 h
    simp only [hc, if_true, bn_eq_refl, Bool.and_eq_true, bn_ge_iff]
    exact ⟨⟨Nat.le_refl _, trivial⟩, trivial⟩
  · have hc : BoundedNat.ge a b = false := by
      cases hh : BoundedNat.ge a b
      · rfl
      · exact absurd ((bn_ge_iff a b).1 hh) h
    simp only [hc, Bool.false_eq_true, if_false, bn_eq_refl, Bool.and_eq_true, bn_ge_iff]
    refine ⟨⟨by omega, Nat.le_refl _⟩, ?_⟩
    split <;> rfl

end BackendComparison.Basic_Proofs
export BackendComparison.Basic_Proofs (max_correct)

