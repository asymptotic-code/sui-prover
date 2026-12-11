-- sui-lean:proof-source v1
import BackendComparison.Basic

-- sui-lean:obligation-fingerprint v1 name=wrapped_value_is_some_correct sha256=ccc576fcefd3d7d077888eafae687ffdecd5d4190728b245bcd5dec1fe3cf940
namespace BackendComparison.Basic_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem wrapped_value_is_some_correct (value : BoundedNat (2^64)) : BackendComparison.Basic.wrapped_value_is_some_correct value :=
  by
  unfold BackendComparison.Basic.wrapped_value_is_some_correct
    BackendComparison.Basic.wrapped_value_is_some_spec.ensures
    BackendComparison.Basic.wrapped_value_is_some
    MoveOption.is_some MoveOption.some MoveVector.is_empty MoveVector.singleton
  simp

end BackendComparison.Basic_Proofs
export BackendComparison.Basic_Proofs (wrapped_value_is_some_correct)

