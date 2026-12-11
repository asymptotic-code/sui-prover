-- sui-lean:proof-source v1
import BackendComparison.Basic

-- sui-lean:obligation-fingerprint v1 name=wrapped_value_is_some_asserts_correct sha256=c96456ab797c4f569f26753871efdd0422af9d14f17590598910fc7ce4656d82
namespace BackendComparison.Basic_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem wrapped_value_is_some_asserts_correct (value : BoundedNat (2^64)) : BackendComparison.Basic.wrapped_value_is_some_asserts_correct value :=
  by
  unfold BackendComparison.Basic.wrapped_value_is_some_asserts_correct
    BackendComparison.Basic.wrapped_value_is_some.aborts
  simp only [MoveOption.some.aborts, MoveOption.is_some.aborts]

end BackendComparison.Basic_Proofs
export BackendComparison.Basic_Proofs (wrapped_value_is_some_asserts_correct)

