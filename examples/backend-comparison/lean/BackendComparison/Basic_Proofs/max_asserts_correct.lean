-- sui-lean:proof-source v1
import BackendComparison.Basic

-- sui-lean:obligation-fingerprint v1 name=max_asserts_correct sha256=1e9cf07761921302206cfced29c4132dfd60730f7e9ea99d6fd0a8be53319945
namespace BackendComparison.Basic_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem max_asserts_correct (a : BoundedNat (2^64)) (b : BoundedNat (2^64)) : BackendComparison.Basic.max_asserts_correct a b :=
  by
  unfold BackendComparison.Basic.max_asserts_correct BackendComparison.Basic.max.aborts
  exact Iff.rfl

end BackendComparison.Basic_Proofs
export BackendComparison.Basic_Proofs (max_asserts_correct)

