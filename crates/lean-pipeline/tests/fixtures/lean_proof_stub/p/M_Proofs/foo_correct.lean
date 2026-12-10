-- sui-lean:proof-source v1
import p.M

-- sui-lean:obligation-fingerprint v1 name=foo_correct sha256=bd04b56a758d9a103a352e59013880a1d2e654ce8c5b53afb21affdddc053286
namespace p.M_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem foo_correct (T : Type) [DecidableEq T] [Inhabited T] [HasCode _root_.TyCode T] (x : BoundedNat (2^64)) (b : Bool) : p.M.foo_correct T x b :=
  by sorry

end p.M_Proofs
export p.M_Proofs (foo_correct)

