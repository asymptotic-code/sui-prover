import playground.Math
import playground.Math

set_option maxRecDepth 4096
set_option maxHeartbeats 400000

namespace Math_proofs

open _root_.Math

theorem add_spec_aborts (a : BoundedNat (2^64)) (b : BoundedNat (2^64)) :
    add_spec.asserts_cond a b →
    Math.add.aborts a b = false := by
  sorry

theorem add_spec_ensures (a : BoundedNat (2^64)) (b : BoundedNat (2^64)) :
    add_spec.asserts_cond a b →
    add_spec.ensures a b := by
  sorry

end Math_proofs
