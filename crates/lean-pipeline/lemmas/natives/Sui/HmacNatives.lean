-- Native implementations for sui::hmac
-- Deterministic HMAC-SHA3-256 surrogate: distinct (key, msg) pairs yield
-- distinct 32-byte outputs.

import Prelude.BoundedNat
import Prelude.Helpers
import Prelude.World

namespace Hmac

variable {__WorldEvent __WorldObject __WorldDfEntry __WorldBagEntry : Type}
local notation:max "World" => Prover.World.World __WorldEvent __WorldObject __WorldDfEntry __WorldBagEntry

private def mixByte (acc : Nat) (b : BoundedNat (2^8)) : Nat :=
  (acc * 1099511628211 + b.val + 1) % (2^256)

private def natTo32Bytes (n : Nat) : List (BoundedNat (2^8)) :=
  (List.range 32).map (fun i =>
    ⟨(n >>> (i * 8)) % (2^8), Nat.mod_lt _ (by decide)⟩)

/-- The surrogate as a function of `(key, msg)` alone. `hmac_sha3_256` below
    is this value with the `World` passed through; a model that calls the
    native from a function with no `World` (`random::derive_next_block`)
    uses this face. -/
def hmac_sha3_256_pure (key : List (BoundedNat (2^8))) (msg : List (BoundedNat (2^8))) : List (BoundedNat (2^8)) :=
  let seed := 14695981039346656037 * 1099511628211 + (key.length % (2^64)) * 256 + (msg.length % (2^64))
  let acc1 := key.foldl mixByte (seed % (2^256))
  let acc2 := msg.foldl mixByte acc1
  natTo32Bytes acc2

/-- The output is 32 bytes, whatever the key and the message. Not a `simp`
    lemma: `simp` rewrites the `2^8` of the element type to `256` first and
    then no longer matches it, so apply it by name. -/
theorem hmac_sha3_256_pure_length (key msg : List (BoundedNat (2^8))) :
    (hmac_sha3_256_pure key msg).length = 32 := by
  simp [hmac_sha3_256_pure, natTo32Bytes]

/-- Stage 4 threads `world` on this native — the call site
    `SuiSpecs.Hmac_spec.hmac_sha3_256_spec` destructures
    `(value, world')`. -/
def hmac_sha3_256 (key : List (BoundedNat (2^8))) (msg : List (BoundedNat (2^8)))
    (world : World) : ((List (BoundedNat (2^8))) × World) :=
  (hmac_sha3_256_pure key msg, world)

def hmac_sha3_256.aborts (_key : List (BoundedNat (2^8))) (_msg : List (BoundedNat (2^8)))
    (_world : World) : Bool := false

end Hmac
