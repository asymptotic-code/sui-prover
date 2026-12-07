import Prelude.World
import MoveStdlib.MoveStringNatives

namespace Protocol_config

variable {E O D B : Type}
local notation "World" => Prover.World.World E O D B

/-- The VM returns false for unknown or invalid UTF-8 names and otherwise reads
    the epoch's feature configuration without changing transaction state. -/
def is_feature_enabled (name : List (BoundedNat (2^8))) (world : World) : Bool × World :=
  ((MoveString.internal_check_utf8 name world).1 && world.protocol_features.contains name, world)

@[simp] theorem is_feature_enabled_preserves_world (name : List (BoundedNat (2^8))) (world : World) :
    (is_feature_enabled name world).2 = world := rfl

theorem invalid_utf8_disabled (world : World) :
    (is_feature_enabled [128] world).1 = false := rfl

theorem configured_feature_enabled (world : World) :
    (is_feature_enabled [65] { world with protocol_features := [[65]] }).1 = true := rfl

theorem unconfigured_feature_disabled (world : World) :
    (is_feature_enabled [66] { world with protocol_features := [[65]] }).1 = false := rfl

end Protocol_config
