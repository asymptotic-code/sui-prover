-- Native implementations for sui::config
--
-- Only the CURRENT-epoch read is modelled by hand. The structs and every
-- other function are translated from their Move bodies, whose dynamic-field
-- operations go through the World store.

import Prelude.BoundedNat
import Prelude.Helpers
import MoveStdlib.MoveOption
import Sui.ObjectNatives
import Sui.Tx_contextNatives

namespace Config

/-- The value a setting has during `epoch`. Uninterpreted: a proof learns
neither that a setting is present nor that it is absent.

The World is not an argument because writes do not move it: a write in epoch
`e` only replaces the value for `e + 1`, and the value read in `e` stays
`older_value_opt`. The epoch is an argument because the value does change
between epochs.

`noncomputable` keeps `native_decide` from reading the `Inhabited` witness. -/
noncomputable opaque setting_in_epoch (Name Value : Type) [Inhabited Value]
    (config : Object.ID) (name : Name) (epoch : BoundedNat (2^64)) :
    MoveOption.MoveOption Value

noncomputable def read_setting (Name Value : Type)
    [BEq Name] [Inhabited Name] [BEq Value] [Inhabited Value]
    (config : Object.ID) (name : Name) (ctx : Tx_context.TxContext) :
    MoveOption.MoveOption Value :=
  setting_in_epoch Name Value config name ctx.epoch

def read_setting_impl (_tv0 : Type) [BEq _tv0] [Inhabited _tv0] (_tv1 : Type) [BEq _tv1] [Inhabited _tv1] (_tv2 : Type) [BEq _tv2] [Inhabited _tv2] (tv3 : Type) [BEq tv3] [Inhabited tv3] (_config_id : Address) (_setting_df : Address) (_epoch : BoundedNat (2^64)) : MoveOption.MoveOption tv3 :=
  default

end Config
