-- Native implementations for sui::random.
-- Move struct definitions live here (the renderer treats `sui::random`
-- as a native module since the package has native fun decls; the
-- struct definitions don't fall out of translation, so they must be
-- hand-written).

import Prelude.BoundedNat
import Prelude.Helpers
import Prelude.World
import Sui.ObjectNatives
import Sui.Tx_contextNatives
import Sui.Versioned
import Sui.RandomInnerNatives
import Sui.HmacNatives
import Prelude.Universe
import Sui.BagNatives
import Sui.TransferNatives

namespace Random

variable {__WorldEvent __WorldObject __WorldDfEntry __WorldBagEntry : Type}
local notation:max "World" => Prover.World.World __WorldEvent __WorldObject __WorldDfEntry __WorldBagEntry

-- Move source: `public struct Random has key { id: UID, inner: Versioned }`.
structure Random where
  id    : Object.UID
  inner : Versioned.Versioned
deriving DecidableEq
instance : Inhabited Random where default := ⟨default, default⟩

-- Framework native object: the renderer only emits `HasObjectId` for
-- user `key` structs (cf. BagNatives), so provide it here.
instance : Object.HasObjectId Random where
  uid r := r.id

-- Move source: `public struct RandomGenerator has drop {
--   seed: vector<u8>, counter: u16, buffer: vector<u8> }`.
structure RandomGenerator where
  seed    : List (BoundedNat (2^8))
  counter : BoundedNat (2^16)
  buffer  : List (BoundedNat (2^8))
deriving DecidableEq
instance : Inhabited RandomGenerator where
  default := ⟨[], default, []⟩

-- 32 zero bytes — deterministic and unobservable for tests that don't
-- depend on cryptographic randomness.
def generate_rand_seed_for_testing : List (BoundedNat (2^8)) :=
  List.replicate 32 ⟨0, by decide⟩

/-- BCS of a `u16`: two bytes, little-endian. -/
def counter_bytes (c : BoundedNat (2^16)) : List (BoundedNat (2^8)) :=
  [⟨c.val % 2^8, Nat.mod_lt _ (by decide)⟩, ⟨c.val / 2^8 % 2^8, Nat.mod_lt _ (by decide)⟩]

-- ---------------------------------------------------------------------------
-- RNG natives.
--
-- `random::new_generator(rnd: &Random, ctx: &mut TxContext): RandomGenerator`
-- and the `random::generate_u<N>(gen: &mut RandomGenerator): u<N>`
-- family. Stage 3 mut-to-let augments any `&mut` parameter; the
-- natives below ship the augmented value-form return shape (one
-- output per `&mut` slot). The `generate_u<N>` values are abstract
-- defaults -- the verification harness models real randomness as ghost
-- state. `generate_bytes` and the generator's shape (`new_generator`'s
-- zero counter and empty buffer, the counter and buffer after a draw)
-- follow the framework source, because contracts are stated about them.
-- ---------------------------------------------------------------------------

/-- `random::new_generator(rnd: &Random, ctx: &mut TxContext): RandomGenerator`.
Stage 3 augments TxContext return. -/
def new_generator (_rnd : Random) (ctx : Tx_context.TxContext)
    : RandomGenerator × Tx_context.TxContext :=
  -- Source: `RandomGenerator { seed, counter: 0, buffer: vector[] }`, with
  -- `seed = hmac_sha3_256(inner.random_bytes, fresh_object_address)`.
  -- The counter and the buffer are the source's: `generate_bytes` aborts
  -- on a counter overflow, so a counter that started anywhere else would
  -- give every caller an abort the code does not have.
  -- The seed is a stand-in derived from the tx sender, so distinct
  -- transactions/senders produce distinct byte streams. Deterministic (no
  -- real entropy) but varying -- enough for tests that only assert on
  -- length / uniqueness, not specific random values. (It used to ride in
  -- the counter, with an empty seed.)
  ({ seed := counter_bytes ⟨ctx.sender.bytes.val % 2^16, Nat.mod_lt _ (by decide)⟩,
     counter := ⟨0, by decide⟩, buffer := [] }, ctx)

def new_generator.aborts (_rnd : Random) (_ctx : Tx_context.TxContext) : Bool := false

/-- `random::generator_seed(r: &RandomGenerator): &vector<u8>` (test-only accessor). -/
def generator_seed (r : RandomGenerator) : List (BoundedNat (2^8)) := r.seed

def generator_seed.aborts (_r : RandomGenerator) : Bool := false

/-- `random::generator_counter(r: &RandomGenerator): u16` (test-only accessor). -/
def generator_counter (r : RandomGenerator) : BoundedNat (2^16) := r.counter

def generator_counter.aborts (_r : RandomGenerator) : Bool := false

/-- `random::generator_buffer(r: &RandomGenerator): &vector<u8>` (test-only accessor). -/
def generator_buffer (r : RandomGenerator) : List (BoundedNat (2^8)) := r.buffer

def generator_buffer.aborts (_r : RandomGenerator) : Bool := false

/-- The block `random::derive_next_block` derives, and the generator after it:
`g.counter = g.counter + 1; hmac_sha3_256(&g.seed, &bcs::to_bytes(&g.counter))`.
The `+ 1` is a `u16` add and aborts at 65535; `generate_bytes.aborts` carries
that, and the counter here wraps so the value stays total. -/
def next_block (g : RandomGenerator) : List (BoundedNat (2^8)) × RandomGenerator :=
  (Hmac.hmac_sha3_256_pure g.seed
     (counter_bytes ⟨(g.counter.val + 1) % 2^16, Nat.mod_lt _ (by decide)⟩),
   { g with counter := ⟨(g.counter.val + 1) % 2^16, Nat.mod_lt _ (by decide)⟩ })

/-- `k` blocks derived one after another: their bytes in order, and the
generator after the last. -/
def next_blocks : Nat → RandomGenerator → List (BoundedNat (2^8)) × RandomGenerator
  | 0, g => ([], g)
  | k + 1, g =>
    ((next_block g).1 ++ (next_blocks k (next_block g).2).1, (next_blocks k (next_block g).2).2)

/-- The generator after `generate_bytes` tops its buffer up for a tail of
`remaining` bytes: one more block appended when the buffer is shorter. -/
def refill (g : RandomGenerator) (remaining : Nat) : RandomGenerator :=
  if g.buffer.length < remaining then
    { (next_block g).2 with buffer := g.buffer ++ (next_block g).1 }
  else g

/-- Blocks `generate_bytes` derives, one counter increment each: one per whole
32-byte block, plus one refill when the buffer is shorter than the tail. -/
def blocks_needed (gen : RandomGenerator) (num_of_bytes : BoundedNat (2^16)) : Nat :=
  num_of_bytes.val / 32 + (if gen.buffer.length < num_of_bytes.val % 32 then 1 else 0)

/-- `random::generate_bytes(gen: &mut RandomGenerator, num_of_bytes: u16): vector<u8>`.
Returns `(bytes, augmented_gen)`. Follows the source step by step:

    let num_of_blocks = num_of_bytes / RAND_OUTPUT_LEN;
    num_of_blocks.do!(|_| result.append(g.derive_next_block()));
    let remaining = num_of_bytes - result.length();
    if (g.buffer.length() < remaining) { g.buffer.append(g.derive_next_block()) };
    remaining.do!(|_| result.push_back(g.buffer.pop_back()));

The tail is popped off the back of the buffer, so it comes out reversed. -/
def generate_bytes (gen : RandomGenerator) (num_of_bytes : BoundedNat (2^16))
    : List (BoundedNat (2^8)) × RandomGenerator :=
  ((next_blocks (num_of_bytes.val / 32) gen).1 ++
     ((refill (next_blocks (num_of_bytes.val / 32) gen).2 (num_of_bytes.val % 32)).buffer.reverse.take
       (num_of_bytes.val % 32)),
   { refill (next_blocks (num_of_bytes.val / 32) gen).2 (num_of_bytes.val % 32) with
     buffer :=
       (refill (next_blocks (num_of_bytes.val / 32) gen).2 (num_of_bytes.val % 32)).buffer.take
         ((refill (next_blocks (num_of_bytes.val / 32) gen).2 (num_of_bytes.val % 32)).buffer.length
           - num_of_bytes.val % 32) })

/-- The one abort of `generate_bytes`: a `derive_next_block` whose `u16`
counter increment overflows. -/
def generate_bytes.aborts (gen : RandomGenerator) (num_of_bytes : BoundedNat (2^16)) : Bool :=
  decide (2^16 ≤ gen.counter.val + blocks_needed gen num_of_bytes)

-- ---------------------------------------------------------------------------
-- What `generate_bytes` does to the generator, as facts a proof can cite:
-- the length of the result, and the counter, buffer and seed afterwards.
-- ---------------------------------------------------------------------------

theorem next_block_length (g : RandomGenerator) : (next_block g).1.length = 32 :=
  Hmac.hmac_sha3_256_pure_length _ _

@[simp] theorem next_block_seed (g : RandomGenerator) : (next_block g).2.seed = g.seed := rfl

@[simp] theorem next_block_buffer (g : RandomGenerator) : (next_block g).2.buffer = g.buffer := rfl

theorem next_block_counter (g : RandomGenerator) :
    (next_block g).2.counter.val = (g.counter.val + 1) % 2^16 := rfl

theorem next_blocks_length (k : Nat) (g : RandomGenerator) :
    (next_blocks k g).1.length = 32 * k := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    have hb := next_block_length g
    simp only [next_blocks, List.length_append, ih, hb]; omega

@[simp] theorem next_blocks_seed (k : Nat) (g : RandomGenerator) :
    (next_blocks k g).2.seed = g.seed := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih => simp [next_blocks, ih]

@[simp] theorem next_blocks_buffer (k : Nat) (g : RandomGenerator) :
    (next_blocks k g).2.buffer = g.buffer := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih => simp [next_blocks, ih]

theorem next_blocks_counter (k : Nat) (g : RandomGenerator) (h : g.counter.val + k < 2^16) :
    (next_blocks k g).2.counter.val = g.counter.val + k := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    have h1 : (next_block g).2.counter.val = g.counter.val + 1 := by
      rw [next_block_counter]; omega
    simp only [next_blocks]
    rw [ih _ (by omega), h1]; omega

/-- `generate_bytes` returns as many bytes as were asked for. -/
theorem generate_bytes_length (g : RandomGenerator) (n : BoundedNat (2^16)) :
    (generate_bytes g n).1.length = n.val := by
  have hmod : n.val % 32 < 32 := Nat.mod_lt _ (by decide)
  have hdiv := Nat.div_add_mod n.val 32
  have hb := next_block_length (next_blocks (n.val / 32) g).2
  have hw := next_blocks_length (n.val / 32) g
  simp only [generate_bytes, refill, next_blocks_buffer]
  split
  · simp only [List.length_append, List.length_take, List.length_reverse, hw, hb]; omega
  · simp only [List.length_append, List.length_take, List.length_reverse, hw, next_blocks_buffer]; omega

/-- The seed is never written. -/
theorem generate_bytes_seed (g : RandomGenerator) (n : BoundedNat (2^16)) :
    (generate_bytes g n).2.seed = g.seed := by
  simp only [generate_bytes, refill, next_blocks_buffer]
  split <;> simp

/-- The tail is popped off the buffer, after one 32-byte refill when the
buffer was shorter than the tail. -/
theorem generate_bytes_buffer_length (g : RandomGenerator) (n : BoundedNat (2^16)) :
    (generate_bytes g n).2.buffer.length =
      if g.buffer.length < n.val % 32 then g.buffer.length + 32 - n.val % 32
      else g.buffer.length - n.val % 32 := by
  have hmod : n.val % 32 < 32 := Nat.mod_lt _ (by decide)
  have hb := next_block_length (next_blocks (n.val / 32) g).2
  simp only [generate_bytes, refill, next_blocks_buffer]
  split
  · simp only [List.length_append, List.length_take, hb]; omega
  · simp only [List.length_take, next_blocks_buffer]; omega

/-- Without the abort, the counter moved by one per derived block. -/
theorem generate_bytes_counter (g : RandomGenerator) (n : BoundedNat (2^16))
    (h : generate_bytes.aborts g n = false) :
    (generate_bytes g n).2.counter.val = g.counter.val + blocks_needed g n := by
  simp only [generate_bytes.aborts, blocks_needed, decide_eq_false_iff_not, Nat.not_le] at h
  simp only [generate_bytes, refill, next_blocks_buffer, blocks_needed]
  split
  · rename_i hlt
    simp only [hlt, if_true] at h
    simp only [next_block_counter]
    rw [next_blocks_counter _ _ (by omega)]; omega
  · rename_i hge
    simp only [hge, if_false] at h
    rw [next_blocks_counter _ _ (by omega)]; omega

/-- A new generator starts at counter 0 with an empty buffer, so no single
`generate_bytes` on it can overflow the counter. The fact a caller of
`new_generator` + `generate_bytes` needs for its abort contract. -/
@[simp] theorem generate_bytes_aborts_new_generator (rnd : Random) (ctx : Tx_context.TxContext)
    (n : BoundedNat (2^16)) : generate_bytes.aborts (new_generator rnd ctx).1 n = false := by
  have hn : n.val < 65536 := n.property
  simp only [generate_bytes.aborts, blocks_needed, new_generator, decide_eq_false_iff_not,
    Nat.not_le]
  split <;> omega

/-- `random::generate_u8(gen: &mut RandomGenerator): u8`.
Stage 3 augments: `(u8, RandomGenerator)`. -/
def generate_u8 (gen : RandomGenerator) : BoundedNat (2^8) × RandomGenerator :=
  -- Derive a byte from the seed and the counter and advance the counter,
  -- so successive draws differ and so do draws of generators with
  -- different seeds. Deterministic but non-constant (the prior stub
  -- returned a fixed `default`, making every generated string identical).
  (⟨(((gen.seed.head?).map (·.val)).getD 0 + gen.counter.val) % 2^8, Nat.mod_lt _ (by decide)⟩,
   { gen with counter := ⟨(gen.counter.val + 1) % 2^16, Nat.mod_lt _ (by decide)⟩ })

def generate_u8.aborts (_gen : RandomGenerator) : Bool := false

/-- `random::generate_u16(gen: &mut RandomGenerator): u16`. -/
def generate_u16 (gen : RandomGenerator) : BoundedNat (2^16) × RandomGenerator :=
  (default, gen)

def generate_u16.aborts (_gen : RandomGenerator) : Bool := false

/-- `random::generate_u32(gen: &mut RandomGenerator): u32`. -/
def generate_u32 (gen : RandomGenerator) : BoundedNat (2^32) × RandomGenerator :=
  (default, gen)

def generate_u32.aborts (_gen : RandomGenerator) : Bool := false

/-- `random::generate_u64(gen: &mut RandomGenerator): u64`. -/
def generate_u64 (gen : RandomGenerator) : BoundedNat (2^64) × RandomGenerator :=
  (default, gen)

def generate_u64.aborts (_gen : RandomGenerator) : Bool := false

/-- `random::generate_u128(gen: &mut RandomGenerator): u128`. -/
def generate_u128 (gen : RandomGenerator) : BoundedNat (2^128) × RandomGenerator :=
  (default, gen)

def generate_u128.aborts (_gen : RandomGenerator) : Bool := false

/-- `random::generate_u256(gen: &mut RandomGenerator): u256`. -/
def generate_u256 (gen : RandomGenerator) : BoundedNat (2^256) × RandomGenerator :=
  (default, gen)

def generate_u256.aborts (_gen : RandomGenerator) : Bool := false

/-- `random::generate_bool(gen: &mut RandomGenerator): bool`. -/
def generate_bool (gen : RandomGenerator) : Bool × RandomGenerator := (false, gen)

def generate_bool.aborts (_gen : RandomGenerator) : Bool := false

-- ---------------------------------------------------------------------------
-- `random::generate_u<N>_in_range(gen: &mut RandomGenerator, min, max): u<N>`.
--
-- The framework builds all five on one `uint_in_range` macro, which
-- `assert!(min <= max, EInvalidRange)` and then returns a value in
-- `[min, max]`. The value returned here is `min` rather than `default`:
-- unlike the plain `generate_u<N>` family above, this one has a
-- FRAMEWORK SPEC (`specs::random_spec::u128_in_range_spec` ships
-- `ensures(result >= min)` / `ensures(result <= max)` under
-- `asserts(min <= max)`), and that spec is trusted, i.e. it becomes an
-- axiom over this model. `default` (0) would make that axiom false for
-- every `min > 0` -- an inconsistent axiom, not a weak one. `min` is
-- degenerate but satisfies the contract for every admitted input.
--
-- No `.aborts` companion, deliberately. `EInvalidRange` is a REAL abort
-- condition (`min > max`), so a `:= false` companion would be a lie, and
-- a real one would have to be listed in `NATIVES_WITH_ABORTS_COMPANIONS`
-- to be visible to stage 7 at all -- which changes the `.aborts` face of
-- every caller fleet-wide. With no companion the natives stay `Partial`
-- in `native_effects` and stage 7 keeps the coarse, sound `true`.
-- ---------------------------------------------------------------------------

/-- `random::generate_u8_in_range(gen: &mut RandomGenerator, min: u8, max: u8): u8`. -/
def generate_u8_in_range (gen : RandomGenerator) (min _max : BoundedNat (2^8))
    : BoundedNat (2^8) × RandomGenerator :=
  (min, gen)

/-- `random::generate_u16_in_range(gen: &mut RandomGenerator, min: u16, max: u16): u16`. -/
def generate_u16_in_range (gen : RandomGenerator) (min _max : BoundedNat (2^16))
    : BoundedNat (2^16) × RandomGenerator :=
  (min, gen)

/-- `random::generate_u32_in_range(gen: &mut RandomGenerator, min: u32, max: u32): u32`. -/
def generate_u32_in_range (gen : RandomGenerator) (min _max : BoundedNat (2^32))
    : BoundedNat (2^32) × RandomGenerator :=
  (min, gen)

/-- `random::generate_u64_in_range(gen: &mut RandomGenerator, min: u64, max: u64): u64`. -/
def generate_u64_in_range (gen : RandomGenerator) (min _max : BoundedNat (2^64))
    : BoundedNat (2^64) × RandomGenerator :=
  (min, gen)

/-- `random::generate_u128_in_range(gen: &mut RandomGenerator, min: u128, max: u128): u128`. -/
def generate_u128_in_range (gen : RandomGenerator) (min _max : BoundedNat (2^128))
    : BoundedNat (2^128) × RandomGenerator :=
  (min, gen)

/-- `random::create_for_testing(ctx: &mut TxContext)` (test-only).
Move return is `()`; the function calls `create(ctx)` which shares
the Random object via `transfer::share_object`. Stage 4 (effects)
threads `world`. Stage 3 augments `&mut TxContext` to a return
slot, giving the call shape `(ctx: TxContext, world: World) ->
(TxContext, World)`. The stub returns the inputs unchanged. -/
def create_for_testing
    {ObjUniv : Type} [Universe ObjUniv] [HasCode ObjUniv Random]
    (ctx : Tx_context.TxContext)
    (world : Prover.World.World __WorldEvent (Bag.Entry ObjUniv) __WorldDfEntry __WorldBagEntry)
    : Tx_context.TxContext × Prover.World.World __WorldEvent (Bag.Entry ObjUniv) __WorldDfEntry __WorldBagEntry :=
  -- Real `random::create_for_testing` creates a `Random` shared object.
  -- The prior stub returned `(ctx, world)` unchanged, so `world.shared`
  -- never held a Random and any `take_shared<Random>` aborted (code 3 in
  -- the test_scenario model). Create a fresh UID, build the Random, and
  -- register it as shared so `take_shared` can retrieve it.
  let (uid, ctx', world') := Object.new ctx world
  let r : Random := { id := uid, inner := default }
  let id_u : Nat := Object.uidKey uid
  (ctx', Prover.World.World.share world' id_u (Transfer.Object.toEntry Random r))

def create_for_testing.aborts (_ctx : Tx_context.TxContext) (_world : World) : Bool := false

end Random
