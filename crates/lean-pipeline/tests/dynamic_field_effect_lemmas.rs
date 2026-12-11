use std::process::Command;

use lean_pipeline::ir::Program;
use lean_pipeline::render::{loop_termination::LoopMode, render_program_to_dir};

#[test]
fn generic_dynamic_field_effect_lemmas_compile() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let manifest = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    render_program_to_dir(
        &Program::default(),
        tmp.path(),
        Some(&manifest.join("lemmas")),
        None,
        None,
        LoopMode::Proof,
        None,
        None,
    )
    .expect("render temp Lake package");
    std::fs::write(
        tmp.path().join("MoveStdlib/MoveOption.lean"),
        "namespace MoveOption\nend MoveOption\n",
    )
    .expect("write generated MoveOption stand-in");

    let source = r#"
import Sui.Dynamic_fieldNatives

inductive TestCode where
  | nat
  | bool
deriving DecidableEq

instance : Universe TestCode where
  decEq := inferInstance
  interp
    | .nat => Nat
    | .bool => Bool
  decEqInterp
    | .nat => inferInstance
    | .bool => inferInstance
  typeName
    | .nat => "nat"
    | .bool => "bool"

instance : HasCode TestCode Nat where
  code := .nat
  proof := rfl

instance : HasCode TestCode Bool where
  code := .bool
  proof := rfl

abbrev PlainWorld :=
  Prover.World.World Unit Unit (Bag.Entry TestCode) Unit

abbrev BagWorld :=
  Prover.World.World Unit Unit (Bag.Entry TestCode) (Bag.Entry TestCode)

example (uid : Object.UID) (key value : Nat) (world : PlainWorld) :
    Dynamic_field.add.aborts Nat Nat uid key value world =
      (Dynamic_field.has Nat uid key world).1 := by
  simp only [move_effect]

-- A read aborts unless a field of the type it names is stored: the abort
-- face is the TYPED presence check, not the key-only one.
example (uid : Object.UID) (key : Nat) (world : PlainWorld) :
    Dynamic_field.borrow.aborts Nat Bool uid key world =
      !(Dynamic_field.has_with_type Nat Bool uid key world).1 := by
  simp only [move_effect]

example (uid : Object.UID) (key : Nat) (world : PlainWorld) :
    Dynamic_field.remove.aborts Nat Bool uid key world =
      !(Dynamic_field.has_with_type Nat Bool uid key world).1 := by
  simp only [move_effect]

-- A write of a `Nat` leaves a `Nat` under the key, and nothing of another
-- type: reading it back as a `Bool` aborts although the key is present.
example (uid : Object.UID) (key value : Nat) (world : PlainWorld) :
    (Dynamic_field.has_with_type Nat Nat uid key
      (Dynamic_field.set Nat Nat uid key value world)).1 = true := by
  simp only [move_effect]

example (uid : Object.UID) (key value : Nat) (world : PlainWorld) :
    (Dynamic_field.has_with_type Nat Bool uid key
      (Dynamic_field.set Nat Nat uid key value world)).1 = false :=
  DynamicFieldEffects.has_with_type_set_same_of_code_ne uid key value world
    (by decide)

example (uid : Object.UID) (key value : Nat) (world : PlainWorld) :
    Dynamic_field.borrow.aborts Nat Bool uid key
      (Dynamic_field.set Nat Nat uid key value world) = true := by
  simp [DynamicFieldEffects.borrow_aborts_eq_not_has_with_type,
    DynamicFieldEffects.has_with_type_set_same_of_code_ne]

example (uid : Object.UID) (key value : Nat) (world : PlainWorld) :
    Dynamic_field.remove.aborts Nat Bool uid key
      (Dynamic_field.set Nat Nat uid key value world) = true := by
  simp [DynamicFieldEffects.remove_aborts_eq_not_has_with_type,
    DynamicFieldEffects.has_with_type_set_same_of_code_ne]

-- One key holds one type, in every world.
example (uid : Object.UID) (key : Nat) (world : PlainWorld)
    (h : (Dynamic_field.has_with_type Nat Nat uid key world).1 = true) :
    (Dynamic_field.has_with_type Nat Bool uid key world).1 = false :=
  DynamicFieldEffects.has_with_type_exclusive uid key world (by decide) h

example (uid : Object.UID) (key : Nat) (world : PlainWorld)
    (h : (Dynamic_field.has_with_type Nat Bool uid key world).1 = true) :
    (Dynamic_field.has Nat uid key world).1 = true :=
  DynamicFieldEffects.has_of_has_with_type uid key world h

-- The read agrees with the typed presence check in every world: where no
-- `Bool` is stored under the key, which is where the `Bool` read aborts, the
-- read is the default.
example (uid : Object.UID) (key : Nat) (world : PlainWorld)
    (h : (Dynamic_field.has_with_type Nat Bool uid key world).1 = false) :
    (Dynamic_field.borrow Nat Bool uid key world).1 = default :=
  DynamicFieldEffects.borrow_fst_eq_default_of_not_has_with_type uid key world h

example (uid : Object.UID) (key : Nat) (world : PlainWorld)
    (h : (Dynamic_field.has_with_type Nat Bool uid key world).1 = false) :
    (Dynamic_field.remove Nat Bool uid key world).1 = default :=
  DynamicFieldEffects.remove_fst_eq_default_of_not_has_with_type uid key world h

-- Two entries under one key, which an obligation's quantifier ranges over
-- although no sequence of writes produces it: the first one is the field. A
-- `Nat` in front of a `Bool` is a `Nat` field, so the `Bool` read aborts and
-- reads the default. It used to return the later entry's `true` while
-- aborting, which made `asserts <-> aborts` obligations over a typed read
-- false.
example (uid : Object.UID) (key stored : Nat) (world : PlainWorld) :
    let twice : PlainWorld := { world with df_entries :=
      [(Dynamic_field.uidKey uid, { kc := .nat, k := key, vc := .nat, v := stored }),
       (Dynamic_field.uidKey uid, { kc := .nat, k := key, vc := .bool, v := true })] }
    Dynamic_field.borrow.aborts Nat Bool uid key twice = true ∧
      (Dynamic_field.borrow Nat Bool uid key twice).1 = false ∧
      (Dynamic_field.borrow Nat Nat uid key twice).1 = stored := by
  have h_field : Bag.Entry.keyMatches
      ({ kc := .nat, k := key, vc := .nat, v := stored } : Bag.Entry TestCode) key = true :=
    BagFacts.keyMatches_pack (U := TestCode) key stored
  have h_bool : (HasCode.code (U := TestCode) (T := Bool)) = .bool := rfl
  have h_nat : (HasCode.code (U := TestCode) (T := Nat)) = .nat := rfl
  simp [Dynamic_field.borrow.aborts, Dynamic_field.has_with_type,
    Dynamic_field.value_code, Dynamic_field.borrow, h_field, h_bool, h_nat]

-- Frames: another key, another parent, a removal, an allocation.
example (uid other : Object.UID) (key otherKey value : Nat) (world : PlainWorld)
    (h : key ≠ otherKey) :
    (Dynamic_field.has_with_type Nat Bool uid key
      (Dynamic_field.set Nat Nat other otherKey value world)).1 =
      (Dynamic_field.has_with_type Nat Bool uid key world).1 := by
  simp [Dynamic_field.has_with_type,
    DynamicFieldEffects.value_code_set_key_ne uid other key otherKey value world h]

example (uid other : Object.UID) (key otherKey value : Nat) (world : PlainWorld)
    (h : Dynamic_field.uidKey uid ≠ Dynamic_field.uidKey other) :
    (Dynamic_field.has_with_type Nat Bool uid key
      (Dynamic_field.set Nat Nat other otherKey value world)).1 =
      (Dynamic_field.has_with_type Nat Bool uid key world).1 := by
  simp [Dynamic_field.has_with_type,
    DynamicFieldEffects.value_code_set_uid_ne uid other key otherKey value world h]

example (uid : Object.UID) (key : Nat) (world : PlainWorld) :
    (Dynamic_field.has_with_type Nat Nat uid key
      (Dynamic_field.remove Nat Nat uid key world).2).1 = false := by
  simp [Dynamic_field.has_with_type]

example (uid : Object.UID) (key : Nat) (world : PlainWorld) (id : Nat) :
    (Dynamic_field.has_with_type Nat Bool uid key
      (Prover.World.World.allocate_id world id)).1 =
      (Dynamic_field.has_with_type Nat Bool uid key world).1 := by
  simp

example (uid : Object.UID) (key : Nat) (ctx : Tx_context.TxContext)
    (world : PlainWorld) :
    (Dynamic_field.has_with_type Nat Bool uid key (Object.new ctx world).2.2).1 =
      (Dynamic_field.has_with_type Nat Bool uid key world).1 := by
  simp

example (uid : Object.UID) (key value : Nat) (world : PlainWorld) :
    (Dynamic_field.has Nat uid key
      (Dynamic_field.set Nat Nat uid key value world)).1 = true := by
  simp only [move_effect]

example (uid : Object.UID) (key value : Nat) (world : PlainWorld) :
    (Dynamic_field.borrow Nat Nat uid key
      (Dynamic_field.set Nat Nat uid key value world)).1 = value := by
  simp only [move_effect]

example (updated queried : Object.UID) (updatedKey queryKey value : Nat)
    (world : PlainWorld)
    (h_ne : Dynamic_field.uidKey queried ≠ Dynamic_field.uidKey updated) :
    (Dynamic_field.has Nat queried queryKey
      (Dynamic_field.set Nat Nat updated updatedKey value world)).1 =
      (Dynamic_field.has Nat queried queryKey world).1 := by
  exact dynamic_field_has_set_uid_ne updated queried updatedKey queryKey value world h_ne

example (uid : Object.UID) (key : Nat) (world : PlainWorld) :
    (Dynamic_field.remove Nat Nat uid key world).1 =
      (Dynamic_field.borrow Nat Nat uid key world).1 := by
  simp only [move_effect]

example (uid : Object.UID) (key : Nat) (world : PlainWorld) :
    (Dynamic_field.has Nat uid key
      (Dynamic_field.remove Nat Nat uid key world).2).1 = false := by
  simp only [move_effect]

example (uid : Object.UID) (key : Nat) (bag : Bag.Bag TestCode)
    (world : BagWorld) :
    Dynamic_field.store_bag_add.aborts
        Nat (Bag.Bag TestCode) uid key bag world =
      ((Dynamic_field.store_bag_has Nat uid key world).1 ||
        (Dynamic_field.has Nat uid key world).1) := by
  simp only [move_effect]

example (uid : Object.UID) (key bagKey : Nat) (bag : Bag.Bag TestCode)
    (world : BagWorld) :
    Bag.borrow Nat Nat
        (Dynamic_field.store_bag_borrow Nat (Bag.Bag TestCode) uid key
          (Dynamic_field.store_bag_set Nat (Bag.Bag TestCode) uid key bag world)).1
        bagKey =
      Bag.borrow Nat Nat bag bagKey := by
  simp only [move_effect]

-- ---------------------------------------------------------------------------
-- Allocation frame: the `allocate_id` trio and the composition it enables.
--
-- All closed by bare `simp`, never `rfl` / `exact`. That is the property under
-- test: the statements are true by `rfl`, so a `rfl` proof here would pass
-- with the lemmas deleted, moved to an unimported module, or stripped of
-- `@[simp]` -- which is exactly the failure mode the allocation-frame pack was
-- shipped to fix (the same facts sat proven-but-unreachable in
-- `Sui/WorldFrameLemmas.lean` while four client repos hand-rolled them).
-- What has to hold is DEFAULT-SIMP-SET MEMBERSHIP from a module clients
-- import.
-- ---------------------------------------------------------------------------

example (uid : Object.UID) (key : Nat) (world : PlainWorld) (id : Nat) :
    (Dynamic_field.has Nat uid key
      (Prover.World.World.allocate_id world id)).1 =
      (Dynamic_field.has Nat uid key world).1 := by
  simp

example (uid : Object.UID) (key value : Nat) (world : PlainWorld) (id : Nat) :
    Dynamic_field.add.aborts Nat Nat uid key value
        (Prover.World.World.allocate_id world id) =
      Dynamic_field.add.aborts Nat Nat uid key value world := by
  simp

example (uid : Object.UID) (key : Nat) (world : PlainWorld) (id : Nat) :
    (Dynamic_field.borrow Nat Nat uid key
      (Prover.World.World.allocate_id world id)).1 =
      (Dynamic_field.borrow Nat Nat uid key world).1 := by
  simp

-- The composition the pack exists to enable, and which
-- `table_native_lemmas.rs` cannot reach: a uid minted from `world`, the field
-- added at a LATER world that allocation has since moved on from. Freshness
-- still comes from `Object.new_uid_validForNewId_eq_true`; the frame is what
-- carries it across the hop.
example (ctx : Tx_context.TxContext) (key value : Nat) (world : PlainWorld)
    (id : Nat) :
    Dynamic_field.add.aborts Nat Nat (Object.new ctx world).1 key value
        (Prover.World.World.allocate_id (Object.new ctx world).2.2 id) = false := by
  simp
"#;
    let snippet = tmp.path().join("DynamicFieldEffectLemmasTest.lean");
    std::fs::write(&snippet, source).expect("write Lean snippet");

    let build = Command::new("lake")
        .arg("build")
        .arg("Sui.Dynamic_fieldNatives")
        .current_dir(tmp.path())
        .output()
        .expect("spawn lake build");
    assert!(
        build.status.success(),
        "Sui.Dynamic_fieldNatives failed to build:\nSTDOUT:\n{}\nSTDERR:\n{}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr),
    );

    let check = Command::new("lake")
        .arg("env")
        .arg("lean")
        .arg(snippet.file_name().unwrap())
        .current_dir(tmp.path())
        .output()
        .expect("spawn Lean");
    assert!(
        check.status.success(),
        "generic Dynamic Field effect snippet failed:\nSTDOUT:\n{}\nSTDERR:\n{}",
        String::from_utf8_lossy(&check.stdout),
        String::from_utf8_lossy(&check.stderr),
    );
}
