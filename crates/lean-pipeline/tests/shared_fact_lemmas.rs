//! Consumption test for the shared shipped-type fact lemmas promoted out of
//! the client overlays (`ListFacts`, `BoundedNatFacts`, `MoveVectorFacts`,
//! `BagFacts`, `TableEffects.contains_set`, `DynamicFieldEffects`).
//!
//! Two things are asserted, both of which a plain `lake build` of the lemma
//! tree would miss:
//!
//! 1. Every promoted lemma is USABLE from a downstream module in the shapes a
//!    client proof actually presents (hypothesis-driven `rw`/`simp` steps,
//!    not just `exact <name> <args>`).
//! 2. Every promoted lemma is kernel-proven: `#print axioms` must not mention
//!    `sorryAx` nor any `native_decide` axiom
//!    (`<decl>._native.native_decide.ax_N_M` on Lean 4.32).
//!
//! The file also re-declares, as `private theorem ... : True`, the exact
//! helper names the client overlays picked for these same facts. Those
//! declarations only elaborate because every promoted lemma lives inside a
//! namespace -- a root-namespace addition would collide and break the module,
//! which is the failure this guards against
//! (see `plans/lean-pipeline/shared-proof-infra.md`).

use std::process::Command;

use lean_pipeline::ir::Program;
use lean_pipeline::render::{loop_termination::LoopMode, render_program_to_dir};

const CONSUMER_SOURCE: &str = r#"
import Prelude.Helpers
import MoveStdlib.MoveVectorNatives
import Sui.TableNatives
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

-- ListFacts ------------------------------------------------------------

example (xs : List Nat) (keep : Nat → Bool) :
    (xs.filter (fun x => !(keep x && !keep x))).any keep = xs.any keep := by
  apply ListFacts.any_filter_not_of_disjoint
  intro x h
  simp at h

example (xs : List Nat) (drop : Nat → Bool) (read : Nat → Option Bool)
    (h : ∀ x, drop x = true → read x = none) :
    List.findSome? read (xs.filter (fun x => !drop x)) =
      List.findSome? read xs :=
  ListFacts.findSome?_filter_not_of_removed_none drop read xs h

example (xs : List Nat) (keep : Nat → Bool) (read : Nat → Option Bool)
    (h : ∀ x, keep x = false → read x = none) :
    (xs.filter keep).findSome? read = xs.findSome? read :=
  ListFacts.findSome?_filter_of_dropped_none xs keep read h

example (xs : List Nat) (i : Nat) (h : i < xs.length) :
    (xs.map (fun n => n + 1)).getD i default = xs.getD i default + 1 :=
  ListFacts.getD_map_of_lt _ xs i h

-- BoundedNatFacts ------------------------------------------------------

example (a b : BoundedNat (2^64))
    (h : BoundedNat.add_aborts a b = false) :
    (BoundedNat.add a b).val < 2^64 := by
  rw [BoundedNatFacts.add_val_of_add_aborts_false a b h]
  have := (bn_add_aborts_eq_false_iff a b).mp h
  omega

example (idx count : BoundedNat (2^64))
    (h : BoundedNat.lt idx count = true) :
    BoundedNat.add_aborts idx (1 : BoundedNat (2^64)) = false :=
  BoundedNatFacts.add_one_aborts_of_lt idx count h

example (idx count : BoundedNat (2^64))
    (h : BoundedNat.lt idx count = true) :
    (BoundedNat.add idx (1 : BoundedNat (2^64))).val ≤ count.val := by
  rw [BoundedNatFacts.add_one_val_of_lt idx count h]
  have := (bn_lt_iff idx count).mp h
  omega

example (value : BoundedNat (2^64))
    (h : value.val < 18446744073709551615) :
    BoundedNat.add_aborts value (1 : BoundedNat (2^64)) = false :=
  BoundedNatFacts.add_one_aborts_of_lt_max value h

example (value : BoundedNat (2^64))
    (h : value.val < 18446744073709551615) :
    (BoundedNat.add value (1 : BoundedNat (2^64))).val =
      value.val + 1 :=
  BoundedNatFacts.add_one_val_of_lt_max value h

example (a : BoundedNat (2^64)) (k : BoundedNat (2^8)) :
    BoundedNat.shl_bounded_aborts (BoundedNat.convert a : BoundedNat (2^256)) k
      = false :=
  BoundedNatFacts.shl_bounded_aborts_u256_u8_eq_false _ k

-- The generic form: the shift amount's BOUND must fit the shiftee's bit width.
-- (`2^8` shift amounts only fit `2^256`; a `u8` shift of a `u16` really can
-- abort, so there is no such instance at narrower widths.)
example (a : BoundedNat (2^16)) (k : BoundedNat 16) :
    BoundedNat.shl_bounded_aborts a k = false :=
  BoundedNatFacts.shl_bounded_aborts_eq_false_of_bound_le a k (by decide)

example (a : BoundedNat (2^64)) :
    ((BoundedNat.convert (BoundedNat.convert a : BoundedNat (2^128))
      : BoundedNat (2^256))).val = a.val := by
  rw [BoundedNatFacts.convert_val_u128_u256,
    BoundedNatFacts.convert_val_u64_u128]

-- MoveVectorFacts ------------------------------------------------------

example {α : Type} [BEq α] [Inhabited α] (xs : List α)
    (idx : BoundedNat (2^64))
    (h : BoundedNat.lt idx (MoveVector.length α xs) = true) :
    MoveVector.borrow.aborts α xs idx = false :=
  MoveVectorFacts.borrow_aborts_eq_false_of_lt_length xs idx h

example {α : Type} [BEq α] [Inhabited α] (xs : List α)
    (idx : BoundedNat (2^64))
    (h : BoundedNat.lt idx (MoveVector.length α xs) = true) :
    BoundedNat.add_aborts idx (1 : BoundedNat (2^64)) = false :=
  MoveVectorFacts.add_one_aborts_eq_false_of_lt_length xs idx h

-- A walk step: bump the index, stay inside the vector's length bound.
example {α : Type} [BEq α] [Inhabited α] (xs : List α)
    (idx : BoundedNat (2^64))
    (h : BoundedNat.lt idx (MoveVector.length α xs) = true) :
    (BoundedNat.add idx (1 : BoundedNat (2^64))).val ≤ xs.length := by
  rw [MoveVectorFacts.add_one_val_of_lt_length xs idx h]
  have := (MoveVectorFacts.lt_length_iff xs idx).mp h
  omega

-- TableEffects ---------------------------------------------------------

-- The whole point of the unconditional form: no `key ≠ updated` hypothesis.
example {K V : Type} [BEq K] [LawfulBEq K] [Inhabited V]
    (table : Table.Table K V) (updated key : K) (value : V)
    (h : Table.contains K V table key = true) :
    Table.contains K V (Table.set K V table updated value) key = true := by
  rw [TableEffects.contains_set, h]

-- BagFacts -------------------------------------------------------------

-- Cited generically, exactly as the df frame proofs cite it: the packed entry
-- is built from the ambient `HasCode` instances.
example {U K V : Type} [Universe U] [hkc : HasCode U K] [hvc : HasCode U V]
    [DecidableEq K] (key : K) (value : V) :
    Bag.Entry.keyMatches
      { kc := hkc.code, k := hkc.proof.symm ▸ key,
        vc := hvc.code, v := hvc.proof.symm ▸ value } key = true :=
  BagFacts.keyMatches_pack key value

example (entry : Bag.Entry TestCode) (left right : Nat) (h : left ≠ right)
    (hl : Bag.Entry.keyMatches entry left = true) :
    Bag.Entry.keyMatches entry right = false :=
  BagFacts.keyMatches_eq_false_of_ne entry left right h hl

-- DynamicFieldEffects --------------------------------------------------

example (readUid writeUid : Object.UID) (readKey writeKey : Nat)
    (value : Bool) (world : PlainWorld) (h : readKey ≠ writeKey)
    (h_present : (Dynamic_field.has Nat readUid readKey world).1 = true) :
    (Dynamic_field.has Nat readUid readKey
      (Dynamic_field.set Nat Bool writeUid writeKey value world)).1 = true := by
  rw [DynamicFieldEffects.has_set_key_ne (V := Bool) readUid writeUid readKey
    writeKey value world h, h_present]

example (readUid writeUid : Object.UID) (readKey writeKey : Nat)
    (value : Bool) (world : PlainWorld) (h : readKey ≠ writeKey) :
    (Dynamic_field.borrow Nat Nat readUid readKey
      (Dynamic_field.set Nat Bool writeUid writeKey value world)).1 =
      (Dynamic_field.borrow Nat Nat readUid readKey world).1 :=
  DynamicFieldEffects.borrow_set_key_ne (WriteV := Bool) readUid writeUid
    readKey writeKey value world h

example (uid : Object.UID) (key : Nat) (ctx : Tx_context.TxContext)
    (world : PlainWorld) :
    (Dynamic_field.borrow Nat Bool uid key
      (Object.new ctx world).2.2).1 =
      (Dynamic_field.borrow Nat Bool uid key world).1 :=
  DynamicFieldEffects.borrow_object_new uid key ctx world

example (uid : Object.UID) (key : Nat) (world : PlainWorld) (id : Nat)
    (recipient : Address) (obj : Unit) :
    (Dynamic_field.has Nat uid key
      (Prover.World.World.transfer_to world id recipient obj)).1 =
      (Dynamic_field.has Nat uid key world).1 :=
  DynamicFieldEffects.has_transfer_to uid key world id recipient obj

example (uid : Object.UID) (key : Nat) (world : PlainWorld) (id : Nat)
    (recipient : Address) (obj : Unit) :
    (Dynamic_field.borrow Nat Bool uid key
      (Prover.World.World.transfer_to world id recipient obj)).1 =
      (Dynamic_field.borrow Nat Bool uid key world).1 :=
  DynamicFieldEffects.borrow_transfer_to uid key world id recipient obj

example (uid : Object.UID) (key : Nat) (value : Bool) (world : PlainWorld) :
    (Dynamic_field.borrow Nat Bool uid key
      (Dynamic_field.add Nat Bool uid key value world)).1 = value :=
  DynamicFieldEffects.borrow_add_same uid key value world

example (uid : Object.UID) (key : Nat) (value : Bool) (world : PlainWorld) :
    Dynamic_field.borrow.aborts Nat Bool uid key
      (Dynamic_field.add Nat Bool uid key value world) = false :=
  DynamicFieldEffects.borrow_aborts_add_same_eq_false uid key value world

-- A two-write frame chain, the shape client df proofs actually present.
example (uid otherUid : Object.UID) (key otherKey : Nat) (value : Bool)
    (ctx : Tx_context.TxContext) (world : PlainWorld)
    (h : key ≠ otherKey) :
    (Dynamic_field.borrow Nat Bool uid key
      (Dynamic_field.set Nat Bool otherUid otherKey value
        (Object.new ctx world).2.2)).1 =
      (Dynamic_field.borrow Nat Bool uid key world).1 := by
  rw [DynamicFieldEffects.borrow_set_key_ne (WriteV := Bool) uid otherUid key
    otherKey value _ h, DynamicFieldEffects.borrow_object_new]

-- Namespace guard: these are the names the client overlays gave the SAME
-- facts. They elaborate only because every promoted lemma above is
-- namespaced; a root-namespace promotion would make each of these a
-- "non-private declaration has already been declared" error.
private theorem addOneValOfLt : True := trivial
private theorem bounded_ge_true_iff : True := trivial
private theorem u64_add_one_val_of_lt_max : True := trivial
private theorem u64_add_one_noabort_of_lt_max : True := trivial
private theorem u256_one_shl_noabort : True := trivial
private theorem table_contains_set_preserved : True := trivial
private theorem entry_key_matches_new : True := trivial
private theorem entry_key_matches_ne : True := trivial
private theorem dynamic_field_borrow_set_ne : True := trivial
private theorem dynamic_field_has_set_ne : True := trivial
private theorem list_any_filter_not_eq_of_disjoint : True := trivial
private theorem list_findSome_filter_not_eq_of_removed_none : True := trivial
private theorem pool_list_getD_map_of_lt : True := trivial
"#;

const AXIOM_SOURCE: &str = r#"
import Prelude.Helpers
import MoveStdlib.MoveVectorNatives
import Sui.TableNatives
import Sui.Dynamic_fieldNatives

#print axioms ListFacts.any_filter_not_of_disjoint
#print axioms ListFacts.findSome?_filter_not_of_removed_none
#print axioms ListFacts.findSome?_filter_of_dropped_none
#print axioms ListFacts.getD_map_of_lt
#print axioms BoundedNatFacts.add_val_of_add_aborts_false
#print axioms BoundedNatFacts.add_one_aborts_of_lt
#print axioms BoundedNatFacts.add_one_val_of_lt
#print axioms BoundedNatFacts.add_one_aborts_of_lt_max
#print axioms BoundedNatFacts.add_one_val_of_lt_max
#print axioms BoundedNatFacts.shl_bounded_aborts_eq_false_of_bound_le
#print axioms BoundedNatFacts.shl_bounded_aborts_u256_u8_eq_false
#print axioms BoundedNatFacts.convert_val_u64_u128
#print axioms BoundedNatFacts.convert_val_u128_u256
#print axioms MoveVectorFacts.lt_length_iff
#print axioms MoveVectorFacts.borrow_aborts_eq_false_of_lt_length
#print axioms MoveVectorFacts.add_one_aborts_eq_false_of_lt_length
#print axioms MoveVectorFacts.add_one_val_of_lt_length
#print axioms TableEffects.contains_set
#print axioms BagFacts.keyMatches_pack
#print axioms BagFacts.keyMatches_eq_false_of_ne
#print axioms DynamicFieldEffects.has_set_key_ne
#print axioms DynamicFieldEffects.borrow_set_key_ne
#print axioms DynamicFieldEffects.borrow_object_new
#print axioms DynamicFieldEffects.has_transfer_to
#print axioms DynamicFieldEffects.borrow_transfer_to
#print axioms DynamicFieldEffects.borrow_add_same
#print axioms DynamicFieldEffects.borrow_aborts_add_same_eq_false
"#;

#[test]
fn shared_fact_lemmas_are_consumable_and_kernel_proven() {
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
    // `Sui.Dynamic_fieldNatives` imports the GENERATED `MoveStdlib.MoveOption`;
    // an empty program renders no such module, so stand one in (same trick as
    // `dynamic_field_effect_lemmas.rs`).
    std::fs::write(
        tmp.path().join("MoveStdlib/MoveOption.lean"),
        "namespace MoveOption\nend MoveOption\n",
    )
    .expect("write generated MoveOption stand-in");

    let build = Command::new("lake")
        .arg("build")
        .arg("Prelude.Helpers")
        .arg("MoveStdlib.MoveVectorNatives")
        .arg("Sui.TableNatives")
        .arg("Sui.Dynamic_fieldNatives")
        .current_dir(tmp.path())
        .output()
        .expect("spawn lake build");
    assert!(
        build.status.success(),
        "shared-fact lemma libraries failed to build:\nSTDOUT:\n{}\nSTDERR:\n{}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr),
    );

    let consumer = tmp.path().join("SharedFactLemmasTest.lean");
    std::fs::write(&consumer, CONSUMER_SOURCE).expect("write consumer snippet");
    let check = Command::new("lake")
        .arg("env")
        .arg("lean")
        .arg(consumer.file_name().unwrap())
        .current_dir(tmp.path())
        .output()
        .expect("spawn Lean");
    assert!(
        check.status.success(),
        "shared-fact lemma consumer snippet failed:\nSTDOUT:\n{}\nSTDERR:\n{}",
        String::from_utf8_lossy(&check.stdout),
        String::from_utf8_lossy(&check.stderr),
    );

    let axioms_file = tmp.path().join("SharedFactLemmasAxioms.lean");
    std::fs::write(&axioms_file, AXIOM_SOURCE).expect("write axiom snippet");
    let axioms = Command::new("lake")
        .arg("env")
        .arg("lean")
        .arg(axioms_file.file_name().unwrap())
        .current_dir(tmp.path())
        .output()
        .expect("spawn Lean");
    assert!(
        axioms.status.success(),
        "shared-fact lemma axiom snippet failed:\nSTDOUT:\n{}\nSTDERR:\n{}",
        String::from_utf8_lossy(&axioms.stdout),
        String::from_utf8_lossy(&axioms.stderr),
    );
    let report = String::from_utf8_lossy(&axioms.stdout).into_owned();
    let printed = report
        .lines()
        .filter(|line| line.contains("depends on axioms"))
        .count();
    let expected = AXIOM_SOURCE
        .lines()
        .filter(|line| line.starts_with("#print axioms "))
        .count();
    assert_eq!(
        printed, expected,
        "expected one axiom report per promoted lemma, got:\n{report}"
    );
    assert!(
        !report.contains("sorryAx"),
        "a promoted shared-fact lemma depends on sorryAx:\n{report}"
    );
    assert!(
        !report.contains("_native.native_decide.ax_"),
        "a promoted shared-fact lemma depends on a native_decide axiom:\n{report}"
    );
    assert!(
        !report.contains("Lean.ofReduceBool"),
        "a promoted shared-fact lemma depends on Lean.ofReduceBool:\n{report}"
    );
}
