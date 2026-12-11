use std::process::Command;

use lean_pipeline::ir::Program;
use lean_pipeline::render::{loop_termination::LoopMode, render_program_to_dir};

/// Datatype-invariant kit for `sui::vec_set` / `sui::vec_map`.
///
/// `VecSet`/`VecMap` are modeled as plain structural records over `List`, so
/// the model admits duplicate entries that no real execution can produce --
/// uniqueness is enforced off-model by the defining module's API plus Move's
/// field encapsulation. `Vec_{set,map}Natives.lean` name that invariant as
/// `Inv` and discharge establishment + preservation for every writer; this
/// test is what keeps the kit honest.
///
/// It pins three separate things, and each has been a real failure mode:
///
/// 1. **The theorems exist and elaborate.** Before this test NOTHING in the
///    Rust suite elaborated either file -- the only path that compiled them
///    was the nightly client-corpus sweep (`run_new_pipeline.py --phases all`),
///    so a broken proof in the shipped model surfaced a day late, as a client
///    build failure.
/// 2. **The axiom footprint stays clean.** The kit must rest on Lean core plus
///    the pre-existing documented model bounds only. A `sorryAx` here would
///    silently contaminate every client proof citing an `Inv` lemma.
/// 3. **`Inv` is never assumed as an axiom.** A blanket
///    `axiom inv_universal : forall m, Inv m` is INCONSISTENT over a
///    structural model -- the structure constructor is total, so a
///    two-identical-entries literal refutes it -- and the two refutations
///    below are the executable form of that argument. If someone later
///    "simplifies" the design by axiomatizing well-formedness, these fail.
///
/// See `plans/lean-pipeline/container-datatype-invariants.md`.
#[test]
fn container_datatype_invariant_lemmas_compile() {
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

    // Both natives files import GENERATED MoveStdlib modules that a
    // `Program::default()` render does not emit. Same stand-in device as
    // `dynamic_field_effect_lemmas.rs`, except these two are USED (not merely
    // imported), so the stand-ins carry the real shapes: `Vec_setNatives`
    // reaches `MoveVector.list_length_bounded*` (which live in the natives
    // model, hence the re-export) and `Vec_mapNatives.try_get` builds a
    // `MoveOption` structure literal.
    std::fs::write(
        tmp.path().join("MoveStdlib/MoveVector.lean"),
        "import MoveStdlib.MoveVectorNatives\n",
    )
    .expect("write generated MoveVector stand-in");
    std::fs::write(
        tmp.path().join("MoveStdlib/MoveOption.lean"),
        "import Prelude.BoundedNat\n\
         namespace MoveOption\n\
         structure MoveOption (tv0 : Type) where\n  \
           vec : List tv0\n\
         deriving DecidableEq\n\
         instance [Inhabited tv0] : Inhabited (MoveOption tv0) where default := \u{27e8}default\u{27e9}\n\
         end MoveOption\n",
    )
    .expect("write generated MoveOption stand-in");

    let source = r#"
import Sui.Vec_setNatives
import Sui.Vec_mapNatives

-- === 1. Every kit declaration exists at the stated shape. ===
-- Citing each theorem as a proof term is the file's existence test: a rename,
-- a deletion or a hypothesis change is a Lean elaboration error here.

-- Establishment.
example (K V : Type) [Inhabited K] [Inhabited V] :
    Vec_map.Inv K V (Vec_map.empty K V) :=
  Vec_map.vec_map_inv_empty K V

example (K : Type) : Vec_set.Inv K (Vec_set.empty K) :=
  Vec_set.vec_set_inv_empty K

example (K : Type) (k : K) : Vec_set.Inv K (Vec_set.singleton K k) :=
  Vec_set.vec_set_inv_singleton K k

example (K : Type) (ks : List K) (h : ks.Nodup) :
    Vec_set.Inv K (Vec_set.from_keys K ks) :=
  Vec_set.vec_set_inv_from_keys K ks h

-- Preservation. `Vec_map.insert` is UNCONDITIONAL (the model filters the key
-- out before appending); `Vec_set.insert` appends blindly -- faithful to
-- `vec_set.move`, which aborts rather than replacing -- so its preservation is
-- conditioned on its own abort face.
example (K V : Type) [BEq K] [LawfulBEq K] [Inhabited V]
    (m : Vec_map.VecMap K V) (k : K) (v : V) (h : Vec_map.Inv K V m) :
    Vec_map.Inv K V (Vec_map.insert K V m k v) :=
  Vec_map.vec_map_inv_insert K V m k v h

example (K V : Type) [BEq K] [Inhabited V]
    (m : Vec_map.VecMap K V) (k : K) (v : V) (h : Vec_map.Inv K V m) :
    Vec_map.Inv K V (Vec_map.set K V m k v) :=
  Vec_map.vec_map_inv_set K V m k v h

example (K V : Type) [BEq K] [Inhabited K] [Inhabited V]
    (m : Vec_map.VecMap K V) (k : K) (h : Vec_map.Inv K V m) :
    Vec_map.Inv K V (Vec_map.remove K V m k).2.2 :=
  Vec_map.vec_map_inv_remove K V m k h

example (K V : Type) [BEq K] [Inhabited K] [Inhabited V]
    (m : Vec_map.VecMap K V) (h : Vec_map.Inv K V m) :
    Vec_map.Inv K V (Vec_map.pop K V m).2.2 :=
  Vec_map.vec_map_inv_pop K V m h

example (K : Type) [BEq K] [LawfulBEq K] (s : Vec_set.VecSet K) (k : K)
    (h : Vec_set.Inv K s) (hno : Vec_set.insert.aborts K s k = false) :
    Vec_set.Inv K (Vec_set.insert K s k) :=
  Vec_set.vec_set_inv_insert_of_no_abort K s k h hno

example (K : Type) [BEq K] [LawfulBEq K] (s : Vec_set.VecSet K) (k : K)
    (h : Vec_set.Inv K s) (hc : Vec_set.contains K s k = false) :
    Vec_set.Inv K (Vec_set.insert K s k) :=
  Vec_set.vec_set_inv_insert_of_not_contains K s k h hc

example (K : Type) [BEq K] [LawfulBEq K] (s : Vec_set.VecSet K) (k : K)
    (h : Vec_set.Inv K s) (hc : Vec_set.contains K s k = false) :
    Vec_set.Inv K (Vec_set.insert_pure K s k) :=
  Vec_set.vec_set_inv_insert_pure_of_not_contains K s k h hc

example (K : Type) [BEq K] (s : Vec_set.VecSet K) (k : K)
    (h : Vec_set.Inv K s) :
    Vec_set.Inv K (Vec_set.remove K s k) :=
  Vec_set.vec_set_inv_remove K s k h

-- The payoff: EXACT size arithmetic. Without `Inv` the model's `remove`
-- filters every match, so only the `le` / `lt` rows above are available.
example (K V : Type) [BEq K] [LawfulBEq K] [Inhabited K] [Inhabited V]
    (m : Vec_map.VecMap K V) (k : K)
    (h : Vec_map.Inv K V m) (hc : Vec_map.contains K V m k = true) :
    Vec_map.size K V (Vec_map.remove K V m k).2.2
      = BoundedNat.sub (Vec_map.size K V m) (1 : BoundedNat (2^64)) :=
  Vec_map.vec_map_size_remove_of_contains K V m k h hc

example (K : Type) [BEq K] [LawfulBEq K] (s : Vec_set.VecSet K) (k : K)
    (h : Vec_set.Inv K s) (hc : Vec_set.contains K s k = true) :
    Vec_set.size K (Vec_set.remove K s k)
      = BoundedNat.sub (Vec_set.size K s) (1 : BoundedNat (2^64)) :=
  Vec_set.vec_set_size_remove_of_contains K s k h hc

-- === 2. The `*_key_is_unique` migration, worked. ===
-- cetus `config::fee_tier_key_is_unique(m, k)` is
--   contains(m,k) && size(remove(m,k)) == size(m) - 1
-- Its second conjunct -- the entire reason the helper predicate exists -- is
-- now a one-line consequence of `Inv` + `contains`, with no helper and no
-- bespoke rewrite. This is the shape `delete_fee_tier_correct` consumes.
example (K V : Type) [BEq K] [LawfulBEq K] [Inhabited K] [Inhabited V]
    (m : Vec_map.VecMap K V) (k : K)
    (h_inv : Vec_map.Inv K V m)
    (h_contains : Vec_map.contains K V m k = true) :
    BoundedNat.eq
        (Vec_map.size K V (Vec_map.remove K V m k).2.2)
        (BoundedNat.sub (Vec_map.size K V m) (1 : BoundedNat (2^64))) = true := by
  rw [Vec_map.vec_map_size_remove_of_contains K V m k h_inv h_contains]
  simp [BoundedNat.eq]

-- === 3. `Inv` is a HYPOTHESIS, never an axiom. ===
-- A blanket well-formedness axiom over a structural model proves `False`: the
-- structure constructor is total, so a duplicate-carrying literal is a
-- well-typed closed term at which the invariant is decidably false. For
-- `VecSet` the violating term is not even hand-written -- `Vec_set.insert s k`
-- IS one whenever `contains s k`, and the generator emits that value face
-- alongside its abort guard.
example : ¬ (∀ (m : Vec_map.VecMap Nat Nat), Vec_map.Inv Nat Nat m) := by
  intro h
  have := h ⟨[{ key := 0, value := 0 }, { key := 0, value := 0 }]⟩
  simp [Vec_map.Inv, Vec_map.keys] at this

example : ¬ (∀ (s : Vec_set.VecSet Nat), Vec_set.Inv Nat s) := by
  intro h
  have := h ⟨[0, 0]⟩
  simp [Vec_set.Inv, Vec_set.keys] at this

-- === 4. Axiom audit. ===
#print axioms Vec_map.vec_map_inv_empty
#print axioms Vec_map.vec_map_inv_insert
#print axioms Vec_map.vec_map_inv_set
#print axioms Vec_map.vec_map_inv_remove
#print axioms Vec_map.vec_map_inv_pop
#print axioms Vec_map.vec_map_size_remove_val_eq_sub_one_of_contains
#print axioms Vec_map.vec_map_size_remove_of_contains
#print axioms Vec_map.vec_map_length_remove_val_eq_sub_one_of_contains
#print axioms Vec_set.vec_set_inv_empty
#print axioms Vec_set.vec_set_inv_singleton
#print axioms Vec_set.vec_set_inv_from_keys
#print axioms Vec_set.vec_set_inv_insert_of_no_abort
#print axioms Vec_set.vec_set_inv_insert_of_not_contains
#print axioms Vec_set.vec_set_inv_insert_pure_of_not_contains
#print axioms Vec_set.vec_set_inv_remove
#print axioms Vec_set.vec_set_size_remove_val_eq_sub_one_of_contains
#print axioms Vec_set.vec_set_size_remove_of_contains
#print axioms Vec_set.vec_set_length_remove_val_eq_sub_one_of_contains
"#;

    let snippet = tmp.path().join("ContainerInvariantLemmasTest.lean");
    std::fs::write(&snippet, source).expect("write Lean snippet");

    let build = Command::new("lake")
        .arg("build")
        .arg("Sui.Vec_setNatives")
        .arg("Sui.Vec_mapNatives")
        .current_dir(tmp.path())
        .output()
        .expect("spawn lake build");
    assert!(
        build.status.success(),
        "container natives failed to build:\nSTDOUT:\n{}\nSTDERR:\n{}",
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
        "container invariant snippet failed:\nSTDOUT:\n{}\nSTDERR:\n{}",
        String::from_utf8_lossy(&check.stdout),
        String::from_utf8_lossy(&check.stderr),
    );

    let stdout = String::from_utf8_lossy(&check.stdout).to_string();

    // The audit is only meaningful if it actually ran: one report per
    // `#print axioms` line, or the assertions below are vacuous.
    let expected_reports = source.matches("#print axioms").count();
    let actual_reports = stdout.matches("depends on axioms").count()
        + stdout.matches("does not depend on any axioms").count();
    assert_eq!(
        actual_reports, expected_reports,
        "axiom audit did not report on every declaration:\n{stdout}"
    );

    // The kit rests on Lean core (`propext` / `Quot.sound`) plus the
    // pre-existing documented model bounds it reaches through `size`
    // (`MoveVector.list_length_bounded_pred`, `BoundedNat_bound_zero_absurd`).
    // The forbidden set is what `shared_fact_lemmas.rs` forbids: a `sorry`
    // anywhere in the kit, or a kernel-reduction escape hatch. A `sorryAx`
    // here would silently contaminate every client proof citing an `Inv`
    // lemma, and the audit would still show the obligation "proven".
    for forbidden in ["sorryAx", "_native.native_decide.ax_", "Lean.ofReduceBool"] {
        assert!(
            !stdout.contains(forbidden),
            "container invariant kit depends on `{forbidden}`:\n{stdout}"
        );
    }
}
