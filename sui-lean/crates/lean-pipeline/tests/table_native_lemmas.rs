use std::process::Command;

use lean_pipeline::ir::{MutLevel, Program};
use lean_pipeline::render::{loop_termination::LoopMode, render_program_to_dir};
use lean_pipeline::stage_02_ir_cfg::native_effects;

/// A Move collection constructor that allocates an object identity.
///
/// These four are the only natives whose effect classification changed
/// from pure to world-writing when collection identity was modeled
/// (`table::new` and friends allocate a `UID` via `Object.new`, and
/// identity freshness is a World effect). That classification is what
/// makes stage 4 append `world` to every emitted call and a third slot to
/// every destructure, so the shipped Lean model has to declare the
/// matching arity. When the two halves disagree the failure is a wall of
///
///   error: <Module>.lean:<line>: Function expected at
///     Table.new K V ctx.val
///   but this term has type
///     Table.Table K V x Tx_context.TxContext
///   Note: Expected a function because this term is being applied to the
///   argument world
///
/// out of the render-time `native-model classification` Lean query, i.e.
/// generation fails outright for every table-using client. The Lean
/// `example`s that pin each shape are built from `native_effects`
/// (`collection_constructor_contract_snippet`), so a change on either side
/// must be made on both to keep this test green.
struct CollectionConstructor {
    /// `Sui::<module>::new`.
    module: &'static str,
    /// The Lean call head the renderer emits, universe pin included.
    call: &'static str,
    /// The Lean call head of the `.aborts` companion. Stage 4 gives it
    /// the world PARAM only (it reads world, never returns it).
    aborts_call: &'static str,
    /// Lean type of the constructed value.
    value_ty: &'static str,
}

const COLLECTION_CONSTRUCTORS: &[CollectionConstructor] = &[
    CollectionConstructor {
        module: "table",
        call: "Table.new Nat Bool",
        aborts_call: "Table.new.aborts Nat Bool",
        value_ty: "Table.Table Nat Bool",
    },
    CollectionConstructor {
        module: "object_table",
        call: "Object_table.new Nat Bool",
        aborts_call: "Object_table.new.aborts Nat Bool",
        value_ty: "Object_table.ObjectTable Nat Bool",
    },
    CollectionConstructor {
        module: "bag",
        call: "Bag.new (U := U)",
        aborts_call: "Bag.new.aborts (U := U)",
        value_ty: "Bag.Bag U",
    },
    CollectionConstructor {
        module: "object_bag",
        call: "Object_bag.new (U := U)",
        aborts_call: "Object_bag.new.aborts (U := U)",
        value_ty: "Object_bag.ObjectBag U",
    },
];

/// Build the Lean half of the world-threading contract from the Rust
/// half. Each constructor contributes two `example`s pinned to the exact
/// shape stage 4 emits for it: the value/ctx/world destructure of the
/// constructor, and the `.aborts` companion application.
fn collection_constructor_contract_snippet() -> String {
    let mut out =
        String::from("\n-- Generated from `native_effects` -- see `CollectionConstructor`.\n");
    for ctor in COLLECTION_CONSTRUCTORS {
        let effects = native_effects("Sui", ctor.module, "new");
        // A world-writing native is necessarily GlobalMut: `is_world_callee`
        // gates signature augmentation on the mutation level, not on
        // `world_writes`, so a `world_writes` native that is not GlobalMut
        // would never get its `world` parameter and every call site would
        // pass one anyway.
        assert_eq!(
            effects.world_writes,
            effects.mutation == MutLevel::GlobalMut,
            "Sui::{}::new: world_writes and GlobalMut must agree -- stage 4 \
             threads world off the mutation level",
            ctor.module,
        );
        out.push_str(&format!(
            "\n-- Sui::{}::new (world_writes = {})\n",
            ctor.module, effects.world_writes,
        ));
        if effects.world_writes {
            out.push_str(&format!(
                "example {{U : Type}} [Universe U] (ctx : Tx_context.TxContext)\n    \
                 (world : TableNewWorld) :\n    \
                 {value_ty} × Tx_context.TxContext × TableNewWorld :=\n  \
                 let (value, ctx_after, world_after) := {call} ctx world\n  \
                 (value, ctx_after, world_after)\n\n\
                 example {{U : Type}} [Universe U] (ctx : Tx_context.TxContext)\n    \
                 (world : TableNewWorld) : Bool :=\n  \
                 {aborts_call} ctx world\n\n\
                 -- Allocation-frame pack: the constructor allocates a UID and\n\
                 -- touches nothing else, so dynamic-field storage survives the\n\
                 -- hop. Closed by bare `simp` ON PURPOSE: the lemma is useless\n\
                 -- to a client unless it is in the DEFAULT simp set, and the\n\
                 -- module that states it is one a client build actually\n\
                 -- imports. `rfl` would pass even if both were false.\n\
                 example {{U : Type}} [Universe U] (ctx : Tx_context.TxContext)\n    \
                 (world : TableNewWorld) :\n    \
                 (({call} ctx world).2.2).df_entries = world.df_entries := by\n  \
                 simp\n",
                value_ty = ctor.value_ty,
                call = ctor.call,
                aborts_call = ctor.aborts_call,
            ));
        } else {
            out.push_str(&format!(
                "example {{U : Type}} [Universe U] (ctx : Tx_context.TxContext) :\n    \
                 {value_ty} × Tx_context.TxContext :=\n  \
                 let (value, ctx_after) := {call} ctx\n  \
                 (value, ctx_after)\n\n\
                 example {{U : Type}} [Universe U] (ctx : Tx_context.TxContext) : Bool :=\n  \
                 {aborts_call} ctx\n",
                value_ty = ctor.value_ty,
                call = ctor.call,
                aborts_call = ctor.aborts_call,
            ));
        }
    }
    out
}

#[test]
fn generic_table_effect_and_frame_lemmas_compile() {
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

    let source = r#"
import Sui.TableNatives
import Sui.BagNatives
import Sui.Object_bagNatives
import Sui.Object_tableNatives

example {K V : Type} [BEq K] [Inhabited V]
    (table : Table.Table K V) (key : K) (value : V) :
    Table.add.aborts K V table key value = Table.contains K V table key :=
  TableEffects.add_aborts_eq_contains K V table key value

example {K V : Type} [BEq K] [Inhabited V]
    (table : Table.Table K V) (key : K) :
    Table.borrow.aborts K V table key = !Table.contains K V table key :=
  TableEffects.borrow_aborts_eq_not_contains K V table key

example {K V : Type} [BEq K] [Inhabited V]
    (table : Table.Table K V) (key : K) :
    Table.borrow_mut.aborts K V table key = !Table.contains K V table key :=
  TableEffects.borrow_mut_aborts_eq_not_contains K V table key

example {K V : Type} [BEq K] [Inhabited V]
    (table : Table.Table K V) (key : K) :
    Table.remove.aborts K V table key = !Table.contains K V table key :=
  TableEffects.remove_aborts_eq_not_contains K V table key

example {K V : Type} [BEq K] [Inhabited V]
    (table : Table.Table K V) (key : K)
    (h_contains : Table.contains K V table key = true) :
    Table.borrow.aborts K V table key = false := by
  simp only [TableEffects.borrow_aborts_eq_not_contains, h_contains, Bool.not_true]

example {K V : Type} [BEq K] [Inhabited V]
    (table : Table.Table K V) (key : K) (value : V)
    (h_not_contains : Table.contains K V table key = false) :
    Table.add.aborts K V table key value = false := by
  simp only [TableEffects.add_aborts_eq_contains, h_not_contains]

example {K V : Type} [BEq K] [LawfulBEq K] [Inhabited V]
    (table : Table.Table K V) (updated key : K) (value : V)
    (h_ne : key ≠ updated) :
    Table.contains K V (Table.set K V table updated value) key =
      Table.contains K V table key :=
  TableEffects.contains_set_ne K V table updated key value h_ne

example {K V : Type} [BEq K] [LawfulBEq K] [Inhabited V]
    (table : Table.Table K V) (updated key : K) (value : V)
    (h_ne : key ≠ updated) :
    Table.borrow K V (Table.set K V table updated value) key =
      Table.borrow K V table key :=
  TableEffects.borrow_set_ne K V table updated key value h_ne

example {K V : Type} [BEq K] [Inhabited V]
    (table : Table.Table K V) (key : K) (value : V) :
    Table.contains K V (Table.set K V table key value) key =
      Table.contains K V table key := by
  simp only [move_effect]

example {K V : Type} [BEq K] [LawfulBEq K] [Inhabited V]
    (table : Table.Table K V) (removed key : K)
    (h_ne : key ≠ removed) :
    Table.borrow K V (Table.remove K V table removed).2 key =
      Table.borrow K V table key := by
  have h_beq : (key == removed) = false := by
    exact Bool.eq_false_iff.mpr (fun h => h_ne (LawfulBEq.eq_of_beq h))
  simp only [move_effect, h_beq, Bool.false_eq_true, if_false]

example {K V : Type} [BEq K] [Inhabited V]
    (table : Table.Table K V) (key : K) :
    (Table.remove K V table key).1 = Table.borrow K V table key := by
  simp only [move_effect]

example :
    let uid : Object.UID := ⟨⟨Address.mk 7⟩, 7⟩
    let table : Table.Table Nat Bool :=
      ⟨uid, ⟨3, by decide⟩, [(3, true), (3, false), (4, true)]⟩
    (Table.spec_keys Nat Bool table ()).1 = [3, 4] := by
  decide

abbrev TableNewWorld := Prover.World.World Unit Unit Unit Unit

example {K V World : Type} [DecidableEq K] [BEq K] [LawfulBEq K] [Inhabited V]
    (table : Table.Table K V) (world : World) (key : K) :
    key ∈ (Table.spec_keys K V table world).1 ↔
      Table.contains K V table key = true :=
  Table.mem_spec_keys_iff_contains table world key

example {K V World : Type} [DecidableEq K] [BEq K] [LawfulBEq K] [Inhabited V]
    (table : Table.Table K V) (world : World) (property : K → Prop) :
    (∀ key, key ∈ (Table.spec_keys K V table world).1 → property key) ↔
      (∀ key, Table.contains K V table key = true → property key) := by
  simp

example {K V World : Type} [DecidableEq K]
    (table : Table.Table K V) (world : World) :
    (Table.spec_keys K V table world).1.Nodup :=
  Table.spec_keys_nodup table world

example {K V World : Type} [DecidableEq K]
    (table : Table.Table K V) (before after : World) :
    (Table.spec_keys K V table before).1 =
      (Table.spec_keys K V table after).1 :=
  Table.spec_keys_fst_world_irrelevant table before after

example {K V World : Type} [DecidableEq K]
    (table : Table.Table K V) (world : World) :
    (Table.spec_keys K V table world).2 = world := by
  exact Table.spec_keys_world_passthrough table world

example {K V World : Type} [DecidableEq K] [BEq K] [LawfulBEq K] [Inhabited V]
    (table : Table.Table K V) (world : World) (added key : K) (value : V) :
    key ∈ (Table.spec_keys K V (Table.add K V table added value) world).1 ↔
      key = added ∨ key ∈ (Table.spec_keys K V table world).1 := by
  simp only [move_effect]

example {K V World : Type} [DecidableEq K] [BEq K] [LawfulBEq K] [Inhabited V]
    (table : Table.Table K V) (world : World) (key : K) (value : V)
    (h_not_contains : Table.contains K V table key = false) :
    (Table.spec_keys K V (Table.add K V table key value) world).1.length =
      (Table.spec_keys K V table world).1.length + 1 := by
  simp only [move_effect, h_not_contains]

example {K V World : Type} [DecidableEq K] [BEq K] [LawfulBEq K] [Inhabited V]
    (table : Table.Table K V) (world : World) (removed key : K) :
    key ∈ (Table.spec_keys K V (Table.remove K V table removed).2 world).1 ↔
      key ≠ removed ∧ key ∈ (Table.spec_keys K V table world).1 := by
  simp only [move_effect]

example {K V World : Type} [DecidableEq K] [BEq K] [LawfulBEq K] [Inhabited V]
    (table : Table.Table K V) (world : World) (key : K)
    (h_contains : Table.contains K V table key = true) :
    (Table.spec_keys K V (Table.remove K V table key).2 world).1.length =
      (Table.spec_keys K V table world).1.length - 1 := by
  simp only [move_effect, h_contains]

example {K V World : Type} [DecidableEq K] [BEq K] [Inhabited V]
    (table : Table.Table K V) (world : World) (key : K) (value : V) :
    (Table.spec_keys K V (Table.set K V table key value) world).1 =
      (Table.spec_keys K V table world).1 := by
  simp only [move_effect]

example {K V World : Type} [DecidableEq K] [BEq K] [Inhabited V]
    (ctx : Tx_context.TxContext) (world : TableNewWorld)
    (observer_world : World) :
    (Table.spec_keys K V (Table.new K V ctx world).1 observer_world).1 = [] := by
  simp

example (ctx : Tx_context.TxContext) (world : TableNewWorld) :
    let first := Table.new Nat Bool ctx world
    let second := Table.new Nat Bool first.2.1 first.2.2
    Object.uid_token first.1.id ≠ Object.uid_token second.1.id := by
  simp only [Table.new]
  exact Object.new_uid_token_ne_new_uid_token_after_new ctx world

example {U : Type} [Universe U] (ctx : Tx_context.TxContext) (world : TableNewWorld) :
    let first := Bag.new (U := U) ctx world
    let second := Bag.new (U := U) first.2.1 first.2.2
    Object.uid_token first.1.id ≠ Object.uid_token second.1.id := by
  simp only [Bag.new]
  exact Object.new_uid_token_ne_new_uid_token_after_new ctx world

example {U : Type} [Universe U] (ctx : Tx_context.TxContext) (world : TableNewWorld) :
    let first := Object_bag.new (U := U) ctx world
    let second := Object_bag.new (U := U) first.2.1 first.2.2
    Object.uid_token first.1.id ≠ Object.uid_token second.1.id := by
  simp only [Object_bag.new]
  exact Object.new_uid_token_ne_new_uid_token_after_new ctx world

example (ctx : Tx_context.TxContext) (world : TableNewWorld) :
    let first := Object_table.new Nat Bool ctx world
    let second := Object_table.new Nat Bool first.2.1 first.2.2
    Object.uid_token first.1.id ≠ Object.uid_token second.1.id := by
  simp only [Object_table.new]
  exact Object.new_uid_token_ne_new_uid_token_after_new ctx world

-- ---------------------------------------------------------------------------
-- Allocation-frame pack: the two rungs every container constructor bottoms
-- out in, and the composition they exist to enable.
--
-- All closed by bare `simp`. That is the property under test: these facts
-- were already PROVEN in `Sui/WorldFrameLemmas.lean`, but that module is
-- imported by nobody, so client overlays never saw them and four client
-- repos hand-rolled the same three lemmas. Stating them beside the
-- definitions is what makes them reachable; a `rfl`/`exact` proof here would
-- still pass with the pack back in an unimported module.
-- ---------------------------------------------------------------------------

example (world : TableNewWorld) (id : Nat) :
    (Prover.World.World.allocate_id world id).df_entries = world.df_entries := by
  simp

example (ctx : Tx_context.TxContext) (world : TableNewWorld) :
    ((Object.new ctx world).2.2).df_entries = world.df_entries := by
  simp

-- The composition these rungs exist to enable -- a uid minted from `world`,
-- the dynamic field added at a world since threaded through an allocation --
-- cannot be pinned here: it needs `Sui.Dynamic_fieldNatives`, which imports
-- the GENERATED `MoveStdlib.MoveOption` and so does not build against the
-- `Program::default()` render this test uses. It is pinned in
-- `dynamic_field_effect_lemmas.rs`, which writes a `MoveOption` stand-in and
-- can therefore import that module -- and which likewise pins the
-- `allocate_id` trio (`dynamic_field_{has_fst,add_aborts,borrow_fst}_allocate_id`)
-- under the same bare-`simp` membership discipline.

private theorem table_contains_set_ne : True := by
  trivial

private theorem table_borrow_set_ne : True := by
  trivial
"#;
    let source = format!("{source}{}", collection_constructor_contract_snippet());
    let snippet = tmp.path().join("TableNativeLemmasTest.lean");
    std::fs::write(&snippet, &source).expect("write Lean snippet");

    let build = Command::new("lake")
        .arg("build")
        .arg("Sui.TableNatives")
        .arg("Sui.BagNatives")
        .arg("Sui.Object_bagNatives")
        .arg("Sui.Object_tableNatives")
        .current_dir(tmp.path())
        .output()
        .expect("spawn lake build");
    assert!(
        build.status.success(),
        "Sui.TableNatives failed to build:\nSTDOUT:\n{}\nSTDERR:\n{}",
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
        "generic Table lemma snippet failed:\nSTDOUT:\n{}\nSTDERR:\n{}\n\
         --- snippet (the tail is generated from `native_effects`) ---\n{}",
        String::from_utf8_lossy(&check.stdout),
        String::from_utf8_lossy(&check.stderr),
        source,
    );
}
