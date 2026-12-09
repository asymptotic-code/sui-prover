use std::fs;
use std::path::PathBuf;
use std::process::Command;

use tempfile::tempdir;

fn run(command: &mut Command, label: &str) {
    let output = command.output().unwrap_or_else(|error| {
        panic!("failed to run {label}: {error}");
    });
    assert!(
        output.status.success(),
        "{label} failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn shared_numeric_lemmas_compile() {
    let crate_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let lemmas = crate_dir.join("lemmas");
    let project = tempdir().expect("create temporary Lean project");

    fs::create_dir_all(project.path().join("Prelude")).expect("create Prelude directory");
    fs::create_dir_all(project.path().join("MoveStdlib")).expect("create MoveStdlib directory");
    fs::create_dir_all(project.path().join("Prover")).expect("create Prover directory");
    fs::copy(
        lemmas.join("Prelude/BoundedNat.lean"),
        project.path().join("Prelude/BoundedNat.lean"),
    )
    .expect("copy BoundedNat library");
    fs::copy(
        lemmas.join("natives/MoveStdlib/IntegerNatives.lean"),
        project.path().join("MoveStdlib/IntegerNatives.lean"),
    )
    .expect("copy IntegerNatives library");
    fs::copy(
        lemmas.join("natives/Prover/MoveAutoAttr.lean"),
        project.path().join("Prover/MoveAutoAttr.lean"),
    )
    .expect("copy MoveAuto attributes");

    fs::write(
        project.path().join("lakefile.lean"),
        r#"
import Lake
open Lake DSL

package shared_numeric_lemmas

lean_lib Prelude where
  roots := #[`Prelude]
  globs := #[.submodules `Prelude]

lean_lib MoveStdlib where
  roots := #[`MoveStdlib]
  globs := #[.submodules `MoveStdlib]

lean_lib Prover where
  roots := #[`Prover]
  globs := #[.submodules `Prover]
"#,
    )
    .expect("write lakefile");

    fs::write(
        project.path().join("SharedNumericLemmas.lean"),
        r#"
import MoveStdlib.IntegerNatives

example (a b : Nat) : a.blt b = decide (a < b) :=
  nat_blt_decide a b

example (a b : Nat) : a.ble b = false ↔ b < a :=
  nat_ble_eq_false_iff_lt a b

example {small large : Nat} [NeZero large] (h : small ≤ large) (a : BoundedNat small) :
    (BoundedNat.convert a : BoundedNat large).val = a.val :=
  BoundedNat.convert_val_of_bound_le a h

example {small large : Nat} (h : small ≤ large) (a : BoundedNat small) :
    BoundedNat.convert_aborts (bound_to := large) a = false :=
  BoundedNat.convert_aborts_eq_false_of_bound_le a h

example {small_a small_b large : Nat} [NeZero large]
    (a : BoundedNat small_a) (b : BoundedNat small_b)
    (h_bound_a : small_a ≤ large) (h_bound_b : small_b ≤ large)
    (h_sum : a.val + b.val < large) :
    (BoundedNat.add (BoundedNat.convert a) (BoundedNat.convert b) :
      BoundedNat large).val = a.val + b.val :=
  BoundedNat.add_converted_val_of_bound_le
    a b h_bound_a h_bound_b h_sum

example {small_a small_b large : Nat} [NeZero large]
    (a : BoundedNat small_a) (b : BoundedNat small_b)
    (h_bound_a : small_a ≤ large) (h_bound_b : small_b ≤ large)
    (h_product : a.val * b.val < large) :
    (BoundedNat.mul (BoundedNat.convert a) (BoundedNat.convert b) :
      BoundedNat large).val = a.val * b.val :=
  BoundedNat.mul_converted_val_of_bound_le
    a b h_bound_a h_bound_b h_product

example {bound : Nat} (a b : BoundedNat bound)
    (h : BoundedNat.add_aborts a b = false) :
    (BoundedNat.add a b).val = a.val + b.val :=
  bn_add_val_of_no_abort a b h

example {bound : Nat} (a b : BoundedNat bound)
    (h : BoundedNat.mul_aborts a b = false) :
    (BoundedNat.mul a b).val = a.val * b.val :=
  bn_mul_val_of_no_abort a b h

example {boundFrom boundTo : Nat} [NeZero boundTo] (a : BoundedNat boundFrom)
    (h : BoundedNat.convert_aborts (bound_to := boundTo) a = false) :
    (BoundedNat.convert a : BoundedNat boundTo).val = a.val :=
  bn_convert_val_of_no_abort a h

example {modulus midpoint a b : Nat} (ha : a < modulus) (hb : b < modulus) :
    Integer.lt
      (Integer.signedValue modulus midpoint a)
      (Integer.signedValue modulus midpoint b) ↔
      (midpoint ≤ a ∧ b < midpoint) ∨
      ((a < midpoint ↔ b < midpoint) ∧ a < b) :=
  Integer.signedValue_lt_iff ha hb

example {modulus midpoint a b : Nat} (ha : a < modulus) (hb : b < modulus) :
    Integer.signedValue modulus midpoint a =
      Integer.signedValue modulus midpoint b ↔ a = b :=
  Integer.signedValue_inj_iff ha hb

example {modulus midpoint value : Nat} (h : value < modulus) :
    Integer.is_neg (Integer.signedValue modulus midpoint value) ↔
      midpoint ≤ value :=
  Integer.signedValue_is_neg_iff h

example (x : BoundedNat (2^64)) :
    Integer.signed_from_u64 x =
      Integer.signedValue (2^64) (2^63) x.val :=
  Integer.signed_from_u64_eq_signedValue x

example (x : BoundedNat (2^8)) :
    Integer.signed_from_u8 x =
      Integer.signedValue (2^8) (2^7) x.val :=
  Integer.signed_from_u8_eq_signedValue x

example (x : BoundedNat (2^16)) :
    Integer.signed_from_u16 x =
      Integer.signedValue (2^16) (2^15) x.val :=
  Integer.signed_from_u16_eq_signedValue x

example (x : BoundedNat (2^256)) :
    Integer.signed_from_u256 x =
      Integer.signedValue (2^256) (2^255) x.val :=
  Integer.signed_from_u256_eq_signedValue x

example (x y : BoundedNat (2^64)) :
    Integer.signed_from_u64 x = Integer.signed_from_u64 y ↔
      x.val = y.val := by
  simp only [move_effect]

example (x : BoundedNat (2^8)) :
    Integer.to_u8 (Integer.from_u8 x) = x := by
  simp only [move_effect]

example (x : BoundedNat (2^64)) :
    Integer.to_u64 (Integer.from_u64 x) = x := by
  simp only [move_effect]

example (x : BoundedNat (2^256)) :
    Integer.to_u256 (Integer.from_u256 x) = x := by
  simp only [move_effect]

example (x : Integer.Integer) (h : 0 ≤ x) :
    Integer.abs x = x := by
  simp only [move_effect, h]

example (x : Integer.Integer) :
    Integer.abs (-x) = Integer.abs x := by
  simp only [move_effect]

-- Fixed-width C/LLVM semantics use the same `BoundedNat` storage while
-- selecting explicit modular or signed operations.
example : (BoundedNat.wrapping_add (255 : BoundedU8) 1).val = 0 := by
  native_decide

example : (BoundedNat.wrapping_sub (0 : BoundedU8) 1).val = 255 := by
  native_decide

example : BoundedNat.slt (255 : BoundedU8) 0 = true := by
  native_decide

example : BoundedNat.sadd_aborts (127 : BoundedU8) 1 = true := by
  native_decide

example : BoundedNat.sadd_aborts (126 : BoundedU8) 1 = false := by
  native_decide

example : (BoundedNat.sdiv (249 : BoundedU8) 3).val = 254 := by
  native_decide

example : (BoundedNat.smod (249 : BoundedU8) 3).val = 255 := by
  native_decide

example : (BoundedNat.ashr (128 : BoundedU8) (1 : BoundedU8)).val = 192 := by
  native_decide

example : (BoundedNat.ashr (253 : BoundedU8) (1 : BoundedU8)).val = 254 := by
  native_decide
"#,
    )
    .expect("write Lean smoke source");

    run(
        Command::new("lake")
            .arg("build")
            .arg("MoveStdlib.IntegerNatives")
            .current_dir(project.path()),
        "building shared numeric libraries",
    );
    run(
        Command::new("lake")
            .arg("env")
            .arg("lean")
            .arg("SharedNumericLemmas.lean")
            .current_dir(project.path()),
        "compiling shared numeric lemma examples",
    );
}
