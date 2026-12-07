//! Real-Lean checks for the fixed-width operations emitted by the C adapter.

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
fn c_adapter_bitvector_casts_elaborate_and_evaluate() {
    let crate_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let project = tempdir().expect("create temporary Lean project");

    fs::create_dir_all(project.path().join("Prelude")).expect("create Prelude directory");
    fs::copy(
        crate_dir.join("lemmas/Prelude/BoundedNat.lean"),
        project.path().join("Prelude/BoundedNat.lean"),
    )
    .expect("copy BoundedNat library");
    fs::write(
        project.path().join("lakefile.lean"),
        r#"
import Lake
open Lake DSL

package bounded_nat_bitops

lean_lib Prelude where
  roots := #[`Prelude]
  globs := #[.submodules `Prelude]
"#,
    )
    .expect("write lakefile");
    fs::write(
        project.path().join("CAdapterBitvectorCasts.lean"),
        r#"
import Prelude.BoundedNat

-- These definitions deliberately match the renderer's terms for LLVM trunc,
-- zext, and sext.  Their result annotations also check that the helpers infer
-- exactly the `UInt(N)` types computed by the IR.
def truncI32ToI8 (x : BoundedU32) : BoundedU8 :=
  BoundedNat.extract 7 0 x

def zextI8ToI32 (x : BoundedU8) : BoundedU32 :=
  BoundedNat.zeroExtend 24 x

def sextI8ToI32 (x : BoundedU8) : BoundedU32 :=
  BoundedNat.signExtend 24 x

def concatI8I8 (high low : BoundedU8) : BoundedU16 :=
  BoundedNat.concat high low

example : (truncI32ToI8 305441741).val = 205 := by native_decide
example : (zextI8ToI32 128).val = 128 := by native_decide
example : (sextI8ToI32 127).val = 127 := by native_decide
example : (sextI8ToI32 128).val = 4294967168 := by native_decide
example : (concatI8I8 171 205).val = 43981 := by native_decide

-- Exercise extraction away from bit zero as well as the truncation shape.
example : (BoundedNat.extract 5 2 (214 : BoundedU8)).val = 5 := by
  native_decide
"#,
    )
    .expect("write Lean cast checks");

    run(
        Command::new("lake")
            .arg("build")
            .arg("Prelude.BoundedNat")
            .current_dir(project.path()),
        "building BoundedNat bitvector helpers",
    );
    run(
        Command::new("lake")
            .arg("env")
            .arg("lean")
            .arg("CAdapterBitvectorCasts.lean")
            .current_dir(project.path()),
        "elaborating and evaluating C adapter bitvector casts",
    );
}
