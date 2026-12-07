use std::process::Command;

use lean_pipeline::ir::Program;
use lean_pipeline::render::{loop_termination::LoopMode, render_program_to_dir};

#[test]
fn generic_mutation_projection_lemmas_compile() {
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
import Prelude.Mutation

open Prover.Mutation

example {K T : Type} (m : Mutation K T) (v : T) :
    (m.updateValue v).path = m.path :=
  Mutation.path_updateValue m v

example {K S T : Type} (m : Mutation K S) (sid offset : Nat)
    (select : S → T) :
    (m.borrowField sid offset select).path =
      m.path ++ [.structField sid offset] :=
  Mutation.path_borrowField m sid offset select

example {K S T : Type} (m : Mutation K S) (sid variant offset : Nat)
    (select : S → T) :
    (m.borrowEnumField sid variant offset select).loc = m.loc :=
  Mutation.loc_borrowEnumField m sid variant offset select

example {K T : Type} [Inhabited T] (m : Mutation K (List T)) (index : Nat) :
    (m.borrowVecIndex index).path = m.path ++ [.vecIndex index] :=
  Mutation.path_borrowVecIndex m index

example {K S V : Type} (m : Mutation K S) (key : K)
    (lookup : S → K → V) :
    (m.borrowMapKey key lookup).path = m.path ++ [.mapKey key] :=
  Mutation.path_borrowMapKey m key lookup

example {K S V : Type} (insert : S → K → V → S) (parent : Mutation K S)
    (child : Mutation K V) :
    (Mutation.writeBackMapKeyLast insert parent child).loc = parent.loc :=
  Mutation.loc_writeBackMapKeyLast insert parent child
"#;
    let snippet = tmp.path().join("MutationProjectionLemmasTest.lean");
    std::fs::write(&snippet, source).expect("write Lean snippet");

    let build = Command::new("lake")
        .arg("build")
        .arg("Prelude.Mutation")
        .current_dir(tmp.path())
        .output()
        .expect("spawn lake build");
    assert!(
        build.status.success(),
        "Prelude.Mutation failed to build:\nSTDOUT:\n{}\nSTDERR:\n{}",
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
        "generic Mutation projection snippet failed:\nSTDOUT:\n{}\nSTDERR:\n{}",
        String::from_utf8_lossy(&check.stdout),
        String::from_utf8_lossy(&check.stderr),
    );
}
