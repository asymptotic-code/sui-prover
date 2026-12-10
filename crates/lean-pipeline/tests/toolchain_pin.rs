//! `GENERATED_LEAN_TOOLCHAIN` is the single source of truth for which Lean the
//! pipeline targets, and every Lean surface the PIPELINE owns must say the same
//! thing. Lake resolves a toolchain by walking ANCESTORS, so an unpinned surface
//! does not fail loudly -- it silently builds under the elan default (or under a
//! stray `lean-toolchain` somewhere above it) and the skew surfaces later as an
//! unrelated-looking elaboration error.
//!
//! SCOPE: `lean-backend/` only, git-tracked only. The monorepo has other Lean
//! projects with their own legitimate toolchains -- `solidity/sol2lean/lean/`,
//! `rust/rust-prover/lean/RustProver/`, the vendored `rust/aeneas/` trees -- and
//! they are separate subprojects, not pipeline surfaces. Untracked paths
//! (`packages-cold/`, generated output projects, `.lake/packages/`) are
//! snapshots written by some past binary, not inputs this repo controls.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

use lean_pipeline::render::GENERATED_LEAN_TOOLCHAIN;

fn lean_backend_root() -> Option<PathBuf> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .find(|dir| dir.file_name().is_some_and(|name| name == "lean-backend"))?
        .to_path_buf();
    root.join("crates").is_dir().then_some(root)
}

fn tracked_files(dir: &Path) -> Option<Vec<String>> {
    let output = Command::new("git")
        .arg("-C")
        .arg(dir)
        .args(["ls-files", "-z"])
        .output()
        .ok()?;
    if !output.status.success() {
        return None;
    }
    Some(
        String::from_utf8(output.stdout)
            .ok()?
            .split('\0')
            .filter(|path| !path.is_empty())
            .map(str::to_string)
            .collect(),
    )
}

#[test]
fn every_tracked_lean_toolchain_under_lean_backend_matches_the_generated_pin() {
    let Some(root) = lean_backend_root() else {
        eprintln!("skipped: not running from a full checkout");
        return;
    };
    let Some(tracked) = tracked_files(&root) else {
        eprintln!(
            "skipped: `git ls-files` unavailable under {}",
            root.display()
        );
        return;
    };

    let toolchains = tracked
        .into_iter()
        .filter(|path| {
            Path::new(path)
                .file_name()
                .is_some_and(|n| n == "lean-toolchain")
        })
        .map(|path| {
            let contents = std::fs::read_to_string(root.join(&path)).unwrap();
            (path, contents)
        })
        .collect::<BTreeMap<_, _>>();

    assert!(
        toolchains.contains_key("vendor/batteries/lean-toolchain"),
        "enumeration found no vendored proof-automation toolchain, so it is not \
         reaching the surfaces that can drift: {:?}",
        toolchains.keys().collect::<Vec<_>>()
    );

    let drifted = toolchains
        .iter()
        .filter(|(_, contents)| *contents != GENERATED_LEAN_TOOLCHAIN)
        .map(|(path, contents)| format!("\n  {path}: {}", contents.trim()))
        .collect::<String>();
    assert!(
        drifted.is_empty(),
        "tracked Lean toolchain(s) under lean-backend/ disagree with \
         GENERATED_LEAN_TOOLCHAIN ({}):{drifted}",
        GENERATED_LEAN_TOOLCHAIN.trim()
    );
}

#[test]
fn the_lean_backend_ci_workflows_install_the_generated_pin() {
    let Some(root) = lean_backend_root() else {
        eprintln!("skipped: not running from a full checkout");
        return;
    };
    let workflows = root.parent().unwrap().join(".github/workflows");
    let expected = GENERATED_LEAN_TOOLCHAIN.trim();

    let mut checked = 0usize;
    for workflow in ["lean-tests.yml", "lean-backend.yml"] {
        let path = workflows.join(workflow);
        let Ok(contents) = std::fs::read_to_string(&path) else {
            continue;
        };
        let mut found = 0usize;
        for (line_number, line) in contents.lines().enumerate() {
            let Some(offset) = line.find("leanprover/lean4:") else {
                continue;
            };
            let reference = line[offset..]
                .split(|c: char| c.is_whitespace() || c == '"' || c == '\'')
                .next()
                .unwrap();
            assert_eq!(
                reference,
                expected,
                "{}:{} installs a Lean the pipeline does not generate for",
                path.display(),
                line_number + 1
            );
            found += 1;
        }
        assert!(
            found > 0,
            "{} no longer names a Lean toolchain, so CI resolves one by default",
            path.display()
        );
        checked += 1;
    }
    if checked == 0 {
        eprintln!(
            "skipped: no lean-backend CI workflow under {}",
            workflows.display()
        );
    }
}
