//! Conformance gate for `lemmas/**` reachability.
//!
//! Every file under `lemmas/` must be one of:
//!   * reachable from GENERATED imports -- the Prelude the renderer always
//!     imports, a `<Module>Natives.lean` sibling the natives forwarder pulls
//!     in, or a `<Module>Lemmas.lean` companion the import mechanism wires;
//!   * subject-registered -- a companion whose subject and disposition are
//!     recorded in `render/lemma_companions.rs::REGISTRY`;
//!   * explicitly allowlisted, with a reason.
//!
//! A NINTH ISLAND (a proven, useful lemma module nobody imports) cannot ship
//! silently: adding a `*Lemmas.lean` whose subject the convention cannot
//! derive fails `companion_subjects_are_derivable_or_registered`, and adding
//! any other unreferenced file fails `every_lemma_file_is_reachable`.
//!
//! The wiring itself is pinned end to end by two fixture renders: one whose
//! subject keeps the constants the companion names (import emitted, file
//! copied) and one whose tree-shaking dropped them (no import, no file, the
//! package still renders).

use lean_pipeline::ir::{
    Block, BlockTail, Expr, Field, Function, FunctionKind, Module, Param, Program, Signature, Stmt,
    Struct, Type, VarId,
};
use lean_pipeline::render::lemma_companions as companions;
use lean_pipeline::render::loop_termination::LoopMode;
use lean_pipeline::render::render_program_to_dir;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use tempfile::tempdir;

fn lemmas_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lemmas")
}

fn walk(root: &Path, dir: &Path, out: &mut Vec<String>) {
    let mut entries: Vec<_> = std::fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("read_dir({}): {e}", dir.display()))
        .map(|e| e.unwrap().path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            walk(root, &path, out);
        } else {
            out.push(
                path.strip_prefix(root)
                    .unwrap()
                    .components()
                    .map(|c| c.as_os_str().to_string_lossy().into_owned())
                    .collect::<Vec<_>>()
                    .join("/"),
            );
        }
    }
}

fn all_lemma_files() -> Vec<String> {
    let root = lemmas_dir();
    let mut out = Vec::new();
    walk(&root, &root, &mut out);
    out
}

/// The seven companions, with the disposition each must carry. A new
/// companion, a rename, or a disposition flip has to be made here
/// deliberately -- which is the point. (`Sui/WorldFrameLemmas.lean`, the
/// held five-subject island, was retired by the Phase-3 lemma wave landing:
/// duplicates deleted, unique content migrated beside its definitions.)
const EXPECTED_COMPANIONS: &[(&str, &str, &str)] = &[
    // file (relative to lemmas/), subject(s), disposition
    (
        "natives/MoveStdlib/MoveOptionLemmas.lean",
        "MoveStdlib.MoveOption",
        "wire",
    ),
    (
        "natives/MoveStdlib/U64Lemmas.lean",
        "MoveStdlib.U64",
        "wire",
    ),
    ("natives/Prover/AbortLemmas.lean", "Prover.Abort", "wire"),
    ("natives/Sui/BalanceLemmas.lean", "Sui.Balance", "wire"),
    (
        "natives/Sui/BalanceSupplyLemmas.lean",
        "Sui.Balance",
        "wire-registered",
    ),
    ("natives/Sui/Table_vecLemmas.lean", "Sui.Table_vec", "wire"),
    ("natives/Sui/TransferLemmas.lean", "Sui.Transfer", "wire"),
];

#[test]
fn companion_inventory_matches_the_registry() {
    let found: BTreeSet<String> = all_lemma_files()
        .into_iter()
        .filter(|f| f.ends_with("Lemmas.lean"))
        .collect();
    let expected: BTreeSet<String> = EXPECTED_COMPANIONS
        .iter()
        .map(|(file, _, _)| file.to_string())
        .collect();
    assert_eq!(
        found, expected,
        "the set of `*Lemmas.lean` companions changed. Every companion needs a \
         subject (by the `<Lib>/<Module>Lemmas.lean` convention or an explicit \
         REGISTRY entry in render/lemma_companions.rs) and a row here, or it \
         ships as an island nobody imports."
    );
}

#[test]
fn companion_subjects_are_derivable_or_registered() {
    for (file, subjects, disposition) in EXPECTED_COMPANIONS {
        let derived = companions::derived_subject(file);
        let registered = companions::REGISTRY.iter().find(|e| e.file == *file);
        match *disposition {
            "wire" => {
                assert!(
                    registered.is_none(),
                    "{file} is marked convention-derived but carries a REGISTRY entry"
                );
                assert_eq!(
                    derived.as_deref(),
                    Some(*subjects),
                    "{file}: the naming convention must derive its subject"
                );
            }
            "wire-registered" | "hold-registered" => {
                let entry =
                    registered.unwrap_or_else(|| panic!("{file} must carry a REGISTRY entry"));
                assert_eq!(entry.subjects.join(","), *subjects, "{file}: subjects");
                let held = matches!(entry.disposition, companions::Disposition::Hold(_));
                assert_eq!(
                    held,
                    *disposition == "hold-registered",
                    "{file}: disposition"
                );
            }
            other => panic!("unknown disposition `{other}` for {file}"),
        }
    }
}

#[test]
fn every_lemma_file_is_reachable() {
    let allowlisted: BTreeSet<&str> = companions::REACHABILITY_ALLOWLIST
        .iter()
        .map(|(file, reason)| {
            assert!(!reason.is_empty(), "{file} is allowlisted with no reason");
            *file
        })
        .collect();

    let mut unreachable = Vec::new();
    for file in all_lemma_files() {
        let name = file.rsplit('/').next().unwrap();
        let reachable =
            // Always-imported prelude: `collect_module_imports` pushes every
            // `Prelude.*` unconditionally.
            file.starts_with("Prelude/")
            // Natives siblings: `resolve_native_forward` imports
            // `<Pkg>.<Module>Natives` into the generated module stub.
            || name.ends_with("Natives.lean")
            // Companions: wired by the import mechanism, or registered.
            || name.ends_with("Lemmas.lean")
            || allowlisted.contains(file.as_str());
        if !reachable {
            unreachable.push(file);
        }
    }
    assert!(
        unreachable.is_empty(),
        "these files under lemmas/ are reachable from nothing generated and are \
         not allowlisted (add them to REACHABILITY_ALLOWLIST with a reason, or \
         wire them): {unreachable:?}"
    );
}

// ---------------------------------------------------------------------------
// Fixture renders: the positive control and the tree-shaking negative control.
// ---------------------------------------------------------------------------

fn total_effects() -> lean_pipeline::ir::Effects {
    lean_pipeline::ir::Effects {
        aborts: lean_pipeline::ir::AbortBit::Total,
        det: lean_pipeline::ir::DetBit::Det,
        mutation: lean_pipeline::ir::MutLevel::NoMut,
        world_writes: false,
    }
}

fn u64_fn(module: usize, name: &str, arity: usize) -> Function {
    let params: Vec<Param> = (0..arity)
        .map(|i| Param {
            name: format!("p{i}"),
            var: VarId::from(format!("p{i}").as_str()),
            ty: Type::UInt(64),
        })
        .collect();
    let tail = if params.is_empty() {
        Expr::Const(lean_pipeline::ir::Const::UInt {
            bits: 64,
            value: ethnum::U256::from(0u32),
        })
    } else {
        Expr::Var(params[0].var.clone())
    };
    Function {
        module,
        name: name.to_string(),
        signature: Signature {
            type_params: vec![],
            params,
            return_type: Type::UInt(64),
        },
        body: Block {
            stmts: vec![],
            tail: BlockTail::Value(tail),
        },
        kind: FunctionKind::Source,
        effects: total_effects(),
        explicit_pure: false,
    }
}

/// `MoveStdlib::u64` plus a `Playground::math` caller. `with_pow` decides
/// whether the shaken `std::u64` still carries `pow` and its loop helpers --
/// i.e. whether `MoveStdlib.U64Lemmas`'s requirements hold.
fn fixture(with_pow: bool) -> Program {
    let mut prog = Program::default();
    prog.modules.insert(
        0,
        Module {
            name: "u64".to_string(),
            package_name: "MoveStdlib".to_string(),
            address: String::new(),
            required_imports: vec![],
            is_native: false,
        },
    );
    prog.modules.insert(
        1,
        Module {
            name: "math".to_string(),
            package_name: "Playground".to_string(),
            address: String::new(),
            required_imports: vec![],
            is_native: false,
        },
    );

    // The callee the Playground module reaches. Always present, so the
    // `Playground.Math -> MoveStdlib.U64` import edge exists in BOTH arms
    // and only the companion import can differ.
    prog.functions.insert(0, u64_fn(0, "min", 2));

    if with_pow {
        // Exactly the six declarations `U64Lemmas.lean` names.
        for (index, (name, arity)) in [
            ("pow", 2usize),
            ("pow.aborts", 2),
            ("pow.while_0", 3),
            ("pow.while_0.after", 3),
            ("pow.aborts.while_0", 3),
            ("pow.aborts.while_0.after", 3),
        ]
        .into_iter()
        .enumerate()
        {
            prog.functions.insert(10 + index, u64_fn(0, name, arity));
        }
    }

    prog.functions.insert(
        100,
        Function {
            module: 1,
            name: "call_u64".to_string(),
            signature: Signature {
                type_params: vec![],
                params: vec![
                    Param {
                        name: "a".to_string(),
                        var: VarId::from("a"),
                        ty: Type::UInt(64),
                    },
                    Param {
                        name: "b".to_string(),
                        var: VarId::from("b"),
                        ty: Type::UInt(64),
                    },
                ],
                return_type: Type::UInt(64),
            },
            body: Block {
                stmts: vec![Stmt::Let {
                    pattern: vec![Some(VarId::from("r"))],
                    value: Expr::Call {
                        fun: 0,
                        type_args: vec![],
                        args: vec![Expr::Var(VarId::from("a")), Expr::Var(VarId::from("b"))],
                    },
                }],
                tail: BlockTail::Value(Expr::Var(VarId::from("r"))),
            },
            kind: FunctionKind::Source,
            effects: total_effects(),
            explicit_pure: false,
        },
    );
    prog
}

fn render(program: &Program, out: &Path) {
    render_program_to_dir(
        program,
        out,
        Some(&lemmas_dir()),
        None,
        None,
        LoopMode::Proof,
        None,
        None,
    )
    .expect("render");
}

#[test]
fn requirement_satisfied_emits_the_companion_import_and_copies_the_file() {
    let tmp = tempdir().unwrap();
    let out = tmp.path();
    render(&fixture(true), out);

    let consumer = std::fs::read_to_string(out.join("Playground").join("Math.lean")).unwrap();
    assert!(
        consumer.contains("import MoveStdlib.U64\n"),
        "fixture must import the subject: {consumer}"
    );
    assert!(
        consumer.contains("import MoveStdlib.U64Lemmas\n"),
        "the companion import was not emitted beside its subject: {consumer}"
    );
    assert!(
        out.join("MoveStdlib").join("U64Lemmas.lean").is_file(),
        "the companion was not copied into the output tree"
    );

    // Acyclicity: the subject must NOT import its own companion.
    let subject = std::fs::read_to_string(out.join("MoveStdlib").join("U64.lean")).unwrap();
    assert!(
        !subject.contains("U64Lemmas"),
        "the subject imports its own companion -- that is the cycle: {subject}"
    );
    let companion = std::fs::read_to_string(out.join("MoveStdlib").join("U64Lemmas.lean")).unwrap();
    assert!(
        companion.contains("import MoveStdlib.U64\n"),
        "the companion must import its subject"
    );
}

#[test]
fn tree_shaken_requirement_drops_both_the_import_and_the_copy() {
    let tmp = tempdir().unwrap();
    let out = tmp.path();
    render(&fixture(false), out);

    let consumer = std::fs::read_to_string(out.join("Playground").join("Math.lean")).unwrap();
    assert!(
        consumer.contains("import MoveStdlib.U64\n"),
        "the subject import is unaffected: {consumer}"
    );
    assert!(
        !consumer.contains("U64Lemmas"),
        "a companion whose constants were shaken away must NOT be imported -- \
         this is the bluefin case, where `std::u64` has no `pow` and a blanket \
         import fails elaboration: {consumer}"
    );
    assert!(
        !out.join("MoveStdlib").join("U64Lemmas.lean").exists(),
        "a companion that cannot build must not be copied either"
    );
    // The package still renders: the negative control is a no-op, not a
    // failure.
    assert!(out.join("lakefile.lean").is_file());

    let consumer_sui = out.join("Sui");
    assert!(
        !consumer_sui.join("Table_vecLemmas.lean").exists(),
        "a wire-eligible companion whose subject module is absent must not be \
         copied"
    );
}

/// The mechanical requirement derivation is the load-bearing half: it is what
/// makes the guard exact instead of a hand-kept list that rots. Pin what the
/// scanner reads out of `U64Lemmas.lean`, and the reason it refuses the
/// shaken arm.
#[test]
fn requirements_are_derived_from_the_companion_text() {
    let verdicts = companions::explain(&fixture(true), Some(&lemmas_dir())).unwrap();
    let u64 = verdicts
        .iter()
        .find(|v| v.module == "MoveStdlib.U64Lemmas")
        .expect("U64Lemmas verdict");
    assert_eq!(u64.subjects, vec!["MoveStdlib.U64".to_string()]);
    assert_eq!(
        u64.requirements,
        vec![
            "U64.pow",
            "U64.pow.aborts",
            "U64.pow.aborts.while_0",
            "U64.pow.aborts.while_0.after",
            "U64.pow.aborts.while_0.eq_def",
            "U64.pow.while_0",
            "U64.pow.while_0.after",
            "U64.pow.while_0.eq_def",
        ]
    );
    assert!(u64.unsatisfied.is_empty(), "{:?}", u64.unsatisfied);
    assert!(u64.wired());

    let shaken = companions::explain(&fixture(false), Some(&lemmas_dir())).unwrap();
    let u64 = shaken
        .iter()
        .find(|v| v.module == "MoveStdlib.U64Lemmas")
        .expect("U64Lemmas verdict");
    assert!(!u64.wired());
    assert!(
        u64.unsatisfied.contains(&"U64.pow".to_string()),
        "the refusal must name the missing constant: {:?}",
        u64.unsatisfied
    );

    // A companion whose subject module the program does not contain at all
    // says so, rather than reporting a vacuous pass.
    let balance = shaken
        .iter()
        .find(|v| v.module == "Sui.BalanceLemmas")
        .expect("BalanceLemmas verdict");
    assert!(!balance.wired());
    assert!(balance
        .unsatisfied
        .iter()
        .any(|reason| reason.contains("subject module absent")));

    // Natives attribution: `TransferLemmas.lean` cites
    // `Transfer.transfer_impl__ghost` and `Transfer.Object.toEntry`, both
    // declared by `TransferNatives.lean` -- which ships with every output
    // tree and is never tree-shaken. Those are references, not requirements;
    // only the generated-head constants remain, so the companion still wires
    // wherever the corpus keeps `public_transfer`.
    let transfer = shaken
        .iter()
        .find(|v| v.module == "Sui.TransferLemmas")
        .expect("TransferLemmas verdict");
    assert_eq!(
        transfer.requirements,
        vec![
            "Transfer.public_transfer",
            "Transfer.public_transfer.aborts"
        ],
        "natives-declared constants must not appear as requirements"
    );
}

// ---------------------------------------------------------------------------
// The escaped-spelling regression: `MoveStdlib.MoveOption`.
// ---------------------------------------------------------------------------

/// `MoveStdlib::option` as the lifter actually produces it: the module is
/// `option` and the struct is `Option`, and BOTH collide with a Lean builtin,
/// so the renderer emits `MoveStdlib/MoveOption.lean` with
/// `structure MoveOption`. `MoveOptionLemmas.lean` cites the rendered
/// spelling (`_root_.MoveOption.MoveOption`), which is the only spelling that
/// could ever elaborate.
///
/// `with_borrow_aborts` is the tree-shaking arm: `MoveOption.borrow.aborts`
/// is a generated `.aborts` companion that pruning really can drop.
fn move_option_fixture(with_borrow_aborts: bool) -> Program {
    let mut prog = Program::default();
    prog.modules.insert(
        0,
        Module {
            name: "option".to_string(),
            package_name: "MoveStdlib".to_string(),
            address: String::new(),
            required_imports: vec![],
            is_native: false,
        },
    );
    prog.modules.insert(
        1,
        Module {
            name: "math".to_string(),
            package_name: "Playground".to_string(),
            address: String::new(),
            required_imports: vec![],
            is_native: false,
        },
    );

    prog.structs.insert(
        0,
        Struct {
            module_id: 0,
            name: "Option".to_string(),
            // Native Option classification uses the source-level qualified
            // name; the numeric address form is not the canonical key.
            qualified_name: "option::Option".to_string(),
            type_params: vec![],
            fields: vec![Field {
                name: "vec".to_string(),
                field_type: Type::UInt(64),
            }],
            variants: None,
            is_native: false,
        },
    );

    // Everything `MoveOptionLemmas.lean` names from its subject, minus the
    // struct: `is_some`, `borrow`, `some`, `some.aborts`, `none.aborts`
    // (`borrow.aborts` is the shakeable one).
    let mut names: Vec<&str> = vec!["is_some", "borrow", "some", "some.aborts", "none.aborts"];
    if with_borrow_aborts {
        names.push("borrow.aborts");
    }
    for (index, name) in names.into_iter().enumerate() {
        prog.functions.insert(10 + index, u64_fn(0, name, 1));
    }

    prog.functions.insert(
        100,
        Function {
            module: 1,
            name: "call_option".to_string(),
            signature: Signature {
                type_params: vec![],
                params: vec![Param {
                    name: "a".to_string(),
                    var: VarId::from("a"),
                    ty: Type::UInt(64),
                }],
                return_type: Type::UInt(64),
            },
            body: Block {
                stmts: vec![Stmt::Let {
                    pattern: vec![Some(VarId::from("r"))],
                    value: Expr::Call {
                        fun: 10,
                        type_args: vec![],
                        args: vec![Expr::Var(VarId::from("a"))],
                    },
                }],
                tail: BlockTail::Value(Expr::Var(VarId::from("r"))),
            },
            kind: FunctionKind::Source,
            effects: total_effects(),
            explicit_pure: false,
        },
    );
    prog
}

/// REGRESSION. The guard compared the IR name against the companion's
/// citation, so `MoveOption.MoveOption` -- a struct the IR calls `Option` and
/// the renderer emits as `MoveOption` -- read as an unsatisfied requirement
/// on EVERY corpus, and the companion was neither imported nor copied. Live
/// importers (cetus 3 overlay modules, ember 4, scallop 1) then failed to
/// build against a freshly regenerated tree.
#[test]
fn the_escaped_struct_spelling_satisfies_the_requirement() {
    let verdicts = companions::explain(&move_option_fixture(true), Some(&lemmas_dir())).unwrap();
    let option = verdicts
        .iter()
        .find(|v| v.module == "MoveStdlib.MoveOptionLemmas")
        .expect("MoveOptionLemmas verdict");
    assert_eq!(option.subjects, vec!["MoveStdlib.MoveOption".to_string()]);
    assert_eq!(
        option.requirements,
        vec![
            "MoveOption.MoveOption",
            "MoveOption.borrow",
            "MoveOption.borrow.aborts",
            "MoveOption.is_some",
            "MoveOption.none.aborts",
            "MoveOption.some",
            "MoveOption.some.aborts",
        ],
        "the seven constants the companion cites from its subject"
    );
    assert!(
        option.unsatisfied.is_empty(),
        "the subject declares all seven under their rendered spellings: {:?}",
        option.unsatisfied
    );
    assert!(option.wired());
}

#[test]
fn the_move_option_companion_is_imported_and_copied() {
    let tmp = tempdir().unwrap();
    let out = tmp.path();
    render(&move_option_fixture(true), out);

    let consumer = std::fs::read_to_string(out.join("Playground").join("Math.lean")).unwrap();
    assert!(
        consumer.contains("import MoveStdlib.MoveOption\n"),
        "fixture must import the subject: {consumer}"
    );
    assert!(
        consumer.contains("import MoveStdlib.MoveOptionLemmas\n"),
        "the companion import was not emitted beside its subject: {consumer}"
    );
    assert!(
        out.join("MoveStdlib")
            .join("MoveOptionLemmas.lean")
            .is_file(),
        "the companion was not copied into the output tree -- this is the \
         false negative that broke cetus / ember / scallop overlays"
    );
}

/// The fix must not blunt the guard: a genuinely shaken constant still
/// withholds both the import and the copy.
#[test]
fn a_shaken_move_option_constant_still_refuses_the_companion() {
    let verdicts = companions::explain(&move_option_fixture(false), Some(&lemmas_dir())).unwrap();
    let option = verdicts
        .iter()
        .find(|v| v.module == "MoveStdlib.MoveOptionLemmas")
        .expect("MoveOptionLemmas verdict");
    assert!(!option.wired());
    assert_eq!(
        option.unsatisfied,
        vec!["MoveOption.borrow.aborts".to_string()],
        "the refusal must name the shaken constant and nothing else"
    );

    let tmp = tempdir().unwrap();
    let out = tmp.path();
    render(&move_option_fixture(false), out);
    assert!(
        !out.join("MoveStdlib")
            .join("MoveOptionLemmas.lean")
            .exists(),
        "a companion that cannot elaborate must not be copied"
    );
}

#[test]
fn a_stale_companion_from_an_earlier_render_is_removed() {
    let tmp = tempdir().unwrap();
    let out = tmp.path();
    render(&fixture(true), out);
    assert!(out.join("MoveStdlib").join("U64Lemmas.lean").is_file());

    // Same output dir, subject now shaken. The lakefile globs submodules, so
    // a left-behind companion would be a build target with no subject.
    render(&fixture(false), out);
    assert!(
        !out.join("MoveStdlib").join("U64Lemmas.lean").exists(),
        "the stale companion survived a re-render"
    );
}
