//! Per-project `Generated/StructIdx.lean` -- the NAME-keyed table of
//! Move datatype tags.
//!
//! `StructId` is a positional integer: `ProgramBuilder::struct_id` hands
//! it out the first time a datatype is REFERENCED while walking modules,
//! so it moves whenever a module's dependencies do, with no datatype
//! added, removed or renamed. Nothing generated may depend on it.
//!
//! Every rendered reference to a datatype's identity is spelled as the
//! datatype's NAME (`StructIdx.SuiSystem__validator__Validator`), and the
//! tag each name stands for is a pure function of the names
//! ([`assign_tag_values`]), emitted in name order. The same set of
//! datatypes therefore gives a byte-identical file whatever the walk
//! order, and every importer of this file (nearly every generated module:
//! see `collect_module_imports`) keeps its trace.
//!
//! A tag only has to be DISTINCT from every other tag: the prelude's
//! `Edge.structField sid offset` compares it for equality and nothing
//! does arithmetic on it. The entries are `abbrev ... : Nat`, i.e.
//! `@[reducible]`, so a tag reduces to its `Nat` literal in one delta
//! step: `decide`, `native_decide`, `rfl` and `simp` matching all behave
//! as they do against any numeral. Tags stay below `2^62` so a compiled
//! `Nat` holds one as an unboxed scalar.
//!
//! Coverage is `Program::structs`, which holds Move `struct` AND
//! `enum` datatypes (an enum is a `Struct` with `variants: Some(..)`).
//! Both take a tag, so both must be tagged.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::io;
use std::path::Path;

use sha2::{Digest, Sha256};

use crate::ir::{Program, StructId};

use super::dyn_type_universe::struct_mangle_prefix;

/// The stable, name-derived Lean identifier for a Move datatype.
///
/// `<module>__<Name>` for lemma-package datatypes,
/// `<Package>__<module>__<Name>` for user-package ones -- the same
/// mangling `TyCode` / `ObjType` constructors already use, so the two
/// tables name the same datatype the same way. No ordinal appears in
/// the result: an unknown `StructId` is a renderer bug, not a case to
/// fall back on.
pub fn struct_tag_ident(struct_id: StructId, program: &Program) -> String {
    assert!(
        program.structs.contains_key(&struct_id),
        "struct tag requested for unknown StructId {struct_id}"
    );
    let ident = struct_mangle_prefix(struct_id, program);
    assert!(
        !ident.is_empty() && !ident.starts_with(|c: char| c.is_ascii_digit()),
        "struct tag for StructId {struct_id} is not a Lean identifier: {ident}"
    );
    ident
}

/// The qualified reference emitted into generated Lean in place of a
/// bare struct index.
pub fn struct_tag_ref(struct_id: StructId, program: &Program) -> String {
    format!("StructIdx.{}", struct_tag_ident(struct_id, program))
}

/// The identifier-safe datatype name used to build ghost binder names
/// (`__ghost_<tag>`) and the opaque ghost-output declarations
/// (`<fn>__ghost_out_<tag>`). Same derivation as [`struct_tag_ident`];
/// separate entry point so the ghost stage does not have to know it is
/// spelling a Lean namespace member.
pub fn struct_tag_name(struct_id: StructId, program: &Program) -> String {
    struct_tag_ident(struct_id, program)
}

/// The tag `ident` asks for on its `attempt`-th try.
fn tag_candidate(ident: &str, attempt: u64) -> u64 {
    let mut hasher = Sha256::new();
    hasher.update(ident.as_bytes());
    hasher.update([0]);
    hasher.update(attempt.to_be_bytes());
    let digest = hasher.finalize();
    let mut wide = [0u8; 8];
    wide.copy_from_slice(&digest[..8]);
    u64::from_be_bytes(wide) >> 2
}

/// A distinct tag per name, as a function of the set of names alone. Names
/// are visited in sorted order and a name whose candidate is taken tries
/// its next one, so even a collision resolves the same way in every walk.
fn assign_tag_values<'a>(
    idents: impl IntoIterator<Item = &'a str>,
    candidate: impl Fn(&str, u64) -> u64,
) -> BTreeMap<&'a str, u64> {
    let sorted: BTreeSet<&str> = idents.into_iter().collect();
    let mut taken = BTreeSet::new();
    let mut values = BTreeMap::new();
    for ident in sorted {
        let value = (0..)
            .map(|attempt| candidate(ident, attempt))
            .find(|value| !taken.contains(value))
            .expect("the attempt counter is unbounded");
        taken.insert(value);
        values.insert(ident, value);
    }
    values
}

fn render_struct_idx(program: &Program) -> String {
    let mut seen: HashMap<String, StructId> = HashMap::new();
    let mut entries: BTreeMap<String, String> = BTreeMap::new();
    let mut collisions: Vec<String> = Vec::new();
    for (sid, s) in program.structs.iter() {
        let ident = struct_tag_ident(*sid, program);
        if let Some(prev) = seen.insert(ident.clone(), *sid) {
            collisions.push(format!(
                "  `{ident}`: StructId {prev} ({}) vs StructId {sid} ({})",
                program
                    .structs
                    .get(&prev)
                    .map(|p| p.qualified_name.as_str())
                    .expect("collision partner exists"),
                s.qualified_name
            ));
        }
        let kind = if s.variants.is_some() {
            "enum"
        } else {
            "struct"
        };
        entries.insert(ident, format!("-- {} {}\n", kind, s.qualified_name));
    }
    assert!(
        collisions.is_empty(),
        "{} datatype tag collision(s):\n{}",
        collisions.len(),
        collisions.join("\n")
    );
    let values = assign_tag_values(entries.keys().map(String::as_str), tag_candidate);

    let mut out = String::new();
    out.push_str("-- Generated per project by the lean-pipeline renderer.\n");
    out.push_str("-- Name-keyed table of Move datatype (struct AND enum) tags.\n");
    out.push_str("--\n");
    out.push_str("-- The renderer emits `StructIdx.<Package>__<module>__<Name>`\n");
    out.push_str("-- wherever a datatype's identity is needed (borrow paths,\n");
    out.push_str("-- ghost binders). A tag is a hash of that name, never a position,\n");
    out.push_str("-- so this file changes only when the set of datatypes does.\n");
    out.push_str("-- Entries are `abbrev`, i.e. reducible, so a tag reduces to its\n");
    out.push_str("-- Nat literal for decide/rfl/simp.\n\n");
    out.push_str("namespace StructIdx\n\n");
    for (ident, comment) in &entries {
        out.push_str(comment);
        out.push_str(&format!(
            "abbrev {} : Nat := {}\n",
            ident,
            values[ident.as_str()]
        ));
    }
    out.push_str("\nend StructIdx\n");
    out
}

pub fn write_struct_idx_file(program: &Program, output_dir: &Path) -> io::Result<()> {
    let gen_dir = output_dir.join("Generated");
    fs::create_dir_all(&gen_dir)?;
    fs::write(gen_dir.join("StructIdx.lean"), render_struct_idx(program))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::program::{Module, Struct};

    fn program(datatypes: &[(StructId, &str, &str, bool)]) -> Program {
        let mut program = Program::default();
        for (index, (id, package, name, is_enum)) in datatypes.iter().enumerate() {
            program.modules.insert(
                index,
                Module {
                    name: "m".to_string(),
                    package_name: package.to_string(),
                    address: String::new(),
                    required_imports: vec![],
                    is_native: false,
                },
            );
            program.structs.insert(
                *id,
                Struct {
                    module_id: index,
                    name: name.rsplit("::").next().unwrap().to_string(),
                    qualified_name: name.to_string(),
                    type_params: vec![],
                    fields: vec![],
                    variants: is_enum.then(Vec::new),
                    is_native: false,
                },
            );
        }
        program
    }

    #[test]
    fn the_table_is_byte_identical_whatever_order_the_walk_met_the_datatypes() {
        let walk = program(&[
            (0, "p", "m::Clock", false),
            (1, "p", "m::Tick", false),
            (2, "q", "n::Kind", true),
            (3, "p", "m::Pool", false),
        ]);
        let other_walk = program(&[
            (7, "p", "m::Pool", false),
            (2, "q", "n::Kind", true),
            (40, "p", "m::Clock", false),
            (0, "p", "m::Tick", false),
        ]);
        assert_eq!(render_struct_idx(&walk), render_struct_idx(&other_walk));
    }

    #[test]
    fn entries_are_sorted_by_name_and_every_comment_names_its_datatype() {
        let table = render_struct_idx(&program(&[
            (0, "p", "m::Tick", false),
            (1, "q", "n::Kind", true),
            (2, "p", "m::Clock", false),
        ]));
        let names: Vec<&str> = table
            .lines()
            .filter_map(|line| line.strip_prefix("abbrev "))
            .map(|line| line.split(' ').next().unwrap())
            .collect();
        assert_eq!(names, ["p__m__Clock", "p__m__Tick", "q__n__Kind"]);
        assert!(table.contains("-- enum n::Kind\nabbrev q__n__Kind : Nat := "));
    }

    fn tag_in(table: &str, ident: &str) -> String {
        let prefix = format!("abbrev {ident} : Nat := ");
        table
            .lines()
            .find_map(|line| line.strip_prefix(prefix.as_str()))
            .unwrap()
            .to_string()
    }

    #[test]
    fn a_new_datatype_leaves_every_other_tag_alone() {
        let before = render_struct_idx(&program(&[
            (0, "p", "m::A", false),
            (1, "p", "m::C", false),
        ]));
        let after = render_struct_idx(&program(&[
            (0, "p", "m::A", false),
            (1, "p", "m::B", false),
            (2, "p", "m::C", false),
        ]));
        assert_eq!(tag_in(&before, "p__m__A"), tag_in(&after, "p__m__A"));
        assert_eq!(tag_in(&before, "p__m__C"), tag_in(&after, "p__m__C"));
    }

    #[test]
    fn a_tag_depends_on_the_name_alone_and_fits_a_lean_scalar() {
        assert_eq!(tag_candidate("p__m__A", 0), tag_candidate("p__m__A", 0));
        assert_ne!(tag_candidate("p__m__A", 0), tag_candidate("p__m__B", 0));
        assert_ne!(tag_candidate("p__m__A", 0), tag_candidate("p__m__A", 1));
        for attempt in 0..64 {
            assert!(tag_candidate("p__m__A", attempt) < 1 << 62);
        }
    }

    #[test]
    fn a_collision_resolves_the_same_way_in_every_order_and_stays_distinct() {
        // Every name asks for 5 first, then 5 + attempt: all of them collide.
        let colliding = |_: &str, attempt: u64| 5 + attempt;
        let forward = assign_tag_values(["c", "a", "b"], colliding);
        let backward = assign_tag_values(["b", "a", "c"], colliding);
        assert_eq!(forward, backward);
        assert_eq!(forward["a"], 5);
        assert_eq!(forward["b"], 6);
        assert_eq!(forward["c"], 7);
    }

    #[test]
    fn only_the_colliding_name_moves_on_a_partial_collision() {
        let candidate = |name: &str, attempt: u64| match (name, attempt) {
            ("a" | "b", 0) => 1,
            ("b", 1) => 2,
            ("z", _) => 9,
            _ => unreachable!("{name} asked for attempt {attempt}"),
        };
        let values = assign_tag_values(["z", "b", "a"], candidate);
        assert_eq!((values["a"], values["b"], values["z"]), (1, 2, 9));
    }

    #[test]
    #[should_panic(expected = "datatype tag collision")]
    fn two_datatypes_with_one_name_are_refused() {
        render_struct_idx(&program(&[
            (0, "p", "m::A", false),
            (1, "p", "m::A", false),
        ]));
    }
}
