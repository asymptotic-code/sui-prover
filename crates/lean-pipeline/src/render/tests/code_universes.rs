//! Constructor order of the generated code universes (`TyCode`, `BagU`,
//! `ObjType`).

use crate::ir::Type;
use crate::render::bag_universe::write_bagu_file;
use crate::render::dyn_type_universe::{write_ty_code_file, DynTypeUniverse, WrappingStruct};
use crate::render::obj_type_universe::{write_obj_type_file, ObjTypeUniverse};

use super::fixtures::*;

/// `LeanMaxCtorTag` in `lean.h`: the highest index at which the pinned Lean
/// compiles a constructor that carries fields.
const LEAN_MAX_CTOR_TAG: usize = 243;

/// With the plain types first, 250 of them pushed the generic ones past the
/// limit, and the interp file failed with "tag for constructor ... is too big,
/// this is a limitation of the current runtime".
#[test]
fn plain_types_do_not_use_up_the_tags_generic_types_need() {
    let mut program = empty_program();
    for id in 0..253 {
        add_struct(
            &mut program,
            id,
            simple_struct(0, &format!("S{id}"), vec![]),
        );
    }
    let leaves: Vec<Type> = (0..250)
        .map(|struct_id| Type::Struct {
            struct_id,
            type_args: vec![],
        })
        .collect();
    let wrappings: Vec<WrappingStruct> = (250..253)
        .map(|struct_id| WrappingStruct {
            struct_id,
            arity: 2,
        })
        .collect();

    let dir = tempfile::tempdir().unwrap();
    let objects = ObjTypeUniverse {
        leaves: leaves.clone(),
        wrappings: wrappings.clone(),
    };
    let values = DynTypeUniverse { leaves, wrappings };
    write_ty_code_file(&values, &program, dir.path()).unwrap();
    write_bagu_file(&values, &program, dir.path()).unwrap();
    write_obj_type_file(&objects, &program, dir.path()).unwrap();

    for name in ["TyCode", "BagU", "ObjType"] {
        let path = dir.path().join(format!("Generated/{name}.lean"));
        let text = std::fs::read_to_string(path).unwrap();
        let constructors: Vec<&str> = text.lines().filter(|l| l.starts_with("  | ")).collect();
        assert_eq!(constructors.len(), 254, "{name}");
        let last_with_fields = constructors.iter().rposition(|c| c.contains('(')).unwrap();
        assert!(
            last_with_fields <= LEAN_MAX_CTOR_TAG,
            "{name}: `{}` has index {last_with_fields}",
            constructors[last_with_fields]
        );
    }
}
