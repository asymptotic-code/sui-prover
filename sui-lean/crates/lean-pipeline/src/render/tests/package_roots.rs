use super::super::package_roots::{PackageRootError, PackageRoots};

fn roots(names: &[&str]) -> PackageRoots {
    PackageRoots::new(names.iter().copied()).unwrap()
}

#[test]
fn packages_without_a_case_collision_keep_their_names() {
    let names = [
        "Sui",
        "MoveStdlib",
        "upshift_vaults",
        "Pyth",
        "Wormhole",
        "",
    ];
    let roots = roots(&names);
    for name in names {
        assert_eq!(roots.root(name), name);
    }
}

#[test]
fn case_colliding_packages_get_roots_that_differ_case_insensitively() {
    let roots = roots(&["Pyth", "pyth", "Wormhole", "wormhole", "specs"]);

    assert_eq!(roots.root("Pyth"), "Pyth");
    assert_eq!(roots.root("Wormhole"), "Wormhole");
    assert_eq!(roots.root("specs"), "specs");
    assert_eq!(roots.root("pyth"), "pyth_case0");
    assert_eq!(roots.root("wormhole"), "wormhole_case0");

    let folded: std::collections::BTreeSet<String> =
        ["Pyth", "pyth", "Wormhole", "wormhole", "specs"]
            .iter()
            .map(|name| roots.root(name).to_lowercase())
            .collect();
    assert_eq!(folded.len(), 5);
}

#[test]
fn every_loser_of_a_collision_gets_its_own_root() {
    let roots = roots(&["ab", "Ab", "aB", "AB"]);

    assert_eq!(roots.root("AB"), "AB");
    assert_eq!(roots.root("Ab"), "Ab_case1");
    assert_eq!(roots.root("aB"), "aB_case2");
    assert_eq!(roots.root("ab"), "ab_case0");
}

#[test]
fn case_mask_covers_names_longer_than_one_nibble() {
    let roots = roots(&["ABCDEFGHI", "abcdEfghI"]);

    assert_eq!(roots.root("ABCDEFGHI"), "ABCDEFGHI");
    assert_eq!(roots.root("abcdEfghI"), "abcdEfghI_case110");
}

#[test]
fn roots_do_not_depend_on_input_order_or_repetition() {
    let forward = roots(&["Pyth", "pyth", "pYth", "Wormhole", "wormhole", "specs"]);
    let backward = roots(&["specs", "wormhole", "Wormhole", "pYth", "pyth", "Pyth"]);
    let repeated = roots(&[
        "pyth", "specs", "Pyth", "pyth", "wormhole", "pYth", "Wormhole", "specs",
    ]);

    assert_eq!(forward, backward);
    assert_eq!(forward, repeated);
    assert_eq!(forward.root("Pyth"), "Pyth");
    assert_eq!(
        forward.renamed().collect::<Vec<_>>(),
        [
            ("pYth", "pYth_case2"),
            ("pyth", "pyth_case0"),
            ("wormhole", "wormhole_case0"),
        ]
    );
}

#[test]
fn a_loser_keeps_its_root_when_another_package_joins_the_collision() {
    let pair = roots(&["Pyth", "pyth"]);
    let triple = roots(&["Pyth", "pyth", "pYth"]);

    assert_eq!(pair.root("pyth"), triple.root("pyth"));
    assert_eq!(triple.root("pYth"), "pYth_case2");
}

#[test]
fn a_disambiguated_root_that_collides_with_a_real_package_is_an_error() {
    let error = PackageRoots::new(["Pyth", "pyth", "PYTH_CASE0"]).unwrap_err();

    assert!(matches!(error, PackageRootError::RootsCollide { .. }));
    let message = error.to_string();
    assert!(message.contains("`pyth`") && message.contains("`PYTH_CASE0`"));
}

#[test]
fn renaming_a_package_the_pipeline_matches_by_name_is_an_error() {
    let error = PackageRoots::new(["SUI", "Sui"]).unwrap_err();

    assert_eq!(
        error,
        PackageRootError::ReservedPackageRenamed {
            package: "Sui".to_string(),
            kept: "SUI".to_string(),
        }
    );
}

#[test]
#[should_panic(expected = "was not registered")]
fn asking_for_an_unregistered_package_panics() {
    roots(&["Pyth"]).root("pyth");
}
