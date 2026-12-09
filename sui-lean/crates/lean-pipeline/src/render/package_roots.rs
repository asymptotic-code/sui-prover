//! Lean root of each Move package.
//!
//! A package's root names its output directory, its Lake library, the head
//! of every import path and namespace, and its proof-overlay directory. Move
//! package names are case-sensitive; the filesystems Lake builds on (APFS,
//! NTFS) are not, so `Pyth` and `pyth` would share one directory there and
//! one of them would import the other's files. The root is therefore decided
//! once, here, and stored as `Module::package_name`: nothing downstream sees
//! the raw Move name.
//!
//! Rule: within a set of names equal under case folding, the byte-wise
//! smallest keeps its name and every other gets `<name>_case<mask>`, where
//! `mask` is the hex bitmask of the positions holding a non-lowercase
//! character (first character = lowest bit). The winner depends only on the
//! set of names, and a renamed root only on its own name, so neither moves
//! with iteration order or when an unrelated package joins the graph. ASCII
//! uppercase sorts before lowercase, so the conventionally capitalized name
//! -- the one bundled models and committed proof overlays already use --
//! is the one that stays put.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use super::function::name_is_lemma_package;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PackageRootError {
    /// A package the pipeline recognises by its literal name would have to
    /// be renamed, which would silently strip its bundled-model treatment.
    ReservedPackageRenamed { package: String, kept: String },
    /// Two roots are still equal under case folding after disambiguation.
    RootsCollide {
        first_package: String,
        second_package: String,
        first_root: String,
        second_root: String,
    },
}

impl fmt::Display for PackageRootError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ReservedPackageRenamed { package, kept } => write!(
                f,
                "Move package `{package}` is identified by name by the Lean pipeline, but \
                 package `{kept}` differs from it only by case and sorts first, so `{package}` \
                 cannot keep its Lean root; rename package `{kept}`"
            ),
            Self::RootsCollide {
                first_package,
                second_package,
                first_root,
                second_root,
            } => write!(
                f,
                "Move packages `{first_package}` and `{second_package}` map to Lean roots \
                 `{first_root}` and `{second_root}`, which differ only by case; rename one of \
                 the packages"
            ),
        }
    }
}

impl std::error::Error for PackageRootError {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackageRoots {
    roots: BTreeMap<String, String>,
}

impl PackageRoots {
    pub fn new<I, S>(package_names: I) -> Result<Self, PackageRootError>
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        let names: BTreeSet<String> = package_names.into_iter().map(Into::into).collect();
        let mut by_fold: BTreeMap<String, Vec<&String>> = BTreeMap::new();
        for name in &names {
            by_fold.entry(case_fold(name)).or_default().push(name);
        }

        let mut roots = BTreeMap::new();
        for group in by_fold.values() {
            let kept = group[0];
            roots.insert(kept.clone(), kept.clone());
            for name in &group[1..] {
                if is_name_matched_package(name) {
                    return Err(PackageRootError::ReservedPackageRenamed {
                        package: (*name).clone(),
                        kept: kept.clone(),
                    });
                }
                roots.insert((*name).clone(), format!("{name}_case{}", case_mask(name)));
            }
        }

        let mut by_root_fold: BTreeMap<String, (&String, &String)> = BTreeMap::new();
        for (name, root) in &roots {
            if let Some((first_package, first_root)) =
                by_root_fold.insert(case_fold(root), (name, root))
            {
                return Err(PackageRootError::RootsCollide {
                    first_package: first_package.clone(),
                    second_package: name.clone(),
                    first_root: first_root.clone(),
                    second_root: root.clone(),
                });
            }
        }

        Ok(Self { roots })
    }

    pub fn renamed(&self) -> impl Iterator<Item = (&str, &str)> {
        self.roots
            .iter()
            .filter(|(name, root)| name != root)
            .map(|(name, root)| (name.as_str(), root.as_str()))
    }

    pub fn root(&self, package_name: &str) -> &str {
        self.roots.get(package_name).unwrap_or_else(|| {
            panic!("package `{package_name}` was not registered when Lean roots were assigned")
        })
    }
}

fn case_fold(name: &str) -> String {
    name.to_lowercase()
}

fn is_name_matched_package(name: &str) -> bool {
    name_is_lemma_package(name) || matches!(name, "SuiSpecs" | "SuiSystem")
}

fn case_mask(name: &str) -> String {
    let bits: Vec<bool> = name
        .chars()
        .map(|c| !c.to_lowercase().eq(std::iter::once(c)))
        .collect();
    let digits: String = bits
        .chunks(4)
        .rev()
        .map(|nibble| {
            let value = nibble
                .iter()
                .enumerate()
                .fold(0u32, |acc, (bit, set)| acc | (u32::from(*set) << bit));
            std::char::from_digit(value, 16).expect("a nibble is a hex digit")
        })
        .collect();
    let trimmed = digits.trim_start_matches('0');
    if trimmed.is_empty() {
        "0".to_string()
    } else {
        trimmed.to_string()
    }
}
