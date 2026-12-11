// Copyright (c) Asymptotic Labs
// SPDX-License-Identifier: Apache-2.0

//! Utilities for extracting Move package information

use move_model::model::{GlobalEnv, ModuleEnv};
use std::fs::read_to_string;
use std::path::{Path, PathBuf};
use toml::{from_str, Value};

/// Extract package name from module by parsing its source location and finding Move.toml
/// For native/framework modules without a Move.toml, returns the module's address as package name
pub fn extract_package_name(env: &GlobalEnv, module_env: &ModuleEnv) -> String {
    let file_path = env.get_file(module_env.get_loc().file_id());
    package_name_of_source(Path::new(""), Path::new(file_path))
        .unwrap_or_else(|| format!("{}", module_env.get_name().addr()))
}

/// The package name `extract_package_name` finds for a module whose source is
/// `source`: that of the nearest `Move.toml` above it that names a package,
/// which is not the package's own manifest when another lies between the two.
/// `source` is the path the model was given, and a relative one is read from
/// `base`. The generation cache keys this lookup, so it has to stay the one
/// generation makes.
pub fn package_name_of_source(base: &Path, source: &Path) -> Option<String> {
    let current_dir = source.parent()?;
    parse_package_name_from_toml(base.join(current_dir).join("Move.toml"))
        .or_else(|| package_name_of_source(base, current_dir))
}

/// Parse the package name from a Move.toml file using proper TOML parsing
fn parse_package_name_from_toml(toml_path: PathBuf) -> Option<String> {
    Some(
        from_str::<Value>(&read_to_string(toml_path).ok()?)
            .ok()?
            .get("package")?
            .get("name")?
            .as_str()?
            .to_string(),
    )
}
