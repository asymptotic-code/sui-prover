use codespan_reporting::diagnostic::Severity;
use itertools::Itertools;
use move_core_types::account_address::AccountAddress;
use move_model::model::{FunctionEnv, GlobalEnv};
use move_package::{
    package_lock::PackageLock, resolution::resolution_graph::ResolvedGraph,
    source_package::layout::SourcePackageLayout, BuildConfig as MoveBuildConfig,
};
use move_stackless_bytecode::{
    function_target_pipeline::{
        FunctionHolderTarget, FunctionTargetPipeline, FunctionTargetsHolder,
    },
    package_targets::PackageTargets,
};
use std::panic::{self, AssertUnwindSafe};
use std::path::{Path, PathBuf};
use std::str::FromStr;
use termcolor::Buffer;

use crate::{
    legacy_builder::ModelBuilderLegacy, prove::BuildConfig, system_dependencies::implicit_deps_for,
};

pub fn build_model(
    path: Option<&Path>,
    build_config: Option<BuildConfig>,
) -> Result<GlobalEnv, anyhow::Error> {
    let (move_build_config, rerooted_path) = move_build_config(path, build_config)?;
    move_model_for_package_legacy(move_build_config, &rerooted_path)
}

/// Reroots into the package, then the Move build config the model is built
/// with: the lock file beside the manifest and the implicit system packages.
fn move_build_config(
    path: Option<&Path>,
    build_config: Option<BuildConfig>,
) -> Result<(MoveBuildConfig, PathBuf), anyhow::Error> {
    let rerooted_path = reroot_path(path)?;
    let mut config = resolve_lock_file_path(
        build_config.unwrap_or_default().into(),
        Some(&rerooted_path),
    )?;
    config.implicit_dependencies = implicit_deps_for(&rerooted_path);
    Ok((config, rerooted_path))
}

/// A package resolved against its dependencies, before anything is compiled:
/// every package the model will be built from, where it is on disk, and the
/// addresses it resolved to.
pub struct ResolvedPackage {
    pub graph: ResolvedGraph,
    flags: move_compiler::Flags,
    path: PathBuf,
}

/// The Lean backend's resolution: `build_model`'s, plus a development
/// `published-at` for a package at 0x0, with builder panics reported as errors.
pub fn resolve_package(
    path: Option<&Path>,
    build_config: Option<BuildConfig>,
) -> Result<ResolvedPackage, anyhow::Error> {
    let (config, path) = move_build_config(path, build_config)?;
    let flags = config.compiler_flags();
    catching_model_panics(&path.clone(), move || {
        let mut graph =
            config.resolution_graph_for_package(&path, None, &mut Buffer::no_color())?;
        apply_development_published_at(&mut graph, &path)?;
        Ok(ResolvedPackage { graph, flags, path })
    })
}

pub fn build_resolved_model(resolved: ResolvedPackage) -> Result<GlobalEnv, anyhow::Error> {
    let ResolvedPackage { graph, flags, path } = resolved;
    catching_model_panics(&path, move || {
        let _mutx = PackageLock::lock();
        ModelBuilderLegacy::create(graph).build_model(flags)
    })
}

// The legacy model builder and the upstream resolution graph step can panic on
// Move source incompatibilities (e.g. `module not found: ghost`, missing methods
// on upstream types after a Sui framework bump) before producing a structured
// error. Catch the panic and surface it as an `anyhow::Error` naming the package.
fn catching_model_panics<T>(
    path: &Path,
    step: impl FnOnce() -> Result<T, anyhow::Error>,
) -> Result<T, anyhow::Error> {
    match panic::catch_unwind(AssertUnwindSafe(step)) {
        Ok(result) => result,
        Err(panic_payload) => Err(anyhow::anyhow!(
            "Move model builder panicked while building `{}`: {}",
            path.display(),
            panic_message(&panic_payload)
        )),
    }
}

fn panic_message(payload: &Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = payload.downcast_ref::<&'static str>() {
        return (*s).to_string();
    }
    if let Some(s) = payload.downcast_ref::<String>() {
        return s.clone();
    }
    "<non-string panic payload>".to_string()
}

pub fn move_model_for_package_legacy(
    config: MoveBuildConfig,
    path: &Path,
) -> Result<GlobalEnv, anyhow::Error> {
    let flags = config.compiler_flags();
    let resolved_graph =
        config.resolution_graph_for_package(path, None, &mut Buffer::no_color())?;
    let _mutx = PackageLock::lock(); // held until function returns

    ModelBuilderLegacy::create(resolved_graph).build_model(flags)
}

/// Test-only version of `move_model_for_package_legacy` that skips the global PackageLock.
///
/// This is safe for tests because each test runs in an isolated tempdir with its own
/// Move.toml and dependencies, so there's no risk of filesystem conflicts that the
/// lock normally protects against.
///
/// Using this unlocked version allows tests to build models in parallel, dramatically
/// improving test performance (from ~30min to ~2-3min for the full suite).
///
/// # Safety
/// Do NOT use this in production code - only for isolated test environments!
#[doc(hidden)]
pub fn move_model_for_package_legacy_unlocked(
    config: MoveBuildConfig,
    path: &Path,
) -> Result<GlobalEnv, anyhow::Error> {
    let flags = config.compiler_flags();
    let resolved_graph =
        config.resolution_graph_for_package(path, None, &mut Buffer::no_color())?;
    // Skip PackageLock for isolated test environments

    ModelBuilderLegacy::create(resolved_graph).build_model(flags)
}

pub(crate) fn apply_development_published_at(
    graph: &mut ResolvedGraph,
    package_path: &Path,
) -> Result<(), anyhow::Error> {
    let Some(package_name) = toml_string(package_path.join("Move.toml"), "package", "name")? else {
        return Ok(());
    };
    let development_manifest = package_path.join("Move.development.toml");
    if let Some(development_address) =
        toml_string(&development_manifest, "addresses", &package_name)?
    {
        let development_address =
            AccountAddress::from_str(&development_address).map_err(|err| {
                anyhow::anyhow!(
                    "invalid Move.development.toml address `{}` for `{}`: {}",
                    development_address,
                    package_name,
                    err
                )
            })?;
        if development_address != AccountAddress::ZERO {
            return Ok(());
        }
    }
    let Some(published_at) = toml_string(&development_manifest, "package", "published-at")? else {
        return Ok(());
    };
    let address = AccountAddress::from_str(&published_at).map_err(|err| {
        anyhow::anyhow!(
            "invalid Move.development.toml published-at address `{}`: {}",
            published_at,
            err
        )
    })?;
    let root = graph.root_package();
    if let Some(pkg) = graph.package_table.get_mut(&root) {
        let package_name = package_name.into();
        let should_apply = pkg
            .resolved_table
            .get(&package_name)
            .map_or(true, |current| current == &AccountAddress::ZERO);
        if should_apply {
            pkg.resolved_table.insert(package_name, address);
        }
    }
    Ok(())
}

fn toml_string(
    path: impl AsRef<Path>,
    section: &str,
    key: &str,
) -> Result<Option<String>, anyhow::Error> {
    let path = path.as_ref();
    let Ok(contents) = std::fs::read_to_string(path) else {
        return Ok(None);
    };
    let mut in_section = false;
    for line in contents.lines() {
        let line = line.split('#').next().unwrap_or("").trim();
        if line.is_empty() {
            continue;
        }
        if let Some(name) = line.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
            in_section = name.trim() == section;
            continue;
        }
        if !in_section {
            continue;
        }
        let Some((found_key, value)) = line.split_once('=') else {
            continue;
        };
        if found_key.trim() != key {
            continue;
        }
        let value = value.trim();
        if let Some(value) = value.strip_prefix('"').and_then(|s| s.strip_suffix('"')) {
            return Ok(Some(value.to_string()));
        }
        anyhow::bail!("expected string value for `{}` in {}", key, path.display());
    }
    Ok(None)
}

fn resolve_lock_file_path(
    mut build_config: MoveBuildConfig,
    package_path: Option<&Path>,
) -> Result<MoveBuildConfig, anyhow::Error> {
    if build_config.lock_file.is_none() {
        let package_root = reroot_path(package_path)?;
        let lock_file_path = package_root.join(SourcePackageLayout::Lock.path());
        build_config.lock_file = Some(lock_file_path);
    }
    Ok(build_config)
}

fn reroot_path(path: Option<&Path>) -> anyhow::Result<PathBuf> {
    let path = path
        .map(Path::canonicalize)
        .unwrap_or_else(|| PathBuf::from(".").canonicalize())?;
    // Always root ourselves to the package root, and then compile relative to that.
    let rooted_path = SourcePackageLayout::try_find_root(&path)?;
    std::env::set_current_dir(rooted_path)?;

    Ok(PathBuf::from("."))
}

#[allow(dead_code)] // This function is used in external cli
pub fn build_model_with_target(
    path: Option<&Path>,
) -> anyhow::Result<(GlobalEnv, PathBuf, FunctionTargetsHolder)> {
    let (move_build_config, rerooted_path) = move_build_config(path, None)?;
    let model = move_model_for_package_legacy(move_build_config, &rerooted_path)?;

    if model.has_errors() {
        let mut error_writer = Buffer::no_color();
        model.report_diag(&mut error_writer, Severity::Error);
        let diagnostic_output = String::from_utf8_lossy(&error_writer.into_inner()).to_string();
        return Err(anyhow::anyhow!(
            "Move Model compiled with errors.\n{}",
            diagnostic_output
        ));
    }

    let package_targets = PackageTargets::new(&model, Default::default(), true, None);
    let mut targets = FunctionTargetsHolder::new(
        Default::default(),
        &package_targets,
        FunctionHolderTarget::All,
    );

    for module in model.get_modules() {
        for func_env in module.get_functions() {
            targets.add_target(&func_env);
        }
    }
    targets.resolve_loop_invariants(&model);

    Ok((model, rerooted_path, targets))
}

#[allow(dead_code)] // This function can be used in external cli
pub fn get_all_funs_in_topological_order<'env>(
    env: &'env GlobalEnv,
    targets: &'env FunctionTargetsHolder,
    only_targeted: bool,
) -> Vec<FunctionEnv<'env>> {
    let mut results = vec![];
    let graph = FunctionTargetPipeline::build_call_graph(env, targets);
    let sccs = petgraph::algo::kosaraju_scc(&graph);
    sccs.iter()
        .map(|scc| scc.iter().map(|node_idx| graph[*node_idx]).collect_vec())
        .for_each(|scc| {
            for qid in &scc {
                let fenv = env.get_function(*qid);
                if !only_targeted || fenv.module_env.is_target() {
                    results.push(fenv);
                }
            }
        });

    results
}
