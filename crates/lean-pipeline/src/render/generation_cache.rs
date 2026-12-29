//! Generated projects kept under a hash of everything they were generated
//! from, beside the project's Lake store, so a second generation of the same
//! inputs publishes the first one's files instead of rendering them again.
//!
//! An entry is one manifest, `entries/<key>.toml`, naming content-addressed
//! blobs under `blobs/`. Blobs are written first and the manifest is renamed
//! into place last, so an entry is whole or absent. Every blob is hashed
//! again when it is read; an entry that fails is removed and reads as a miss.
//! Nothing here removes a sound entry.
//!
//! A hit goes through the renderer's own publication (`RenderPlan`) and its
//! own proof-source application, so the owned-file manifest, the stale files
//! that get removed, the preserved roots and the never-replace rule for proof
//! sources are the ones a render applies, not a copy of them.
//!
//! An entry does not depend on what the proof shards say. The outputs that
//! do (`lakefile.lean` with its `SourceProofs` roots, `obligations.toml` with
//! its `proof_drift` rows, the shards a render seeds) are not kept: the entry
//! keeps what the program decided for them, and a hit applies that to the
//! overlay as it is then, through the renderer's own steps. So a proof edit
//! keeps the key, and the restored project is the one a render of the edited
//! overlay writes.

use std::collections::{BTreeMap, BTreeSet};
use std::io::Write as _;
use std::path::{Component, Path, PathBuf};

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use super::materialize::{BootstrapPolicy, RenderPlan};
use super::{
    add_unowned_generated_removals, apply_source_proof_updates_locked, locked_render_output,
    path_relative_to, proof_automation_dependencies, remove_empty_retired_scaffold_directories,
    resolved_location, write_proof_dependent_outputs, ProofDependentInputs, RenderError,
    RenderOutputLock, RenderResult, RenderedProject, PROOF_DIRECTORY_LOCK,
};

const FORMAT: u32 = 2;

/// The outputs `write_proof_dependent_outputs` writes. An entry does not keep
/// them: a hit writes them again against the overlay it finds.
const PROOF_DEPENDENT_FILES: [&str; 2] = ["lakefile.lean", "obligations.toml"];

/// The overlay files whose content a render reads: the native models under
/// `natives/` and the package's policy file. Every other file in the overlay
/// is a proof shard or helper, read only by the proof application, which a
/// hit runs again; for those only the name is keyed.
fn content_is_read(relative: &Path) -> bool {
    relative.starts_with("natives") || relative == Path::new(super::native_models::POLICY_FILE)
}

fn file_state(relative: &Path, contents: &[u8]) -> String {
    if content_is_read(relative) {
        format!("F{}", sha256_hex(contents))
    } else {
        "F".to_string()
    }
}

#[derive(Serialize, Deserialize)]
struct Entry {
    format: u32,
    key: String,
    user_packages: Vec<String>,
    lemma_libs: Vec<String>,
    removals: Vec<String>,
    /// A digest of everything else the entry lists, so a manifest cut short
    /// between two tables does not read as a smaller, sound entry.
    listing: String,
    #[serde(default)]
    files: Vec<EntryFile>,
    /// `ProofDependentInputs`, as JSON.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    proof_inputs: Option<EntryFile>,
}

#[derive(Serialize, Deserialize)]
struct EntryFile {
    path: String,
    sha256: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    mode: Option<u32>,
}

impl Entry {
    fn listing(&self) -> String {
        let mut digest = Sha256::new();
        for names in [&self.user_packages, &self.lemma_libs, &self.removals] {
            digest.update((names.len() as u64).to_be_bytes());
            for name in names {
                feed(&mut digest, b'N', name.as_bytes());
            }
        }
        for files in [self.files.as_slice(), self.proof_inputs.as_slice()] {
            digest.update((files.len() as u64).to_be_bytes());
            for file in files {
                feed(&mut digest, b'F', file.path.as_bytes());
                feed(&mut digest, b'H', file.sha256.as_bytes());
                feed(&mut digest, b'M', format!("{:?}", file.mode).as_bytes());
            }
        }
        format!("{:x}", digest.finalize())
    }
}

fn cache_error(what: impl Into<String>) -> RenderError {
    RenderError::Io { what: what.into() }
}

/// The cache that belongs to a Lake store: a directory inside it, beside the
/// `artifacts` and `outputs` Lake keeps there and reads nothing else of, so it
/// shares the store's filesystem and lifetime and travels wherever the store
/// is carried.
pub const DIRECTORY: &str = "sui-lean-generations";

pub fn root_in(store: &Path) -> PathBuf {
    store.join(DIRECTORY)
}

pub fn inherited_root() -> Option<PathBuf> {
    Some(root_in(&super::inherited_lake_store()?))
}

fn feed(digest: &mut Sha256, tag: u8, bytes: &[u8]) {
    digest.update([tag]);
    digest.update((bytes.len() as u64).to_be_bytes());
    digest.update(bytes);
}

fn feed_path(digest: &mut Sha256, tag: u8, path: &Path) {
    feed(digest, tag, path.as_os_str().as_encoded_bytes());
}

/// Every entry beneath `directory`, by name, kind and content. Nothing is
/// skipped: what a render ignores is the renderer's to know, not this
/// digest's to assume.
fn feed_tree(digest: &mut Sha256, root: &Path, directory: &Path) -> RenderResult<()> {
    let mut entries = std::fs::read_dir(directory)
        .and_then(|entries| entries.collect::<Result<Vec<_>, _>>())
        .map_err(|error| cache_error(format!("read {}: {error}", directory.display())))?;
    entries.sort_by_key(std::fs::DirEntry::file_name);
    for entry in entries {
        let path = entry.path();
        let relative = path
            .strip_prefix(root)
            .expect("walked entry is beneath its root");
        let metadata = std::fs::symlink_metadata(&path)
            .map_err(|error| cache_error(format!("inspect {}: {error}", path.display())))?;
        if metadata.file_type().is_symlink() {
            feed_path(digest, b'L', relative);
            let target = std::fs::read_link(&path)
                .map_err(|error| cache_error(format!("read link {}: {error}", path.display())))?;
            feed_path(digest, b'T', &target);
        } else if metadata.is_dir() {
            feed_path(digest, b'D', relative);
            feed_tree(digest, root, &path)?;
        } else if metadata.is_file() {
            feed_path(digest, b'F', relative);
            let contents = std::fs::read(&path)
                .map_err(|error| cache_error(format!("read {}: {error}", path.display())))?;
            feed(digest, b'C', &contents);
        } else {
            return Err(cache_error(format!("unsupported entry {}", path.display())));
        }
    }
    Ok(())
}

/// The model bundle a render would read: where it is, every byte under it,
/// and the vendored automation the generated lakefile will name. The vendor
/// trees are resolved and checked against their pinned digests by the
/// renderer's own function, so a tree a render would refuse fails here too.
pub fn model_bundle_digest(lemmas_dir: &Path) -> RenderResult<String> {
    let lemmas_dir = lemmas_dir
        .canonicalize()
        .map_err(|error| cache_error(format!("canonicalize {}: {error}", lemmas_dir.display())))?;
    let mut digest = Sha256::new();
    feed_path(&mut digest, b'B', &lemmas_dir);
    feed_tree(&mut digest, &lemmas_dir, &lemmas_dir)?;
    for dependency in proof_automation_dependencies(Some(&lemmas_dir))? {
        feed(&mut digest, b'V', dependency.name.as_bytes());
        feed(&mut digest, b'V', dependency.config_file.as_bytes());
        feed_path(&mut digest, b'V', &dependency.directory);
    }
    Ok(format!("{:x}", digest.finalize()))
}

/// Which file or directory this is and when it last changed: its device and
/// inode, its size, and its modification and status-change times. Content
/// says what an input holds now. This says whether it held anything else in
/// between: an edit that was put back, or an entry added to a directory and
/// taken away again, leaves the content as it was and this not.
#[cfg(unix)]
pub fn identity(metadata: &std::fs::Metadata) -> String {
    use std::os::unix::fs::MetadataExt as _;
    format!(
        "{}:{}:{}:{}.{}:{}.{}",
        metadata.dev(),
        metadata.ino(),
        metadata.size(),
        metadata.mtime(),
        metadata.mtime_nsec(),
        metadata.ctime(),
        metadata.ctime_nsec()
    )
}

#[cfg(windows)]
pub fn identity(metadata: &std::fs::Metadata) -> String {
    use std::os::windows::fs::MetadataExt as _;
    format!(
        "{}:{}:{}",
        metadata.file_size(),
        metadata.creation_time(),
        metadata.last_write_time()
    )
}

/// What a render reads from the package besides its Move sources: the proof
/// overlay's layout (every entry by name and kind, which decides the shards
/// that are seeded and the `SourceProofs` roots) and the content of the files
/// it reads (`content_is_read`), the loop-termination registry, and where the
/// overlay lies relative to the output, which the generated lakefile spells
/// out. A missing overlay and an empty one are the same input: the render
/// creates it before reading it. What a proof shard or helper says is not an
/// input: a hit applies the proof sources to the overlay it finds.
///
/// The overlay is kept entry by entry rather than as one hash, because a
/// render adds to it: after one, the overlay must be what was keyed plus
/// exactly the proof sources that render created (`follows`).
///
/// `identities` is not part of the digest. It holds the `identity` of the
/// overlay (under the empty path), of each directory, link and read file in
/// it and of the registry, for `follows` to tell an input that stayed from one
/// that came back.
#[derive(Clone, Default, PartialEq, Eq)]
pub struct PackageInputs {
    layout: String,
    overlay: BTreeMap<PathBuf, String>,
    identities: BTreeMap<PathBuf, String>,
    registry: Option<String>,
}

fn snapshot_tree(
    overlay: &mut BTreeMap<PathBuf, String>,
    identities: &mut BTreeMap<PathBuf, String>,
    root: &Path,
    directory: &Path,
) -> RenderResult<()> {
    let entries = std::fs::read_dir(directory)
        .and_then(|entries| entries.collect::<Result<Vec<_>, _>>())
        .map_err(|error| cache_error(format!("read {}: {error}", directory.display())))?;
    for entry in entries {
        let path = entry.path();
        let relative = path
            .strip_prefix(root)
            .expect("walked entry is beneath its root")
            .to_path_buf();
        let metadata = std::fs::symlink_metadata(&path)
            .map_err(|error| cache_error(format!("inspect {}: {error}", path.display())))?;
        if !metadata.is_file() || content_is_read(&relative) {
            identities.insert(relative.clone(), identity(&metadata));
        }
        let state = if metadata.file_type().is_symlink() {
            let target = std::fs::read_link(&path)
                .map_err(|error| cache_error(format!("read link {}: {error}", path.display())))?;
            format!("L{}", target.display())
        } else if metadata.is_dir() {
            snapshot_tree(overlay, identities, root, &path)?;
            "D".to_string()
        } else if metadata.is_file() {
            if content_is_read(&relative) {
                let contents = std::fs::read(&path)
                    .map_err(|error| cache_error(format!("read {}: {error}", path.display())))?;
                file_state(&relative, &contents)
            } else {
                file_state(&relative, &[])
            }
        } else {
            return Err(cache_error(format!("unsupported entry {}", path.display())));
        };
        overlay.insert(relative, state);
    }
    Ok(())
}

pub fn package_inputs(
    output_dir: &Path,
    proof_overlay_dir: &Path,
    loop_termination_path: &Path,
) -> RenderResult<PackageInputs> {
    let mut digest = Sha256::new();
    feed_path(
        &mut digest,
        b'R',
        &path_relative_to(
            &resolved_location(output_dir)?,
            &resolved_location(proof_overlay_dir)?,
        ),
    );
    let registry = match std::fs::metadata(loop_termination_path) {
        Ok(metadata) => Some(identity(&metadata)),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => None,
        Err(error) => {
            return Err(cache_error(format!(
                "inspect {}: {error}",
                loop_termination_path.display()
            )));
        }
    };
    match std::fs::read(loop_termination_path) {
        Ok(contents) => feed(&mut digest, b'T', &contents),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => digest.update([b'N']),
        Err(error) => {
            return Err(cache_error(format!(
                "read {}: {error}",
                loop_termination_path.display()
            )));
        }
    }
    let mut overlay = BTreeMap::new();
    let mut identities = BTreeMap::new();
    match std::fs::symlink_metadata(proof_overlay_dir) {
        Ok(metadata) if metadata.is_dir() => {
            identities.insert(PathBuf::new(), identity(&metadata));
            snapshot_tree(
                &mut overlay,
                &mut identities,
                proof_overlay_dir,
                proof_overlay_dir,
            )?
        }
        Ok(_) => {
            return Err(cache_error(format!(
                "proof overlay is not a directory: {}",
                proof_overlay_dir.display()
            )));
        }
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
        Err(error) => {
            return Err(cache_error(format!(
                "inspect {}: {error}",
                proof_overlay_dir.display()
            )));
        }
    }
    Ok(PackageInputs {
        layout: format!("{:x}", digest.finalize()),
        overlay,
        identities,
        registry,
    })
}

impl PackageInputs {
    pub fn digest(&self) -> String {
        let mut digest = Sha256::new();
        feed(&mut digest, b'P', self.layout.as_bytes());
        for (path, state) in &self.overlay {
            feed_path(&mut digest, b'E', path);
            feed(&mut digest, b'S', state.as_bytes());
        }
        format!("{:x}", digest.finalize())
    }

    /// Whether these inputs, read after `project` was rendered, are `keyed`
    /// with nothing changed but what that render itself wrote into the
    /// overlay: each proof source it created, with the bytes it created it
    /// with, the directories leading to one, and the writer's lock file
    /// beside one. Every keyed entry must also still be the entry it was,
    /// unchanged since: the render read the overlay between the two reads
    /// compared here, and content that left and came back in that time is
    /// not what it read. A directory the render created an entry in did
    /// change, by gaining it.
    pub fn follows(&self, keyed: &PackageInputs, project: &RenderedProject) -> bool {
        if self.layout != keyed.layout
            || self.registry != keyed.registry
            || keyed
                .overlay
                .iter()
                .any(|(path, state)| self.overlay.get(path) != Some(state))
        {
            return false;
        }
        let gained_an_entry = |path: &Path| {
            project.seeded_proofs.iter().any(|(seeded, _)| {
                seeded
                    .strip_prefix(path)
                    .ok()
                    .and_then(|below| below.components().next())
                    .is_some_and(|entry| !keyed.overlay.contains_key(&path.join(entry)))
            })
        };
        if keyed.identities.iter().any(|(path, identity)| {
            self.identities.get(path) != Some(identity) && !gained_an_entry(path)
        }) {
            return false;
        }
        self.overlay
            .iter()
            .filter(|(path, _)| !keyed.overlay.contains_key(*path))
            .all(|(path, state)| {
                project.seeded_proofs.iter().any(|(seeded, contents)| {
                    if seeded == path {
                        return state == &file_state(path, contents);
                    }
                    let Some(parent) = seeded.parent() else {
                        return false;
                    };
                    (state == "D" && parent.starts_with(path))
                        || (state.starts_with('F') && *path == parent.join(PROOF_DIRECTORY_LOCK))
                })
            })
    }
}

fn sha256_hex(contents: &[u8]) -> String {
    format!("{:x}", Sha256::digest(contents))
}

fn portable(path: &Path) -> RenderResult<String> {
    let mut parts = Vec::new();
    for component in path.components() {
        let Component::Normal(part) = component else {
            return Err(cache_error(format!(
                "not a plain relative path: {}",
                path.display()
            )));
        };
        parts.push(
            part.to_str()
                .ok_or_else(|| cache_error(format!("path is not UTF-8: {}", path.display())))?,
        );
    }
    if parts.is_empty() {
        return Err(cache_error("empty path"));
    }
    Ok(parts.join("/"))
}

fn relative(raw: &str) -> Result<PathBuf, String> {
    let path: PathBuf = raw.split('/').collect();
    if raw.is_empty()
        || !path
            .components()
            .all(|component| matches!(component, Component::Normal(_)))
        || portable(&path).ok().as_deref() != Some(raw)
    {
        return Err(format!("entry names an unsafe path `{raw}`"));
    }
    Ok(path)
}

fn entry_path(root: &Path, key: &str) -> PathBuf {
    root.join("entries").join(format!("{key}.toml"))
}

fn blob_path(root: &Path, sha256: &str) -> PathBuf {
    root.join("blobs").join(&sha256[..2]).join(sha256)
}

pub fn present(root: &Path, key: &str) -> bool {
    valid_key(key) && entry_path(root, key).is_file()
}

fn valid_key(key: &str) -> bool {
    key.len() == 64 && key.bytes().all(|byte| byte.is_ascii_hexdigit())
}

fn write_blob(root: &Path, contents: &[u8]) -> RenderResult<String> {
    let sha256 = sha256_hex(contents);
    let path = blob_path(root, &sha256);
    if std::fs::metadata(&path).is_ok_and(|metadata| metadata.len() == contents.len() as u64) {
        return Ok(sha256);
    }
    let directory = path.parent().expect("blob path has a parent");
    std::fs::create_dir_all(directory)
        .map_err(|error| cache_error(format!("create {}: {error}", directory.display())))?;
    let mut temporary = tempfile::NamedTempFile::new_in(directory)
        .map_err(|error| cache_error(format!("create blob in {}: {error}", directory.display())))?;
    temporary
        .write_all(contents)
        .and_then(|()| temporary.flush())
        .map_err(|error| cache_error(format!("write blob {}: {error}", path.display())))?;
    temporary.persist(&path).map_err(|error| {
        cache_error(format!("publish blob {}: {}", path.display(), error.error))
    })?;
    Ok(sha256)
}

fn contains(haystack: &[u8], needle: &[u8]) -> bool {
    !needle.is_empty()
        && haystack
            .windows(needle.len())
            .any(|window| window == needle)
}

pub enum Store {
    Stored,
    /// Another generation of the same inputs published first.
    Present,
    /// This generation is not one a later hit could reproduce.
    Skipped(String),
}

/// Keep `project` under `key`. `private_paths` are locations that belong to
/// one checkout (its package, its output): a generated file that spells one
/// out would be wrong anywhere else, so such a project is not kept.
pub fn store(
    root: &Path,
    key: &str,
    project: &RenderedProject,
    private_paths: &[PathBuf],
) -> RenderResult<Store> {
    if !valid_key(key) {
        return Err(cache_error(format!("invalid generation key `{key}`")));
    }
    let proof_inputs = project
        .proof_dependent
        .as_ref()
        .map(serde_json::to_vec)
        .transpose()
        .map_err(|error| cache_error(format!("serialize proof-dependent inputs: {error}")))?;
    let kept = |path: &Path| {
        project.proof_dependent.is_none()
            || !PROOF_DEPENDENT_FILES
                .iter()
                .any(|file| path == Path::new(file))
    };
    let named = project
        .files
        .iter()
        .filter(|(path, _)| kept(path))
        .map(|(path, file)| (path.display().to_string(), file.contents()))
        .chain(
            proof_inputs
                .as_deref()
                .map(|contents| ("its proof-dependent inputs".to_string(), contents)),
        );
    for (what, contents) in named {
        for private in private_paths {
            if contains(contents, private.as_os_str().as_encoded_bytes()) {
                return Ok(Store::Skipped(format!(
                    "{what} names the checkout path {}",
                    private.display()
                )));
            }
        }
    }
    let destination = entry_path(root, key);
    if destination.exists() {
        return Ok(Store::Present);
    }
    let mut entry = Entry {
        format: FORMAT,
        key: key.to_string(),
        user_packages: project.user_packages.iter().cloned().collect(),
        lemma_libs: project.lemma_libs.clone(),
        removals: project
            .removals
            .iter()
            .map(|path| portable(path))
            .collect::<RenderResult<_>>()?,
        listing: String::new(),
        files: Vec::new(),
        proof_inputs: None,
    };
    for (path, file) in project.files.iter().filter(|(path, _)| kept(path)) {
        entry.files.push(EntryFile {
            path: portable(path)?,
            sha256: write_blob(root, file.contents())?,
            mode: file.mode(),
        });
    }
    if let Some(contents) = &proof_inputs {
        entry.proof_inputs = Some(EntryFile {
            path: "proof-dependent-inputs.json".to_string(),
            sha256: write_blob(root, contents)?,
            mode: None,
        });
    }
    entry.listing = entry.listing();
    let serialized = toml::to_string(&entry)
        .map_err(|error| cache_error(format!("serialize generation entry: {error}")))?;
    let directory = destination.parent().expect("entry path has a parent");
    std::fs::create_dir_all(directory)
        .map_err(|error| cache_error(format!("create {}: {error}", directory.display())))?;
    let mut temporary = tempfile::NamedTempFile::new_in(directory).map_err(|error| {
        cache_error(format!("create entry in {}: {error}", directory.display()))
    })?;
    temporary
        .write_all(serialized.as_bytes())
        .and_then(|()| temporary.flush())
        .and_then(|()| temporary.as_file().sync_all())
        .map_err(|error| cache_error(format!("write entry {}: {error}", destination.display())))?;
    match temporary.persist_noclobber(&destination) {
        Ok(_) => Ok(Store::Stored),
        Err(error) if error.error.kind() == std::io::ErrorKind::AlreadyExists => Ok(Store::Present),
        Err(error) => Err(cache_error(format!(
            "publish entry {}: {}",
            destination.display(),
            error.error
        ))),
    }
}

struct Loaded {
    plan: RenderPlan,
    proof_inputs: Option<ProofDependentInputs>,
    user_packages: BTreeSet<String>,
    lemma_libs: Vec<String>,
}

struct Unsound {
    reason: String,
    blob: Option<PathBuf>,
}

impl From<String> for Unsound {
    fn from(reason: String) -> Self {
        Self { reason, blob: None }
    }
}

fn read_blob(root: &Path, file: &EntryFile) -> Result<Vec<u8>, Unsound> {
    if !valid_key(&file.sha256) {
        return Err(format!("entry names an invalid blob for `{}`", file.path).into());
    }
    let path = blob_path(root, &file.sha256);
    let contents = std::fs::read(&path)
        .map_err(|error| format!("blob for `{}` is unreadable: {error}", file.path))?;
    if sha256_hex(&contents) != file.sha256 {
        return Err(Unsound {
            reason: format!("blob for `{}` does not match its hash", file.path),
            blob: Some(path),
        });
    }
    Ok(contents)
}

fn load(root: &Path, key: &str) -> Result<Option<Loaded>, Unsound> {
    let serialized = match std::fs::read_to_string(entry_path(root, key)) {
        Ok(serialized) => serialized,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(error) => return Err(format!("entry is unreadable: {error}").into()),
    };
    let entry: Entry =
        toml::from_str(&serialized).map_err(|error| format!("entry does not parse: {error}"))?;
    if entry.format != FORMAT || entry.key != key {
        return Err(format!("entry is format {} for key {}", entry.format, entry.key).into());
    }
    if entry.listing != entry.listing() {
        return Err("entry does not list what it was stored with"
            .to_string()
            .into());
    }
    let mut plan = RenderPlan::new();
    for file in &entry.files {
        let contents = read_blob(root, file)?;
        plan.insert_with_mode(&relative(&file.path)?, contents, file.mode)
            .map_err(|error| format!("entry file `{}`: {error:?}", file.path))?;
    }
    for removal in &entry.removals {
        plan.remove(relative(removal)?)
            .map_err(|error| format!("entry removal `{removal}`: {error:?}"))?;
    }
    let proof_inputs = match &entry.proof_inputs {
        Some(file) => Some(
            serde_json::from_slice(&read_blob(root, file)?)
                .map_err(|error| format!("proof-dependent inputs do not parse: {error}"))?,
        ),
        None => None,
    };
    Ok(Some(Loaded {
        plan,
        proof_inputs,
        user_packages: entry.user_packages.into_iter().collect(),
        lemma_libs: entry.lemma_libs,
    }))
}

pub enum Restore {
    Hit,
    Absent,
    /// The entry was there and failed its checks; it has been removed.
    Discarded(String),
}

/// Publish the project kept under `key` into `output_dir`, after applying
/// its proof sources to the overlay as it is now and writing the outputs that
/// depend on them, the way a render does. An `Err` means the entry is sound
/// but this tree did not take it (the proof application refused the overlay,
/// the output refused the publication); whatever was written is rolled back
/// the way a failed render rolls back, and the caller generates.
pub fn restore(
    root: &Path,
    key: &str,
    output_dir: &Path,
    proof_sources_dir: Option<&Path>,
    output_lock: &RenderOutputLock,
) -> RenderResult<Restore> {
    if !valid_key(key) {
        return Err(cache_error(format!("invalid generation key `{key}`")));
    }
    let Loaded {
        mut plan,
        proof_inputs,
        user_packages,
        lemma_libs,
    } = match load(root, key) {
        Ok(Some(loaded)) => loaded,
        Ok(None) => return Ok(Restore::Absent),
        Err(unsound) => {
            for path in std::iter::once(entry_path(root, key)).chain(unsound.blob) {
                match std::fs::remove_file(&path) {
                    Ok(()) => {}
                    Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
                    Err(error) => eprintln!(
                        "generation cache: could not remove the unsound {}: {error}",
                        path.display()
                    ),
                }
            }
            return Ok(Restore::Discarded(unsound.reason));
        }
    };
    let canonical_output = locked_render_output(output_dir, proof_sources_dir, output_lock)?;
    let proof_inputs = proof_inputs
        .map(|inputs| inputs.beneath(proof_sources_dir))
        .transpose()?;

    let applied = match (&proof_inputs, proof_sources_dir) {
        (Some(inputs), Some(source_dir)) => Some(apply_source_proof_updates_locked(
            source_dir,
            &inputs.source_proof_updates,
        )?),
        _ => None,
    };
    let published = (|| {
        if let Some(inputs) = &proof_inputs {
            let staging_parent = canonical_output
                .parent()
                .ok_or_else(|| cache_error("render output has no parent for staging"))?;
            let staging = tempfile::Builder::new()
                .prefix(".sui-lean-render-")
                .tempdir_in(staging_parent)
                .map_err(|error| {
                    cache_error(format!(
                        "create staging directory under {}: {error}",
                        staging_parent.display()
                    ))
                })?;
            write_proof_dependent_outputs(
                staging.path(),
                proof_sources_dir,
                inputs,
                applied.as_ref(),
            )?;
            for (path, file) in RenderPlan::from_staging_tree(staging.path())?.into_files() {
                plan.insert_with_mode(&path, file.contents().to_vec(), file.mode())?;
            }
        }
        add_unowned_generated_removals(&mut plan, output_dir, &user_packages, &lemma_libs)?;
        plan.publish_with_bootstrap(output_dir, BootstrapPolicy::AdoptExistingPlannedPaths)
    })();
    let publication = match published {
        Ok(publication) => publication,
        Err(error) => {
            return Err(match applied {
                Some(applied) => applied.rollback(error),
                None => error,
            });
        }
    };
    publication.commit()?;
    remove_empty_retired_scaffold_directories(output_dir);
    Ok(Restore::Hit)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::render::acquire_render_output_lock;
    use crate::render::materialize::OWNED_MANIFEST_FILE;

    const KEY: &str = "00000000000000000000000000000000000000000000000000000000000000aa";

    fn project(files: &[(&str, &str)], proofs: &[(&str, &str)]) -> RenderedProject {
        let mut plan = RenderPlan::new();
        for (path, contents) in files {
            plan.insert(path, contents.as_bytes().to_vec()).unwrap();
        }
        RenderedProject {
            files: plan.into_files(),
            removals: vec![PathBuf::from("expected_obligations.toml")],
            user_packages: BTreeSet::from(["pkg".to_string()]),
            lemma_libs: vec!["Prelude".to_string()],
            seeded_proofs: proofs
                .iter()
                .map(|(path, contents)| (PathBuf::from(path), contents.as_bytes().to_vec()))
                .collect(),
            proof_dependent: None,
        }
    }

    /// A rendered project whose generation seeded one proof shard: the shard
    /// and the proof-dependent outputs come from its proof-dependent inputs.
    fn sample() -> RenderedProject {
        let mut sample = project(
            &[
                ("lakefile.lean", "lakefile"),
                ("obligations.toml", "obligations"),
                ("pkg/A.lean", "def a := 1"),
                ("Prelude/P.lean", "def p := 1"),
            ],
            &[(
                "pkg/A_Proofs/a_correct.lean",
                "theorem a_correct := by sorry",
            )],
        );
        sample.proof_dependent = Some(ProofDependentInputs {
            source_proof_updates: vec![super::super::SourceProofUpdate {
                path: PathBuf::from("pkg/A_Proofs/a_correct.lean"),
                root: "pkg.A_Proofs.a_correct".to_string(),
                module_namespace: "pkg.A".to_string(),
                plan: super::super::ProofFilePlan {
                    body: "theorem a_correct := by sorry".to_string(),
                    required_import: "pkg.A".to_string(),
                    stubs: Vec::new(),
                },
            }],
            lakefile: "lakefile\n".to_string(),
            obligations: super::super::ObligationsManifest::default(),
        });
        sample
    }

    struct Tree {
        _temp: tempfile::TempDir,
        output: PathBuf,
        overlay: PathBuf,
    }

    fn tree() -> Tree {
        let temp = tempfile::tempdir().unwrap();
        let output = temp.path().join("output");
        let overlay = temp.path().join("lean");
        Tree {
            _temp: temp,
            output,
            overlay,
        }
    }

    fn restore_into(root: &Path, tree: &Tree) -> RenderResult<Restore> {
        let lock = acquire_render_output_lock(&tree.output, Some(&tree.overlay), None)?;
        restore(root, KEY, &tree.output, Some(&tree.overlay), &lock)
    }

    fn snapshot(directory: &Path) -> Vec<(PathBuf, Vec<u8>)> {
        fn walk(root: &Path, directory: &Path, out: &mut Vec<(PathBuf, Vec<u8>)>) {
            let mut entries: Vec<_> = std::fs::read_dir(directory)
                .unwrap()
                .map(|entry| entry.unwrap().path())
                .collect();
            entries.sort();
            for path in entries {
                if path.is_dir() {
                    walk(root, &path, out);
                } else {
                    out.push((
                        path.strip_prefix(root).unwrap().to_path_buf(),
                        std::fs::read(&path).unwrap(),
                    ));
                }
            }
        }
        let mut out = Vec::new();
        walk(directory, directory, &mut out);
        out
    }

    fn write(path: &Path, contents: &str) {
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, contents).unwrap();
    }

    /// What a render of `project`, which seeds no proof source, leaves: its
    /// plan through the same publication.
    fn render_into(project: &RenderedProject, tree: &Tree) {
        let _lock = acquire_render_output_lock(&tree.output, Some(&tree.overlay), None).unwrap();
        let mut plan = RenderPlan::new();
        for (path, file) in &project.files {
            plan.insert_with_mode(path, file.contents().to_vec(), file.mode())
                .unwrap();
        }
        for removal in &project.removals {
            plan.remove(removal).unwrap();
        }
        add_unowned_generated_removals(
            &mut plan,
            &tree.output,
            &project.user_packages,
            &project.lemma_libs,
        )
        .unwrap();
        plan.publish_with_bootstrap(&tree.output, BootstrapPolicy::AdoptExistingPlannedPaths)
            .unwrap()
            .commit()
            .unwrap();
    }

    fn listing(directory: &Path) -> Vec<(String, String)> {
        snapshot(directory)
            .into_iter()
            .map(|(path, contents)| {
                (
                    portable(&path).unwrap(),
                    String::from_utf8(contents).unwrap(),
                )
            })
            .collect()
    }

    fn pairs(expected: &[(&str, &str)]) -> Vec<(String, String)> {
        expected
            .iter()
            .map(|(path, contents)| (path.to_string(), contents.to_string()))
            .collect()
    }

    #[test]
    fn a_hit_publishes_the_project_and_keeps_what_a_render_keeps() {
        let cache = tempfile::tempdir().unwrap();
        assert!(matches!(
            store(cache.path(), KEY, &sample(), &[]).unwrap(),
            Store::Stored
        ));
        let tree = tree();
        write(&tree.output.join("pkg/Stale.lean"), "stale");
        write(&tree.output.join(".lake/build/keep.olean"), "built");
        write(&tree.output.join("Proofs/Helper.lean"), "helper");
        write(&tree.output.join("expected_obligations.toml"), "old");
        write(&tree.overlay.join("pkg/Other_Proofs/kept.lean"), "kept");
        assert!(matches!(
            restore_into(cache.path(), &tree).unwrap(),
            Restore::Hit
        ));

        let mut output = listing(&tree.output);
        let owned = output
            .iter()
            .position(|(path, _)| path == OWNED_MANIFEST_FILE)
            .map(|index| output.remove(index).1)
            .expect("a hit writes the ownership manifest");
        for path in ["lakefile.lean", "pkg/A.lean", "Prelude/P.lean"] {
            assert!(owned.contains(&format!("\"{path}\"")), "{path}: {owned}");
        }
        assert!(!owned.contains("Stale") && !owned.contains("Helper"));
        let lakefile = output
            .iter()
            .position(|(path, _)| path == "lakefile.lean")
            .map(|index| output.remove(index).1)
            .expect("a hit writes the lakefile");
        assert!(lakefile.starts_with("lakefile\n"), "{lakefile}");
        assert!(lakefile.contains("pkg.A_Proofs.a_correct"), "{lakefile}");
        assert_eq!(
            output,
            pairs(&[
                (".lake/build/keep.olean", "built"),
                ("Prelude/P.lean", "def p := 1"),
                ("Proofs/Helper.lean", "helper"),
                ("obligations.toml", ""),
                ("pkg/A.lean", "def a := 1"),
            ])
        );
        assert_eq!(
            listing(&tree.overlay),
            pairs(&[
                ("pkg/A_Proofs/.sui-lean-proof-directory.lock", ""),
                (
                    "pkg/A_Proofs/a_correct.lean",
                    "theorem a_correct := by sorry"
                ),
                ("pkg/Other_Proofs/kept.lean", "kept"),
            ])
        );
    }

    #[test]
    fn a_manifest_cut_between_two_tables_is_not_a_smaller_entry() {
        let cache = tempfile::tempdir().unwrap();
        store(cache.path(), KEY, &sample(), &[]).unwrap();
        let entry = entry_path(cache.path(), KEY);
        let whole = std::fs::read_to_string(&entry).unwrap();
        let cut = whole.rfind("[[files]]").expect("files are tables");
        let shorter = &whole[..cut];
        assert!(toml::from_str::<Entry>(shorter).is_ok());
        std::fs::write(&entry, shorter).unwrap();
        let tree = tree();
        assert!(matches!(
            restore_into(cache.path(), &tree).unwrap(),
            Restore::Discarded(_)
        ));
        assert!(snapshot(&tree.output).is_empty());
    }

    #[cfg(unix)]
    fn make_files_read_only(directory: &Path) {
        use std::os::unix::fs::PermissionsExt as _;
        for entry in std::fs::read_dir(directory).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                make_files_read_only(&path);
            } else {
                std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o444)).unwrap();
            }
        }
    }

    /// A store restored from its transport has read-only files in writable
    /// directories.
    #[cfg(unix)]
    #[test]
    fn a_restored_read_only_store_still_hits_stores_and_discards() {
        const OTHER: &str = "00000000000000000000000000000000000000000000000000000000000000bb";
        let cache = tempfile::tempdir().unwrap();
        store(cache.path(), KEY, &sample(), &[]).unwrap();
        make_files_read_only(cache.path());

        assert!(matches!(
            restore_into(cache.path(), &tree()).unwrap(),
            Restore::Hit
        ));
        let sibling = project(
            &[("lakefile.lean", "lakefile"), ("pkg/A.lean", "def a := 2")],
            &[],
        );
        assert!(matches!(
            store(cache.path(), OTHER, &sibling, &[]).unwrap(),
            Store::Stored
        ));

        let blob = blob_path(cache.path(), &sha256_hex(b"def a := 1"));
        std::fs::remove_file(&blob).unwrap();
        std::fs::write(&blob, "def a := 1, damaged").unwrap();
        make_files_read_only(cache.path());
        assert!(matches!(
            restore_into(cache.path(), &tree()).unwrap(),
            Restore::Discarded(_)
        ));
        assert!(!blob.exists() && !entry_path(cache.path(), KEY).exists());
        assert!(matches!(
            store(cache.path(), KEY, &sample(), &[]).unwrap(),
            Store::Stored
        ));
        assert!(matches!(
            restore_into(cache.path(), &tree()).unwrap(),
            Restore::Hit
        ));
    }

    /// A package whose overlay holds one proof source, keyed, and how to read
    /// it again.
    fn keyed_overlay(temp: &Path) -> (PathBuf, PathBuf, PackageInputs) {
        let overlay = temp.join("pkg/lean");
        let registry = temp.join("pkg/loop_termination.txt");
        std::fs::create_dir_all(temp.join("pkg/output")).unwrap();
        write(&overlay.join("pkg/B_Proofs/b.lean"), "kept");
        write(&overlay.join("natives/BNatives.lean"), "model");
        let keyed = package_inputs(&temp.join("pkg/output"), &overlay, &registry).unwrap();
        (overlay, registry, keyed)
    }

    fn follows_after(change: impl FnOnce(&Path, &Path)) -> bool {
        let temp = tempfile::tempdir().unwrap();
        let (overlay, registry, keyed) = keyed_overlay(temp.path());
        change(&overlay, &registry);
        package_inputs(&temp.path().join("pkg/output"), &overlay, &registry)
            .unwrap()
            .follows(&keyed, &sample())
    }

    /// Past one tick of a filesystem clock that stamps changes by the tick,
    /// so that the next change is stamped later than the last.
    fn next_tick() {
        std::thread::sleep(std::time::Duration::from_millis(30));
    }

    fn seed(overlay: &Path) {
        write(
            &overlay.join("pkg/A_Proofs/a_correct.lean"),
            "theorem a_correct := by sorry",
        );
        write(
            &overlay.join("pkg/A_Proofs/.sui-lean-proof-directory.lock"),
            "",
        );
    }

    #[test]
    fn after_a_render_the_overlay_may_differ_only_by_what_that_render_seeded() {
        assert!(follows_after(|_, _| {}));
        assert!(follows_after(|overlay, _| seed(overlay)));

        let temp = tempfile::tempdir().unwrap();
        let (overlay, registry, keyed) = keyed_overlay(temp.path());
        seed(&overlay);
        let seeded = package_inputs(&temp.path().join("pkg/output"), &overlay, &registry).unwrap();
        assert_ne!(seeded.digest(), keyed.digest());

        assert!(
            follows_after(|overlay, _| {
                seed(overlay);
                write(&overlay.join("pkg/A_Proofs/a_correct.lean"), "edited since");
            }),
            "what a seeded proof says is not an input"
        );
        assert!(
            follows_after(|overlay, _| write(&overlay.join("pkg/B_Proofs/b.lean"), "changed")),
            "what a proof says is not an input"
        );
        assert!(
            !follows_after(|overlay, _| write(&overlay.join("natives/BNatives.lean"), "changed")),
            "a native model changed"
        );
        assert!(
            !follows_after(|overlay, _| write(&overlay.join("Proofs/Helper.lean"), "new helper")),
            "a file nobody seeded"
        );
        assert!(
            !follows_after(|overlay, _| {
                std::fs::remove_file(overlay.join("pkg/B_Proofs/b.lean")).unwrap()
            }),
            "a keyed file is gone"
        );
        assert!(
            !follows_after(|_, registry| write(registry, "loop")),
            "the registry appeared"
        );
    }

    #[test]
    fn an_overlay_entry_that_left_and_came_back_is_not_the_one_that_was_keyed() {
        assert!(
            !follows_after(|overlay, _| {
                next_tick();
                write(&overlay.join("natives/BNatives.lean"), "changed");
                write(&overlay.join("natives/BNatives.lean"), "model");
            }),
            "a native model was changed and put back"
        );
        assert!(
            !follows_after(|overlay, _| {
                seed(overlay);
                next_tick();
                write(&overlay.join("natives/BNatives.lean"), "changed");
                write(&overlay.join("natives/BNatives.lean"), "model");
            }),
            "a native model was changed and put back beside a seeded proof"
        );
        assert!(
            !follows_after(|overlay, _| {
                std::fs::remove_file(overlay.join("pkg/B_Proofs/b.lean")).unwrap();
                write(&overlay.join("pkg/B_Proofs/b.lean"), "kept");
            }),
            "a keyed file was removed and written again"
        );
        assert!(
            !follows_after(|overlay, _| {
                next_tick();
                write(&overlay.join("pkg/B_Proofs/extra.lean"), "a helper");
                std::fs::remove_file(overlay.join("pkg/B_Proofs/extra.lean")).unwrap();
            }),
            "a file was added beside a keyed one and taken away"
        );
        assert!(
            !follows_after(|overlay, _| {
                next_tick();
                write(&overlay.join("Proofs/Helper.lean"), "a helper");
                std::fs::remove_dir_all(overlay.join("Proofs")).unwrap();
            }),
            "a directory was added to the overlay and taken away"
        );

        let temp = tempfile::tempdir().unwrap();
        let (overlay, registry, _) = keyed_overlay(temp.path());
        write(&registry, "loop");
        let read = || package_inputs(&temp.path().join("pkg/output"), &overlay, &registry).unwrap();
        let keyed = read();
        assert!(read().follows(&keyed, &sample()));
        next_tick();
        write(&registry, "another loop");
        write(&registry, "loop");
        assert_eq!(read().digest(), keyed.digest());
        assert!(
            !read().follows(&keyed, &sample()),
            "the registry was changed and put back"
        );
    }

    #[test]
    fn a_hit_removes_what_an_earlier_generation_owned() {
        let cache = tempfile::tempdir().unwrap();
        let tree = tree();
        render_into(
            &project(&[("pkg/A.lean", "old"), ("pkg/Gone.lean", "gone")], &[]),
            &tree,
        );
        store(
            cache.path(),
            KEY,
            &project(&[("pkg/A.lean", "new")], &[]),
            &[],
        )
        .unwrap();
        assert!(matches!(
            restore_into(cache.path(), &tree).unwrap(),
            Restore::Hit
        ));
        assert_eq!(
            std::fs::read_to_string(tree.output.join("pkg/A.lean")).unwrap(),
            "new"
        );
        assert!(!tree.output.join("pkg/Gone.lean").exists());
    }

    #[test]
    fn a_hit_never_replaces_a_proof_source() {
        let cache = tempfile::tempdir().unwrap();
        store(cache.path(), KEY, &sample(), &[]).unwrap();
        let tree = tree();
        let proof = tree.overlay.join("pkg/A_Proofs/a_correct.lean");
        write(&proof, "theorem a_correct := by simp");
        write(&tree.output.join("pkg/A.lean"), "before");

        assert!(matches!(
            restore_into(cache.path(), &tree).unwrap(),
            Restore::Hit
        ));
        assert_eq!(
            std::fs::read_to_string(&proof).unwrap(),
            "theorem a_correct := by simp"
        );
        assert_eq!(
            std::fs::read_to_string(tree.output.join("pkg/A.lean")).unwrap(),
            "def a := 1"
        );
    }

    #[test]
    fn a_refused_publication_takes_back_the_proof_sources_it_created() {
        let cache = tempfile::tempdir().unwrap();
        store(cache.path(), KEY, &sample(), &[]).unwrap();
        let tree = tree();
        write(&tree.output.join("lakefile.lean/blocker"), "not a file");

        assert!(restore_into(cache.path(), &tree).is_err());
        assert!(!tree.overlay.join("pkg/A_Proofs/a_correct.lean").exists());
        assert!(!tree.output.join("pkg/A.lean").exists());
    }

    #[test]
    fn a_damaged_entry_is_removed_and_reads_as_absent_afterwards() {
        let cache = tempfile::tempdir().unwrap();
        store(cache.path(), KEY, &sample(), &[]).unwrap();
        let blob = blob_path(cache.path(), &sha256_hex(b"def a := 1"));
        std::fs::write(&blob, "def a := 2").unwrap();
        let tree = tree();

        assert!(matches!(
            restore_into(cache.path(), &tree).unwrap(),
            Restore::Discarded(_)
        ));
        assert!(!blob.exists());
        assert!(!entry_path(cache.path(), KEY).exists());
        assert!(snapshot(&tree.output).is_empty());
        assert!(snapshot(&tree.overlay).is_empty());
        assert!(matches!(
            restore_into(cache.path(), &tree).unwrap(),
            Restore::Absent
        ));

        assert!(matches!(
            store(cache.path(), KEY, &sample(), &[]).unwrap(),
            Store::Stored
        ));
        assert!(matches!(
            restore_into(cache.path(), &tree).unwrap(),
            Restore::Hit
        ));
    }

    #[test]
    fn an_entry_missing_a_blob_or_cut_short_is_discarded() {
        for damage in ["missing blob", "truncated blob", "truncated manifest"] {
            let cache = tempfile::tempdir().unwrap();
            store(cache.path(), KEY, &sample(), &[]).unwrap();
            let blob = blob_path(cache.path(), &sha256_hex(b"def a := 1"));
            match damage {
                "missing blob" => std::fs::remove_file(&blob).unwrap(),
                "truncated blob" => std::fs::write(&blob, "def").unwrap(),
                _ => {
                    let entry = entry_path(cache.path(), KEY);
                    let whole = std::fs::read_to_string(&entry).unwrap();
                    std::fs::write(&entry, &whole[..whole.len() / 2]).unwrap();
                }
            }
            let tree = tree();
            assert!(
                matches!(
                    restore_into(cache.path(), &tree).unwrap(),
                    Restore::Discarded(_)
                ),
                "{damage}"
            );
            assert!(snapshot(&tree.output).is_empty(), "{damage}");
            assert!(matches!(
                store(cache.path(), KEY, &sample(), &[]).unwrap(),
                Store::Stored
            ));
            assert!(matches!(
                restore_into(cache.path(), &tree).unwrap(),
                Restore::Hit
            ));
        }
    }

    #[test]
    fn a_generation_that_cannot_be_replayed_elsewhere_is_not_kept() {
        let cache = tempfile::tempdir().unwrap();
        let private = PathBuf::from("/worktrees/one/pkg");
        let named = project(
            &[("lakefile.lean", "srcDir := \"/worktrees/one/pkg/lean\"")],
            &[],
        );
        assert!(matches!(
            store(cache.path(), KEY, &named, &[private]).unwrap(),
            Store::Skipped(_)
        ));
        assert!(!entry_path(cache.path(), KEY).exists());
    }

    #[test]
    fn publishers_of_one_key_leave_one_sound_entry() {
        let cache = tempfile::tempdir().unwrap();
        let outcomes: Vec<Store> = std::thread::scope(|scope| {
            let handles: Vec<_> = (0..8)
                .map(|_| scope.spawn(|| store(cache.path(), KEY, &sample(), &[]).unwrap()))
                .collect();
            handles
                .into_iter()
                .map(|handle| handle.join().unwrap())
                .collect()
        });
        assert_eq!(
            outcomes
                .iter()
                .filter(|outcome| matches!(outcome, Store::Stored))
                .count(),
            1
        );
        assert!(outcomes
            .iter()
            .all(|outcome| matches!(outcome, Store::Stored | Store::Present)));
        let entries: Vec<_> = std::fs::read_dir(cache.path().join("entries"))
            .unwrap()
            .map(|entry| entry.unwrap().file_name())
            .collect();
        assert_eq!(entries, [std::ffi::OsString::from(format!("{KEY}.toml"))]);
        let tree = tree();
        assert!(matches!(
            restore_into(cache.path(), &tree).unwrap(),
            Restore::Hit
        ));
    }

    #[test]
    fn a_store_that_cannot_be_written_reports_an_error_and_keeps_nothing() {
        let temp = tempfile::tempdir().unwrap();
        let blocked = temp.path().join("cache");
        std::fs::write(&blocked, "a file where the cache directory would go").unwrap();
        assert!(store(&blocked, KEY, &sample(), &[]).is_err());
    }

    #[test]
    fn the_package_digest_follows_the_overlay_layout_and_the_files_a_render_reads() {
        let temp = tempfile::tempdir().unwrap();
        let package = temp.path().join("pkg");
        let overlay = package.join("lean");
        let output = package.join("output");
        let registry = package.join("loop_termination.txt");
        std::fs::create_dir_all(&output).unwrap();
        let digest = |output: &Path| {
            package_inputs(output, &overlay, &registry)
                .unwrap()
                .digest()
        };

        let absent = digest(&output);
        std::fs::create_dir_all(&overlay).unwrap();
        assert_eq!(digest(&output), absent);

        let mut seen = BTreeSet::from([absent]);
        std::fs::create_dir(overlay.join("Proofs")).unwrap();
        assert!(seen.insert(digest(&output)));
        write(&overlay.join("pkg/A_Proofs/a.lean"), "one");
        assert!(seen.insert(digest(&output)));
        write(&overlay.join("pkg/A_Proofs/a.lean"), "two");
        assert!(!seen.insert(digest(&output)), "what a proof says");
        write(&overlay.join("natives/ANatives.lean"), "one");
        assert!(seen.insert(digest(&output)));
        write(&overlay.join("natives/ANatives.lean"), "two");
        assert!(seen.insert(digest(&output)));
        write(&overlay.join("native_model_policy.toml"), "");
        assert!(seen.insert(digest(&output)));
        write(
            &overlay.join("native_model_policy.toml"),
            "[datatype_invariants]",
        );
        assert!(seen.insert(digest(&output)));
        write(&registry, "loop");
        assert!(seen.insert(digest(&output)));
        let elsewhere = temp.path().join("elsewhere/output");
        std::fs::create_dir_all(&elsewhere).unwrap();
        assert!(seen.insert(digest(&elsewhere)));
    }

    #[test]
    fn the_cache_sits_inside_the_lake_store() {
        assert_eq!(
            root_in(Path::new("/stores/project.lake-store")),
            PathBuf::from("/stores/project.lake-store/sui-lean-generations")
        );
    }
}
