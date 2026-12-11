//! The Lean 4 backend (`--backend lean`): translates the package's Move code and
//! specs to Lean through the `lean-pipeline` crate, and checks the proofs.

mod audit;
mod generation_cache;
mod lake;
mod lean_pipeline_overrides;
mod lean_test;
mod package_name;
mod prove;
mod test_results;

pub use prove::{build_olean_seed, execute, LeanConfig, LeanGenerationMode};
