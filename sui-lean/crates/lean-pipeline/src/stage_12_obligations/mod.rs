//! Stage 12 -- proof-obligation synthesis.
//!
//! Runs after the late transformation steps, once every
//! companion (`.aborts` / `.requires` / `.asserts` / `.ensures`) is in
//! its final signature shape. Purely additive: for each `#[spec]`
//! wrapper paired with a translated or native impl (via `Program::spec_to_impl`),
//! it emits up to two `FunctionKind::Theorem` proof obligations:
//!
//! - `<impl>_correct`        : `requires -> asserts -> ensures(impl args)`
//! - `<impl>_asserts_correct` : `requires -> (isAborted(impl.aborts args) <-> not asserts)`
//!
//! TARGETLESS prove-specs (`Program::targetless_prove_specs`:
//! `#[spec(prove)]` with no `target=`) are standalone lemmas with no impl
//! to pair with. They get the SAME `_correct` statement with the WRAPPER
//! in the impl slot -- `requires -> (asserts ->) ensures(spec args)` --
//! because that shape references only the spec's own companions; the impl
//! side of a paired obligation drives dispatch and the `target` metadata,
//! never the statement. They get NO `_asserts_correct`: that obligation is
//! an abort-faithfulness claim between an impl and its spec, and with no
//! impl there is nothing to be faithful to. Before this, six sui-system
//! prove-specs -- including the security-relevant frozen-deactivation-rate
//! property -- emitted nothing at all, under a `0 missing` header.
//!
//! WHAT BOOGIE PROVES FOR ONE (and so what `_correct` must say). Upstream
//! calls these SCENARIO SPECS (`PackageTargets::scenario_specs`, the
//! `check_spec_scope` arm with neither a `target=` nor a name-derived
//! implicit target). `translate_spec` verifies each in exactly ONE
//! `AssertsMode`, chosen by `ignore_abort`, and the two modes differ in
//! precisely one way -- what an abort site becomes:
//!
//! - WITHOUT `ignore_abort`: `AssertsMode::Check`. Every `AbortAction::Check`
//!   site (any `can_abort()` op -- `as u64` narrowing included -- and any
//!   call not proven total) emits `assert !$abort_flag`. Boogie therefore
//!   proves TOTALITY *and* the postcondition. The unguarded
//!   `requires -> ensures` rendered here is sound against that: it evaluates
//!   the postcondition in the TOTAL semantics, which coincides with Move's
//!   wherever no abort occurs -- and Boogie has proved none does.
//! - WITH `ignore_abort`: `AssertsMode::Assume`. The same sites emit
//!   `assume !$abort_flag`, so Boogie proves the postcondition ONLY on the
//!   no-abort path and proves NOTHING about aborts. An unguarded rendering
//!   is then strictly stronger than the discharged claim, and provably
//!   FALSE where the total semantics diverges from Move's: `as u64` in
//!   `BoundedNat.convert` wraps (`% 2^64`) exactly where Move aborts, so a
//!   quotient of `2^64` reads as `0` and an inequality flips. Four momentum
//!   obligations were refuted at concrete witnesses that way. The
//!   `not isAborted(wrapper.aborts args)` guard below -- the same guard a
//!   PAIRED `ignore_abort` wrapper already gets, over the wrapper's own
//!   abort face instead of an impl's -- restores the Boogie statement.
//!
//! NOT COVERED, and named rather than papered over: the totality half of
//! the non-`ignore_abort` case has no Lean face. It is a real Boogie check
//! with no obligation here. Synthesizing it would ADD one obligation per
//! such spec (31 across the client fleet when this was written) rather than
//! correct any statement, so it is a separate change with its own
//! re-baseline.
//!
//! TRUSTED pairs (`Program::trusted_spec_to_impl`: `#[spec(target=...)]`
//! without `prove` or with `skip`, plus `run_on="boogie"` specs) get the
//! SAME statements but as `FunctionKind::Axiom` -- assumed, rendered as
//! a Lean `axiom`, never seeded into `<Mod>_Proofs.lean`. Their impl
//! side may be a NATIVE decl: the impl call and its Bool-valued native
//! `.aborts` companion (vs the AbortResult-valued translated shape)
//! both resolve through `lookup_callee` / `spec_target`.
//!
//! UNMODELLED WRAPPERS (`Program::unmodelled_functions`: stage 1 / 2
//! could not translate the wrapper) have no spec companions. A trusted one
//! gets NO axiom. A prove one owns the obligations the rules below give it
//! (`_asserts_correct` as usual, `_correct` always), each stating
//! `not isAborted(<wrapper>.aborts params)`: the renderer emits that
//! companion as `sorry`, so the obligation stays open and audits as `sorry`.
//!
//! `_asserts_correct` is emitted for any PAIRED impl with a `.aborts`
//! companion unless the wrapper's spec has `ignore_abort`; when the wrapper
//! has no `.asserts` (precondition `true`) the RHS is `false`, so the
//! obligation is the totality claim "never aborts". For `ignore_abort`
//! wrappers, `<impl>_correct` is guarded by `not isAborted(<abort face> args)`
//! so the postcondition is checked only on non-aborting paths -- the abort
//! face being the impl's for a paired wrapper and the wrapper's OWN for a
//! targetless one, which is the only one that exists there.
//!
//! The statements are Bool-valued `Expr` trees over the wrapper's spec
//! companions, the impl's `.aborts`, and the three logical-connective
//! natives (`Connective::{Imp,Iff,Neg}`, registered here on demand).
//! `Prop` never enters the IR -- the renderer coerces Bool to Prop at
//! render time. `isAborted` is a `Match` on the `AbortResult` enum.
//!
//! WORLD-WELLFORMEDNESS INJECTION. Every obligation whose impl
//! transitively touches bag-valued dynamic-field storage (a `store_bag_*`
//! World native -- see [`needs_world_wf`]) gets the framework predicate
//! `Dynamic_field.world_wf world` prepended as an extra hypothesis
//! (`world_wf world -> <rest>`), threaded on whichever world param the
//! obligation already quantifies. Bag reads/writes are only sound when
//! every parked bag has unique packed keys; `world_wf` carries that
//! precondition into the proof so clients never write it by hand. The
//! `@[simp]` op-preservation lemmas (`world_wf_*` in
//! `lemmas/natives/Sui/Dynamic_fieldNatives.lean`) discharge it across
//! impure callee bodies -- which obligation proofs UNFOLD -- so NO
//! per-function postcondition (`world_wf world_out`) is conjoined into the
//! goal. Prove obligations only: trusted axioms and world-asymmetric /
//! native cases (impl not in [`needs_world_wf`], or no world param) are
//! left untouched.
//!
//! MOVE-OPTION INVARIANT INJECTION (opt-in, [`ObligationOptions`]).
//! Move's `Option<T>` is `{ vec: vector<T> }` with at most one element;
//! only `std::option` can build or mutate one (private field), and every
//! writer there keeps the length <= 1. The Lean model is the plain
//! structural record `MoveOption { vec : List T }`, so obligations
//! quantify over junk values with two or more elements, at which
//! `option::borrow` (element 0) and `option::destroy_some` / `extract` /
//! `swap` (`pop_back`, the LAST element) disagree. TRUE Move specs are
//! then FALSE in Lean (launchpad `finalize_asserts_correct`:
//! `currency.supply.vec = [Unknown, Fixed x]` satisfies every assert, yet
//! `make_supply_fixed`'s `swap` pops `Fixed x` and aborts). With
//! `move_option_inv` on, every obligation gets one antecedent
//! `MoveOption.Inv T e -> ...` per Option-typed value `e` reachable from
//! its parameters through plain (non-native, non-enum) struct fields --
//! `currency.supply`, `self.allocation_plan`. The hypothesis is TRUE of
//! every Move state, so it only discards junk inputs: sound. It is
//! deliberately a hypothesis and never an axiom -- `MoveOption.mk [a, b]`
//! is a well-typed closed term, so `forall o, Inv o` proves `False`.
//! Applied to trusted axioms too (it weakens them, which is the sound
//! direction: an unhypothesized trusted `_holds` over junk options can be
//! inconsistent). Opt-in per package -- for every spec, or for a listed
//! set of spec wrappers ([`OptionInvScope`]) -- because every touched
//! statement moves its fingerprint (`ProofStatementDrift`); see
//! `plans/lean-pipeline/container-datatype-invariants.md` section 3.5.
//! NOT reached: Options inside vectors, tables, enum payloads, another
//! Option's payload, native structs, or World-stored objects.
//!
//! ALWAYS-`some` FRAMEWORK FIELDS ([`ALWAYS_SOME_OPTION_FIELDS`], built in,
//! not opt-in). `Inv` admits the EMPTY Option, and on it `option::borrow`
//! returns the model's `default` while `option::swap` aborts. For a field
//! its module never empties that is one more junk state (launchpad
//! `finalize_asserts_correct` at `currency.supply = none`: every assert
//! holds, `make_supply_fixed`'s `swap` aborts; no accessor tells `none` from
//! `some(Unknown)`). A reached Option read through a table field gets
//! `MoveOption.InvSome T e` (`e.vec.length = 1`) in EVERY obligation,
//! whatever `move_option_inv` says, instead of `Inv`.
//!
//! The renderer emits each obligation twice: in the module file as a
//! named proposition `def NAME (params) : Prop := <statement>`, and in
//! a durable sibling `<Mod>_Proofs.lean` as the module-qualified theorem
//! `<pkg>.<mod>_Proofs.NAME`, exported under its short name for compatibility
//! with sibling proof imports. See `render/function.rs` (`is_theorem` /
//! `as_proof_stub`) and `render/mod.rs` (the `<Mod>_Proofs.lean` seeding).
//!
//! See `plans/lean-pipeline/theorem-emission.md` (design) and
//! `theorem-emission-progress.md` (build log + decisions).

use crate::ir::connectives::Connective;
use crate::ir::expr::{Block, BlockTail, Expr, MatchArm};
use crate::ir::function::{Effects, Function, FunctionKind, Param, Signature};
use crate::ir::ty::{Const, Type};
use crate::ir::{FunId, ModId, Program, StructId, VarId};
use crate::stage_07_dejumps::option_aborts::{
    ensure_aborts_types, OPTION_NONE_TAG, OPTION_SOME_TAG,
};

/// Synthesize proof obligations into `program`. Reads `spec_to_impl`
/// (prove pairs -> `FunctionKind::Theorem`) and `trusted_spec_to_impl`
/// (trusted pairs -> `FunctionKind::Axiom`, same statement shape but
/// ASSUMED -- rendered as a Lean `axiom`, never seeded into
/// `<Mod>_Proofs.lean`) and the spec companions; appends the
/// synthesized functions.
/// One obligation-producing wrapper. `impl_fid` is the function the
/// statement constrains: a translated or native impl for a paired spec,
/// and the WRAPPER ITSELF when `targetless` (a `#[spec(prove)]` lemma
/// with no `target=`).
struct Pairing {
    spec_fid: FunId,
    impl_fid: FunId,
    trust: Option<crate::ir::TrustReason>,
    targetless: bool,
}

/// Package-level switches for generator-injected obligation hypotheses.
/// All default off: turning one on moves the fingerprint of every
/// obligation it touches, so it is a per-package migration decision (read
/// from the package's `lean/native_model_policy.toml`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ObligationOptions {
    /// Inject `MoveOption.Inv T e` for every Option reachable from the
    /// obligation's parameters (see the module header).
    pub move_option_inv: OptionInvScope,
}

/// Which spec wrappers get the `MoveOption.Inv` hypotheses.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub enum OptionInvScope {
    #[default]
    Off,
    /// Every obligation of the package.
    All,
    /// Only the obligations of these spec wrappers, keyed
    /// `<module>::<wrapper>` (e.g. `launch_specs::finalize_spec`) or, to
    /// name one package's wrapper when several translated packages share
    /// the module name, `<package>::<module>::<wrapper>` (`<package>` is
    /// the Move.toml package name). Lets a package fix one spec without
    /// moving the fingerprint of every other committed proof. A key that
    /// names no spec, or a two-part key that matches wrappers in more than
    /// one package, is an error.
    Specs(std::collections::BTreeSet<String>),
}

impl OptionInvScope {
    fn is_off(&self) -> bool {
        matches!(self, Self::Off)
    }

    /// The scope keys that select `<package>::<module>::<wrapper>`
    /// (empty when none does); `All` is reported as a match with no key.
    fn matching_keys(&self, package: &str, module: &str, wrapper: &str) -> Option<Vec<String>> {
        match self {
            Self::Off => None,
            Self::All => Some(Vec::new()),
            Self::Specs(specs) => {
                let short = format!("{module}::{wrapper}");
                let long = format!("{package}::{short}");
                let keys: Vec<String> = [short, long]
                    .into_iter()
                    .filter(|k| specs.contains(k))
                    .collect();
                (!keys.is_empty()).then_some(keys)
            }
        }
    }
}

/// `[datatype_invariants] option = [...]` keys stage 12 could not apply.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct OptionInvScopeError {
    /// Keys that matched no spec wrapper (a typo must not silently leave a
    /// statement unhypothesized).
    pub unknown: Vec<String>,
    /// Two-part keys that matched wrappers in several packages, with those
    /// packages: qualify them as `<package>::<module>::<wrapper>`.
    pub ambiguous: Vec<(String, Vec<String>)>,
}

impl std::fmt::Display for OptionInvScopeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut parts = Vec::new();
        if !self.unknown.is_empty() {
            parts.push(format!(
                "names spec wrapper(s) that do not exist (expected `<module>::<wrapper>` or \
                 `<package>::<module>::<wrapper>`): {}",
                self.unknown.join(", ")
            ));
        }
        for (key, packages) in &self.ambiguous {
            parts.push(format!(
                "key {key} matches spec wrappers in packages {}; qualify it as \
                 `<package>::{key}`",
                packages.join(", ")
            ));
        }
        write!(f, "[datatype_invariants] option {}", parts.join("; "))
    }
}

pub fn run(program: &mut Program) {
    run_with_options(program, &ObligationOptions::default())
        .expect("default obligation options name no spec")
}

/// [`run`] with the package's opt-in hypotheses. `Err` carries every
/// `OptionInvScope::Specs` key that matched no spec wrapper or matched
/// wrappers in more than one package.
pub fn run_with_options(
    program: &mut Program,
    options: &ObligationOptions,
) -> Result<(), OptionInvScopeError> {
    let mut matched_option_inv_specs: std::collections::BTreeMap<
        String,
        std::collections::BTreeSet<String>,
    > = std::collections::BTreeMap::new();
    // Pairs to process, tagged with `Some(TrustReason)` when trusted.
    // Both prove and trusted pairs may target a native. The statement is
    // built from the translated WRAPPER's companions plus calls to the native
    // declaration, so a native target still has a real specification theorem
    // to prove. Either way the wrapper itself must be translated -- its
    // companions carry the statement.
    let mut pairs: Vec<Pairing> = program
        .spec_to_impl
        .iter()
        .map(|(s, i)| Pairing {
            spec_fid: *s,
            impl_fid: *i,
            trust: None,
            targetless: false,
        })
        .filter(|p| {
            program.functions.contains_key(&p.spec_fid)
                && program.lookup_callee(p.impl_fid).is_some()
        })
        .collect();
    // Standalone lemmas: `#[spec(prove)]` with no `target=`. The
    // `_correct` statement references only the wrapper's own companions
    // (`requires -> (asserts ->) ensures(spec args)`) -- the impl side of
    // a paired obligation drives DISPATCH and the `target` metadata, not
    // the statement -- so the same shape is well-formed with the wrapper
    // itself in the target slot. No `_asserts_correct`: that obligation
    // is an abort-FAITHFULNESS claim between an impl and its spec, and
    // here there is no impl to be faithful to.
    for &spec_fid in &program.targetless_prove_specs {
        if !program.functions.contains_key(&spec_fid) {
            eprintln!(
                "new-pipeline: targetless prove spec fid {} has no translated wrapper -- \
                 NO OBLIGATION EMITTED",
                spec_fid
            );
            continue;
        }
        pairs.push(Pairing {
            spec_fid,
            impl_fid: spec_fid,
            trust: None,
            targetless: true,
        });
    }
    for (&spec_fid, &(impl_fid, reason)) in &program.trusted_spec_to_impl {
        if !program.functions.contains_key(&spec_fid) {
            eprintln!(
                "new-pipeline: trusted spec fid {} has no translated wrapper -- no axiom emitted",
                spec_fid
            );
            continue;
        }
        if program.lookup_callee(impl_fid).is_none() {
            eprintln!(
                "new-pipeline: trusted spec fid {} targets unknown fid {} -- no axiom emitted",
                spec_fid, impl_fid
            );
            continue;
        }
        pairs.push(Pairing {
            spec_fid,
            impl_fid,
            trust: Some(reason),
            targetless: false,
        });
    }
    if pairs.is_empty() {
        return unmatched_option_inv_specs(&options.move_option_inv, &matched_option_inv_specs);
    }

    // Register the connective natives once (idempotent). Module is
    // arbitrary -- the renderer maps these calls to Lean operators by
    // name, never emitting them as `Module.imp`.
    let module = program.first_module_id();
    let imp = register_connective(program, Connective::Imp, module);
    let iff = register_connective(program, Connective::Iff, module);
    let neg = register_connective(program, Connective::Neg, module);
    let abort_struct = ensure_aborts_types(program).option;

    // World-wellformedness gate: the set of translated functions that
    // transitively touch bag storage, and (only when that set is
    // non-empty) the `Dynamic_field.world_wf` predicate native the
    // injection references. Registered in the `Sui::dynamic_field`
    // module so it renders as `_root_.Dynamic_field.world_wf` -- the
    // same namespace as the `store_bag_*` ops it constrains.
    let needs_wf = needs_world_wf(program);
    let world_wf_fid = if needs_wf.is_empty() {
        None
    } else {
        Some(register_world_wf(program))
    };

    // Move-Option invariant predicate: registered only when the package
    // opted in AND the program has `std::option::Option` at all.
    let option_inv = if !options.move_option_inv.is_off() {
        crate::ir::analysis::type_of::framework_option_struct(program)
            .map(|option_sid| (option_sid, register_option_inv(program, option_sid)))
    } else {
        None
    };
    // `MoveOption.InvSome`: registered only when some obligation reaches an
    // always-`some` field, so every other program renders as before.
    let option_sid = crate::ir::analysis::type_of::framework_option_struct(program);
    let option_some = option_sid
        .filter(|&option_sid| {
            pairs.iter().any(|p| {
                let params = &impl_ref(program, p.impl_fid).signature().params;
                reached_options(program, option_sid, params)
                    .iter()
                    .any(|(_, _, always_some)| *always_some)
            })
        })
        .map(|option_sid| register_option_predicate(program, option_sid, OPTION_SOME_NAME));

    // Theorem FunIds start above everything (incl. the just-registered
    // connectives and `world_wf`); each new theorem bumps the local
    // counter.
    let mut next = program.next_function_id();
    let mut new_fns: Vec<(FunId, Function)> = Vec::new();

    // Pre-pass: count how many pairs would emit each obligation name
    // (keyed by the wrapper module + the impl's bare name). A count > 1 means
    // a collision that the per-pair logic below disambiguates.
    let mut ob_name_counts: std::collections::HashMap<(ModId, String), usize> =
        std::collections::HashMap::new();
    for p in &pairs {
        let key = (
            program.functions[&p.spec_fid].module,
            impl_ref(program, p.impl_fid).name().to_string(),
        );
        *ob_name_counts.entry(key).or_insert(0) += 1;
    }

    for Pairing {
        spec_fid,
        impl_fid,
        trust,
        targetless,
    } in pairs
    {
        let is_trusted = trust.is_some();
        // Extract owned data, dropping the borrows before the lookups.
        let (wrapper_name, wrapper_module) = {
            let w = &program.functions[&spec_fid];
            (w.name.clone(), w.module)
        };
        // The impl side may be a native declaration; resolve through
        // `lookup_callee` so both translated and native shapes serve the same role.
        let (impl_name, impl_module, params, type_params) = {
            let i = impl_ref(program, impl_fid);
            (
                i.name().to_string(),
                i.module(),
                i.signature().params.clone(),
                i.signature().type_params.clone(),
            )
        };

        // Obligation defs (`<impl>_correct` / `<impl>_asserts_correct`) live in
        // the wrapper's module. Two distinct impls that share a short name
        // (e.g. `interest_rate_scale` in two modules) both spec'd into one spec
        // module collide on that name. ONLY on a real collision do we adopt the
        // wrapper's author-chosen disambiguation -- the spec author already
        // module-prefixes the colliding wrapper
        // (`interest_model_interest_rate_scale_spec`), so the obligation mirrors
        // it (`interest_model_interest_rate_scale_*`) while its bare sibling keeps
        // the plain impl name. Non-colliding obligations are never renamed, so
        // existing `_Proofs.lean` theorem names stay stable.
        // A targetless lemma has no impl name to borrow, so the base is
        // the wrapper's own with `_spec` dropped -- ONE rule, no
        // collision fallback, so `prove.rs`'s roster mirror of this
        // naming stays a single line. If two obligations in a module ever
        // did land on the same name, `obligations.toml` would carry a
        // duplicate `lean_decl` and the audit rejects that by name.
        let ob_base: String = if targetless {
            crate::ir::names::targetless_obligation_base(&wrapper_name).to_string()
        } else {
            let collides = ob_name_counts
                .get(&(wrapper_module, impl_name.clone()))
                .copied()
                .unwrap_or(0)
                > 1;
            let stripped = wrapper_name
                .strip_suffix("_spec")
                .unwrap_or(wrapper_name.as_str());
            if collides && stripped != impl_name {
                stripped.to_string()
            } else {
                impl_name.clone()
            }
        };

        let args: Vec<Expr> = params.iter().map(|p| Expr::Var(p.var.clone())).collect();
        let type_args: Vec<Type> = (0..type_params.len() as u16).map(Type::TypeParam).collect();

        // Companions: requires/asserts/ensures belong to the wrapper;
        // `.aborts` belongs to the impl. Looked up by (module, name).
        let requires = find_fn(
            program,
            wrapper_module,
            &crate::ir::names::requires_name(&wrapper_name),
        );
        let asserts = find_fn(
            program,
            wrapper_module,
            &crate::ir::names::asserts_name(&wrapper_name),
        );
        let ensures = find_fn(
            program,
            wrapper_module,
            &crate::ir::names::ensures_name(&wrapper_name),
        );
        // The impl's `.aborts`: a translated companion (AbortResult-
        // valued) or, for native impls, the synthetic native companion
        // registered at module lift (Bool-valued, back-referencing the
        // base via `spec_target`).
        // For a TARGETLESS lemma `impl_fid == spec_fid`, so this resolves
        // to the WRAPPER'S OWN `.aborts` -- which is exactly the face the
        // `ignore_abort` guard below needs, and the only one that exists.
        // It is still NOT used for `_asserts_correct` (see the gate on
        // that emission): abort-faithfulness is a claim between an impl
        // and its spec, and a targetless lemma has no impl.
        let impl_aborts_name = crate::ir::names::aborts_name(&impl_name);
        let aborts = find_fn(program, impl_module, &impl_aborts_name).or_else(|| {
            program
                .natives
                .decls
                .iter()
                .find(|(_, d)| d.spec_target == Some(impl_fid) && d.name == impl_aborts_name)
                .map(|(fid, _)| *fid)
        });
        let ignore_abort = program
            .spec_ignore_aborts
            .get(&spec_fid)
            .copied()
            .unwrap_or(false);
        if is_trusted && aborts.is_none() && !ignore_abort {
            eprintln!(
                "new-pipeline: trusted spec `{}`: target `{}` has no .aborts companion -- \
                 abort-faithfulness axiom skipped (postcondition axiom only)",
                wrapper_name, impl_name
            );
        }
        // An `ignore_abort` wrapper whose `.aborts` companion is missing
        // would silently render the UNGUARDED postcondition -- a strictly
        // stronger claim than the one Boogie discharges. Never observed on
        // the corpus; disclosed rather than assumed away.
        if ignore_abort && aborts.is_none() {
            eprintln!(
                "new-pipeline: `ignore_abort` spec `{}`: no `{}` companion -- \
                 `_correct` emitted WITHOUT its no-abort premise",
                wrapper_name, impl_aborts_name
            );
        }

        // Spec companions (`.requires`/`.asserts`/`.ensures`) are
        // world-threaded copies of the impl: their params are the impl's with
        // zero or more ambient `world` params inserted (the spec reads df-backed
        // state through a world-threaded helper the impl itself doesn't thread).
        // Align the spec WRAPPER's params against the impl's once to recover (a)
        // the call-arg list every spec companion takes -- impl args with the
        // ambient world dropped into each inserted slot, wherever it sits -- and
        // (b) the ambient world Param(s) the obligation must quantify. A
        // world-threaded impl shares its `world`, so nothing is inserted and the
        // obligation is unchanged. The impl's own `.aborts` is NOT a spec
        // companion (not world-threaded) -- it always keeps the plain `args`.
        let spec_params = program.functions[&spec_fid].signature.params.clone();
        let ghost_slots = |fid: FunId| program.ghost_vars.get(&fid).map_or(&[][..], Vec::as_slice);
        let (threaded_args, ambient_worlds) = match align_world_threaded_args(
            &spec_params,
            &params,
            &args,
            ghost_slots(spec_fid),
            ghost_slots(impl_fid),
        ) {
            Some(pair) => pair,
            // Not the clean "impl + inserted worlds" shape -- don't thread;
            // companions get the plain impl args (pre-existing behavior).
            None => (args.clone(), Vec::new()),
        };

        let ob_kind = if let Some(reason) = trust {
            FunctionKind::Axiom {
                target: impl_fid,
                source: spec_fid,
                reason,
            }
        } else {
            FunctionKind::Theorem {
                target: impl_fid,
                source: spec_fid,
            }
        };
        // `isAborted` over the impl's `.aborts` result: translated
        // companions return `AbortResult` (match on it); native
        // companions are Bool-valued already ("does it abort?").
        let aborted = |aborts_fid: FunId| -> Expr {
            if let Some(decl) = program.natives.decls.get(&aborts_fid) {
                // A native companion keeps its lift-time signature: ghost
                // slots stage 4 appended to the BASE decl are not on the
                // companion (render-side ghost dispatch swaps the base
                // call to `<name>__ghost`; the aborts call stays plain --
                // e.g. `Object.new.aborts ctx world` next to
                // `Object.new__ghost ctx world ghost`). Ghost params are
                // strictly appended, so the companion's arg list is
                // exactly the prefix of the impl args at its own arity
                // (cetus `object::new` + `SpecObjectNewValue` ghost).
                let arity = decl.signature.params.len();
                call(aborts_fid, type_args.clone(), args[..arity].to_vec())
            } else {
                is_aborted_expr(
                    abort_struct,
                    call(aborts_fid, type_args.clone(), args.clone()),
                )
            }
        };
        let mk = |body: Expr, name: String, ob_params: Vec<Param>| Function {
            module: wrapper_module,
            name,
            signature: Signature {
                type_params: type_params.clone(),
                params: ob_params,
                return_type: Type::Bool,
            },
            body: Block {
                stmts: Vec::new(),
                tail: BlockTail::Value(body),
            },
            kind: ob_kind.clone(),
            effects: Effects::PURE,
            explicit_pure: false,
        };

        // Prepend `world_wf world` as the OUTERMOST hypothesis of a
        // bag-touching PROVE obligation: `world_wf world -> <goal>`. Gated
        // on the impl transitively reaching bag storage (`needs_wf`) and
        // the obligation already quantifying a world param (searched in the
        // final `ob_params` -- the world-threaded impl's trailing `world`
        // or an inserted ambient world). Trusted axioms and
        // worldless / world-asymmetric-non-bag cases are returned
        // unchanged. Applied AFTER every other hypothesis wrap so it sits
        // outermost.
        let inject_world_wf = |goal: Expr, ob_params: &[Param]| -> Expr {
            let Some(wf_fid) = world_wf_fid else {
                return goal;
            };
            if is_trusted || !needs_wf.contains(&impl_fid) {
                return goal;
            }
            match ob_params.iter().find(|p| {
                p.var
                    .starts_with(crate::stage_04_effects::common::WORLD_VAR)
            }) {
                Some(world) => call(
                    imp,
                    vec![],
                    vec![
                        call(wf_fid, vec![], vec![Expr::Var(world.var.clone())]),
                        goal,
                    ],
                ),
                None => goal,
            }
        };

        // Prepend `MoveOption.Inv T e -> ...` for every Option `e`
        // reachable from the obligation's params (opt-in; see the module
        // header). Applied BEFORE `inject_world_wf` so `world_wf` stays the
        // outermost hypothesis of the statements that already carry it.
        let wrapper_mod = &program.modules[&wrapper_module];
        let option_inv_here = match options.move_option_inv.matching_keys(
            &wrapper_mod.package_name,
            &wrapper_mod.name,
            &wrapper_name,
        ) {
            None => None,
            Some(keys) => {
                for key in keys {
                    matched_option_inv_specs
                        .entry(key)
                        .or_default()
                        .insert(wrapper_mod.package_name.clone());
                }
                option_inv
            }
        };
        let inject_option_inv = |goal: Expr, ob_params: &[Param]| -> Expr {
            let inv_fid = option_inv_here.map(|(_, inv_fid)| inv_fid);
            let Some(option_sid) = option_sid.filter(|_| inv_fid.or(option_some).is_some()) else {
                return goal;
            };
            reached_options(program, option_sid, ob_params)
                .into_iter()
                .rev()
                .fold(
                    goal,
                    |goal, (value, payload, always_some)| match option_some
                        .filter(|_| always_some)
                        .or(inv_fid)
                    {
                        Some(fid) => call(
                            imp,
                            vec![],
                            vec![call(fid, vec![payload], vec![value]), goal],
                        ),
                        None => goal,
                    },
                )
        };

        // A wrapper stage 1 / 2 could not translate is a placeholder stub
        // (`Program::unmodelled_functions`): it has no `.requires` /
        // `.asserts` / `.ensures` companions, so the statements below
        // would read "the impl never aborts" with no postcondition. As a
        // trusted axiom that proves `False` against any target that can
        // abort; as a theorem it is provable for a total impl and audits
        // green while the spec is never checked. Assume nothing about a
        // trusted one. For a prove one, every obligation it would own
        // states that the wrapper's own `.aborts` (rendered `sorry`) does
        // not abort, so the obligation stays open and audits as `sorry`.
        if program.unmodelled_functions.contains(&spec_fid) {
            if is_trusted {
                eprintln!(
                    "new-pipeline: trusted spec `{}` could not be translated (unmodelled) -- \
                     no axiom emitted for `{}`",
                    wrapper_name, impl_name
                );
                continue;
            }
            let wrapper_aborts = find_fn(
                program,
                wrapper_module,
                &crate::ir::names::aborts_name(&wrapper_name),
            )
            .expect("stage 7 gives every source function, stubs included, an `.aborts` companion");
            let open_signature = Signature {
                return_type: Type::Bool,
                ..program.functions[&wrapper_aborts].signature.clone()
            };
            let open = call(
                neg,
                vec![],
                vec![is_aborted_expr(
                    abort_struct,
                    call(
                        wrapper_aborts,
                        (0..open_signature.type_params.len() as u16)
                            .map(Type::TypeParam)
                            .collect(),
                        open_signature
                            .params
                            .iter()
                            .map(|p| Expr::Var(p.var.clone()))
                            .collect(),
                    ),
                )],
            );
            let mut names = Vec::new();
            if aborts.is_some() && !ignore_abort && !targetless {
                names.push(crate::ir::names::asserts_correct_theorem_name(&ob_base));
            }
            names.push(crate::ir::names::correct_theorem_name(&ob_base));
            for name in names {
                new_fns.push((
                    next,
                    Function {
                        module: wrapper_module,
                        name,
                        signature: open_signature.clone(),
                        body: Block {
                            stmts: Vec::new(),
                            tail: BlockTail::Value(open.clone()),
                        },
                        kind: ob_kind.clone(),
                        effects: Effects::PURE,
                        explicit_pure: false,
                    },
                ));
                next += 1;
            }
            eprintln!(
                "new-pipeline: prove spec `{}` could not be translated (unmodelled) -- \
                 its obligations are left open",
                wrapper_name
            );
            continue;
        }

        // f_asserts_correct: requires -> (isAborted(impl.aborts args) <-> not asserts).
        // Needs the impl's `.aborts`. A missing `.asserts` companion means
        // the precondition is implicitly `true`, so `not asserts` is `false`
        // and the obligation degenerates to `isAborted <-> false`, i.e. the
        // impl never aborts, guarded by `.requires` when the spec has one.
        // NOT emitted for a targetless lemma: this is an abort-FAITHFULNESS
        // claim between an impl and its spec, and there is no impl. Boogie
        // does check a `<>`-shaped totality claim on a NON-`ignore_abort`
        // scenario spec (`assert !$abort_flag` at every abort site under
        // `AssertsMode::Check`); that face is not synthesized here -- see
        // the module header.
        if let Some(aborts_fid) = aborts.filter(|_| !ignore_abort && !targetless) {
            // `impl.aborts` keeps the plain impl `args`; `.asserts` (a spec
            // companion) and `.requires` take the world-threaded args.
            let is_aborted = aborted(aborts_fid);
            let rhs = match asserts {
                Some(asserts_fid) => call(
                    neg,
                    vec![],
                    vec![call(asserts_fid, type_args.clone(), threaded_args.clone())],
                ),
                None => Expr::Const(Const::Bool(false)),
            };
            let mut body = call(iff, vec![], vec![is_aborted, rhs]);
            if let Some(requires_fid) = requires {
                body = call(
                    imp,
                    vec![],
                    vec![
                        call(requires_fid, type_args.clone(), threaded_args.clone()),
                        body,
                    ],
                );
            }
            let mut ob_params = params.clone();
            if asserts.is_some() || requires.is_some() {
                ob_params.extend(ambient_worlds.iter().cloned());
            }
            let body = inject_option_inv(body, &ob_params);
            let body = inject_world_wf(body, &ob_params);
            new_fns.push((
                next,
                mk(
                    body,
                    crate::ir::names::asserts_correct_theorem_name(&ob_base),
                    ob_params,
                ),
            ));
            next += 1;
        }

        // f_correct: requires -> asserts -> ensures(args ++ [impl result]).
        // Only meaningful with a postcondition (ensures).
        if let Some(ensures_fid) = ensures {
            // The `.ensures` companion takes the world-threaded args plus a
            // trailing `result`. When the spec is world-asymmetric (ambient
            // worlds were inserted), the impl's own result lacks the world the
            // ensures expects re-tupled into its `result`, so feed the spec
            // WRAPPER applied to the SAME threaded args -- post spec-extraction
            // the wrapper's value IS the impl call re-tupled with the world,
            // which sidesteps a tuple-destructure the IR can't express in a
            // tail-only body. With no ambient world the wrapper and impl results
            // coincide; use the impl call directly so non-world obligations stay
            // byte-identical. `.requires` / `.asserts` take the threaded args
            // too. All share the single ambient world the obligation quantifies.
            //
            // Native-target pairs ALWAYS use the wrapper: a native impl with a
            // `&mut` param renders as a value call (`native _ctx.val`)
            // returning the plain value, while the wrapper (translated,
            // Mutation-threaded) returns the `Mutation`-retupled shape the
            // `.ensures` result slot expects (observed: SuiSpecs
            // `fresh_object_address_spec` -- `Address × TxContext` vs
            // `Address × Mutation TxContext`). Translated prove targets keep the
            // impl call so existing obligation text stays byte-identical.
            let impl_is_native = program.natives.decls.contains_key(&impl_fid);
            let result = if ambient_worlds.is_empty() && !is_trusted && !impl_is_native {
                call(impl_fid, type_args.clone(), args.clone())
            } else {
                call(spec_fid, type_args.clone(), threaded_args.clone())
            };
            let mut ens_args = threaded_args.clone();
            ens_args.push(result);
            let mut goal = call(ensures_fid, type_args.clone(), ens_args);
            if let Some(asserts_fid) = asserts {
                goal = call(
                    imp,
                    vec![],
                    vec![
                        call(asserts_fid, type_args.clone(), threaded_args.clone()),
                        goal,
                    ],
                );
            }
            if ignore_abort {
                if let Some(aborts_fid) = aborts {
                    let no_abort = call(neg, vec![], vec![aborted(aborts_fid)]);
                    goal = call(imp, vec![], vec![no_abort, goal]);
                }
            }
            if let Some(requires_fid) = requires {
                goal = call(
                    imp,
                    vec![],
                    vec![
                        call(requires_fid, type_args.clone(), threaded_args.clone()),
                        goal,
                    ],
                );
            }
            let mut ob_params = params.clone();
            ob_params.extend(ambient_worlds.iter().cloned());
            let goal = inject_option_inv(goal, &ob_params);
            let goal = inject_world_wf(goal, &ob_params);
            new_fns.push((
                next,
                mk(
                    goal,
                    crate::ir::names::correct_theorem_name(&ob_base),
                    ob_params,
                ),
            ));
            next += 1;
        }
    }

    for (fid, f) in new_fns {
        program.functions.insert(fid, f);
    }
    unmatched_option_inv_specs(&options.move_option_inv, &matched_option_inv_specs)
}

fn unmatched_option_inv_specs(
    scope: &OptionInvScope,
    matched: &std::collections::BTreeMap<String, std::collections::BTreeSet<String>>,
) -> Result<(), OptionInvScopeError> {
    let OptionInvScope::Specs(specs) = scope else {
        return Ok(());
    };
    let error = OptionInvScopeError {
        unknown: specs
            .iter()
            .filter(|k| !matched.contains_key(*k))
            .cloned()
            .collect(),
        ambiguous: matched
            .iter()
            .filter(|(k, packages)| k.split("::").count() == 2 && packages.len() > 1)
            .map(|(k, packages)| (k.clone(), packages.iter().cloned().collect()))
            .collect(),
    };
    if error.unknown.is_empty() && error.ambiguous.is_empty() {
        Ok(())
    } else {
        Err(error)
    }
}

fn call(fun: FunId, type_args: Vec<Type>, args: Vec<Expr>) -> Expr {
    Expr::Call {
        fun,
        type_args,
        args,
    }
}

/// Align a spec companion's params against the impl's to build the companion's
/// call args and discover the extra params -- ambient `world`s and `__ghost_*`
/// ghost-globals -- the obligation must quantify.
///
/// Spec companions are the impl's params with zero or more ambient `world`
/// params inserted (the spec reads df-backed state through a world-threaded
/// helper the impl doesn't thread). Walk both in order: when the spec param and
/// the next impl param agree on world-ness they are the same param -- consume
/// the impl arg; otherwise the spec has an extra `world` the impl lacks -- emit
/// it as an ambient world (its own `Var`, which the obligation quantifies) and
/// DON'T advance the impl cursor. A world-threaded impl shares its own `world`
/// (both are worlds at that position), so nothing is inserted there.
///
/// Ghost params (`__ghost_*`, appended by stage_04_ghost so the spec can read
/// havoc'd ghost-global state) are matched by SLOT, not position: `spec_slots`
/// and `impl_slots` are the two functions' `(K, V)` sets, in param order and in
/// the same type parameters. A spec slot the impl also has takes the impl's arg.
/// One the impl lacks is extra -- the obligation quantifies it and threads it
/// into every companion; the wrapper re-tuples it into `.ensures`' trailing
/// `result`, so the `ambient`-driven "use the wrapper call as result" path below
/// covers it too. Position would hand an extra slot that sorts first the impl's
/// arg for a different cell, which type-checks whenever the two values share a
/// type.
///
/// `spec_params` is the wrapper's own param list (the companions share it, minus
/// the `.ensures` trailing `result`). Returns `None` -- meaning "not the clean
/// `impl + inserted worlds` shape, don't thread" -- if a spec param is neither a
/// shared impl param nor an inserted world or extra ghost, or if impl params are
/// left unconsumed; the caller then falls back to the plain impl args.
fn align_world_threaded_args(
    spec_params: &[Param],
    impl_params: &[Param],
    impl_args: &[Expr],
    spec_slots: &[(Type, Type)],
    impl_slots: &[(Type, Type)],
) -> Option<(Vec<Expr>, Vec<Param>)> {
    let is_world = |p: &Param| {
        p.var
            .starts_with(crate::stage_04_effects::common::WORLD_VAR)
    };
    let is_ghost = |p: &Param| p.var.starts_with("__ghost");
    let (impl_ghosts, impl_plain): (Vec<_>, Vec<_>) = impl_params
        .iter()
        .zip(impl_args)
        .partition(|(p, _)| is_ghost(p));
    if impl_ghosts.len() != impl_slots.len()
        || spec_params.iter().filter(|p| is_ghost(p)).count() != spec_slots.len()
    {
        return None;
    }
    let mut spec_slots = spec_slots.iter();
    let mut threaded = Vec::with_capacity(spec_params.len());
    let mut ambient = Vec::new();
    let mut plain = impl_plain.iter();
    let mut next_plain = plain.next();
    let mut shared_ghosts = 0;
    for sp in spec_params {
        if is_ghost(sp) {
            let slot = spec_slots.next()?;
            match impl_slots.iter().position(|s| s == slot) {
                Some(at) => {
                    threaded.push(impl_ghosts[at].1.clone());
                    shared_ghosts += 1;
                }
                None => {
                    threaded.push(Expr::Var(sp.var.clone()));
                    ambient.push(sp.clone());
                }
            }
        } else if let Some(arg) = next_plain.filter(|(p, _)| is_world(p) == is_world(sp)) {
            threaded.push(arg.1.clone());
            next_plain = plain.next();
        } else if is_world(sp) {
            threaded.push(Expr::Var(sp.var.clone()));
            ambient.push(sp.clone());
        } else {
            return None;
        }
    }
    if next_plain.is_some() || shared_ghosts != impl_slots.len() {
        return None;
    }
    Some((threaded, ambient))
}

/// `isAborted(r)` for `r : AbortResult` -- a `Match` returning the Bool
/// `false` on `NoAbort`, `true` on `Aborted(_)`.
fn is_aborted_expr(abort_struct: StructId, aborts_call: Expr) -> Expr {
    let bool_block = |b: bool| Block {
        stmts: Vec::new(),
        tail: BlockTail::Value(Expr::Const(Const::Bool(b))),
    };
    Expr::Match {
        struct_id: abort_struct,
        selector: Box::new(aborts_call),
        cases: vec![
            MatchArm {
                variant: OPTION_NONE_TAG,
                bindings: vec![],
                body: Box::new(bool_block(false)),
            },
            MatchArm {
                variant: OPTION_SOME_TAG,
                bindings: vec![VarId::from("_abort_code")],
                body: Box::new(bool_block(true)),
            },
        ],
    }
}

fn find_fn(program: &Program, module: ModId, name: &str) -> Option<FunId> {
    program
        .functions
        .iter()
        .find(|(_, f)| f.module == module && f.name == name)
        .map(|(fid, _)| *fid)
}

/// Resolve a pair's impl fid -- a translated function or (for trusted
/// pairs) a native decl. Pair construction in `run` already verified
/// the fid resolves, so a miss here is a bug.
fn impl_ref(program: &Program, impl_fid: FunId) -> crate::ir::CalleeRef<'_> {
    program.lookup_callee(impl_fid).unwrap_or_else(|| {
        panic!(
            "stage 12: impl fid {} resolves to neither a translated function nor a native decl",
            impl_fid
        )
    })
}

fn register_connective(program: &mut Program, c: Connective, module: ModId) -> FunId {
    program.insert_synthetic_native(
        c.native_name(),
        c.signature(),
        crate::ir::SyntheticNativeOpts {
            module,
            effects: Effects::PURE,
            explicit_pure: true,
            spec_target: None,
        },
    )
}

/// The bag-valued dynamic-field storage ops (`store_bag_*` World
/// natives). A call reaching any of these evaluates against
/// `World.df_bag_entries` -- the slot `world_wf` constrains.
const STORE_BAG_OPS: [&str; 5] = [
    "store_bag_borrow",
    "store_bag_has",
    "store_bag_set",
    "store_bag_add",
    "store_bag_remove",
];

/// The reserved name of the world-wellformedness predicate native,
/// registered in the `Sui::dynamic_field` module (renders as
/// `_root_.Dynamic_field.world_wf`). Its Lean def lives in
/// `lemmas/natives/Sui/Dynamic_fieldNatives.lean` (returns `Prop`); the
/// renderer emits a call to it bare, without the Bool `= true` coercion.
pub(crate) const WORLD_WF_NAME: &str = "world_wf";

fn world_wf_signature() -> Signature {
    Signature {
        type_params: Vec::new(),
        params: vec![Param {
            name: crate::stage_04_effects::common::WORLD_VAR.to_string(),
            var: VarId::from(crate::stage_04_effects::common::WORLD_VAR),
            ty: Type::Unit,
        }],
        return_type: Type::Bool,
    }
}

/// Functions whose body transitively (through impure callees, whose
/// bodies obligation proofs UNFOLD) reaches a call to any `store_bag_*`
/// World native. Modeled on
/// [`crate::stage_04_effects::common::compute_needs_world`]: seed on the
/// direct `store_bag_*` callers, then propagate to callers -- including
/// callees inside `Quantifier` bodies (`collect_callees` walks them) --
/// to a fixpoint. Contains only translated functions; native decls are
/// never members (they are the seeds, not the reachers).
fn needs_world_wf(program: &Program) -> std::collections::BTreeSet<FunId> {
    use crate::stage_04_effects::common::collect_callees;
    use std::collections::BTreeSet;

    let bag_native_fids: BTreeSet<FunId> = program
        .natives
        .decls
        .iter()
        .filter(|(_, d)| STORE_BAG_OPS.contains(&d.name.as_str()))
        .map(|(id, _)| *id)
        .collect();

    // Seed: any function that directly calls a `store_bag_*` native.
    let mut needs: BTreeSet<FunId> = program
        .functions
        .iter()
        .filter(|(_, f)| {
            collect_callees(&f.body)
                .iter()
                .any(|c| bag_native_fids.contains(c))
        })
        .map(|(id, _)| *id)
        .collect();

    // Transitive closure over the call graph (callers of members).
    loop {
        let mut changed = false;
        for (fid, func) in &program.functions {
            if needs.contains(fid) {
                continue;
            }
            let reaches = collect_callees(&func.body)
                .iter()
                .any(|c| needs.contains(c));
            if reaches {
                needs.insert(*fid);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    needs
}

/// The `Sui::dynamic_field` module id, where the `store_bag_*` and
/// `world_wf` natives live (see `stage_02_ir_cfg::dynamic_fields`).
fn find_dynamic_field_module(program: &Program) -> Option<ModId> {
    program.module_id_by_name("Sui", "dynamic_field")
}

pub(crate) fn is_world_wf_native(program: &Program, fid: FunId) -> bool {
    let Some(decl) = program.natives.decls.get(&fid) else {
        return false;
    };
    find_dynamic_field_module(program) == Some(decl.module)
        && decl.name == WORLD_WF_NAME
        && decl.signature == world_wf_signature()
        && decl.effects == Effects::PURE
        && decl.explicit_pure
        && decl.is_framework
        && decl.spec_target.is_none()
        && decl.user_native.is_none()
}

/// Register the `world_wf` predicate native. Idempotent. Lives in the
/// `Sui::dynamic_field` module so it renders as
/// `_root_.Dynamic_field.world_wf` -- matching the Lean def's namespace.
/// The IR signature is `(world) -> Bool` (a single opaque world slot,
/// zero type params -- the Lean def's `{Ev Ob Df Bg}` are all inferred):
/// Bool keeps it a valid connective operand, and the renderer emits the
/// call bare (it is a `Prop` in Lean). A non-empty `needs_world_wf`
/// guarantees the module exists (its `store_bag_*` seeds are registered
/// there), so the lookup never falls back.
fn register_world_wf(program: &mut Program) -> FunId {
    let module = find_dynamic_field_module(program)
        .expect("world_wf injection requires the Sui::dynamic_field module");
    program.insert_synthetic_native(
        WORLD_WF_NAME,
        world_wf_signature(),
        crate::ir::SyntheticNativeOpts {
            module,
            effects: Effects::PURE,
            explicit_pure: true,
            spec_target: None,
        },
    )
}

/// The reserved name of the Move-Option invariant predicate native,
/// registered in the `MoveStdlib::option` module (renders as
/// `_root_.MoveOption.Inv T e`). Its Lean def is emitted by the renderer
/// right after the `MoveOption` structure (`render/struct_def.rs`) and is
/// `Prop`-valued, so calls render bare like `world_wf`.
pub(crate) const OPTION_INV_NAME: &str = "Inv";

fn option_inv_signature(option_sid: StructId) -> Signature {
    Signature {
        type_params: vec!["T".to_string()],
        params: vec![Param {
            name: "o".to_string(),
            var: VarId::from("o"),
            ty: Type::Struct {
                struct_id: option_sid,
                type_args: vec![Type::TypeParam(0)],
            },
        }],
        return_type: Type::Bool,
    }
}

/// The reserved name of the always-`some` predicate native
/// (`_root_.MoveOption.InvSome T e`, `e.vec.length = 1`); registered and
/// rendered exactly like [`OPTION_INV_NAME`].
pub(crate) const OPTION_SOME_NAME: &str = "InvSome";

/// Framework Option fields that are ALWAYS `some`, as
/// `(package, module, struct, field)`; matched on the full identity, so a
/// same-named struct elsewhere never matches. An entry is a trusted claim
/// about the framework source -- re-check it when the pinned Sui framework
/// moves.
///
/// `sui::coin_registry::Currency.supply`: private field, constructed
/// `option::some(SupplyState::Unknown)` in all three `Currency` constructors,
/// afterwards only `borrow`ed / `borrow_mut`ed / `swap`ped or moved
/// unchanged.
const ALWAYS_SOME_OPTION_FIELDS: &[(&str, &str, &str, &str)] =
    &[("Sui", "coin_registry", "Currency", "supply")];

fn register_option_inv(program: &mut Program, option_sid: StructId) -> FunId {
    register_option_predicate(program, option_sid, OPTION_INV_NAME)
}

fn register_option_predicate(program: &mut Program, option_sid: StructId, name: &str) -> FunId {
    let module = program.structs[&option_sid].module_id;
    program.insert_synthetic_native(
        name,
        option_inv_signature(option_sid),
        crate::ir::SyntheticNativeOpts {
            module,
            effects: Effects::PURE,
            explicit_pure: true,
            spec_target: None,
        },
    )
}

/// Is `fid` the synthetic `MoveOption.Inv` predicate registered by
/// [`register_option_inv`]? Matched on the full decl shape so a user native
/// that happens to be called `Inv` is never rendered bare.
pub(crate) fn is_option_inv_native(program: &Program, fid: FunId) -> bool {
    is_option_predicate_native(program, fid, OPTION_INV_NAME)
}

/// Is `fid` the synthetic `MoveOption.InvSome` predicate?
pub(crate) fn is_option_some_native(program: &Program, fid: FunId) -> bool {
    is_option_predicate_native(program, fid, OPTION_SOME_NAME)
}

fn is_option_predicate_native(program: &Program, fid: FunId, name: &str) -> bool {
    let Some(decl) = program.natives.decls.get(&fid) else {
        return false;
    };
    let Some(option_sid) = crate::ir::analysis::type_of::framework_option_struct(program) else {
        return false;
    };
    decl.module == program.structs[&option_sid].module_id
        && decl.name == name
        && decl.signature == option_inv_signature(option_sid)
        && decl.effects == Effects::PURE
        && decl.explicit_pure
        && decl.is_framework
        && decl.spec_target.is_none()
        && decl.user_native.is_none()
}

/// Does the program carry the `MoveOption.Inv` predicate (so the renderer
/// must emit its definition beside the `MoveOption` structure)?
pub(crate) fn program_has_option_inv(program: &Program) -> bool {
    program
        .natives
        .decls
        .keys()
        .any(|fid| is_option_inv_native(program, *fid))
}

/// Does the program carry the `MoveOption.InvSome` predicate?
pub(crate) fn program_has_option_some(program: &Program) -> bool {
    program
        .natives
        .decls
        .keys()
        .any(|fid| is_option_some_native(program, *fid))
}

/// Every Option reachable from `params` (the world params excluded), with
/// its payload type and whether it is an [`ALWAYS_SOME_OPTION_FIELDS`] field.
fn reached_options(
    program: &Program,
    option_sid: StructId,
    params: &[Param],
) -> Vec<(Expr, Type, bool)> {
    let mut reached = Vec::new();
    for p in params {
        if p.var
            .starts_with(crate::stage_04_effects::common::WORLD_VAR)
        {
            continue;
        }
        collect_option_values(
            program,
            option_sid,
            &p.ty,
            Expr::Var(p.var.clone()),
            false,
            &mut reached,
        );
    }
    reached
}

/// Walk `ty` (the type of `value`) and collect every `std::option::Option`
/// value reachable through references and plain struct fields, with its
/// payload type. Stops at Options (their payload is not walked), enums,
/// native structs (their IR fields need not match the Lean model's),
/// vectors and type parameters. Move structs are not recursive, so the walk
/// terminates.
fn collect_option_values(
    program: &Program,
    option_sid: StructId,
    ty: &Type,
    value: Expr,
    always_some: bool,
    out: &mut Vec<(Expr, Type, bool)>,
) {
    match ty {
        Type::Reference(inner) | Type::MutableRef { inner, .. } => {
            collect_option_values(program, option_sid, inner, value, always_some, out)
        }
        Type::Struct {
            struct_id,
            type_args,
        } => {
            if *struct_id == option_sid {
                let [payload] = type_args.as_slice() else {
                    panic!("std::option::Option must carry exactly one type argument");
                };
                out.push((value, payload.clone(), always_some));
                return;
            }
            let Some(s) = program.structs.get(struct_id) else {
                return;
            };
            if s.is_native || s.variants.is_some() {
                return;
            }
            let module = program.modules.get(&s.module_id);
            for (index, field) in s.fields.iter().enumerate() {
                let field_ty = crate::ir::analysis::type_of::substitute_type_params(
                    &field.field_type,
                    type_args,
                );
                collect_option_values(
                    program,
                    option_sid,
                    &field_ty,
                    Expr::Field {
                        struct_id: *struct_id,
                        field_index: index,
                        base: Box::new(value.clone()),
                    },
                    module.is_some_and(|m| {
                        ALWAYS_SOME_OPTION_FIELDS.contains(&(
                            m.package_name.as_str(),
                            m.name.as_str(),
                            s.name.as_str(),
                            field.name.as_str(),
                        ))
                    }),
                    out,
                );
            }
        }
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::program::Module;
    use crate::ir::{SpecKind, VarId};
    use crate::stage_07_dejumps::option_aborts::{ensure_aborts_types, OPTION_QUALIFIED_NAME};

    const IMPL: FunId = 0;
    const WRAPPER: FunId = 1;
    const ABORTS: FunId = 2;
    const REQUIRES: FunId = 3;
    const ASSERTS: FunId = 4;
    const ENSURES: FunId = 5;

    fn module() -> Module {
        Module {
            name: "m".to_string(),
            package_name: "p".to_string(),
            address: String::new(),
            required_imports: Vec::new(),
            is_native: false,
        }
    }

    fn param(name: &str, ty: Type) -> Param {
        Param {
            name: name.to_string(),
            var: VarId::from(name),
            ty,
        }
    }

    fn sig(params: Vec<Param>, return_type: Type) -> Signature {
        Signature {
            type_params: Vec::new(),
            params,
            return_type,
        }
    }

    fn value(e: Expr) -> Block {
        Block {
            stmts: Vec::new(),
            tail: BlockTail::Value(e),
        }
    }

    fn func(name: &str, signature: Signature, body: Block, kind: FunctionKind) -> Function {
        Function {
            module: 0,
            name: name.to_string(),
            signature,
            body,
            kind,
            effects: Effects::PURE,
            explicit_pure: false,
        }
    }

    fn fixture(has_requires: bool, has_asserts: bool) -> Program {
        let mut program = Program::default();
        program.modules.insert(0, module());
        let abort_types = ensure_aborts_types(&mut program);
        let x = param("x", Type::Bool);

        program.functions.insert(
            IMPL,
            func(
                "foo",
                sig(vec![x.clone()], Type::Bool),
                value(Expr::Const(Const::Bool(true))),
                FunctionKind::Source,
            ),
        );
        program.functions.insert(
            WRAPPER,
            func(
                "foo_spec",
                sig(vec![x.clone()], Type::Bool),
                value(Expr::Const(Const::Bool(true))),
                FunctionKind::Source,
            ),
        );
        program.functions.insert(
            ABORTS,
            func(
                &crate::ir::names::aborts_name("foo"),
                sig(vec![x.clone()], abort_types.option_abort_code_type()),
                value(abort_types.make_none()),
                FunctionKind::Spec {
                    kind: SpecKind::Aborts,
                    target: IMPL,
                },
            ),
        );
        if has_requires {
            program.functions.insert(
                REQUIRES,
                func(
                    &crate::ir::names::requires_name("foo_spec"),
                    sig(vec![x.clone()], Type::Prop),
                    value(Expr::Const(Const::Bool(true))),
                    FunctionKind::Spec {
                        kind: SpecKind::Requires,
                        target: WRAPPER,
                    },
                ),
            );
        }
        if has_asserts {
            program.functions.insert(
                ASSERTS,
                func(
                    &crate::ir::names::asserts_name("foo_spec"),
                    sig(vec![x], Type::Bool),
                    value(Expr::Const(Const::Bool(true))),
                    FunctionKind::Spec {
                        kind: SpecKind::Asserts,
                        target: WRAPPER,
                    },
                ),
            );
        }
        program.spec_to_impl.insert(WRAPPER, IMPL);
        program
    }

    fn fixture_with_ensures(has_requires: bool, has_asserts: bool) -> Program {
        let mut program = fixture(has_requires, has_asserts);
        let x = param("x", Type::Bool);
        let result = param("result", Type::Bool);
        program.functions.insert(
            ENSURES,
            func(
                &crate::ir::names::ensures_name("foo_spec"),
                sig(vec![x, result], Type::Bool),
                value(Expr::Const(Const::Bool(true))),
                FunctionKind::Spec {
                    kind: SpecKind::Ensures,
                    target: WRAPPER,
                },
            ),
        );
        program
    }

    fn native(program: &Program, name: &str) -> FunId {
        program
            .natives
            .decls
            .iter()
            .find(|(_, decl)| decl.name == name)
            .map(|(fid, _)| *fid)
            .expect("native present")
    }

    fn theorem_body(program: &Program) -> Expr {
        program
            .functions
            .values()
            .find(|f| f.name == "foo_asserts_correct")
            .and_then(|f| match &f.body.tail {
                BlockTail::Value(e) => Some(e.clone()),
                _ => None,
            })
            .expect("asserts_correct theorem present")
    }

    fn correct_theorem_body(program: &Program) -> Expr {
        program
            .functions
            .values()
            .find(|f| f.name == "foo_correct")
            .and_then(|f| match &f.body.tail {
                BlockTail::Value(e) => Some(e.clone()),
                _ => None,
            })
            .expect("correct theorem present")
    }

    fn has_theorem(program: &Program, name: &str) -> bool {
        program
            .functions
            .values()
            .any(|f| f.name == name && matches!(f.kind, FunctionKind::Theorem { .. }))
    }

    fn has_axiom(program: &Program, name: &str) -> bool {
        program
            .functions
            .values()
            .any(|f| f.name == name && matches!(f.kind, FunctionKind::Axiom { .. }))
    }

    fn obligation_body(program: &Program, name: &str) -> Expr {
        program
            .functions
            .values()
            .find(|f| f.name == name)
            .and_then(|f| match &f.body.tail {
                BlockTail::Value(e) => Some(e.clone()),
                _ => None,
            })
            .unwrap_or_else(|| panic!("obligation `{}` present", name))
    }

    fn is_aborted(program: &Program) -> Expr {
        let abort_struct = program
            .struct_id_by_qualified_name(OPTION_QUALIFIED_NAME)
            .expect("abort result struct present");
        is_aborted_expr(
            abort_struct,
            call(ABORTS, Vec::new(), vec![Expr::Var(VarId::from("x"))]),
        )
    }

    #[test]
    fn asserts_correct_is_guarded_by_requires_when_present_without_asserts() {
        let mut program = fixture(true, false);
        run(&mut program);

        let imp = native(&program, Connective::Imp.native_name());
        let iff = native(&program, Connective::Iff.native_name());
        let expected = call(
            imp,
            Vec::new(),
            vec![
                call(REQUIRES, Vec::new(), vec![Expr::Var(VarId::from("x"))]),
                call(
                    iff,
                    Vec::new(),
                    vec![is_aborted(&program), Expr::Const(Const::Bool(false))],
                ),
            ],
        );

        assert_eq!(theorem_body(&program), expected);
    }

    #[test]
    fn asserts_correct_keeps_explicit_asserts_under_requires() {
        let mut program = fixture(true, true);
        run(&mut program);

        let imp = native(&program, Connective::Imp.native_name());
        let iff = native(&program, Connective::Iff.native_name());
        let neg = native(&program, Connective::Neg.native_name());
        let expected = call(
            imp,
            Vec::new(),
            vec![
                call(REQUIRES, Vec::new(), vec![Expr::Var(VarId::from("x"))]),
                call(
                    iff,
                    Vec::new(),
                    vec![
                        is_aborted(&program),
                        call(
                            neg,
                            Vec::new(),
                            vec![call(ASSERTS, Vec::new(), vec![Expr::Var(VarId::from("x"))])],
                        ),
                    ],
                ),
            ],
        );

        assert_eq!(theorem_body(&program), expected);
    }

    #[test]
    fn asserts_correct_without_requires_stays_unconditional() {
        let mut program = fixture(false, false);
        run(&mut program);

        let iff = native(&program, Connective::Iff.native_name());
        let expected = call(
            iff,
            Vec::new(),
            vec![is_aborted(&program), Expr::Const(Const::Bool(false))],
        );

        assert_eq!(theorem_body(&program), expected);
    }

    #[test]
    fn ignore_abort_skips_asserts_correct() {
        let mut program = fixture(false, false);
        program.spec_ignore_aborts.insert(WRAPPER, true);
        run(&mut program);

        assert!(!has_theorem(&program, "foo_asserts_correct"));
    }

    #[test]
    fn ignore_abort_guards_correct_with_no_abort() {
        let mut program = fixture_with_ensures(false, false);
        program.spec_ignore_aborts.insert(WRAPPER, true);
        run(&mut program);

        let imp = native(&program, Connective::Imp.native_name());
        let neg = native(&program, Connective::Neg.native_name());
        let expected = call(
            imp,
            Vec::new(),
            vec![
                call(neg, Vec::new(), vec![is_aborted(&program)]),
                call(
                    ENSURES,
                    Vec::new(),
                    vec![
                        Expr::Var(VarId::from("x")),
                        call(IMPL, Vec::new(), vec![Expr::Var(VarId::from("x"))]),
                    ],
                ),
            ],
        );

        assert_eq!(correct_theorem_body(&program), expected);
    }

    #[test]
    fn non_ignore_abort_keeps_correct_unguarded() {
        let mut program = fixture_with_ensures(false, false);
        run(&mut program);

        let expected = call(
            ENSURES,
            Vec::new(),
            vec![
                Expr::Var(VarId::from("x")),
                call(IMPL, Vec::new(), vec![Expr::Var(VarId::from("x"))]),
            ],
        );

        assert_eq!(correct_theorem_body(&program), expected);
    }

    #[test]
    fn trusted_pair_emits_axiom_obligations_with_theorem_statement() {
        // Same fixture as the prove path, but routed through
        // `trusted_spec_to_impl`: identical statements, `Axiom` kind.
        let mut program = fixture_with_ensures(false, false);
        let impl_fid = program.spec_to_impl.remove(&WRAPPER).expect("pair");
        program
            .trusted_spec_to_impl
            .insert(WRAPPER, (impl_fid, crate::ir::TrustReason::Skip));
        run(&mut program);

        assert!(has_axiom(&program, "foo_correct"));
        assert!(has_axiom(&program, "foo_asserts_correct"));
        assert!(!has_theorem(&program, "foo_correct"));
        assert!(!has_theorem(&program, "foo_asserts_correct"));

        // Trusted `_correct` uses the WRAPPER call as `result` (a native
        // impl's value-form return wouldn't match the ensures slot).
        let expected = call(
            ENSURES,
            Vec::new(),
            vec![
                Expr::Var(VarId::from("x")),
                call(WRAPPER, Vec::new(), vec![Expr::Var(VarId::from("x"))]),
            ],
        );
        assert_eq!(correct_theorem_body(&program), expected);
    }

    const WRAPPER_ABORTS: FunId = 6;

    // `foo_spec` as stage 1 / 2 leave a wrapper they could not translate:
    // an unmodelled stub with its own `.aborts` and no spec companions.
    fn unmodelled_wrapper_fixture() -> Program {
        let mut program = fixture(false, false);
        let abort_types = ensure_aborts_types(&mut program);
        program.functions.insert(
            WRAPPER_ABORTS,
            func(
                &crate::ir::names::aborts_name("foo_spec"),
                sig(
                    vec![param("x", Type::Bool)],
                    abort_types.option_abort_code_type(),
                ),
                value(abort_types.make_none()),
                FunctionKind::Spec {
                    kind: SpecKind::Aborts,
                    target: WRAPPER,
                },
            ),
        );
        program.unmodelled_functions.insert(WRAPPER);
        program
    }

    fn wrapper_does_not_abort(program: &Program) -> Expr {
        let abort_struct = program
            .struct_id_by_qualified_name(OPTION_QUALIFIED_NAME)
            .expect("abort result struct present");
        call(
            native(program, Connective::Neg.native_name()),
            Vec::new(),
            vec![is_aborted_expr(
                abort_struct,
                call(
                    WRAPPER_ABORTS,
                    Vec::new(),
                    vec![Expr::Var(VarId::from("x"))],
                ),
            )],
        )
    }

    #[test]
    fn unmodelled_trusted_wrapper_emits_no_axiom() {
        // The stub has no `.asserts`, so the old `_asserts_correct_holds`
        // said `foo` never aborts: `False` for any target that can.
        let mut program = unmodelled_wrapper_fixture();
        let impl_fid = program.spec_to_impl.remove(&WRAPPER).expect("pair");
        program
            .trusted_spec_to_impl
            .insert(WRAPPER, (impl_fid, crate::ir::TrustReason::NonProve));
        run(&mut program);

        assert!(
            !program
                .functions
                .values()
                .any(|f| matches!(f.kind, FunctionKind::Axiom { .. })),
            "an unmodelled trusted wrapper must assume nothing"
        );
    }

    #[test]
    fn unmodelled_prove_wrapper_leaves_both_obligations_open_over_the_wrapper() {
        // Before: only `foo_asserts_correct := foo.aborts aborted <-> false`,
        // provable for a total `foo`, and no `_correct` at all.
        let mut program = unmodelled_wrapper_fixture();
        run(&mut program);

        assert!(has_theorem(&program, "foo_asserts_correct"));
        assert!(has_theorem(&program, "foo_correct"));
        let open = wrapper_does_not_abort(&program);
        assert_eq!(obligation_body(&program, "foo_asserts_correct"), open);
        assert_eq!(obligation_body(&program, "foo_correct"), open);
    }

    #[test]
    fn unmodelled_ignore_abort_prove_wrapper_still_owns_an_open_correct() {
        // Before: nothing at all, counted only by the non-failing
        // `spec_no_obligation`.
        let mut program = unmodelled_wrapper_fixture();
        program.spec_ignore_aborts.insert(WRAPPER, true);
        run(&mut program);

        assert!(!has_theorem(&program, "foo_asserts_correct"));
        assert_eq!(
            obligation_body(&program, "foo_correct"),
            wrapper_does_not_abort(&program)
        );
    }

    const NATIVE_IMPL: FunId = 10;
    const NATIVE_ABORTS: FunId = 11;
    const NATIVE_WRAPPER: FunId = 12;
    const NATIVE_ENSURES: FunId = 13;

    fn native_fixture(with_aborts: bool) -> Program {
        let mut program = Program::default();
        program.modules.insert(0, module());
        let x = param("x", Type::Bool);
        program.natives.decls.insert(
            NATIVE_IMPL,
            crate::ir::NativeDecl {
                module: 0,
                name: "nfoo".to_string(),
                signature: sig(vec![x.clone()], Type::Bool),
                effects: Effects::PURE,
                explicit_pure: false,
                is_framework: true,
                spec_target: None,
                user_native: None,
            },
        );
        if with_aborts {
            // Native `.aborts` companions are Bool-valued ("does it
            // abort?"), unlike the AbortResult-valued translated shape.
            program.natives.decls.insert(
                NATIVE_ABORTS,
                crate::ir::NativeDecl {
                    module: 0,
                    name: crate::ir::names::aborts_name("nfoo"),
                    signature: sig(vec![x.clone()], Type::Bool),
                    effects: Effects::PURE,
                    explicit_pure: true,
                    is_framework: true,
                    spec_target: Some(NATIVE_IMPL),
                    user_native: None,
                },
            );
        }
        program.functions.insert(
            NATIVE_WRAPPER,
            func(
                "nfoo_spec",
                sig(vec![x.clone()], Type::Bool),
                value(Expr::Const(Const::Bool(true))),
                FunctionKind::Source,
            ),
        );
        program.functions.insert(
            NATIVE_ENSURES,
            func(
                &crate::ir::names::ensures_name("nfoo_spec"),
                sig(vec![x, param("result", Type::Bool)], Type::Bool),
                value(Expr::Const(Const::Bool(true))),
                FunctionKind::Spec {
                    kind: SpecKind::Ensures,
                    target: NATIVE_WRAPPER,
                },
            ),
        );
        program.trusted_spec_to_impl.insert(
            NATIVE_WRAPPER,
            (NATIVE_IMPL, crate::ir::TrustReason::NonProve),
        );
        program
    }

    #[test]
    fn trusted_native_target_uses_bool_aborts_directly() {
        let mut program = native_fixture(true);
        run(&mut program);

        assert!(has_axiom(&program, "nfoo_correct"));
        assert!(has_axiom(&program, "nfoo_asserts_correct"));

        // The native's Bool `.aborts` is the abort condition itself --
        // no AbortResult match wrapper.
        let iff = native(&program, Connective::Iff.native_name());
        let expected = call(
            iff,
            Vec::new(),
            vec![
                call(NATIVE_ABORTS, Vec::new(), vec![Expr::Var(VarId::from("x"))]),
                Expr::Const(Const::Bool(false)),
            ],
        );
        assert_eq!(obligation_body(&program, "nfoo_asserts_correct"), expected);

        // Trusted `_correct` feeds the WRAPPER call as `result`, never
        // the native impl call (value-form return vs Mutation-retupled).
        let expected_correct = call(
            NATIVE_ENSURES,
            Vec::new(),
            vec![
                Expr::Var(VarId::from("x")),
                call(
                    NATIVE_WRAPPER,
                    Vec::new(),
                    vec![Expr::Var(VarId::from("x"))],
                ),
            ],
        );
        assert_eq!(obligation_body(&program, "nfoo_correct"), expected_correct);
    }

    #[test]
    fn prove_native_target_emits_theorem_obligations() {
        let mut program = native_fixture(true);
        let (impl_fid, _) = program
            .trusted_spec_to_impl
            .remove(&NATIVE_WRAPPER)
            .expect("trusted pair");
        program.spec_to_impl.insert(NATIVE_WRAPPER, impl_fid);
        run(&mut program);

        assert!(has_theorem(&program, "nfoo_correct"));
        assert!(has_theorem(&program, "nfoo_asserts_correct"));
        assert!(!has_axiom(&program, "nfoo_correct"));
        assert!(!has_axiom(&program, "nfoo_asserts_correct"));

        // The wrapper preserves the Mutation/world-retupled result shape for a
        // native target, just as it does on the trusted path.
        let expected = call(
            NATIVE_ENSURES,
            Vec::new(),
            vec![
                Expr::Var(VarId::from("x")),
                call(
                    NATIVE_WRAPPER,
                    Vec::new(),
                    vec![Expr::Var(VarId::from("x"))],
                ),
            ],
        );
        assert_eq!(obligation_body(&program, "nfoo_correct"), expected);
    }

    /// A spec slot the impl lacks must not take the impl's arg for another
    /// cell just because it sorts first. Both are `Bool`, so nothing downstream
    /// would notice the mix-up.
    #[test]
    fn ghost_args_align_by_slot_not_position() {
        let tag = |arg: u16| Type::Struct {
            struct_id: 7,
            type_args: vec![Type::TypeParam(arg)],
        };
        let spec_slots = [(tag(0), Type::Bool), (tag(1), Type::Bool)];
        let impl_slots = [(tag(1), Type::Bool)];
        let spec_params = [
            param("x", Type::Bool),
            param("__ghost_a", Type::Bool),
            param("__ghost_b", Type::Bool),
        ];
        let impl_params = [param("x", Type::Bool), param("__ghost_only", Type::Bool)];
        let impl_args: Vec<Expr> = impl_params
            .iter()
            .map(|p| Expr::Var(p.var.clone()))
            .collect();
        let (threaded, ambient) = align_world_threaded_args(
            &spec_params,
            &impl_params,
            &impl_args,
            &spec_slots,
            &impl_slots,
        )
        .expect("clean shape");
        assert_eq!(
            threaded,
            vec![
                Expr::Var(VarId::from("x")),
                Expr::Var(VarId::from("__ghost_a")),
                Expr::Var(VarId::from("__ghost_only")),
            ]
        );
        assert_eq!(ambient, vec![param("__ghost_a", Type::Bool)]);
    }

    #[test]
    fn trusted_native_aborts_uses_companion_arity_not_base() {
        // Stage 4 appends ghost slots to the BASE native decl only; the
        // `.aborts` companion keeps its lift-time signature. The
        // obligation's aborts call must use the companion's own arity
        // (cetus `object::new` + `SpecObjectNewValue` ghost).
        let mut program = native_fixture(true);
        let g = param("__ghost_1", Type::Bool);
        program
            .natives
            .decls
            .get_mut(&NATIVE_IMPL)
            .expect("base native")
            .signature
            .params
            .push(g.clone());
        program
            .functions
            .get_mut(&NATIVE_WRAPPER)
            .expect("wrapper")
            .signature
            .params
            .push(g.clone());
        let ens = program.functions.get_mut(&NATIVE_ENSURES).expect("ensures");
        let result = ens.signature.params.pop().expect("result param");
        ens.signature.params.push(g);
        ens.signature.params.push(result);
        let slot = vec![(Type::Unit, Type::Bool)];
        program.ghost_vars.insert(NATIVE_IMPL, slot.clone());
        program.ghost_vars.insert(NATIVE_WRAPPER, slot);
        run(&mut program);

        let iff = native(&program, Connective::Iff.native_name());
        let expected = call(
            iff,
            Vec::new(),
            vec![
                call(NATIVE_ABORTS, Vec::new(), vec![Expr::Var(VarId::from("x"))]),
                Expr::Const(Const::Bool(false)),
            ],
        );
        assert_eq!(obligation_body(&program, "nfoo_asserts_correct"), expected);
    }

    #[test]
    fn trusted_native_without_aborts_emits_correct_only() {
        let mut program = native_fixture(false);
        run(&mut program);

        assert!(has_axiom(&program, "nfoo_correct"));
        assert!(program
            .functions
            .values()
            .all(|f| f.name != "nfoo_asserts_correct"));
    }

    // ---- world_wf injection -----------------------------------------

    const BAG_NATIVE: FunId = 20;
    const BAG_IMPL: FunId = 21;
    const BAG_WRAPPER: FunId = 22;
    const BAG_ENSURES: FunId = 23;
    const NONBAG_IMPL: FunId = 24;
    const NONBAG_WRAPPER: FunId = 25;
    const NONBAG_ENSURES: FunId = 26;

    fn df_module() -> Module {
        Module {
            name: "dynamic_field".to_string(),
            package_name: "Sui".to_string(),
            address: String::new(),
            required_imports: Vec::new(),
            is_native: true,
        }
    }

    fn store_bag_borrow_native(module: crate::ir::ModId) -> crate::ir::NativeDecl {
        crate::ir::NativeDecl {
            module,
            name: "store_bag_borrow".to_string(),
            signature: sig(vec![param("uid", Type::Unit)], Type::Bool),
            effects: Effects::PURE,
            explicit_pure: true,
            is_framework: true,
            spec_target: None,
            user_native: None,
        }
    }

    /// Two world-threaded `(x, world)` impls, each with a spec wrapper +
    /// `.ensures`: `bag_impl` calls the `store_bag_borrow` native (so it is
    /// in `needs_world_wf`), `plain_impl` touches no bag op. Used to prove
    /// the gate discriminates.
    fn bag_fixture() -> Program {
        let mut program = Program::default();
        program.modules.insert(0, module());
        let df_mod: crate::ir::ModId = 1;
        program.modules.insert(df_mod, df_module());
        ensure_aborts_types(&mut program);

        program
            .natives
            .decls
            .insert(BAG_NATIVE, store_bag_borrow_native(df_mod));

        let x = param("x", Type::Bool);
        let world = param("world", Type::Unit);
        let result = param("result", Type::Bool);

        program.functions.insert(
            BAG_IMPL,
            func(
                "bag_impl",
                sig(vec![x.clone(), world.clone()], Type::Bool),
                value(call(
                    BAG_NATIVE,
                    Vec::new(),
                    vec![Expr::Const(Const::Bool(true))],
                )),
                FunctionKind::Source,
            ),
        );
        program.functions.insert(
            BAG_WRAPPER,
            func(
                "bag_impl_spec",
                sig(vec![x.clone(), world.clone()], Type::Bool),
                value(Expr::Const(Const::Bool(true))),
                FunctionKind::Source,
            ),
        );
        program.functions.insert(
            BAG_ENSURES,
            func(
                &crate::ir::names::ensures_name("bag_impl_spec"),
                sig(vec![x.clone(), world.clone(), result.clone()], Type::Bool),
                value(Expr::Const(Const::Bool(true))),
                FunctionKind::Spec {
                    kind: SpecKind::Ensures,
                    target: BAG_WRAPPER,
                },
            ),
        );
        program.spec_to_impl.insert(BAG_WRAPPER, BAG_IMPL);

        program.functions.insert(
            NONBAG_IMPL,
            func(
                "plain_impl",
                sig(vec![x.clone(), world.clone()], Type::Bool),
                value(Expr::Const(Const::Bool(true))),
                FunctionKind::Source,
            ),
        );
        program.functions.insert(
            NONBAG_WRAPPER,
            func(
                "plain_impl_spec",
                sig(vec![x.clone(), world.clone()], Type::Bool),
                value(Expr::Const(Const::Bool(true))),
                FunctionKind::Source,
            ),
        );
        program.functions.insert(
            NONBAG_ENSURES,
            func(
                &crate::ir::names::ensures_name("plain_impl_spec"),
                sig(vec![x, world, result], Type::Bool),
                value(Expr::Const(Const::Bool(true))),
                FunctionKind::Spec {
                    kind: SpecKind::Ensures,
                    target: NONBAG_WRAPPER,
                },
            ),
        );
        program.spec_to_impl.insert(NONBAG_WRAPPER, NONBAG_IMPL);

        program
    }

    #[test]
    fn needs_world_wf_seeds_direct_bag_callers_only() {
        let program = bag_fixture();
        let needs = needs_world_wf(&program);
        assert!(
            needs.contains(&BAG_IMPL),
            "a direct store_bag_borrow caller seeds the set"
        );
        assert!(
            !needs.contains(&NONBAG_IMPL),
            "a non-bag world-threading impl is excluded"
        );
        assert!(
            !needs.contains(&BAG_NATIVE),
            "the bag native is a seed, not a member"
        );
    }

    #[test]
    fn reserved_native_collisions_do_not_alias_obligation_intrinsics() {
        let mut program = bag_fixture();
        let imp_collision = 100;
        program.natives.decls.insert(
            imp_collision,
            crate::ir::NativeDecl {
                module: 0,
                name: Connective::Imp.native_name().to_string(),
                signature: Connective::Imp.signature(),
                effects: Effects::PURE,
                explicit_pure: true,
                is_framework: false,
                spec_target: None,
                user_native: Some(true),
            },
        );
        let world_wf_collision = 101;
        program.natives.decls.insert(
            world_wf_collision,
            crate::ir::NativeDecl {
                module: 1,
                name: WORLD_WF_NAME.to_string(),
                signature: world_wf_signature(),
                effects: Effects::PURE,
                explicit_pure: true,
                is_framework: false,
                spec_target: None,
                user_native: Some(true),
            },
        );

        let imp = register_connective(&mut program, Connective::Imp, 0);
        let world_wf = register_world_wf(&mut program);

        assert_ne!(imp, imp_collision);
        assert_ne!(world_wf, world_wf_collision);
        assert_eq!(
            Connective::from_native_decl(&program.natives.decls[&imp]),
            Some(Connective::Imp)
        );
        assert_eq!(
            Connective::from_native_decl(&program.natives.decls[&imp_collision]),
            None
        );
        assert!(is_world_wf_native(&program, world_wf));
        assert!(!is_world_wf_native(&program, world_wf_collision));
        assert_eq!(register_connective(&mut program, Connective::Imp, 0), imp);
        assert_eq!(register_world_wf(&mut program), world_wf);
    }

    #[test]
    fn world_wf_prepended_only_on_bag_touching_correct_obligation() {
        let mut program = bag_fixture();
        run(&mut program);

        let imp = native(&program, Connective::Imp.native_name());
        let world_wf = native(&program, WORLD_WF_NAME);
        let world = || Expr::Var(VarId::from("world"));
        let x = || Expr::Var(VarId::from("x"));

        // Bag-touching `_correct`:
        //   world_wf world -> ensures(x, world, impl(x, world)).
        let ens = call(
            BAG_ENSURES,
            Vec::new(),
            vec![x(), world(), call(BAG_IMPL, Vec::new(), vec![x(), world()])],
        );
        let expected = call(
            imp,
            Vec::new(),
            vec![call(world_wf, Vec::new(), vec![world()]), ens],
        );
        assert_eq!(obligation_body(&program, "bag_impl_correct"), expected);

        // Non-bag `_correct`: same shape, NO world_wf hypothesis.
        let plain_expected = call(
            NONBAG_ENSURES,
            Vec::new(),
            vec![
                x(),
                world(),
                call(NONBAG_IMPL, Vec::new(), vec![x(), world()]),
            ],
        );
        assert_eq!(
            obligation_body(&program, "plain_impl_correct"),
            plain_expected
        );
    }

    // --- targetless prove specs (`#[spec(prove)]` with no `target=`) ---

    const LEMMA: FunId = 20;
    const LEMMA_ABORTS: FunId = 21;
    const LEMMA_REQUIRES: FunId = 22;
    const LEMMA_ASSERTS: FunId = 23;
    const LEMMA_ENSURES: FunId = 24;

    /// A standalone lemma with the full companion set the renderer
    /// already emits for one (`.aborts`, `.requires`, `.ensures`, and
    /// optionally `.asserts`) and NO entry in `spec_to_impl`.
    fn targetless_fixture(has_requires: bool, has_asserts: bool, has_ensures: bool) -> Program {
        let mut program = Program::default();
        program.modules.insert(0, module());
        let abort_types = ensure_aborts_types(&mut program);
        let x = param("x", Type::Bool);

        program.functions.insert(
            LEMMA,
            func(
                "frozen_rate_spec",
                sig(vec![x.clone()], Type::Bool),
                value(Expr::Const(Const::Bool(true))),
                FunctionKind::Source,
            ),
        );
        program.functions.insert(
            LEMMA_ABORTS,
            func(
                &crate::ir::names::aborts_name("frozen_rate_spec"),
                sig(vec![x.clone()], abort_types.option_abort_code_type()),
                value(abort_types.make_none()),
                FunctionKind::Spec {
                    kind: SpecKind::Aborts,
                    target: LEMMA,
                },
            ),
        );
        if has_requires {
            program.functions.insert(
                LEMMA_REQUIRES,
                func(
                    &crate::ir::names::requires_name("frozen_rate_spec"),
                    sig(vec![x.clone()], Type::Prop),
                    value(Expr::Const(Const::Bool(true))),
                    FunctionKind::Spec {
                        kind: SpecKind::Requires,
                        target: LEMMA,
                    },
                ),
            );
        }
        if has_asserts {
            program.functions.insert(
                LEMMA_ASSERTS,
                func(
                    &crate::ir::names::asserts_name("frozen_rate_spec"),
                    sig(vec![x.clone()], Type::Bool),
                    value(Expr::Const(Const::Bool(true))),
                    FunctionKind::Spec {
                        kind: SpecKind::Asserts,
                        target: LEMMA,
                    },
                ),
            );
        }
        if has_ensures {
            program.functions.insert(
                LEMMA_ENSURES,
                func(
                    &crate::ir::names::ensures_name("frozen_rate_spec"),
                    sig(vec![x, param("result", Type::Bool)], Type::Bool),
                    value(Expr::Const(Const::Bool(true))),
                    FunctionKind::Spec {
                        kind: SpecKind::Ensures,
                        target: LEMMA,
                    },
                ),
            );
        }
        program.targetless_prove_specs.insert(LEMMA);
        program
    }

    fn lemma_x() -> Expr {
        Expr::Var(VarId::from("x"))
    }

    #[test]
    fn targetless_prove_spec_emits_correct_from_its_own_companions() {
        let mut program = targetless_fixture(true, false, true);
        run(&mut program);

        let imp = native(&program, Connective::Imp.native_name());
        let expected = call(
            imp,
            Vec::new(),
            vec![
                call(LEMMA_REQUIRES, Vec::new(), vec![lemma_x()]),
                call(
                    LEMMA_ENSURES,
                    Vec::new(),
                    vec![lemma_x(), call(LEMMA, Vec::new(), vec![lemma_x()])],
                ),
            ],
        );
        assert_eq!(obligation_body(&program, "frozen_rate_correct"), expected);
    }

    #[test]
    fn targetless_prove_spec_keeps_the_asserts_clause_when_present() {
        let mut program = targetless_fixture(true, true, true);
        run(&mut program);

        let imp = native(&program, Connective::Imp.native_name());
        let expected = call(
            imp,
            Vec::new(),
            vec![
                call(LEMMA_REQUIRES, Vec::new(), vec![lemma_x()]),
                call(
                    imp,
                    Vec::new(),
                    vec![
                        call(LEMMA_ASSERTS, Vec::new(), vec![lemma_x()]),
                        call(
                            LEMMA_ENSURES,
                            Vec::new(),
                            vec![lemma_x(), call(LEMMA, Vec::new(), vec![lemma_x()])],
                        ),
                    ],
                ),
            ],
        );
        assert_eq!(obligation_body(&program, "frozen_rate_correct"), expected);
    }

    /// The wrapper's own `.aborts` is NOT an impl's abort face. Emitting
    /// `_asserts_correct` off it would turn the obligation into a
    /// "this lemma's scenario is executable" claim, which nobody declared.
    #[test]
    fn targetless_prove_spec_emits_no_asserts_correct() {
        let mut program = targetless_fixture(true, true, true);
        run(&mut program);

        assert!(has_theorem(&program, "frozen_rate_correct"));
        assert!(!has_theorem(&program, "frozen_rate_asserts_correct"));
        assert!(!has_theorem(&program, "frozen_rate_spec_asserts_correct"));
    }

    fn lemma_is_aborted(program: &Program) -> Expr {
        let abort_struct = program
            .struct_id_by_qualified_name(OPTION_QUALIFIED_NAME)
            .expect("abort result struct present");
        is_aborted_expr(
            abort_struct,
            call(LEMMA_ABORTS, Vec::new(), vec![lemma_x()]),
        )
    }

    /// A targetless `#[spec(prove, ignore_abort)]` wrapper is verified by
    /// Boogie under `AssertsMode::Assume`, which turns every abort site in
    /// the scenario body into `assume !$abort_flag`. The Lean obligation
    /// must carry the matching premise, over the wrapper's OWN `.aborts` --
    /// the only abort face a targetless lemma has. Without it the statement
    /// is strictly stronger than the discharged claim and, where the total
    /// rendering wraps instead of aborting, false: four momentum
    /// obligations were refuted at concrete witnesses.
    #[test]
    fn targetless_ignore_abort_correct_is_guarded_by_its_own_no_abort() {
        let mut program = targetless_fixture(true, true, true);
        program.spec_ignore_aborts.insert(LEMMA, true);
        run(&mut program);

        let imp = native(&program, Connective::Imp.native_name());
        let neg = native(&program, Connective::Neg.native_name());
        let expected = call(
            imp,
            Vec::new(),
            vec![
                call(LEMMA_REQUIRES, Vec::new(), vec![lemma_x()]),
                call(
                    imp,
                    Vec::new(),
                    vec![
                        call(neg, Vec::new(), vec![lemma_is_aborted(&program)]),
                        call(
                            imp,
                            Vec::new(),
                            vec![
                                call(LEMMA_ASSERTS, Vec::new(), vec![lemma_x()]),
                                call(
                                    LEMMA_ENSURES,
                                    Vec::new(),
                                    vec![lemma_x(), call(LEMMA, Vec::new(), vec![lemma_x()])],
                                ),
                            ],
                        ),
                    ],
                ),
            ],
        );
        assert_eq!(obligation_body(&program, "frozen_rate_correct"), expected);
    }

    /// The guard is scoped to `ignore_abort` and nothing else. WITHOUT it
    /// upstream verifies the same scenario under `AssertsMode::Check`,
    /// which ASSERTS `!$abort_flag` at every abort site -- so Boogie proves
    /// totality as well as the postcondition, and the unguarded statement
    /// is sound. Adding the premise there would weaken an obligation
    /// nobody asked to weaken.
    #[test]
    fn targetless_without_ignore_abort_keeps_correct_unguarded() {
        let mut program = targetless_fixture(true, true, true);
        run(&mut program);

        let imp = native(&program, Connective::Imp.native_name());
        let expected = call(
            imp,
            Vec::new(),
            vec![
                call(LEMMA_REQUIRES, Vec::new(), vec![lemma_x()]),
                call(
                    imp,
                    Vec::new(),
                    vec![
                        call(LEMMA_ASSERTS, Vec::new(), vec![lemma_x()]),
                        call(
                            LEMMA_ENSURES,
                            Vec::new(),
                            vec![lemma_x(), call(LEMMA, Vec::new(), vec![lemma_x()])],
                        ),
                    ],
                ),
            ],
        );
        assert_eq!(obligation_body(&program, "frozen_rate_correct"), expected);
    }

    /// Resolving the wrapper's own `.aborts` for the `_correct` guard must
    /// not leak it into an `_asserts_correct` face: abort-faithfulness is a
    /// claim between an impl and its spec, and there is no impl here.
    #[test]
    fn targetless_ignore_abort_still_emits_no_asserts_correct() {
        let mut program = targetless_fixture(true, true, true);
        program.spec_ignore_aborts.insert(LEMMA, true);
        run(&mut program);

        assert!(has_theorem(&program, "frozen_rate_correct"));
        assert!(!has_theorem(&program, "frozen_rate_asserts_correct"));
    }

    /// No `.aborts` companion means no premise to add. The obligation is
    /// still emitted (unguarded, as before) and the render discloses it on
    /// stderr rather than silently overstating the claim.
    #[test]
    fn targetless_ignore_abort_without_an_aborts_companion_stays_unguarded() {
        let mut program = targetless_fixture(true, false, true);
        program.spec_ignore_aborts.insert(LEMMA, true);
        program.functions.remove(&LEMMA_ABORTS);
        run(&mut program);

        let imp = native(&program, Connective::Imp.native_name());
        let expected = call(
            imp,
            Vec::new(),
            vec![
                call(LEMMA_REQUIRES, Vec::new(), vec![lemma_x()]),
                call(
                    LEMMA_ENSURES,
                    Vec::new(),
                    vec![lemma_x(), call(LEMMA, Vec::new(), vec![lemma_x()])],
                ),
            ],
        );
        assert_eq!(obligation_body(&program, "frozen_rate_correct"), expected);
    }

    #[test]
    fn targetless_prove_spec_without_ensures_emits_nothing() {
        let mut program = targetless_fixture(true, true, false);
        run(&mut program);

        assert!(!program
            .functions
            .values()
            .any(|f| matches!(f.kind, FunctionKind::Theorem { .. })));
    }

    /// `target` and `source` both name the wrapper: the manifest's
    /// `target_source` must agree with the authoritative roster, which
    /// rosters a targetless lemma against itself.
    #[test]
    fn targetless_obligation_targets_the_wrapper_itself() {
        let mut program = targetless_fixture(true, false, true);
        run(&mut program);

        let kind = program
            .functions
            .values()
            .find(|f| f.name == "frozen_rate_correct")
            .map(|f| f.kind.clone())
            .expect("targetless obligation present");
        assert!(matches!(
            kind,
            FunctionKind::Theorem {
                target: LEMMA,
                source: LEMMA
            }
        ));
    }

    #[test]
    fn targetless_prove_spec_with_no_translated_wrapper_emits_nothing() {
        let mut program = targetless_fixture(true, false, true);
        program.functions.remove(&LEMMA);
        run(&mut program);

        assert!(!has_theorem(&program, "frozen_rate_correct"));
    }

    /// Paired and targetless obligations coexist in one module without
    /// either renaming the other.
    #[test]
    fn targetless_obligations_coexist_with_paired_ones() {
        let mut program = fixture_with_ensures(true, false);
        let x = param("x", Type::Bool);
        program.functions.insert(
            LEMMA,
            func(
                "frozen_rate_spec",
                sig(vec![x.clone()], Type::Bool),
                value(Expr::Const(Const::Bool(true))),
                FunctionKind::Source,
            ),
        );
        program.functions.insert(
            LEMMA_ENSURES,
            func(
                &crate::ir::names::ensures_name("frozen_rate_spec"),
                sig(vec![x, param("result", Type::Bool)], Type::Bool),
                value(Expr::Const(Const::Bool(true))),
                FunctionKind::Spec {
                    kind: SpecKind::Ensures,
                    target: LEMMA,
                },
            ),
        );
        program.targetless_prove_specs.insert(LEMMA);
        run(&mut program);

        assert!(has_theorem(&program, "foo_correct"));
        assert!(has_theorem(&program, "foo_asserts_correct"));
        assert!(has_theorem(&program, "frozen_rate_correct"));
    }

    // --- opt-in Move-Option invariant hypotheses ---

    const OPT_IMPL: FunId = 40;
    const OPT_WRAPPER: FunId = 41;
    const OPT_ENSURES: FunId = 42;
    const OPTION_SID: StructId = 50;
    const HOLDER_SID: StructId = 51;
    const INNER_SID: StructId = 52;
    const ENUM_SID: StructId = 53;
    const NATIVE_SID: StructId = 54;

    fn plain_struct(module_id: ModId, name: &str, fields: Vec<(&str, Type)>) -> crate::ir::Struct {
        crate::ir::Struct {
            module_id,
            name: name.to_string(),
            qualified_name: format!("m::{name}"),
            type_params: Vec::new(),
            fields: fields
                .into_iter()
                .map(|(name, field_type)| crate::ir::program::Field {
                    name: name.to_string(),
                    field_type,
                })
                .collect(),
            variants: None,
            is_native: false,
        }
    }

    fn option_of(payload: Type) -> Type {
        Type::Struct {
            struct_id: OPTION_SID,
            type_args: vec![payload],
        }
    }

    /// `fun f(h: &mut Holder, o: Option<u64>, world)` where
    /// `Holder { slot: Option<u64>, inner: Inner { flag: Option<bool> },
    /// tags: vector<Option<u8>>, kind: SomeEnum, nat: NativeThing }`.
    fn option_fixture() -> Program {
        let mut program = Program::default();
        program.modules.insert(0, module());
        program.modules.insert(
            1,
            Module {
                name: "option".to_string(),
                package_name: "MoveStdlib".to_string(),
                address: "0x1".to_string(),
                required_imports: Vec::new(),
                is_native: false,
            },
        );
        ensure_aborts_types(&mut program);
        program.structs.insert(
            OPTION_SID,
            crate::ir::Struct {
                module_id: 1,
                name: "Option".to_string(),
                qualified_name: "option::Option".to_string(),
                type_params: vec!["T".to_string()],
                fields: vec![crate::ir::program::Field {
                    name: "vec".to_string(),
                    field_type: Type::Vector(Box::new(Type::TypeParam(0))),
                }],
                variants: None,
                is_native: false,
            },
        );
        program.structs.insert(
            INNER_SID,
            plain_struct(0, "Inner", vec![("flag", option_of(Type::Bool))]),
        );
        let mut an_enum = plain_struct(0, "Kind", Vec::new());
        an_enum.variants = Some(vec![crate::ir::program::Variant {
            name: "Has".to_string(),
            tag: 0,
            fields: vec![crate::ir::program::Field {
                name: "o".to_string(),
                field_type: option_of(Type::UInt(64)),
            }],
        }]);
        program.structs.insert(ENUM_SID, an_enum);
        let mut native = plain_struct(0, "NativeThing", vec![("o", option_of(Type::UInt(64)))]);
        native.is_native = true;
        program.structs.insert(NATIVE_SID, native);
        let strukt = |struct_id| Type::Struct {
            struct_id,
            type_args: Vec::new(),
        };
        program.structs.insert(
            HOLDER_SID,
            plain_struct(
                0,
                "Holder",
                vec![
                    ("slot", option_of(Type::UInt(64))),
                    ("inner", strukt(INNER_SID)),
                    ("tags", Type::Vector(Box::new(option_of(Type::UInt(8))))),
                    ("kind", strukt(ENUM_SID)),
                    ("nat", strukt(NATIVE_SID)),
                ],
            ),
        );

        let holder = strukt(HOLDER_SID);
        let params = vec![
            param(
                "h",
                Type::MutableRef {
                    inner: Box::new(holder.clone()),
                    root: Box::new(holder),
                },
            ),
            param("o", option_of(Type::UInt(64))),
            param("world", Type::Unit),
        ];
        let mut ens_params = params.clone();
        ens_params.push(param("result", Type::Bool));
        program.functions.insert(
            OPT_IMPL,
            func(
                "opt_impl",
                sig(params.clone(), Type::Bool),
                value(Expr::Const(Const::Bool(true))),
                FunctionKind::Source,
            ),
        );
        program.functions.insert(
            OPT_WRAPPER,
            func(
                "opt_impl_spec",
                sig(params, Type::Bool),
                value(Expr::Const(Const::Bool(true))),
                FunctionKind::Source,
            ),
        );
        program.functions.insert(
            OPT_ENSURES,
            func(
                &crate::ir::names::ensures_name("opt_impl_spec"),
                sig(ens_params, Type::Bool),
                value(Expr::Const(Const::Bool(true))),
                FunctionKind::Spec {
                    kind: SpecKind::Ensures,
                    target: OPT_WRAPPER,
                },
            ),
        );
        program.spec_to_impl.insert(OPT_WRAPPER, OPT_IMPL);
        program
    }

    fn option_inv_calls(program: &Program, e: &Expr, out: &mut Vec<Expr>) {
        if let Expr::Call { fun, args, .. } = e {
            if is_option_inv_native(program, *fun) {
                out.push(e.clone());
            }
            for a in args {
                option_inv_calls(program, a, out);
            }
        }
    }

    #[test]
    fn option_inv_is_off_by_default() {
        let mut program = option_fixture();
        run(&mut program);
        assert!(!program_has_option_inv(&program));
        let mut found = Vec::new();
        option_inv_calls(
            &program,
            &obligation_body(&program, "opt_impl_correct"),
            &mut found,
        );
        assert!(found.is_empty(), "{found:?}");
    }

    #[test]
    fn option_inv_prepends_one_hypothesis_per_reachable_option() {
        let mut program = option_fixture();
        run_with_options(
            &mut program,
            &ObligationOptions {
                move_option_inv: OptionInvScope::All,
            },
        )
        .unwrap();
        assert!(program_has_option_inv(&program));
        let imp = native(&program, Connective::Imp.native_name());
        let inv = native(&program, OPTION_INV_NAME);
        assert!(is_option_inv_native(&program, inv));

        let h = || Expr::Var(VarId::from("h"));
        let field = |struct_id, field_index, base: Expr| Expr::Field {
            struct_id,
            field_index,
            base: Box::new(base),
        };
        let x = |v: &str| Expr::Var(VarId::from(v));
        let ens = call(
            OPT_ENSURES,
            Vec::new(),
            vec![
                x("h"),
                x("o"),
                x("world"),
                call(OPT_IMPL, Vec::new(), vec![x("h"), x("o"), x("world")]),
            ],
        );
        // Param order, then field order; nothing through the vector, the
        // enum payload, the native struct, or the world param.
        let hyps = [
            call(inv, vec![Type::UInt(64)], vec![field(HOLDER_SID, 0, h())]),
            call(
                inv,
                vec![Type::Bool],
                vec![field(INNER_SID, 0, field(HOLDER_SID, 1, h()))],
            ),
            call(inv, vec![Type::UInt(64)], vec![x("o")]),
        ];
        let expected = hyps
            .into_iter()
            .rev()
            .fold(ens, |goal, hyp| call(imp, Vec::new(), vec![hyp, goal]));
        assert_eq!(obligation_body(&program, "opt_impl_correct"), expected);
    }

    #[test]
    fn option_inv_scoped_to_listed_specs_and_rejects_unknown_keys() {
        let scoped = |keys: &[&str]| ObligationOptions {
            move_option_inv: OptionInvScope::Specs(keys.iter().map(|k| k.to_string()).collect()),
        };
        let mut program = option_fixture();
        run_with_options(&mut program, &scoped(&["m::opt_impl_spec"])).unwrap();
        let mut found = Vec::new();
        option_inv_calls(
            &program,
            &obligation_body(&program, "opt_impl_correct"),
            &mut found,
        );
        assert_eq!(found.len(), 3, "{found:?}");

        let mut program = option_fixture();
        let error = run_with_options(&mut program, &scoped(&["m::opt_impl_spec", "m::typo_spec"]))
            .unwrap_err();
        assert_eq!(error.unknown, vec!["m::typo_spec".to_string()]);
        assert!(error.ambiguous.is_empty());

        let mut program = option_fixture();
        assert_eq!(
            run_with_options(&mut program, &scoped(&["m::other_spec"]))
                .unwrap_err()
                .unknown,
            vec!["m::other_spec".to_string()]
        );
        let mut found = Vec::new();
        option_inv_calls(
            &program,
            &obligation_body(&program, "opt_impl_correct"),
            &mut found,
        );
        assert!(
            found.is_empty(),
            "an unlisted spec keeps its statement: {found:?}"
        );

        // The package-qualified form selects the same wrapper.
        let mut program = option_fixture();
        run_with_options(&mut program, &scoped(&["p::m::opt_impl_spec"])).unwrap();
        let mut found = Vec::new();
        option_inv_calls(
            &program,
            &obligation_body(&program, "opt_impl_correct"),
            &mut found,
        );
        assert_eq!(found.len(), 3, "{found:?}");
        let mut program = option_fixture();
        assert_eq!(
            run_with_options(&mut program, &scoped(&["q::m::opt_impl_spec"]))
                .unwrap_err()
                .unknown,
            vec!["q::m::opt_impl_spec".to_string()],
            "a key naming another package does not match"
        );
    }

    /// `option_fixture` plus a second package `q` whose module is ALSO
    /// named `m` and holds its own `opt_impl` / `opt_impl_spec` pair.
    fn two_package_option_fixture() -> Program {
        const Q_MOD: ModId = 2;
        const Q_IMPL: FunId = 140;
        const Q_WRAPPER: FunId = 141;
        const Q_ENSURES: FunId = 142;
        let mut program = option_fixture();
        let mut q = module();
        q.package_name = "q".to_string();
        program.modules.insert(Q_MOD, q);
        for (from, to) in [
            (OPT_IMPL, Q_IMPL),
            (OPT_WRAPPER, Q_WRAPPER),
            (OPT_ENSURES, Q_ENSURES),
        ] {
            let mut f = program.functions[&from].clone();
            f.module = Q_MOD;
            if let FunctionKind::Spec { target, .. } = &mut f.kind {
                *target = Q_WRAPPER;
            }
            program.functions.insert(to, f);
        }
        program.spec_to_impl.insert(Q_WRAPPER, Q_IMPL);
        program
    }

    fn option_inv_obligations_per_package(program: &Program) -> Vec<(String, usize)> {
        let mut out: Vec<(String, usize)> = program
            .functions
            .values()
            .filter(|f| f.name == "opt_impl_correct")
            .map(|f| {
                let body = match &f.body.tail {
                    BlockTail::Value(e) => e.clone(),
                    other => panic!("unexpected obligation tail {other:?}"),
                };
                let mut found = Vec::new();
                option_inv_calls(program, &body, &mut found);
                (program.modules[&f.module].package_name.clone(), found.len())
            })
            .collect();
        out.sort();
        out
    }

    /// Scope keys omit the package by default, so two translated packages
    /// with the same module name would both match `m::opt_impl_spec`. That
    /// must be an error asking for `<package>::m::opt_impl_spec`, and the
    /// qualified key must touch only its own package's statement.
    #[test]
    fn option_inv_two_part_key_matching_two_packages_is_ambiguous() {
        let scoped = |keys: &[&str]| ObligationOptions {
            move_option_inv: OptionInvScope::Specs(keys.iter().map(|k| k.to_string()).collect()),
        };
        let mut program = two_package_option_fixture();
        let error = run_with_options(&mut program, &scoped(&["m::opt_impl_spec"])).unwrap_err();
        assert!(error.unknown.is_empty(), "{error:?}");
        assert_eq!(
            error.ambiguous,
            vec![(
                "m::opt_impl_spec".to_string(),
                vec!["p".to_string(), "q".to_string()]
            )]
        );
        assert!(error.to_string().contains("qualify it"), "{error}");

        let mut program = two_package_option_fixture();
        run_with_options(&mut program, &scoped(&["q::m::opt_impl_spec"])).unwrap();
        assert_eq!(
            option_inv_obligations_per_package(&program),
            vec![("p".to_string(), 0), ("q".to_string(), 3)]
        );
    }

    #[test]
    fn option_inv_is_skipped_when_the_program_has_no_option() {
        let mut program = fixture_with_ensures(false, false);
        run_with_options(
            &mut program,
            &ObligationOptions {
                move_option_inv: OptionInvScope::All,
            },
        )
        .unwrap();
        assert!(!program_has_option_inv(&program));
    }

    /// A built-in always-`some` field gets `InvSome` in every obligation,
    /// with the `option` scope off (alone) and on (replacing `Inv` for that
    /// field only); a same-named struct in another package does not match.
    #[test]
    fn always_some_field_gets_inv_some_whatever_the_option_scope() {
        let fixture = |package: &str| {
            let mut program = option_fixture();
            let mut sui = module();
            sui.package_name = package.to_string();
            sui.name = "coin_registry".to_string();
            program.modules.insert(7, sui);
            let mut holder = program.structs[&HOLDER_SID].clone();
            holder.module_id = 7;
            holder.name = "Currency".to_string();
            holder.fields[0].name = "supply".to_string();
            program.structs.insert(HOLDER_SID, holder);
            program
        };
        let hyps = |program: &Program| {
            let mut names = Vec::new();
            let mut e = obligation_body(program, "opt_impl_correct");
            while let Expr::Call { args, .. } = e {
                let [Expr::Call { fun: hyp, .. }, goal] = args.as_slice() else {
                    break;
                };
                if is_option_some_native(program, *hyp) {
                    names.push(OPTION_SOME_NAME);
                } else if is_option_inv_native(program, *hyp) {
                    names.push(OPTION_INV_NAME);
                }
                e = goal.clone();
            }
            names
        };
        let on = ObligationOptions {
            move_option_inv: OptionInvScope::All,
        };

        let mut program = fixture("Sui");
        run(&mut program);
        assert!(program_has_option_some(&program) && !program_has_option_inv(&program));
        assert_eq!(hyps(&program), vec![OPTION_SOME_NAME]);

        let mut program = fixture("Sui");
        run_with_options(&mut program, &on).unwrap();
        assert_eq!(
            hyps(&program),
            vec![OPTION_SOME_NAME, OPTION_INV_NAME, OPTION_INV_NAME]
        );

        let mut program = fixture("other");
        run(&mut program);
        assert!(!program_has_option_some(&program));
        assert!(hyps(&program).is_empty());
        let mut program = fixture("other");
        run_with_options(&mut program, &on).unwrap();
        assert!(!program_has_option_some(&program));
        assert_eq!(hyps(&program), vec![OPTION_INV_NAME; 3]);
    }

    #[test]
    fn a_user_native_named_inv_is_not_the_option_invariant() {
        let mut program = option_fixture();
        let fid = program.insert_synthetic_native(
            OPTION_INV_NAME,
            option_inv_signature(OPTION_SID),
            crate::ir::SyntheticNativeOpts {
                module: 0,
                effects: Effects::PURE,
                explicit_pure: true,
                spec_target: None,
            },
        );
        assert!(!is_option_inv_native(&program, fid));
        assert!(!program_has_option_inv(&program));
    }
}
