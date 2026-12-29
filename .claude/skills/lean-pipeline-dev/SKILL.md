---
name: lean-pipeline-dev
description: Use when developing the Lean pipeline — the `lean-pipeline` crate in the sui-prover repo (asymptotic-code/sui-prover, `crates/lean-pipeline/`) that translates Move stackless bytecode to Lean 4 through a sequence of numbered stages, run by `sui-prover --backend lean`. Covers the staged architecture, the build/run/diff dev loop, the cross-stage invariants framework, output layout, the roster, and where the design docs live. Trigger phrases include "new lean pipeline", "lean pipeline", "lean-pipeline crate", "--backend lean", "dump-ir-stages", "stage 01/02/03/05/07/08", "mut_to_let", "dejumps", "bounded_nat", "bytecode CFG", or any work inside sui-prover's `crates/lean-pipeline/` or `crates/sui-prover/src/lean/`. NOT for USING the pipeline on a client package (that's the foxy `lean_backend` / `spec_proof_with_lean` skills, which drive this pipeline and consume its output), or for sui-prover's Boogie backend.
version: 1.0.0
language: move
---

# Lean Pipeline — Development

Tribal knowledge for working on the lean pipeline: the `lean-pipeline` crate
that lowers Move stackless bytecode to Lean 4 via small, single-purpose, numbered
stages. The crate lives in the public sui-prover repo (asymptotic-code/sui-prover)
and runs as `sui-prover --backend lean`, which every proof campaign, every foxy
skill, and CI use. Unsupported constructs surface as `RenderError`s / `sorry`
stubs. This skill is a **living document** — when you learn a non-obvious thing,
add it here so the next session doesn't re-learn it.

Crate and driver paths below are relative to this repo. `plans/`, `clients/`
and `lean-backend/` paths are in the agent repo (asymptotic-code/agent), which
holds the design corpus, the client sweep and foxy, the pipeline's main consumer.

## Orient before you touch anything

| | |
|---|---|
| Crate | `crates/lean-pipeline` (one crate, staged; `lemmas/` is the shipped Lean library) |
| IR | `lean-pipeline::ir` (its own `Program`/`Expr`/`Stmt`) |
| Renderer | `crates/lean-pipeline/src/render/` |
| Driver | `crates/sui-prover/src/lean/` (`prove.rs`, `audit.rs`, `generation_cache.rs`, `lake.rs`, `lean_test.rs`, ...) |
| Invoked by | `sui-prover --backend lean --path …` |
| Vendored Lean libs | `vendor/` (batteries, aesop, lean-auto) |
| Sweep script (agent repo) | `lean-backend/run_new_pipeline.py` (+ `test_packages.yml`) |
| Output tree (agent repo) | `lean-backend/packages-new-pipeline/`, `prover-results-new-pipeline/` |
| Docs | `CLAUDE.md` and `crates/sui-prover/CLAUDE.md`; design in the agent repo's `plans/lean-pipeline/*.md` (this skill maps them) |

Boogie and Lean are two backends of the one `sui-prover` binary; `--backend lean`
selects this crate. A dropped `--backend lean` is refused when a Lean-only flag
(`--audit-proofs`, `--strict`, `--test`, ...) is present, and otherwise silently
runs Boogie. The Boogie backend owns the specs this pipeline emits trusted axioms
for.

The Move front end (`crates/move-model`, `crates/move-stackless-bytecode`) is in
the same repo, so spec-attribute questions ("is this key still accepted?") are
answered there, next to the pipeline.

## Where things live — point, don't duplicate

The design corpus already exists and is large (~90 docs). This skill is an index over it.

| Topic | Authoritative source |
|---|---|
| Umbrella overview + rebuild rationale | `plans/done/lean-pipeline-rebuild.md` (`status: proposal`; predates impl — see gotcha) |
| Proof automation (grind/aesop/smt) plan | `plans/lean-pipeline/proof-automation.md` |
| sui-prover CLI, build and test commands, `prove::execute` | `CLAUDE.md`, `crates/sui-prover/CLAUDE.md` |
| Crate entry + stage wiring + stage signatures | `crates/lean-pipeline/src/lib.rs` (read this first) |
| New IR data model | `plans/lean-pipeline/ir.md` |
| Per-stage design + impl notes | `plans/lean-pipeline/stage-NN-*.md` and `stage-NN-*-impl.md` |
| Cross-stage invariants framework | `plans/lean-pipeline/invariants.md`, `new-invariant-checks.md` |
| Test conventions | `plans/lean-pipeline/testing-strategy.md` |
| Mutable refs / writeback model | `plans/lean-pipeline/mutable-references.md`, `writeback-model.md` |
| Dynamic-field typing | `plans/lean-pipeline/dynamic-typing-via-repr-design.md`, `labeled-block-ir.md`, `stage-09-dyn-fields.md` |
| Session handoffs (day-to-day grind, client blockers) | `plans/lean-pipeline/*-handoff.md`, `*-session-*.md` |
| Refactoring backlog (tech-debt survey, tiers, sequencing) | `plans/lean-pipeline/refactoring-backlog.md` |
| Container/df target model (PathStep, `dynamic_field::set`, in-value Table/Bag, validation gates) | `plans/lean-pipeline/container-df-unification.md` |
| Shipped Lean library: MoveAuto + tactics, prelude, native models, `native_model_policy.toml` | `crates/lean-pipeline/lemmas/` (`Prelude/`, `natives/`) |

Lean CLI flags are `LeanConfig` in `crates/sui-prover/src/lean/prove.rs` (the
"Lean Options" block of `sui-prover --help`); shared ones such as
`--generate-only` and `--test` are `GeneralConfig` in `crates/sui-prover/src/prove.rs`.

`lemmas/` is copied verbatim into every generated output tree, so a change there
lands in every client's next build: `natives/Prover/MoveAuto.lean` (the
`move_auto` tactic family, `abort_obtain` / `abort_peel` / `abort_derive` /
`abort_from`, `mutation_obtain`, `move_frame`), `natives/Prover/MoveAutoAttr.lean`
(the three simp attributes `move_auto_base` / `move_summary` / `move_effect`),
`natives/<Lib>/<Module>Natives.lean` and `<Module>Lemmas.lean` (native models and
their axioms), and `native_model_policy.toml` (the trusted-native classification
gate — an unclassified native is a soundness hole, not a warning).

## The staged architecture

One pass per concern. Stages do not share an input/output type (see `lib.rs`): stage 1
is `&[Bytecode] -> BytecodeCfg`, stage 2 is `BytecodeCfg -> IR (ProgramBuilder)`, and
later passes mutate `&mut Program`; their fallibility varies by module.

| Stage module | Role | Status | Design doc |
|---|---|---|---|
| `stage_01_bytecode_cfg` | stackless bytecode → structured CFG | active | `stage-01-bytecode-cfg.md` |
| `stage_02_ir_cfg` | CFG + `FunctionTarget` → IR; also hosts the driver `run_pipeline`; folds in dyn-fields | active | `stage-02-ir-cfg.md`, `stage-09-dyn-fields.md` |
| `stage_03_mut_to_let` | thread mutable refs into let-bindings + writebacks | **active** | `stage-03-mut-to-let.md` (+ `-impl`) |
| `stage_04_effects` | effects / postcondition, call augmentation | **active** | `stage-04-effects.md` |
| `stage_04_ghost` | spec-only ghost-var threading + op lowering; opaque ghost outputs for ensures-published ghosts (runs after effects, before SSA) | active | `ghost-support.md` (Parts 2–4) |
| `stage_05_ssa` | SSA form (phi recovery, alpha-rename, loops) | active | `stage-05-ssa.md` (+ `-impl`) |
| `stage_05_chain_complete` | writeback chain completion (runs post-SSA) | active | `writeback-lowering.md` |
| `stage_04_writeback` | in-stage WriteBack lowering (runs post-SSA, after chain_complete) | active | `writeback-lowering.md` |
| `stage_06_let_inline` | let-inline + dead-code elimination | active | `stage-06-let-inline.md` (+ `-impl`) |
| `stage_07_dejumps` | de-jump: `.aborts` variant, control-flow/labeled-block/loop extraction, return lift | active | `stage-07-dejumps.md`, `stage-07-rewrite.md` |
| `stage_08_loops` | final World-write closure over the Stage-7 helper graph | active | `stage-08-loops.md` |
| `stage_10_bounded_nat` | bounded-nat rewriting (runs 2× — see order below) | active | `stage-10-bounded-nat.md` |
| (`stage_09`) | dyn-fields — **folded into stage 2**, no module | n/a | `stage-09-dyn-fields.md` |
| (`stage_11`) | builtins — **not implemented** | deferred | `stage-11-builtins.md` |
| `stage_12_obligations` | dead-last obligation synthesis: `FunctionKind::Theorem` (`_correct` / `_asserts_correct`) for prove specs; `FunctionKind::Axiom` (same statements, emitted as Lean `axiom <name>_holds`, no `_Proofs.lean` seeding) for TRUSTED specs (non-`prove` / `skip` / `ext(backend = b"boogie")`, incl. native targets) | active | `theorem-emission.md` (as-built corrections + 2026-07 trusted-axiom extension in header) |

Cross-cutting: `src/ir/` (IR + `ir/invariants/` framework), `src/render/` (IR → Lean;
the workhorse is the `render/expr/` directory — 9 files: `mod.rs`, `body.rs`,
`call.rs`, `coercion.rs`, `mutation_uses.rs`, `sources.rs`, `types.rs`, `util.rs`,
`writeback.rs`).

### Execution order is NOT numeric

The dump-hook order (authoritative for the subdirectories emitted by
`--dump-ir-stages`) is:

```
stage_02_post_translation
  → stage_03_mut_to_let
  → stage_04_effects
  → stage_04_ghost
  → stage_05_ssa
  → stage_05_chain_complete
  → stage_04_writeback
  → stage_10_bounded_nat_pre_stage7
  → stage_07_dejumps
  → stage_06_let_inline
  → stage_08_loops
  → stage_10_bounded_nat_final
  → stage_12_obligations
```

Unhooked in-driver normalization steps occur between these entries; consult
`pipeline.rs` when their exact placement matters.

bounded_nat (stage 10) runs **twice**, at two semantic boundaries. The first
pass makes aborting integer operations visible before stage 7 derives abort
companions. The final pass follows cleanup and full operand normalization.
Stage 7 owns loop extraction; stage 8 only recomputes the final World-write
closure over the resulting helper graph. Trust this list (or re-derive it from
`--dump-ir-stages` output).

## Dev loop

Build and run from this checkout. A checkout build reads the checkout's
own `crates/lean-pipeline/lemmas` and `vendor/` (`$SUI_LEAN_LEMMAS_DIR` points it
elsewhere); an installed one reads `<prefix>/share/sui-lean`.

```bash
# Build
cargo build --release -p sui-prover

# Run the pipeline on one package, generate-only (skip the slow lake build)
./target/release/sui-prover --backend lean --path <move-pkg-with-Move.toml> -g
# (or: cargo run --release -p sui-prover -- --backend lean --path <pkg> -g)

# CI gate: hard-fail on the first per-function failure instead of leaving a sorry stub
./target/release/sui-prover --backend lean --strict --path <pkg> -g

# Inspect the post-pipeline IR (pseudocode). Dir/trailing-slash => one file per module.
./target/release/sui-prover --backend lean --path <pkg> -g --dump-ir /tmp/ir

# Diff the IR between stages — the highest-value debugging tool
./target/release/sui-prover --backend lean --path <pkg> -g --dump-ir-stages /tmp/stages
diff -r /tmp/stages/stage_05_ssa /tmp/stages/stage_06_let_inline

# Focus the per-stage dump on ONE function + its companions (.aborts/.ensures/.while_N/…)
./target/release/sui-prover --backend lean --path <pkg> -g \
  --dump-ir-stages /tmp/stages --dump-ir-function math::count_up
# -> /tmp/stages/math__count_up.ir.txt  (all stages back-to-back)
# Filter syntax is `module::name` or bare `name` (matches `name` exactly OR
# `name.<suffix>`); a wrong module qualifier silently yields "(no functions
# match filter ...)". An impl function's `.aborts` companion is only
# generated when something REACHES it — for a plain impl fn reached by tests
# (not a `#[spec]` target), use --test to materialise it; the dump hook fires
# during generation, so add -g and read the dump file as it's written (well
# before the slow lake build finishes):
#   sui-prover --backend lean --test --ci --path <impl-pkg> -g \
#     --dump-ir-stages /tmp/x --dump-ir-function destroy_some

# Tests — the crate is heavily test-driven (the lake tests skip without lake on PATH)
cargo test -p lean-pipeline
cargo test -p sui-prover --lib lean::
cargo test -p sui-prover --test lean_translate

# Full client sweep, from the agent repo's lean-backend/ (drives `sui-prover --backend lean`):
# specs-gen → specs-lake → tests-gen → tests-lake → tests-run,
# parallel where safe, auto-baseline diff against the prior run
uv run --with pyyaml python run_new_pipeline.py
uv run --with pyyaml python run_new_pipeline.py --list-clients        # preview roster
uv run --with pyyaml python run_new_pipeline.py --phases specs-gen,specs-lake --clients <client>
uv run --with pyyaml python run_new_pipeline.py --show-failures       # hide clean rows
```

Canonical phases are `specs-gen`, `specs-lake`, `auto-prove`, `tests-gen`,
`tests-lake`, `tests-run`; `--phases all` selects the five non-`auto-prove` ones
(`auto-prove`, a batch `move_auto` replay over the durable overlay, is opt-in and
read-only without `--auto-prove-write`).

`--generation-mode {all,module,function}` controls output granularity. **Default is
`all`** — one combined Lean project per package, which is what every consumer
expects; `module` is the retired per-module layout. `sui-prover` reroots into the
package dir (`reroot_path`, `crates/sui-prover/src/build_model.rs`) — don't compute
paths relative to your starting CWD after a run starts.

## Output & roster

- Per-package IR/Lean + lake builds: `lean-backend/packages-new-pipeline/<repo>/`
  (one combined project — `lakefile.lean` at its root, one subdir per translated
  package; the `<addr>::<module>/` subdirs only appear under `--generation-mode module`)
- Logs + combined JSON/Markdown summaries: `lean-backend/prover-results-new-pipeline/`
- Roster is the merge of `clients/<client>/config.yml` (`repos.<repo>.specs_path` — source
  of truth for which repos exist) and `lean-backend/test_packages.yml` (`impl_path` per
  repo, for the `--test` phases). One entry per repo that has at least one of the two.
- A client's own checked-in proof overlay lives at `<package>/lean/`, NOT in the
  output tree. The generated lakefile reaches it via `lean_lib SourceProofs` with
  `srcDir := "../lean"`, so a renderer change to the lakefile's `roots` list can
  silently drop a hand-written helper from the build.

## Testing & invariants — the distinctive part

The pipeline is built test-first. Most stages ship a `postcondition.rs` (what must
hold after the stage) and a `tests/` dir including `run_invariants.rs`. `src/ir/invariants/`
is a **cross-stage invariant framework** (`baseline.rs`, `stages.rs`, `registry.rs`,
`report.rs`, `cross_stage_tests.rs`) that checks IR-shape invariants against a recorded
baseline as the program flows through stages. When you change IR shape or add a stage,
extend the invariants — read `plans/lean-pipeline/invariants.md` and `new-invariant-checks.md`
before, and `testing-strategy.md` for fixture/coverage conventions.

## Foxy-side status — wired, with known soft spots

The foxy skills drive this pipeline; they are consumers, and a renderer change
that moves a name or a path breaks them.

- `foxy/skills/lean_backend/` — runs `sui-prover --backend lean`
  (`$FOXY_SUI_PROVER_BIN`, else `sui-prover` on PATH). `DEFAULT_ARGS` is
  `["--backend", "lean", "--skip-fetch-latest-git-deps"]`, and its preflight fails
  fast if the binary does not advertise `--backend` / `--audit-proofs`.
  Note for CLI changes: clap hard-errors on a repeated flag, so renaming or
  splitting one breaks every caller that composes `DEFAULT_ARGS + [...]`.
- `foxy/skills/spec_proof_with_lean/` — the per-obligation proof agent. It
  generates with `--generation-mode all --generate-only`, writes into the durable
  overlay `<package>/lean/<Pkg>/<Module>_Proofs.lean`, and validates with a
  focused `lake build <Pkg>.<Module>_Proofs`. It depends on the seeded theorem
  NAME, the obligation fingerprint marker, and `obligations.toml` — all three are
  renderer output, so treat them as public API.
- `foxy/skills/move_summary_with_lean/` — authors `@[move_summary]` /
  `@[move_effect]` helpers under `<package>/lean/Proofs/`, and audits the result
  against the exact vendored dependency set the generated manifest names.
- `foxy/skills/lean_proof_server/` — HTTP job runner around the above. Its own
  Lean-artifact discovery still assumes the retired per-module layout; see that
  skill's "Known limitations" section.

The remaining per-module-layout assumption is in `spec_knowledge`'s `_lean_ir`
field, which still generates with `--generation-mode module` and looks for an
`output/<addr>::<module>/` directory.

## Gotchas

### Backend partition and trusted axioms

- **Two backends, one binary.** `sui-prover` alone = Boogie; `--backend lean` =
  this crate. Don't conflate.
- **The backend partition is `#[ext(backend = b"lean" | b"boogie" | b"both")]`, and
  no attribute means `Both`.** Both is a Lean prove obligation — silence is not
  opt-out. The classifier is NOT the pipeline's: `SpecBackend`, `backend_for` (the
  default is `Both`), `select_backend` (which only PRUNES an already-decided
  partition), and `boogie_backend_specs()` all live in the shared front end,
  `crates/move-stackless-bytecode/src/package_targets.rs`; the Lean driver only
  calls them, and `crates/sui-prover/src/lean/prove.rs` uses the result to decide
  what stage 12 emits as a trusted
  `axiom <name>_holds` instead of a theorem. On a toolchain whose
  `VALID_RUN_ON_VALUES` has dropped them, the old `run_on = b"lean" | b"boogie"`
  key raises a front-end error diagnostic
  (`"..." is a verification backend, not a run location`) from the same file, and
  `run_on` takes only `local` / `cloud`. The blast radius is asymmetric: a stale
  value hard-blocks the whole package on the BOOGIE side, whereas the lean flow
  drains the diagnostic, drops the offending wrapper, and still builds the package
  minus its axioms (same drain-and-retry path as the next bullet). Older toolchains
  accept the key as a real backend selector — check `VALID_RUN_ON_VALUES` in the
  resolved dep before calling a package broken. When migrating a package off the
  old key, audit for specs that carry it but have NO `ext(backend=)` — stripping the
  key silently flips those from Boogie-trusted to owed Lean obligations.
- **Trusted-spec axioms depend on a prune exemption that can be revoked per wrapper.**
  Trusted specs (non-`prove` / `skip` / `ext(backend = b"boogie")`) only get their Lean
  `axiom`s if the wrapper is TRANSLATED. `LeanVerificationAnalysisProcessor` keeps them
  through the upstream prune (`crates/sui-prover/src/lean/lean_pipeline_overrides.rs`,
  same shape as the loop_inv keep) — but keeping a wrapper exposes it to analyses the
  prune used to hide it from, and some legitimately reject it (e.g. QuantifierIteratorAnalysis
  "Invalid quantifier macro pattern" on a client's `<module>_specs::transfer_spec`).
  `create_and_process_targets` (`crates/sui-prover/src/lean/prove.rs`) then maps the error diags back to their
  enclosing functions and retries WITHOUT the rejected wrappers — the package still
  builds, minus those axioms, with a stderr note naming them. So: a missing trusted
  axiom + a "rejected trusted spec wrapper(s) [...]" note means the SPEC's pattern
  needs fixing, not the pipeline. `prover::*_spec` / framework wrappers that never
  translate are silently skipped (dependency modules don't get the note). Caveat:
  the retry only catches DIAG errors — a kept closure that PANICS a later stage's
  `assert!` still kills the run (as any panic does); fix the stage or the spec.
- **The trusted-keep materializes impl closures nobody rendered before — expect
  lake-only failures the first time a client's skip-spec closure translates.** Gen
  succeeds; `lake` then hits (a) natives referenced but missing from
  `lemmas/natives/**` ("Unknown identifier" — one client needed `Bls12381.g1_from_bytes` /
  `g1_to_uncompressed_g1`, `Vec_map.try_get`, `Type_name.get_address` + its
  `EFF_PDN` entry in `stage_02_ir_cfg/natives.rs` — remember the `COVERED_KEYS`
  count test pin), or (b) universe-pin gaps for the first-ever caller of a
  U-parametric native ("typeclass instance problem is stuck" — `object_bag::new`
  needed adding to the `is_bag_new` pin in `render/expr/call.rs`, mirroring
  `bag::new`). Diagnose with a lake run, not gen. A trusted spec ON a native (the
  whole point of many axiom specs) requires that native modeled in `lemmas/natives`
  — its wrapper body calls it.
- **Trusted-axiom obligations leave vestigial seed stubs:** a spec demoted to
  (or created as) a trusted axiom emits `axiom <name>_holds`, but
  seed-once-per-file keeps any pre-existing `theorem` stub for it. The stub
  statement may be genuinely FALSE as a theorem (that's why it's an axiom);
  discharge by `exact`-ing the pipeline axiom or delete the stub — don't
  attempt a proof.
- **A trusted axiom next to a transparent body it was never checked
  against derives `False`.** A `skip` spec's `_holds` axioms quantify over
  the real target, and an ABI port's `abort 404` body says the opposite of
  "never aborts" -- blast-v2 proved `False` from
  `live_venue_fee_bps_asserts_correct_holds` (2026-10-09) and the audit
  accepted it (a manifest-paired `_holds` is trusted). Fixed by rendering
  the target of every `TrustReason::Skip` pair, plus its `.aborts`
  companion, as `noncomputable opaque NAME params : T := <body>` (body =
  inhabitation witness only; the kernel never unfolds it, and
  `noncomputable` keeps the compiler from it: a plain `opaque` is compiled
  from its witness even inside `noncomputable section`, so `native_decide`
  read the witness and launchpad derived `False` again, 2026-11-17; ghost
  outputs are `noncomputable opaque` for the same reason, while the
  `large_uint_*` aliases stay computable because their body is the true
  value): `Program::opaque_trusted_targets`
  -> `RenderContext::renders_opaque` -> `render_function`. Execution mode
  keeps the body; a recursive skip target fails closed
  (`RenderError::RecursiveOpaqueTarget`). Classification is shared by the
  builder and the Lean driver's roster in `ir::TrustClassifier`: upstream
  `boogie_backend_specs()` is every spec PINNED `ext(backend = b"boogie")`,
  proven or not, so `skip` must win over Boogie (a skip+boogie spec used to
  be labelled `run_on_boogie` and kept its body). A skip spec whose target
  a CHECKED spec (`target_specs`: Lean prove or Boogie-proven) also covers
  -- blast-v2's Boogie-only `probe_specs::*_opaque_spec` cuts -- is NOT
  trusted at all (stderr note, no axiom, no roster row): the checked spec
  needs the transparent body, and an unchecked claim beside it is the same
  hole. NonProve targets still render transparently (focus mode, framework
  summaries over natives) -- a false NonProve spec is still a `False`
  source. Regression: `skip_spec_target_is_opaque_and_cannot_derive_false`
  (`crates/sui-prover/tests/lean_translate.rs`).
- **Trusted-axiom seed stubs: the seeder is ALREADY correct.** The seed loop
  filters `FunctionKind::Theorem` only, so fresh seeds never stub `Axiom`
  obligations. Vestigial `theorem … := by sorry` stubs for now-axiomatized
  obligations are historical seed-once residue — fix by hand-editing the
  committed `_Proofs.lean` (delete the stub or `exact` the `<name>_holds`
  axiom), NOT by changing the seeder.

### Stages, renderer, and IR defects

- **A loop has ONE structured exit, and stage 1 must pick the right one.**
  `label_analysis::find_loop_decision` (shared by the structurer and the
  edge classifier) walks the header's post-dom chain for in/out branches;
  an `assert!` / early `return` at the top of a `loop` qualifies too. It
  now prefers the first candidate whose exit arm does NOT itself end in
  `Ret`/`Abort`, keeping the guard as an aborting `if` in the header.
  Before 2026-10-10 it took the assert, and because the
  `ignore_return_abort` CFG lets the abort block fall through into the
  body, the real `break` branch's post-dominator was the out-of-loop
  target: the arm came back empty, became the implicit continue, and the
  post-loop code vanished (`sui::bcs::peel_vec_length` rendered
  `while_0.after := default` and aborted with code 2 on every input).
  `close_arms_leaving_loop` now closes any `If`/`Switch` arm that falls
  to an out-of-loop post-dominator with an explicit `Break` /
  `ReturnFromBlock`, and REJECTS (`UnsupportedGoto`) a second continuing
  exit it cannot name. Symptom of this class: the stage-2 dump already
  shows `if c { () }` where the source has `if c break`.
  Second half (2026-10-11): a `Term(Break)` resumes at the loop's
  `exit_succ`, but the leaf `Jump` dispatch used to emit `Break` for ANY
  jump leaving the loop body, and the labeled-block classifier took any
  Jump-terminated block as a trampoline. On origin/main a `match` in a
  loop behind an early-return guard rendered its `break` arm as a
  continue, and an inner `assert!` became the loop exit (its abort
  jumped to the post-loop code), and an `assert!` firing under a live
  `&mut` (failure path = `IsParent` write-back diamonds, then `abort`)
  lost its abort (`deepbook::clob_v2::clean_up_expired_orders`). Now
  `leave_loop_by_jump` emits `Break` only for the exit (modulo
  content-free bridges); a single-entry region whose every path ends in
  Ret/Abort (`terminating_region`) is structured in place with NO loop
  stack, also as an If/Switch arm (`structure_arm`); everything else is
  rejected. Trampolines must be content-free. One-block `block_terminates` lookahead is deliberate (a
  break into a return tail is a private chain to `Ret` too). Concrete
  regression: `loop_exit_shapes_evaluate_concretely`.
  "Content-free" means translates to no IR (`label_analysis::emits_no_ir`:
  labels, `Nop`, `Destroy`, `Trace*`), and `bridge_end` decides "same
  program point" for the edge classifier and the structurer alike: a
  second `break` whose pad only `destroy`s live `&mut`s, or that jumps
  straight to the post-loop code, is the loop's one `Break`
  (`vault::resolve_fun_receipts`, 2026-11-22;
  `loop_with_two_breaks_evaluates_concretely`).

- **Post-SSA writeback stages run out of numeric order.** `stage_05_chain_complete`
  (writeback chain completion) and `stage_04_writeback` (in-stage WriteBack lowering)
  both run *after* stage 5 SSA despite their numeric prefixes — see the execution
  order above. The retained `stage_03_demut` / `stage_04_erase_mut` prototypes are
  inactive; the live path is `stage_03_mut_to_let` + `stage_04_writeback`.
- **Stage numbering has holes.** 9 is folded into 2; 11 is unimplemented; 10 runs 2×.
- **Coverage is partial.** Unsupported constructs surface as `RenderError`s / `sorry`
  stubs (or a hard abort under `--strict`). Gaps are expected, not bugs per se;
  many are tracked in `*-handoff.md` docs. A function stage 1 / 2 rejects becomes
  `lift_function_stub`'s placeholder (`abort 0` body), recorded in
  `Program::unmodelled_functions`; a PROOF render emits it and its `.aborts` as `sorry`
  (`RenderContext::renders_unmodelled_sorry`), so every obligation reaching it audits as
  `sorry`. A `--test` render keeps the placeholder (`#eval` refuses `sorryAx`). In a
  proof the placeholder would make every caller abort there, so a caller's `ignore_abort`
  obligation would hold vacuously and audit clean. An unmodelled SPEC WRAPPER has no
  companions, so no obligation reaches its stub: stage 12 emits no axiom for a trusted
  one (it said "never aborts" and proved `False`), and gives a prove one an open
  `_correct` (plus `_asserts_correct` as usual) over its own `sorry` `.aborts`; the
  `expected_obligations.toml` roster (`planned_obligation_names`) mirrors that.
- **Companion names go through `ir/names.rs`** — every `format!`/parse of `.aborts` /
  `.while_N` / `.while_N.after` / `.cont_N` / `.labeled_N` / `.requires` / `.ensures`
  lives there (builders + `is_aborts_name` / `cont_parent`). Never inline-format these.
  Native OP-name matching (df dispatch on registered decl names like `"add.aborts"`)
  is intentionally out of scope.
- **Traversals go through `ir/visit.rs`** — read-only `Visitor` and in-place `MutVisitor`
  (added 2026-06-10), each with `walk_*_default` helpers so overrides control recursion
  order. Don't hand-roll `fn walk_expr`/`fn rewrite_expr` families in new code; convert
  old ones opportunistically when touching a pass (`stage_06_let_inline/substitute.rs`
  is the reference conversion, including binder-scope hygiene). `stage_05_ssa` is the
  second reference: its read-only collectors + `postcondition.rs` checks use `Visitor`,
  and `walk.rs`'s `Renamer` is the `MutVisitor` pattern fronted by a functional shim
  (clone + in-place visit) so call sites keep a `&Expr -> Result<Expr>` signature while
  control-flow arms still delegate block restructuring to the functional `rewrite_block`.
- **"render-time invariant ... violation" warnings are often false positives from a
  stage-N postcondition re-checked on TRANSFORMED IR.** The live pipeline runs the
  invariant framework once — `verify_at(Stage::Render)` at the end of
  `stage_02_ir_cfg/pipeline.rs`; the per-stage `debug_assert_precondition` hooks are
  `cfg(debug_assertions)`-only. Do NOT assume every stage self-checks in release:
  several stages ship no `postcondition.rs` at all (01, 02, 04_ghost, 04_writeback,
  05_chain_complete, 12), while stage 10's `postcondition::check` runs
  unconditionally from its `run()`. So an
  invariant registered `held_through: Render` (`ir/invariants/stages.rs`) is re-run at
  render on the *final* IR, and a stage-N postcondition whose shape promise a LATER stage
  legitimately breaks will false-fire on correct IR. The two big interactions (2026-06):
  stage-6 `tuple_simplify` demoting a dead-result augmented `let (..) = call` →
  `eval call` (looks like an un-augmented/unthreaded call at render), and stage-4 ghost
  appending return slots AFTER the World slot (breaks the stage-3 return-shape recovery).
  The codebase fixes these three ways — prefer the earliest that applies: **(a) prevent
  the transform from breaking canonical shape** — stage-6 `tuple_simplify`'s `Protection`
  classifier keeps augmented outputs from being nulled (`KeepAll` for `&mut`-param calls,
  `Protect(world_idx)` for GlobalMut calls); **(b) make the render check tolerant** of the
  legitimately-transformed shape (stage-3 peels ghost slots then World before recovering
  the augmented shape; stage-4 `WorldOnPureFunction` exempts symmetric `world: in→out`
  threading; `ReturnMissingWorld` accepts a conditional `if`/`match` world tail); **(c) fix
  the validator / emit canonical IR at the source** (`ir/validate.rs`: a labeled block's
  result binding escapes to the enclosing scope, and a loop HEADER is checked at the
  incremented loop depth since `continue[0]` in it targets that loop; `stage_02` emits
  `Stmt::Eval` not an empty-pattern `Let` for a zero-binding unpack). Diagnostic: for any
  such warning, `--dump-ir-stages` the function and check whether the flagged shape is
  correct at the ESTABLISHING stage but transformed later — if so it's a
  transform-interaction false positive, not a codegen bug. (See PR #500 + the
  `ir/validate.rs` / `translate_op.rs` / stage-4 `postcondition.rs` follow-ups.)
- **Defunctionalized `.aborts.while_N` loops must carry `&mut`s as full `Mutation`,
  not stripped to value.** `stage_07_dejumps/aborts_defunctionalize.rs` rewrites a
  heavy abort loop into a `<Loop>_Step` enum (`cont`/`done`) + a tiny
  `partial_fixpoint` matcher (to keep the monotonicity proof shallow — see the
  module doc). The `cont` variant USED to strip every `MutableRef` param to its
  inner VALUE type, relying on the renderer's value<->Mutation coercion to add
  `.val` at the pack and `Mutation.ofLocal` at the matcher's recursive call. That
  `ofLocal` re-roots each `&mut` to a fresh `localRoot` with EMPTY path every
  iteration, erasing borrow identity (`loc` + `path`). Fine for a self-contained
  loop whose only writeback is the post-loop one — but it silently breaks any
  loop with an IN-LOOP conditional/multi-alias writeback (the `isParent` /
  `isParentHyper` / `isSameMutation` predicates compare `loc`+`path`, so they all
  go `false` and the mutation is dropped). Symptom: a stale field read AFTER a
  loop mutated it — e.g. a liquidity-removal entry point aborting "group not
  empty" because a later helper saw the pre-removal occupancy bitmask.
  The non-defunctionalized `<fn>.while_N` already threads the
  full `Mutation` through its recursive call, so a divergence between a passing
  proof loop and a failing `.aborts`/`--test` loop is the tell. Fix (2026-06):
  `cont` carries `p.ty.clone()` (full `Mutation`), and the two match renderers
  (`render_match_coerced` in `render/expr/body.rs`, `render_match` in
  `render/expr/call.rs`) register loop-step arm-binding types into `var_types`
  before rendering the arm body so the recursive call passes them through without
  re-wrapping. NOTE: the body-rendering `var_types` is built INCREMENTALLY from
  `Stmt::Let` only (`render/function.rs`) — match-arm bindings are NOT collected,
  so any future "binding read as untyped/value-form inside a match arm" bug has
  the same shape.
- **`SpecPurityAnalysis` rejects `&mut`-taking callees in spec exprs; Boogie tolerates
  them.** A Boogie-green client suite can carry spec preambles that thread
  `validators_mut(...)`-style resolver chains inside `requires`/`asserts`; the Lean
  pipeline hard-refuses (error diags → structurer bail). Fix on the SPEC side by
  adding immutable resolver mirrors (sui-system: `any_validator_ref` /
  `candidate_or_active_validator_ref` / `spec_verify_cap_address` next to the `_mut`
  originals — same lookup order and abort points, minus lazy `Versioned` upgrades).
- **Lemma-package bodies must never emit concrete `AnyKey` constructors.** Translated
  framework modules (`Sui::table_vec` etc.) are polymorphic over the key
  (`variable {__MutKey}` + `local notation "AnyKey"`), so a rendered
  `match k with | AnyKey.k_u64 ...` fails with `Invalid pattern` — AND the missing
  `import Generated.AnyKey` does NOT error at the signature because Lean auto-binds
  `AnyKey` as an implicit type variable. Fixed in `render/expr/mod.rs` by routing
  `caller_is_lemma_pkg` to the closure-capture lookup form (`fun p _ => native _ _ p
  <key>`); the same rule applies to any future constructor-emitting site
  (writeback lambdas included). Trigger: first package that actually REACHES
  `table_vec::borrow_mut` (roster clients never did).
- **Recursive Move functions render as `partial_fixpoint` (have `.eq_def`)
  when the recursion is TAIL-position — value face always, abort face after
  the identity-match collapse (2026-07-14; see the source-recursion gotcha
  below).** A non-tail recursion still falls back to opaque `partial def`
  (no `.eq_def`). Probe `#check @<fn>.eq_def` / `#check @<fn>.aborts.eq_def`
  early: if absent, the recursion isn't fixpoint-eligible and the obligation
  is blocked until it is rendered via partial_fixpoint/fuel.
- **AnyKey has THREE key encodings; every wrap / match site must agree.**
  Concrete keys get a per-type `k_<mangled>` ctor; a bare `TypeParam` key
  goes through the `[ToAnyKey K] [FromAnyKey K]` dictionary; a STRUCT over a
  type param (`TreasuryKey<T>`, the phantom-key df idiom) rides the
  TyCode-indexed `AnyKey.k_dyn` (`AnyKey.ofDyn` at the borrow,
  `AnyKey.toDyn?` at the writeback, both needing `HasCode TyCode K`), gated
  by `mutation::is_dyn_key_payload` and emitted only when a user-package
  function uses one. Before 2026-10 the borrow wrapped such keys as
  `AnyKey.unit` and the encodable-df writeback matched on an undeclared
  `k_S_..._T0` ("Invalid pattern" at lake). Any NEW site that calls
  `any_key_ctor_name` on a key type must first check
  `is_concrete_key_payload` (the in-value-map recon sites
  `in_value_map_recon` / `reconstructable_map_fns` still do not). Lemma
  packages keep `AnyKey.unit` for struct-over-param keys (their `AnyKey` is
  `__MutKey`); a concrete caller of a generic borrow helper sees `k_dyn` in
  the path but matches its concrete ctor, so that cross-instantiation
  writeback is still a no-op.
- **MapKey writeback: the native-map `StructField` is a CONTENT PLACEHOLDER,
  not a real field.** A two-step `&mut` borrow (`let t = &mut self.tbl;
  let w = &t[k]`) emits `write_back(ref(t) via hyper(.S#<Table>.f<size> ->
  [mapKey]))`. The leading StructField's field index points at the Table's
  `size` (the IR Table struct has only id/size; the map is a Lean-side
  reified `dynamic_fields`). Do NOT descend it as a record field — the
  trailing MapKey must render on the MAP VALUE via the native `<Map>.set`.
  `is_native_map_content_placeholder` in `render/expr/writeback.rs` skips it
  in both Hyper composers; without it you get the "MapKey writeback into a
  non-native-map parent" sorry (was the dominant sui-system blocker, 18
  sorries).
- **Recursive Move sources: value face AND tail-recursive abort face are
  BOTH partial_fixpoint-able (2026-07-14).** A tail-recursive Move source
  (`max_heapify_recursive`) renders `def … partial_fixpoint` (has `.eq_def`)
  via `body_calls_self`. Its `.aborts` SCC used to stay opaque `partial def`:
  the recursive `.aborts` call sits in a `match` SCRUTINEE (an identity
  abort-propagation `match rec.aborts with NoAbort => NoAbort | Aborted e =>
  Aborted e` inserted by `compose_callee_aborts`), which the flat-order
  monotonicity prover rejects. FIX: `collapse_tail_recursive_aborts_match`
  (`render/function.rs`) collapses that identity match to the bare recursive
  call `rec.aborts` (pointwise-equal: the NoAbort arm is trivially NoAbort
  since the post-recursion `.cont_*` continuation is NoAbort) — moving the
  recursion to tail position (monotone). `scc_is_fixpoint_eligible`
  (`render/mod.rs`) now blesses a loop-anchor-FREE source-abort SCC when it
  is collapsible (checked by running the collapse on a clone and confirming
  no recursive SCC-member call remains in a match scrutinee — see
  `scc_is_collapsible_source_abort`). So a TAIL-recursive source now has BOTH
  `<fn>.eq_def` and `<fn>.aborts.eq_def` (proved end-to-end on
  `max_heapify_recursive`, burning down its `_of_shape` trusted axiom to a
  theorem). NON-tail source recursion (the NoAbort arm still aborts) does not
  collapse and stays opaque `partial def`. The mutual-block members each also
  get their own `.eq_def` (e.g. `<fn>.aborts.cont_0.cont_0.eq_def`).
- **`compute_mutation_users` must walk blocks in the SAME mode the
  renderer emits them.** Inner value blocks erase discarded `let _ :=`
  statements, eval-position blocks (`Stmt::Eval(If|Match)` arms via
  `render_inner_block_for_eval`) keep them. Walking an eval-position
  `Match` as a value once hid the `AnyKey` in
  `coin_registry::is_regulated.aborts` (dead `borrowEnumField` lets from a
  by-ref enum unpack), so callers got no `(__MutKey := AnyKey)` bridge and
  failed with "don't know how to synthesize implicit argument `__MutKey`".
  Stage-6 eval-DCE now also drops dead `Field`/`VariantField` borrows
  (`is_eval_dce_droppable` only; inlining stays strict). Symptom of a new
  mismatch: that error at a USER-package call into a lemma `.aborts`.
- **Plain `transfer::transfer` needs its own ghost seed inheritance.**
  `transfer` is a native (`Transfer.transfer`), NOT lifted like
  `public_transfer`, so its opaque body never reaches ghost-writing
  `transfer_impl`, and SuiSpecs has no `transfer_spec`.
  `derive_native_ghost_seed` makes `transfer` inherit `transfer_impl`'s
  markers + a hand-written `Transfer.transfer__ghost`. Any future
  shadowed-wrapper native over a ghost-writing `_impl` needs the same
  treatment.
- **A read-pattern native's ghost TYPE is the client spec's choice, not the
  native's.** `derive_native_ghost_seed` takes `(K, V)` from whichever spec
  targets the native (client preferred), and the renderer routes every caller,
  framework modules included, to the hand-written `<name>__ghost`. Cetus names
  `object::new`'s result as a `UID`, Yetiswap as its inner `ID`; a model typed
  for one fails the other at lake, in `Sui/Coin.lean` first (the 2026-11-08
  Yetiswap spec-lane hold). `Object.new__ghost` is therefore generic over
  `[Object.NewGhost V]` (instances `UID`, `ID`: the uid is `UID { id }`), and
  any other `V` fails to synthesize the instance rather than being coerced.
  A new read-pattern model must accept every `V` a spec can sensibly name.
- **A ghost cell is the whole `(K, V)` instantiation, never `K`.** Boogie's
  `$global_var__'<K>_<V>'` keys on both, and `ghost::*<K, Coin<A>>` /
  `ghost::*<K, Coin<B>>` are two cells even though `K` is one non-generic
  struct. Until 2026-11 the binder was `__ghost_<K>`, so `(Tag<A>, u64)` and
  `(Tag<B>, u64)` shared it, type-checked, and a false spec went through the
  strict clean-room audit as `proven`. Binders are per function now
  (`ghost_slot_name`): bare `__ghost_<tag>` while a function has one slot of that
  marker, which keeps every older fingerprint, and
  `__ghost_<K with args>__V_<V>` once two slots share it. So a slot may be spelled
  differently in a caller and a callee: threading is `CallThreading::caller_binders`
  (substitute, then look up in the caller's set) and stage 12 aligns by slot
  (`align_world_threaded_args`). Never match ghost binders by name across
  functions. Two type parameters at one type (`f<X, X>` over `(K, T0)`, `(K, T1)`)
  have no correct one-cell merge in the generic model, so stage 4 refuses them
  with `GhostSlotCollapse`, in both modes. Upstream reports the written form as
  E0015 and then panics in `borrow_analysis.rs` when it can see it. It cannot see
  it through a spec-shadowed callee. A generic obligation at `A = B` still talks
  about two cells, in Lean and in Boogie's generic verification alike.
  `SUI_LEAN_GHOST_SLOT_AUDIT=1` prints which functions and Lean specs hold such
  pairs (`stage_04_ghost/audit.rs`).
- **E0011 / E0012 / E0013 are about the spec in the SECONDARY label.** Upstream's
  spec-global check requires a spec to declare every `(K, V)` its target's
  callees, or their specs, touch. Its primary labels sit where the variable is
  declared or used, usually inside a callee's spec, so the error reads as if
  that callee were wrong. Boogie applies the same rule to Boogie-owned specs
  (`--generate-only` reports it; `--check-only` 1.8.6 does not, and Boogie
  never checks a Lean-owned spec), so a Lean-owned spec can land with the
  omission and only Lean generation refuses it, package-wide. The
  trusted-wrapper retry (`create_and_process_targets`) attributes these diags
  to the secondary label, drops nothing for them, and names the spec to fix.
- **Root-cause defects at the IR level, never by pattern-matching proof
  symptoms.** A whole class of sorries was once attributed to "abort guards
  dropped in nested call-argument position"; `--dump-ir-stages` disproved the
  theory outright (every abortable op is let-bound at IR level) and located the
  real defect elsewhere, and several sorries filed under that theory turned out
  to be provable as-is. Reproduce and read the IR before forming a hypothesis.
- **Missing-guard defects cluster on lowering-path asymmetries, and grep audits
  of guard coverage lie.** The precedent: a mutable vector borrow lowered to a
  `Borrow{VecIndex}` path step while the callee-aborts detector only matched
  `Borrow{MapKey}` — the immutable borrow went through the plain-native aborts
  map and was correctly guarded. Namespaces conflate under grep
  (`Table.borrow_mut` hits get counted as vector guards), so audit by lowering
  path, not by name.
- **Renderer term size is the upstream cause of proof-side elaboration walls.**
  Doubly-nested inline struct updates and writebacks in loop bodies are the
  measured root of the worst blowups; let-binding them at render time is the
  highest-leverage improvement available, ahead of any tactic work downstream.

### Model fidelity — what the Lean model does and does not see

- **`MoveOption` admits junk; the length <= 1 invariant is an OPT-IN
  hypothesis, never an axiom (2026-10-10).** `MoveOption { vec : List T }`
  is a total structural record, so obligations range over two-element
  `vec`s where `option::borrow` (element 0) and `destroy_some` / `extract` /
  `swap` (`pop_back`, LAST element) disagree -- true specs become false
  (launchpad `finalize_asserts_correct`: `currency.supply.vec =
  [Unknown, Fixed x]`). A package opts in with `[datatype_invariants]
  option = true` (or `option = ["<module>::<spec wrapper>", ...]` to scope
  it to listed specs; `<package>::<module>::<spec wrapper>` when a module
  name repeats across translated packages -- an ambiguous two-part key fails) in `lean/native_model_policy.toml`; stage 12 then prepends
  `MoveOption.Inv T e →` for every Option reachable from the obligation's
  params through plain struct fields (not vectors / enum payloads / native
  structs / World). Opting in drifts every touched fingerprint
  (`ProofStatementDrift`) by design. The old bundle
  `axiom move_option_vec_length_le_one` proved `False` (instantiate at
  `⟨[a, b]⟩`) and was REMOVED; never reintroduce a blanket
  well-formedness axiom over a structural model. Design + scope:
  `plans/lean-pipeline/container-datatype-invariants.md` 3.5.
- **`_asserts_correct` is an IFF — partial abort envelopes are permanently
  unprovable.** The generated Prop is `(<target>.aborts = Aborted) ↔
  ¬(asserts-conjunction)` (requires-conditioned); a spec with zero asserts
  claims "never aborts". The sui-system inner specs' documented-partial
  convention ("aborts if X; no single predicate at this layer, so stated
  abort-free") produces FALSE obligations — such sorries can never be
  discharged until the envelope is made exact. When a spec comment claims a
  predicate doesn't exist, check first: `any_validator_resolves` /
  `candidate_or_active_resolves` / `spec_verify_cap_address` etc.
  (validator_set.move ~1400-1540) were added 2026-07-07 precisely for this.
  Special subcase where the fix is MODEL code, not the spec: an asserts clause
  that IS `prover::asserts_of(b"...")` generates a permanently-false
  obligation — `Prover.asserts_of` is modeled as constant `false` (documented
  under-approximation, Prover/Prover.lean:51) while the delegated-to native's
  abort model is NoAbort, so the iff is `False ↔ True`. Boogie resolves
  `asserts_of` to the named spec's assert set; Lean doesn't. Hit by
  `validator_specs::validate_metadata_spec` (sui-system). Fix belongs in the
  prelude model (make `asserts_of` consistent with the native abort model);
  until then such obligations stay sorried with an analysis comment.
- **omega is blind to the `Integer` ABBREV in the LE/LT type argument — not
  just to `Integer.lte/gte`** (M6 investigation, 2026-07-08). Even a bare
  `(x y : Integer.Integer) (h : x ≤ y) ⊢ x ≤ y+1` fails omega: the elaborated
  `@LE.le Integer.Integer Int.instLEInt …` is never reduced to `@LE.le Int`;
  omega only reads it when an operand forces genuine `Int` (`(0:Int)`,
  `↑(n:Nat)`). Consequence: reshaping `lte/gte` (Bool-valued or
  @[simp]-bridged) CANNOT fix it — the real fix would be renderer-side (emit
  spec ints over `Int` instead of the `Integer` abbrev). Until then the
  per-proof defeq re-type is the only clean escape:
  `have h' : ((x:Nat):Int) ≤ ((c:Nat):Int) := h`. Explicit `Int.ofNat n` is
  likewise an opaque atom to omega, unlinked from `↑n` — normalize spellings
  first.
- **Container add-overflow is a length-bound problem, not an abort-face
  problem (M2, 2026-07-08).** The `length() < u64::MAX` assert conjunct on
  mutating specs (Boogie's `size+1` guard) is dischargeable model-side:
  `MoveVector.list_length_bounded_pred : v.length + 1 < 2^64` is the single
  trusted bound, with the weak `list_length_bounded : < 2^64` derived from
  it. It is quantified over every Lean `List`, so it derives `False`
  (`List.replicate (2^64 - 1) ()`, #799) and the audit still accepts it as
  bundle trust: do not cite it in new proofs or lemmas. The sound
  replacement is a well-formedness hypothesis on obligation inputs, as #798
  did for Option. `Table.length_lt_u64_max_pred` (the `length() < MAX`
  asserts) and the container `length + 1` lemmas rest on it today.
  Note: `Table.add.aborts` is key-presence-only (no overflow face), unlike
  `Bag.add.aborts`. Also: `TableNatives` did not import `MoveVectorNatives` —
  Table lemmas reaching for the list bounds need the import (Bag already has
  it; cross-lib Sui→MoveStdlib is fine per the lakefile).
- **Bag/Table typed-contains bridge is UNSOUND at a fixed value type (M4
  finding).** The ghost `Entry U` does carry a value-type tag, but `add`/`set`
  filter by KEY only, so a present key's stored type is whatever was last
  added — `contains<K>(k) → contains_with_type<K,V>(k)` at fixed `V` would
  conclude typed presence at ANY type. The typed upsert idiom
  (`if contains(k) remove<K,V>(k)`) is undischargeable without a per-container
  value-type invariant threaded as a hypothesis (datatype-invariant support
  the pipeline lacks). Table/ObjectBag/df share the gap. Don't add the
  blanket axiom. **BUT a SINGLE guarded upsert is dischargeable SPEC-SIDE
  (2026-07-08):** write the exact abort envelope
  `asserts(!contains(k) || contains_with_type<K,V>(k))` using the real framework
  native `bag::contains_with_type<K,V>` (already registered in
  `stage_02_ir_cfg/natives.rs`, modeled as `Bag.contains_with_type`, takes `&Bag`
  so SpecPurityAnalysis passes). `Bag.remove.aborts = !contains_with_type`
  (`@[simp]`), and the trailing `add` is abort-free via `contains(remove.2)=false`
  + the M2 length bound. This proved `store_execution_time_estimates` (v1) with NO
  model change. It does NOT scale to loop-over-dynamic-keys upserts (v2: two
  `while` loops adding/removing chunk keys) — those still need the datatype invariant.
- **Dynamic-field reads are typed by the stored value (2026-11-13).**
  `exists_with_type<K, V>` renders `Dynamic_field.has_with_type K V` (the
  first entry under the key carries the value's type code,
  `Dynamic_field.value_code`); `exists<K>` / `exists_` stay the key-only
  `Dynamic_field.has`. `borrow.aborts` and `remove.aborts` are
  `!has_with_type` -- absent key OR a value of another type -- and
  `remove_opt` / `replace` lower to the framework body (`has` then `remove`),
  so they abort on a mismatch too. An envelope that says `exists_(k)` in front
  of a typed read is therefore not exact; write `exists_with_type<K, V>(k)`.
  Lemmas, all under `DynamicFieldEffects`:
  `{borrow,remove}_aborts_eq_not_has_with_type` (`@[move_effect]`),
  `value_code_*` frames, and
  `has_with_type_{set_same,set_same_of_code_ne,exclusive}`. Not covered:
  bag-valued fields (`store_bag_*`) have no typed or missing-key abort face,
  and `exists<K>` does not see a bag-valued field under the key.
- **TableVec key-density is a trusted MODEL AXIOM, and the file name matters
  (M3, 2026-07-08).** `table_vec::TableVec<T>` wraps `Table<u64,T>` mutated only via
  push_back/pop_back, so keys are the dense prefix `0..length-1`; the un-axiomatized
  `Table` model can't see this, so a linear scan (`find_validator_from_table_vec.aborts`)
  spuriously aborts at an "absent" intermediate index (M3 counterexample: keys {1,7},
  length 2, scan aborts at index 0). Fix: `Table_vec.index_present_iff_lt` +
  corollaries `borrow_noabort_of_lt` / `borrow_noabort_of_index_present` in
  `lemmas/natives/Sui/Table_vecLemmas.lean`, scoped to `TableVec` (NOT blanket
  `Table<u64,V>`, which is genuinely non-dense). TWO placement traps: (1) name it
  `Table_vecLemmas.lean`, NOT `Table_vecNatives.lean` — the renderer auto-imports any
  `<Module>Natives.lean` sibling into the generated `Sui/Table_vec.lean`
  (`render/mod.rs:2906`), and since the axiom file imports the GENERATED
  `Sui.Table_vec` that's a build cycle. (2) The file is copied to EVERY client output
  but only lake-BUILT where something in the build graph imports it, so a roster
  client lacking `Sui/Table_vec.lean` never builds it — no portability regression,
  but the seed sweep needs an explicit `lake build Sui.Table_vecLemmas` first, since
  `lake env lean` does not build imports on demand.
  Consuming the scan axiom is an external fuel-induction lemma
  (`fvftv_aborts_while0_noabort`) exactly like the MoveVector scan precedent
  `ava_while0_noabort`.
- **A compiled-negation witness (`native_decide`-style refutation) must satisfy the
  model axioms.** When you're tempted to conclude an `_asserts_correct` obligation is
  FALSE by exhibiting an aborting state, that state must respect density (M3), the
  MoveOption vec-length≤1 axiom, and the M2 length bound — those axioms constrain the
  value universe, so an "obvious" counterexample (non-dense TableVec, 2-element option,
  saturated container) is ill-formed and does not refute the obligation.
- **F6 envelope-derivation rule: read the generated `.aborts`, not the Move
  source, and know which native faces the model omits.** Deriving an exact
  abort envelope means enumerating the faces the generated `<fn>.aborts`
  actually branches on — the Move source over-suggests. Recurring model
  omissions that make an F6 fix SPEC-side (not a model change):
  `MoveVector.push_back` has no overflow face; `Table.add.aborts` /
  `Bag.add.aborts` (Table) is key-presence only (no size overflow — cf. M2);
  `find_validator.aborts` reduces to `NoAbort` by `rfl` (scan result bound to
  `let _`); `Dynamic_field.remove.aborts` is definitionally
  `borrow.aborts` (so load_value wfc machinery applies to `destroy`);
  `validate_metadata_bcs` native is modeled NoAbort. Conversely a count bound
  like `*_count() < 2^32` in an old envelope usually maps to NO Lean face and
  must be DROPPED (or moved to a documented scale `requires`) for the iff to
  be exact — it was a Boogie-era over-approximation.
- **Known model under-approximation (flag, 2026-07-08):**
  `get_voting_power_thresholds` computes `start_epoch + PHASE_LENGTH`
  (`+14`, `+28`) with NO `add_aborts` face in the generated `.aborts.cont_0`
  — the `a < b + c` idiom's overflow is unmodeled, silently diverging Lean
  from Boogie (which aborts). Harmless for current obligations but the reason
  a `voting_power_admission_start_epoch_bag() < 2^32` conjunct maps to no
  face. Likely a general gap in modeling comparison-with-a-sum.

### Layout, docs, and gates

- **Umbrella-doc path subtlety + staleness.** The umbrella now lives at
  `plans/done/lean-pipeline-rebuild.md` (moved from `plans/` when it was marked done;
  2026-07-04) — **not** in the `plans/lean-pipeline/` subdir. Older
  `plans/lean-pipeline/*.md` backlinks (`../lean-pipeline-rebuild.md`) and any
  `prove.rs` reference to the old path are stale — fix them when touched. The umbrella is
  `status: proposal` and predates implementation — it still says the legacy `IRNode` is reused,
  but the shipped pipeline has its own IR. Where they disagree, trust `plans/lean-pipeline/ir.md`
  + the per-stage docs over the proposal.
- **`lib.rs` status comments drift.** Synced to reality 2026-07-21 (phase summary now
  matches the `--dump-ir-stages` order incl. the two bounded_nat runs; landed/deferred
  note corrected). The principle stands: when prose and `--dump-ir-stages` disagree,
  trust the dump and re-sync the prose.
- **Conventions:** no fallbacks (`assert!`/`panic!`, never `unwrap_or`), no Lean
  `Inhabited`/`default`, no emojis in code, and the load-bearing block comments on
  pipeline functions are documentation — update them when you change behavior.
- **Out-of-tree packages (sui-system precedent, 2026-07-07).** To run the pipeline
  on a package outside `clients/` (e.g. sui_private's
  `crates/sui-framework/packages/sui-system/specs`): (1) the specs package's empty
  `[dependencies]` resolve via `implicit_deps()` from git `asymptotic-code/sui@next`,
  NOT the local checkout — `SUI_PROVER_FRAMEWORK_PATH=<dir>` switches to local dirs,
  but the dir needs `move-stdlib`/`sui-framework`/`sui-system`/`deepbook` PLUS
  `sui-prover` — and because the prover repo's internal deps are RELATIVE local paths
  resolved through the symlink location, `prover` and `sui-specs` siblings must be
  symlinked too (a scratch dir of 7 symlinks works; cache source:
  `~/.move/https___github_com_asymptotic-code_sui-prover_git_main/packages/*`).
  (2) A committed `Move.lock` whose digests match WINS over changed implicit deps —
  move it aside or the env var silently does nothing. (3) Pass an explicit
  `--output-dir`: the default `<package>/output` collides with a legacy checked-in
  output tree.
- **Proof scaffolds use source metadata; semantics belong to audit.** A new
  `<Mod>_Proofs.lean` carries an ownership marker and fingerprinted `by sorry`
  stubs. Existing legacy files use a conservative raw-name occurrence check;
  missing names receive module-qualified stubs immediately after the import
  header, while human proof bodies remain untouched. The renderer does not
  elaborate durable proofs. Run `--audit-proofs` for existence, kind,
  provenance, statement, sorry, and axiom checks against a clean Lean build.
- **`ProofStatementDrift` sets the proof aside; it no longer fails the render.**
  It is still the main way a pipeline change becomes a client's problem. Each seeded theorem carries a
  `sui-lean:obligation-fingerprint` marker line — a sha256 over the qualified
  proposition NAME plus the rendered obligation definition
  (`PROOF_FINGERPRINT_MARKER`, `render/mod.rs`). The theorem DECLARATION has a
  separate digest (`proof_declaration_sha256` in `obligations.toml`) that never
  enters the marker, so editing a theorem's binders does not move the fingerprint.
  If a regenerated stub's fingerprint disagrees with the committed one, the
  statement that was proved is no longer the statement being generated. The render
  decides it once, when it applies the proof sources under the overlay lock just
  before publishing (`set_aside_drift`, after the minutes-long classification
  build), and writes the `SourceProofs` roots and `obligations.toml` from that
  reading (`write_proof_dependent_outputs`): the shard stays
  byte-for-byte, leaves the `SourceProofs` roots, its `obligations.toml` row gets
  `proof_drift`, stderr prints `proof set aside: ProofStatementDrift { ... }` with
  the replacement marker, and the audit reports it `statement_mismatch` unbuilt.
  Every other obligation proves as before, and every drift of a run is reported,
  not just the first. foxy's proof sweep then reheats the owning item and that
  item's next session reseeds the shard (`_reseed_set_aside_proofs`). So any change
  to how an obligation's Prop is built — the obligation def's binder order, a
  `requires` conjunct shape, a name — still un-proves every committed proof of it
  across every client, loudly, but holds nothing else. A shard that changes under
  the render (a writer outside the overlay lock restoring an older proof) is set
  aside the same way; only a drift in a multi-obligation file stays the fatal
  `RenderError::ProofStatementDrift`. There is no bulk override.
- **Proof overlay lives at `<package-root>/lean/` (2026-07-13 layout).** `sources/` is
  Move-only. Proof seeds (`lean/<Pkg>/<Ns>_Proofs.lean`), shared helpers
  (`lean/Proofs/`, globbed by `SourceProofs` as `.submodules `Proofs` so a helper
  added after the render builds; `source_proofs_library`), termination measures
  (`lean/Termination/`), and user-declared
  natives (`lean/natives/<Module>Natives.lean`) all sit under `lean/`.
  `check_proof_layout` (`crates/sui-prover/src/lean/prove.rs`) HARD-ERRORS on an unmigrated package
  (`sources/lean/**/*_Proofs.lean` or `natives/*Natives.lean` present) — never work
  around it; `git mv` the tree. The error exists because the seed-once seeder would
  otherwise silently re-scaffold every obligation as a sorry stub under `lean/`.
- **`obligations.toml` + `--audit-proofs` are the proof-status gate.** Every render
  writes `obligations.toml` at the output root (one `[[obligation]]` per stage-12
  obligation: kind theorem/trusted_axiom, trust reason, the `lean_decl` to audit).
  `sui-prover --backend lean --audit-proofs -g --generation-mode all` then builds the
  audited modules and checks each obligation's transitive axiom footprint.
  Each query is compiled in an isolated directory against bundled `Lean` only,
  then loads the freshly built proof OLean with `Lean.withImportModules`; proof
  syntax cannot rewrite the audit command. Module-qualified new obligations
  coexist with legacy top-level declarations, so groups remain isolated for
  exact provenance. Output `proof_status.toml` classifies each obligation as one of
  TEN values — `proven`, `conditional`, `declared`, `trusted`, `smt_trusted`,
  `sorry`, `suspicious`, `missing`, `statement_mismatch`, `statement_unverified`
  (canonical list and precedence live in `lean_backend`'s SKILL.md). Note
  `declared` OUTRANKS `smt_trusted`, so the `smt_trusted` count under-reports Z3
  use whenever a proof also depends on a declared axiom. Nonzero exit on sorries or
  integrity failures. This replaces grepping lake logs for "declaration uses" — it
  also catches TRANSITIVE sorries through helper lemmas and axioms smuggled outside
  the trusted base (lemma-lib roots + manifest `_holds` set + Lean core five).
- **What a clean-room audit does and does not protect.** It reads no persistent
  query cache and scans the overlay's native models before generation, because
  generation elaborates them. An audit scans the overlay files it can build
  before it builds any: all of them, or under `--functions` the selected proofs'
  import closure, so another spec's unfinished proof does not refuse it. A theorem is `suspicious` if a module it imports fails
  kernel replay, or if an overlay constant it uses compiles from anything but its
  definition. The source scan is a closed list of options plus a denylist of what
  runs code or chooses compiled code, and only `Lean.Order` of Lean's namespace.
  It does not stop a process running as the same user from changing the generated
  tree during the audit: that takes a separate user, which the pipeline does not
  have yet. `native_decide` trusts the compiler by design.
- **Every `NATIVE_FUNCTIONS` row the renderer can call needs a model in
  `lemmas/`, and nothing checks it at generation time.** The prover fork's
  spec-only helpers (`table::add_pure`, `vec_set::remove_pure`,
  `vector::push_back_pure`, `*_or_unknown`, ...) are native rows with no Move
  body, so a missing def surfaces only at a client's lake build as
  `Unknown identifier` (launchpad, 2026-10-09). `natives::tests::
  renderer_callable_natives_have_lean_models` now pins it (with an `exempt`
  list that can only shrink). Note `ext(spec_only)` is NOT `ext(pure)`: a
  spec-only native with no `native_effects` row falls to CONSERVATIVE and is
  world-threaded. Never fix a gap by patching an installed bundle: the binary
  embeds the bundle at build time (`crates/sui-prover/build.rs`) and
  `verify_pinned_lemma_bundle` rejects any drift -- edit `lemmas/` and rebuild.
- **Move-style `@VERIFY(--/…)` markers inside Lean comments:** the `-/`
  substring terminates a Lean block comment mid-token — rephrase when quoting
  them in seed files.
- **Seed proofs have NO Mathlib — `set` is an unknown tactic** (F6, 2026-07-08).
  Use `generalize` (or `let`/`have`) instead of Mathlib's `set … with`.
  Generally: don't reach for a Mathlib-only tactic/lemma in a seed proof;
  the SourceProofs environment is Prelude + generated modules only.
- **Never validate a gen run through a pipe's exit code.** `sui-prover --backend lean … | tail`
  then `echo $?` reports TAIL's status — a Move compile failure exits 0 and
  the output dir silently keeps the PREVIOUS generation, so downstream
  "unchanged sorries / lake green / seeds elaborate" checks all pass against
  stale code (this let a non-compiling spec edit land as "validated",
  2026-07-08). Redirect to a log file and test the prover's own exit code (or
  zsh `${pipestatus[1]}`), and require the "Lean project written to" line.
- **A renderer fix that helps one client regresses others; the roster sweep is
  the ship gate.** Run `run_new_pipeline.py` before and after, diff against the
  prior baseline, and attribute every regression by counter-test (re-run with the
  change stashed) before accepting blame. A sweep that separated one genuine
  improvement from four regressions found all four were pre-existing drift or
  unrelated in-progress edits.
- **Agents sharing one sui-prover checkout must run sequentially.** A build swaps
  `target/release/sui-prover` out from under any concurrent client gate, and a fix
  branch left checked out silently becomes "the toolchain" for every other tree
  on the box — including trees whose spec syntax the new binary now hard-errors
  on. Use a worktree with its own build, or serialize.
  One `CARGO_TARGET_DIR` per worktree, too: cargo's package hash is relative to
  the workspace, so a second worktree on a shared target dir can reuse the first's
  test binary and report results for the wrong source (check the `Lean model
  bundle:` path it prints). A test needing Lean outside a project sets
  `ELAN_TOOLCHAIN` when elan has no default; 13 `render::` unit tests fail without it.

### Proof recipes

- **Proof recipes that work on generated obligations** (validated on 160+ sui-system
  proofs, 2026-07-07): unfold `_correct` → `.ensures` → impl fns → `simp`; per-module
  opaque `large_uint_*` constants are NOT defeq across impl/spec modules (bridge via
  `BoundedNat.ext` + the generated `*_val` theorems + `native_decide`, then
  `simp only [bridge]`); `IntegerNatives.lean` already has the u64 add-overflow assert
  lemmas; `omega` can't consume `Nat.blt x y = false` (rw `Nat.blt_eq` first);
  `by_cases` beats `simp [apply_ite]` for `match (if c then ...)`. Full notes in the
  session journals + `plans/sui-system-staking-fv.md`.
- **partial_fixpoint `while_N` companion recipe** (validated on
  `pool_token_exchange_rate_at_epoch`, 2026-07-07; template lemmas
  `while0_found` / `while0_scan_spec` in `Staking_pool_specs_Proofs.lean`):
  (1) The only principle available AND needed is the unconditional defining
  equation `<fn>.while_N.eq_def` (probe with `#check @<fn>.while_N.eq_def`) —
  flat-order (Nonempty-codomain) fixpoints generate no `.induct` /
  `.partial_correctness`; the abort face's `...aborts.while_N_step` is a plain
  def, ordinary `unfold` works. (2) Do EXTERNAL fuel induction: state the loop
  lemma as `∀ n scan, scan.val ≤ n → <floor hyp> → ∃ e, <post>`, plain
  `induction n`, each step `rw [<fn>.while_N.eq_def]`, recurse at
  `BoundedNat.sub scan 1` (`.val` defeq `scan.val - 1` via `show` + a
  `native_decide`d `(1 : BoundedNat (2^64)).val = 1`). (3) The termination
  witness is the Move loop invariant (e.g. entry-at-activation-epoch floor from
  a `requires`); where the loop would diverge the fixpoint value is unprovable
  garbage — hypotheses matter. (4) Bundle floor + maximality + value face +
  abort face into ONE master ∃-lemma; when importing another SourceProofs root
  (e.g. `ConservationToolkit_Proofs`) from a seed file, `lake build` it first —
  `SourceProofs` IS a `@[default_target]`, so a plain `lake build` covers it, but
  `lake env lean` never builds imports on demand. (5) `omega` is
  blind to `BoundedNat.gt/ge/le/lt` bools (reducible `Nat.blt/ble` wrappers) —
  tiny bridge helpers (`le_of_blt_false` etc.) used via defeq `exact` typecheck
  directly against the bool hypotheses. (6) Generated `(requires ...) = true`
  hypotheses arrive as `X = True` — normalize with
  `simp only [Bool.and_eq_true, eq_iff_iff, iff_true] at h`; same combo on the
  ensures goal. (7) Abort-face bools: `Table.contains.aborts` is `@[simp]`
  false; `Table.borrow.aborts = (find? ...).isNone` — kill via `cases` on
  `find?` against `contains = true`; `U64.min.aborts` is `@[simp]` NoAbort.
- **Cross-layer delegate replay:** generated spec modules re-declare helper
  predicates as byte-identical namespace-local copies (they don't import
  sibling spec modules). So when layer A's function is a pure delegate to
  layer B's (e.g. `Validator.pool_token_exchange_rate_at_epoch self epoch =
  Staking_pool.… self.staking_pool epoch`, same for `.aborts`), the layer-B
  seed proofs replay VERBATIM in layer A's seed under arg substitution +
  namespace swap + an up-front `unfold` of the delegate — impl-side names
  (`while_0`, `has_exchange_rate`, …) are shared, so no bridging lemmas.
  Copy any needed master lemmas between seed files (no seed-to-seed imports).
- **Abort-loop master-lemma recipe** (extends the while_N recipe; validated on
  `sum_voting_power_by_addresses`, 2026-07-07): per case first prove a STEP
  EQUALITY `aborts.while_0 args = X` (X ∈ {NoAbort-after, Aborted c,
  recursive call}) via `rw [….aborts.while_0.eq_def]; unfold ….while_0_step;
  simp only [guard/borrow/callee-aborts equalities, Bool.false_eq_true,
  if_false, if_true]`, then reason at Prop level. State the master as
  `NoAbort ↔ condition` (single iff, not two implications) — one
  `cases habort : …` then yields both directions of `_asserts_correct`.
  `Prover.Abort.AbortResult.match_noAbort` is `@[simp]` and iota handles
  `match (Aborted c)`, so `_step` match chains reduce under `simp only` once
  each scrutinee is a constructor.
- **Spec-support inside FRAMEWORK modules without editing them: module
  extensions** (verified end-to-end 2026-07-08). A specs package can declare
  `#[test_only] extend module sui::versioned;` + functions with FULL
  private-field access; the pipeline renders them as regular members of the
  extended module (value + .aborts companions), SpecPurityAnalysis accepts
  them in requires/asserts. `#[test_only]` is the house gate (Andrei):
  verify_mode's filter keeps TEST_ONLY/TEST (mode_attribute_filter.rs
  "ADDON FOR SPECS" block), so prover builds see it, and it's the
  upstream-documented extension usage — `#[mode(spec_only)]` also works but
  is fork-specific; bare `#[spec_only]` is rejected ("must be gated by a
  'mode' or 'test_only' attribute"). Requirements: (1) the SPECS package's
  Move.toml needs `edition = "2024.alpha"` (ModuleExtension is an
  E2024_ALPHA feature; dependencies stay 2024.beta); (2) extensions apply
  only from the ROOT package — sui-specs is a dependency and cannot host
  shared extensions, so they are per-client; (3) an unused extension fn is
  pruned — it must be reachable from a kept spec. Extension members may use
  the original module's own imports/aliases (injection is pre-processing).
  Naming: no `spec_` prefix inside the extended module's own namespace
  (`versioned::value_present`, not `spec_value_present`).

### Impl-drift repair playbook

Campaign-level workflow for repairing a proof tree after the IMPLEMENTATION moved
under it (a merge, a renderer change, a toolchain sync). A proof file
byte-identical to the last green tip can still be red. This is human/wave work —
the per-obligation `spec_proof_with_lean` agent cannot see across files. Its
boundary is exactly two in-scope repairs, which it DOES perform: re-deriving stale
projection paths, and adding the world-identity lemma for a prepended guard.
Everything else here (build waves, slot renumbering, deleted loop chains, deleting
an obligation theorem) it reports rather than attempts.

- **Work in build waves; the first error census UNDERCOUNTS.** Lake stops at the
  first failing layer, so files whose imports are already red are never reached.
  Fix everything reported, rebuild fully, collect the newly reachable failures,
  repeat until the count stops growing.
- **Re-derive stale projection paths FIRST.** When a getter gains components,
  every hand-written path shifts (`.2.2.2.1` becomes `.2.2.2.2.2.1`). A handful of
  these routinely accounts for most of a file's errors, so fix them before
  investigating any individual goal failure.
- **A prepended guard wants ONE world-identity lemma, not per-site rewrites.** The
  dominant drift class is an extra `match ... .aborts` layer (often with a threaded
  `world`) at the top of an implementation body. Prove `guard ... w = w` once —
  these guards are usually pure dynamic-field reads, and `dynamic_field_borrow_snd`
  in `Sui/Dynamic_fieldNatives.lean` is the ready-made lemma — and add it to the
  `simp only` set (as a surgical `rw` where the surrounding guards contain
  `partial_fixpoint` calls). Every pre-existing body then keeps threading the raw
  `world`, and the residue is one extra `split at hab` / `Aborted => absurd` /
  `NoAbort =>` per new guard — plus bumping any `iterate N` by the number of new
  guards.
- **Verify every renumbering; never sed it.** Adding a function shifts global slot
  ids uniformly above the insertion point: `AnyKey.k_S###` constructors AND
  `Mutation.borrowField <struct id> <field>` move by the same constant, while field
  indices do not move. Check each renumber against the struct NAME in the
  regenerated output, not by arithmetic — a naive sequential sed collides (old 230
  to 232 while old 232 to 234), so rewrite the whole alternative block in one edit
  or descend highest-first. Key greps on the trailing field lambda: the dot-method
  spelling escapes a pattern anchored on `borrowField \S+ \d+ \d+`.
- **When upstream deletes a loop, delete the lemma chain rather than rewriting
  it.** `.while_N`, `.aborts.while_N`, and `.while_N.eq_def` become unknown
  constants and a loop-induction proof has no referent to adjust. Check consumers
  with `grep -rn <name>` first; a chain where each lemma feeds only the next is
  safe to remove wholesale, and the capstone usually collapses to a corollary of
  the delegated function's existing characterization.
- **Before deleting an obligation theorem, separate impl-level from
  obligation-level consumers.** A helper kit about `<Impl>.<fn>.while_0` reasons
  about the implementation loop and survives its spec being flipped to the other
  backend; only declarations naming `<Module>_Proofs.<fn>_correct` are affected.
- Nothing catches this class of rot without a Lean gate in CI: the proof sources
  are unchanged, so no review signal fires.

- **Generated proofs must not assume `rfl` scales.** The conjunct-projection
  pass (`render/conjunct_projection.rs`) emits per-companion `_conj`
  characterization theorems that are definitionally true by construction —
  and sui-system `advance_epoch_conservation` proved that the elaborator's
  isDefEq still fails them at scale (one ~30-let leaf unfolding vs a 62-let
  parent spine → hard "not definitionally equal"; `unfold`'s equation lemmas
  mangle `let`s into `have`-redexes and fail too, `delta` likewise). The
  emitted proof is therefore the fixed cascade `first | rfl | simp
  [<companion>, <leaves>]`. If you add a new emission pass with generated
  proofs, budget for this: validate against the LARGEST corpus shapes
  (sui-system), not just ember/golden fixtures — text-level golden tests
  cannot catch defeq-scale failures. Diagnosis rig that worked: mock-ladder
  the structure with opaque constants, then a minimal-pair probe battery
  (raw-text RHS vs def-app RHS) in a captured env-query workspace. Also:
  stuck tuple-let destructuring is NOT a defeq blocker (structure eta) — do
  not gate emission on it.
- **Any emission change rebuilds every downstream proof corpus.** lake
  invalidates by file hash; changing one character of generated module text
  (e.g. a proof script) invalidates the full proof overlay import chain —
  a corpus re-audit after an emitter change costs the whole proof-build
  phase, plan accordingly (warm-seed `.lake` from a prior stage to keep the
  upstream ~300 modules cached).

- **Generated proofs must not assume `rfl` scales.** The conjunct-projection
  pass (`render/conjunct_projection.rs`) emits per-companion `_conj`
  characterization theorems that are definitionally true by construction —
  and sui-system `advance_epoch_conservation` proved that the elaborator's
  isDefEq still fails them at scale (one ~30-let leaf unfolding vs a 62-let
  parent spine → hard "not definitionally equal"; `unfold`'s equation lemmas
  mangle `let`s into `have`-redexes and fail too, `delta` likewise). The
  emitted proof is therefore the fixed cascade `first | rfl | simp
  [<companion>, <leaves>]`. If you add a new emission pass with generated
  proofs, budget for this: validate against the LARGEST corpus shapes
  (sui-system), not just ember/golden fixtures — text-level golden tests
  cannot catch defeq-scale failures. Diagnosis rig that worked: mock-ladder
  the structure with opaque constants, then a minimal-pair probe battery
  (raw-text RHS vs def-app RHS) in a captured env-query workspace. Also:
  stuck tuple-let destructuring is NOT a defeq blocker (structure eta) — do
  not gate emission on it.
- **Any emission change rebuilds every downstream proof corpus.** lake
  invalidates by file hash; changing one character of generated module text
  (e.g. a proof script) invalidates the full proof overlay import chain —
  a corpus re-audit after an emitter change costs the whole proof-build
  phase, plan accordingly (warm-seed `.lake` from a prior stage to keep the
  upstream ~300 modules cached).

- **Registered-native structs come in TWO kinds, and conflating them is a real bug source.**
  `NATIVE_STRUCTS` (`stage_02_ir_cfg/natives.rs`) registers both (a) genuinely opaque natives whose
  IR fields are synthetic placeholders (`bls12381::G1`'s `dummy_field`) and (b) natives that carry
  REAL field metadata (`std::string::String`'s `bytes` — `module_lift.rs::lift_struct` deliberately
  keeps it). `serialize_struct_value` (`render/dyn_type_universe.rs`) used to early-return `[]` for
  ALL of them, so every `String` field BCS-serialized to nothing while `ascii::String` (not
  registered) round-tripped correctly through the generic walk — which is why `Url` worked and
  `String` silently vanished. Fixed 2026-08-01 (`c6f21cdf0`) by re-running the generic field walk
  for `string::String` before the catch-all. The same class was then closed for `object::ID`,
  `object::UID`, `table::Table`, `object_table::ObjectTable` and `vec_set::VecSet` (`a12de9037`,
  which also added a `NATIVE_BCS` census classifying every registered native as Walk / Special /
  Opaque / Deferred), and for `vec_map::VecMap` + `vec_map::Entry` (2026-08-03). **The pair matters:
  flipping `VecMap` without `Entry` emits a ULEB128 length prefix over `flatMap (fun _ => [])` — a
  non-zero count with no content, strictly worse than the honest `[]`.** Before trusting ANY
  `bcs::to_bytes` output, check the struct's row in `NATIVE_BCS`: `Deferred` means a KNOWN-wrong
  encoding, not an absent one. Caveat worth knowing when you flip the next row: no corpus can
  currently validate such a flip — every concrete `Bcs.to_bytes` instantiation across all generated
  Lean lands on a `BoundedNat`, momentum's generic `t_tv0`, or sui-system's `ValidatorMetadata`, so
  nothing observes these arms and a green audit afterwards proves only that nothing broke.

## Working on it together

When picking up a task: read `lib.rs` for the current stage wiring, find the matching
`plans/lean-pipeline/stage-NN-*.md`, check for an open `*-handoff.md`, then reproduce with
`--dump-ir-stages` on the smallest failing package/function before editing. Keep this file
honest — append gotchas and correct drift as you find it.
