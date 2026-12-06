# Track A Candidate Template: Coarse-Seam Baseline Upgrade

Imagine upgrading a single instrument inside a certified aircraft—say, replacing its fuel-flow meter with a sharper one that keeps extra diagnostics—without rebuilding the wings, rewiring the cockpit, or throwing away the flight-readiness proof for the rest of the plane. That is what **Track A** does in Acorn. Instead of rewriting the entire continual-learning agent from scratch, a Track A candidate swaps out **one coarse mathematical seam** of the versioned baseline and proves that the upgraded part honors the exact same boundary contract.

Why does this matter for [Acorn's mission](../../MISSION.md) and Rich Sutton's **Alberta Plan** and **Options and Knowledge (OaK)** architecture? Continual-learning agents live and learn through tightly coupled feedback loops—features feed predictions, predictions shape options, options guide planning, and exploration feeds fresh experience back into features. When hundreds of human contributors or AI-agent swarms improve those parts in parallel, ad hoc patches and feature flags quickly create an untestable tangle. Track A lets contributors isolate a genuine subsystem boundary (such as exploration, planning, or a sensor-word state mechanism), prove local **Assume-Guarantee (A/G)** and **RUSC** context-invariant refinement against pinned canonical contracts, and verify everything cleanly at the edge before any baseline promotion.

---

## What this starter demonstrates

This standalone Lake package implements a minimal, zero-`sorry`, zero-custom-axiom Track A upgrade over Acorn's persistent-exploration seam (`AcornPrimitives.Exploration.ExploratoryRun`):

- **[`src/AcornCandidate/TrackASeam/Seam.lean`](src/AcornCandidate/TrackASeam/Seam.lean)** — pure executing seam upgrade (`ExplorerSeamState`, `seamStepCosted`, `seamStep`) that preserves the baseline persistent-exploration behavior while adding an auxiliary `servedSteps : UInt64` counter, static `CostedWith` per-step work accounting, a canonical `Format.BoundedExact` / `ExactCodec` binary serializer, a learned-vs-auxiliary `StatePartition`, and an explicit `StatefulContract` declaring its provenance (`[.explorationDuration]`).
- **[`src/AcornCandidate/TrackASeam/Proof.lean`](src/AcornCandidate/TrackASeam/Proof.lean)** — verification skeleton proving:
  1. **Assume-Guarantee satisfaction & refinement** (`candidate_satisfies_ag`, `candidate_refines_baseline_ag` via `AGContract.weaken_strengthen`),
  2. **RUSC context-invariant preservation across all steps** (`candidate_rusc_preserved`, `candidate_rusc_iter` via `RuscContext.preserved_iter`),
  3. **Grade-1 trace bisimulation against the baseline seam** (`candidate_bisimilar_baseline`, `candidate_trace_eq_baseline` via `Grade1Bisimilar.trace_eq`),
  4. **Exact canonical serialization round-trip** (`explorerCodec_roundtrip`, `explorerCodec_canonical`), and
  5. **Grade-2 symmetric-lens state migration & rollback** (`explorerUpgradeLens`, `explorerGrade2Upgrade` satisfying `putrl`).
- **[`lakefile.toml`](lakefile.toml)** and **[`lean-toolchain`](lean-toolchain)** — pinned to Acorn's canonical `leanprover/lean4:v4.36.0`, `acorn-contracts-exec`, `acorn-contracts-verif`, `acorn-primitives`, `regula` (`v0.17.3`), and strict IEEE-754 native float flags (`-ffp-contract=off`, `-fno-fast-math`).

## Quickstart

1. **Copy this template outside your Acorn checkout** (Trusted Verifier Inversion requires candidate trees to live outside the trusted Acorn repository):

   ```sh
   cp -R templates/track-a-seam ../my-track-a-candidate
   cd ../my-track-a-candidate
   ```

2. **Customize your seam module and proofs** under `src/AcornCandidate/` (keep every module under the closed `AcornCandidate` namespace, start every `.lean` file with `module`, and keep zero Lean comments, zero `sorry`, zero custom axioms, and zero `IO`/`unsafe`/`partial`).

3. **Verify locally with Acorn's Trusted Verifier Inversion harness** from your provisioned Acorn checkout:

   ```sh
   ./scripts/verify-candidate.sh --candidate-dir ../my-track-a-candidate/src
   ```

   `verify-candidate.sh` ignores any candidate manifest or scripts, stages only `src/AcornCandidate/**/*.lean` onto canonical pinned Acorn, runs the closed `Init`-only pre-build parser allowlist (enforcing zero comments, `module` headers, and allowed imports/commands), compiles with `lake build --offline --no-cache --wfail` and Acorn's strict float flags, checks compiled capabilities, and requires Regula's exact `standard-logical` proof verdict.

4. **Standalone edge build (optional):** From inside your copied candidate directory (once its dependencies are fetched with `lake update` or cached), you can also build and lint standalone:

   ```sh
   lake build --wfail
   lake lint
   ```

## Track A engineering checklist

- **Strict zero-run and `test_policy: forbid` discipline:** Proved properties replace unit tests and smoke runs; never step an agent or learner over percepts as correctness evidence ([`AGENTS.md`](../../AGENTS.md), [`CONTRIBUTING.md`](../../CONTRIBUTING.md)).
- **Coarse seams only:** Target genuine coarse boundaries (such as *Explorer*, *Planner*, *StateMechanism*, or *FeatureSystem* <-> *ConsumerEnsemble*) rather than splitting fused inner invariants ([`docs/architecture-foundation.md`](../../docs/architecture-foundation.md)).
- **Explicit provenance & resource accounting:** Package state transitions with `CostedWith`, `ExactCodec` (`Format.BoundedExact`), `StatePartition`, and declared `Departure` entries, and keep heavy math/proof modules separate from executing definitions.
- **Keep `src/` strictly Lean-only:** `verify-candidate.sh` refuses non-`.lean` files, hidden files, symlinks, and modules outside `AcornCandidate` inside `--candidate-dir`; keep docs and Lake manifests at the package root while placing `.lean` sources under `src/AcornCandidate/`.

## Further reading

- [Acorn Mission](../../MISSION.md)
- [Architectural Foundation (4-Layer Federation & Coarse Seams)](../../docs/architecture-foundation.md)
- [Verification & Candidate Package Verification (TVI)](../../docs/verification.md#candidate-package-verification)
- [Challenges Guide](../../docs/challenges.md)
- [Track B Whole-Agent Campaign Template](../track-b-campaign/README.md)
