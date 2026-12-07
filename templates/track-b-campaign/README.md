# Track B Candidate Template: Whole-Agent Campaign Entry

Think of a solar-car race where the organizers lock down the road, the weather, the safety cage, and the timing clocks, and then tell every engineering team: *build any powertrain you want inside the envelope—we will judge your car purely by whether it crosses the finish line faster and cleaner than every baseline.* That is **Track B** in Acorn. While Track A upgrades one coarse subsystem inside the current baseline, Track B invites researchers and AI-agent swarms to invent **completely novel whole-agent architectures**—continual neural networks, alternative temporal abstractions, or unified state-option learners—and prove them directly against Acorn's frozen, agent-polymorphic contracts.

Why does this matter for [Acorn's mission](../../MISSION.md) and Rich Sutton's **Alberta Plan** and **Options and Knowledge (OaK)** architecture? In Sutton's *"dilemma of the parts and the whole,"* an agent's internal decomposition is itself a research hypothesis, not a settled API. Track B removes internal slot assumptions so radically new continual-learning designs can compete fairly on frozen **Layer-0** specifications and **Contracts 1–4** (single experience stream, world interface, big-class separation, and continual-learning postcondition), with zero handcrafted shortcuts. Once a Track B entry advances the frontier, a follow-up **distillation challenge** (`challenge:distill`) extracts its reusable mathematical core into `acorn-primitives`, and a **synthesis challenge** (`challenge:synthesize`) composes complementary breakthroughs into a clean epochal baseline without flag creep.

---

## What this starter demonstrates

This standalone Lake package implements a minimal, zero-`sorry`, zero-custom-axiom whole-agent Track B campaign starter (a 2-bit adaptive learner that compiles against any `PolyInterface` and `WireInterface`):

- **[`src/AcornCandidate/TrackBCampaign/Agent.lean`](src/AcornCandidate/TrackBCampaign/Agent.lean)** — pure Layer-0A executing agent (`CandidateState`, `candidateStepCosted`, `candidateStep`, `candidateWireFactory : Acorn.Wire.PolyWireFactory`) with:
  - Total legal-action projection under any step-varying `ActionMask` (`selectLegalAction_legal`, `candidateStep_legal`),
  - Static per-step work accounting via `CostedWith` (`candidateStepCosted_within`),
  - Canonical 2-byte `Format.Exact` / `ExactCodec` state serialization (`candidateCodec`),
  - Learned-vs-auxiliary `StatePartition` and `StatefulContract` with zero handcrafted departures (`departures := []`), and
  - A complete `PolyWireFactory` declaring its `ResourceEnvelope` (`maxStateBytes = 2`, `maxStepWorkUnits = 2`) for Stage-2 wire evaluation.
- **[`src/AcornCandidate/TrackBCampaign/Proof.lean`](src/AcornCandidate/TrackBCampaign/Proof.lean)** — verification skeleton proving:
  1. **Wire protocol & resource-envelope soundness** (`wireFactory_step_legal`, `wireFactory_session_activates`, `wireFactory_session_step_ok`, `wireFactory_envelope_sound`),
  2. **`PolyAgent` and `Kernel.Agent` loop correspondence & memory bound** (`candidate_kernel_loop_eq`, `candidate_memoryWithin`),
  3. **Layer-0 agent-polymorphic Frame-2 / Track-B contract** (`candidate_meets_trackBRung : TrackBRungStatement starterTrackBSpec starterTrackBCandidate`, proving joint action-permutation and observation-relabeling invariance plus dominance over experience-free, reactive, externally frozen, and public-solver rivals), and
  4. **Contracts 1–4 end-to-end** (`candidate_meets_contracts_1_to_4 : AcornVerif.Intent.MissionTheorem.Mission`, establishing `WorldInterface`, `BigClass`, `OneStream`, and `Postcondition` directly on the executing `candidateStep`).
- **[`lakefile.toml`](lakefile.toml)** and **[`lean-toolchain`](lean-toolchain)** — pinned to Acorn's canonical `leanprover/lean4:v4.36.0`, `acorn-contracts-exec`, `acorn-contracts-verif`, `acorn` (`lean/`), `regula` (`v0.17.4`), and strict IEEE-754 native float flags (`-ffp-contract=off`, `-fno-fast-math`).

## Quickstart

1. **Copy this template outside your Acorn checkout** (Trusted Verifier Inversion requires candidate trees to live outside the trusted Acorn repository):

   ```sh
   cp -R templates/track-b-campaign ../my-track-b-candidate
   cd ../my-track-b-candidate
   ```

2. **Replace the starter learner with your own `PolyWireFactory` / `Kernel.Agent`** under `src/AcornCandidate/` (keep all modules under the closed `AcornCandidate` namespace, begin every `.lean` file with `module`, and keep zero Lean comments, zero `sorry`, zero custom axioms, and zero `IO`/`unsafe`/`partial`).

3. **Verify locally with Acorn's Trusted Verifier Inversion harness** from your provisioned Acorn checkout:

   ```sh
   ./scripts/verify-candidate.sh --candidate-dir ../my-track-b-candidate/src
   ```

   `verify-candidate.sh` ignores candidate manifests and scripts, stages only `src/AcornCandidate/**/*.lean` onto canonical pinned Acorn, enforces the closed `Init`-only pre-build parser allowlist (zero comments, `module` headers, allowed imports and commands), compiles offline with `--wfail` and strict float flags, audits compiled capabilities, and checks Regula's exact `standard-logical` proof verdict.

4. **Standalone edge build (optional):** From inside your copied candidate directory (once its dependencies are fetched with `lake update` or cached), you can also build and lint standalone:

   ```sh
   lake build --wfail
   lake lint
   ```

## Track B campaign checklist

- **Strict zero-run and `test_policy: forbid` discipline:** Acceptance is decided by Lean's kernel, `./scripts/verify-candidate.sh`, and independent review under [`docs/review-protocol.md`](../../docs/review-protocol.md)—never by benchmark runs or unit tests ([`AGENTS.md`](../../AGENTS.md), [`CONTRIBUTING.md`](../../CONTRIBUTING.md)).
- **Clean executing vs. verification split:** Keep `Agent.lean` (your executing `PolyWireFactory` and `ExactCodec`) strictly on Layer-0A `AcornContracts.*` (and optional Layer-1 `AcornPrimitives.*`), and place all Mathlib/Frame-2/Contracts 1–4 proofs in separate proof modules such as `Proof.lean`.
- **Keep `src/` strictly Lean-only:** `verify-candidate.sh` refuses non-`.lean` files, hidden files, symlinks, and modules outside `AcornCandidate` inside `--candidate-dir`; keep docs and Lake manifests at the package root and `.lean` modules under `src/AcornCandidate/`.
- **Plan for distillation and synthesis:** If your whole-agent architecture improves an axis on Acorn's multi-axis frontier, keep its core algorithmic mechanism clean and modular so a follow-up `challenge:distill` can promote reusable building blocks into `acorn-primitives`.

## Further reading

- [Acorn Mission](../../MISSION.md)
- [Mission Contract (Contracts 1–4)](../../docs/mission-contract.md)
- [Architectural Foundation (4-Layer Federation & Track B Campaigns)](../../docs/architecture-foundation.md)
- [Verification & Candidate Package Verification (TVI)](../../docs/verification.md#candidate-package-verification)
- [Challenges Guide](../../docs/challenges.md)
- [Track A Coarse-Seam Upgrade Template](../track-a-seam/README.md)
