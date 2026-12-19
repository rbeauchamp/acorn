# ADR-0006: Four-layer federated architecture and frozen v0 reference comparator

## Plain-English overview

Imagine trying to invite hundreds of robotics teams to invent better navigation and memory systems when every single team has to edit the exact same ten wiring diagrams, rebuild the entire factory from scratch on every change, and bolt their experimental gears directly onto one fragile prototype. Progress stalls under merge traffic jams and bloated switches long before better algorithms can emerge.

To support [Acorn's mission](../../MISSION.md) under Rich Sutton's Options and Knowledge architecture and the Alberta Plan—where both individual continual-learning components and coherent whole-agent compositions must improve together—Acorn moved from a single monolithic codebase to a four-layer federated architecture and froze its original prototype as a clean reference comparator.

## Status

Accepted (`#321`, Phases 0.1–2.1 completed via `#322`–`#328`; Phases 2.2–4.1 parked in Milestone 4). Normative architectural commitments live in [architectural intent](../architectural-intent.md) and technical implementation details in [architectural foundation](../architecture-foundation.md).

## Context

Codebase forensics on Acorn's 399 maintained Lean files at baseline commit *9aea3cb* (and Lean v4.35.0 to v4.36.0 compiler/LCNF inspection) identified five structural scaling bottlenecks:

1. **Artificial centralization across ten merge-conflict files:** Monolithic zero-importer decision registries (*lean/Acorn/Decisions.lean* at 8,462 lines / 477 KB and *lean/AcornVerif/Decisions.lean*), a closed 92-constructor `Site` enum (`Cost.lean`), C-mangled string route tables (`Routes.lean`), central `Resources.lean`, `Ownership.lean`, `Departures.lean`, monolithic 4,239-line *AxiomPins.lean*, `Landings.lean`, and the 2,147-declaration Frame-1 pin (*LearnedStateAcorn.frame*).
2. **Global verification blast radius:** Editing core baseline files dirtied ~66% of `AcornVerif` under two 360-second verification stages and a single Regula replay cone.
3. **Closed-enum profile entanglement:** `ResearchProfile` switches manually destructured 5-level nested tuples across 5,178 lines of `lean/Acorn/Handcrafted/` to preserve reference-count-1 in-place array updates.
4. **Lean v4.35/v4.36 compiler laws:** Proof opacity (`.olean.private`) and C ABI efficiency (*impureSigExt*) are orthogonal—unexposed `public def` implementations isolate proof edits while preserving unboxed scalar and borrowed `@&` ABIs—whereas unspecialized ops-structure parameters compile to indirect `.fvar` closure calls that mark arguments owned and box scalars, requiring explicit `@[specialize ops]` + `@[inline]` only on lightweight wiring combinators.
5. **Monolithic *v0* drag:** Continuing to add features and proof stacks onto *acorn-baseline* *v0* (which carries 8 blessed handcrafted departures D1–D8) consumed verification budget while locking new designs into *v0*'s legacy tile-coded abstractions.

## Decisions

1. **Adopt Model D: Four-Layer Federation + Regime-2 Always-On Supervisor.**
   - **Layer 0 (frozen, owner-governed contracts & worlds):** Physically split `packages/acorn-contracts-exec/` (Init-only, zero Mathlib/`lean-intent` deps, strict `-ffp-contract=off -fno-fast-math`), `packages/acorn-contracts-verif/` (Mathlib-backed kernel, Frame 2, comparators, composition laws, wire codecs, IEEE-754 rounding), and `packages/acorn-worlds/` (Grid and Microduck adapters).
   - **Layer 1 (`packages/acorn-primitives/`):** Reusable `module`-opaque continual-learning primitives (`Init` + `acorn-contracts-exec` only, empty root module with explicit Lake globs, `≤ 1,500`-line module cap, blanket `@[expose]` refused fail-closed, cross-package declaration-collision and content-addressed artifact-cache audits).
   - **Layer 2 (federated competing candidate packages, e.g., `packages/acorn-agent-v2/`):** Isolated Track-A (coarse-seam) and Track-B (whole-agent `Kernel.Agent`) packages verified at `O(1)` swarm blast radius via Hosted CI Trusted Verifier Inversion (`.github/workflows/verify-candidate.yml`) and tracked on a [multi-axis Pareto frontier](../pareto-frontier.md), compounding into Layer 1/3 via `challenge:distill` and `challenge:synthesize`.
   - **Layer 3 (`acorn-baseline`):** One clean epochal reference agent per release epoch updated via replace-and-delete consolidation rather than accumulating legacy profile flags.
   - **Regime-2 Always-On Operational Lifecycle (Phases 3–4):** Separates static Regime-1 scientific contracts over immutable releases from Regime-2 always-on supervision (*StreamKeeper* OS-process isolation, quiescent `Stage.ready` symmetric-lens migration across Grades 1–3, finite-budget upgrades, and one identical immutable outer verifier for both external releases and future offline self-improvement).
2. **Eliminate central merge bottlenecks (`#323`–`#324`, `#335`).** Enforce Lean v4.36.0 `module` files repo-wide under Regula `v0.16.1+` (current pin in [verification](../verification.md#regula-audit)), shard decision registries, axiom pins, routes, resources, ownership, and landings into leaf files under fail-closed shard-coverage checks, parameterize `Acorn.CostedWith` over local site types, separate blessed core departures from candidate manifests, and enforce compiled IR/C resource ceilings (`AcornTools.Native.RuntimeResources`; the Phase-0.2 append-only *lean/AcornVerif/Intent/OwnersLog.lean* check was later retired by [ADR-0010](0010-retire-owners-log-and-keep-formal-intent-checks.md)).
3. **Freeze `acorn-baseline` *v0* as a certified reference comparator (solvency pivot).** Freeze *v0* executing code and legacy host drivers (`acorn-core`, `microduck-host`) with zero new *v0* features, proofs, or speculative prior-art ports; archive Rung-1 and Frame-1 witnesses under *lean/AcornRung1Archive/*; and build competing agents such as *acorn-agent v2* (`packages/acorn-agent-v2/`, `0` handcrafted departures) cleanly over Layer 0/1 and `Acorn.Wire`.

## Rejected alternatives

- **Model A — Dynamic runtime plugin bus (Cordis-style) in Lean:** Rejected because dynamic type carriers (*Dynamic*) rely on `unsafe` casts forbidden under Regula RG1006, open extensible families rely on explicit axioms forbidden under RG1001, elaboration hooks are banned by `AcornTools.Boundary.Audit`, indirect `.fvar` closures defeat borrowed `@&` / unboxed scalar ABIs, dependency cycles break OaK feedback loops, and shared-heap plugins defeat OS-process fault isolation.
- **Model B — Monorepo coarse plugins only:** Rejected because a single global Regula cone and profile switches still produce merge contention and Frankenstein flag accumulation at swarm scale.
- **Model C — Whole-agent competition islands only:** Rejected because isolated agents without Layer-1 distillation and multi-axis Pareto synthesis fail to compound discoveries into a coherent successor agent.
- **Separate standalone composition-framework repository upfront:** Rejected as premature abstraction decoupled from Lean FBIP and Regula rules; minimal composition structures stay in `acorn-contracts` until a graduation trigger (two substantially distinct verified agent architectures stabilized across two epochs plus a second Regula-compatible project).
- **Continuing to evolve monolithic *v0* in place:** Rejected because *v0*'s 8 blessed departures, monolithic host coupling, and legacy proof debt impeded clean zero-departure architectures and fast CI iteration.

## Consequences and negative-knowledge lessons

- Competing Layer-2 agents (`acorn-agent-v2` and OR-4 candidate `Acorn.R2A2Cap.r2a2CapWireFactory`) compile, discharge Frame-2 and mission contracts, and execute over `wire-agent` with zero edits to frozen *v0* and zero handcrafted departures.
- Enforcing explicit `module` opacity and sharded registries cut merge contention and preserved unboxed C ABIs across package boundaries, while leaving irreducible TCB boundaries (steganographic replay inside float arrays, compiler/OS/storage sync durability, and human/referee specification reading) explicitly documented in [architectural foundation](../architecture-foundation.md#7-mission-and-trusted-computing-base-tcb-accounting).

## References

- [Architectural intent](../architectural-intent.md)
- [Architectural foundation](../architecture-foundation.md)
- [Multi-axis Pareto frontier](../pareto-frontier.md)
- [Mission admission](../mission-admission.md)
- [ADR-0005](0005-rung-1-withdrawal-and-frame-1-retirement.md)
