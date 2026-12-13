# ADR-0004: Intent-first formal specification at system contracts

## Plain-English overview

Imagine commissioning an architect to build a house. You know what you care about—the rooms stay dry in a storm, the doors lock securely, and the heating bill stays affordable—but you do not want to be woken up every hour to approve the exact thread pitch of every screw hidden inside the drywall. Worse, if the builder writes your requirements only after inspecting an already-built wall, subtle flaws in that wall can quietly sneak into the blueprint itself.

To serve [Acorn's mission](../../MISSION.md) alongside Rich Sutton's Options and Knowledge architecture and the Alberta Plan, Acorn adopted the intent-first formal specification method after running a pilot on small helper functions. The pilot taught a decisive lesson: formal owner-confirmed intent belongs at the system's top-level contracts, while internal helper specifications below those contracts remain explicit engineering design owned by contributors and agents.

## Status

Accepted (refined by [ADR-0010](0010-retire-owners-log-and-keep-formal-intent-checks.md), which retires *lean/AcornVerif/Intent/OwnersLog.lean*, *Confirmation.Read.check*, and *check-owners-log* while keeping all formal `lean-intent` checks active, by [ADR-0011](0011-mechanism-backed-autonomy-and-provenance-budget.md), which codifies the 4-tier authority model and removes the autonomous "strictly tightening" carve-out on Tier-4 governance and target paths, and by [ADR-0012](0012-competence-matched-governance-and-technical-stewardship.md), which partitions `.github/CODEOWNERS` governance into Bucket-1 human-owner-only mission/constitutional decisions and Bucket-2 cross-family technical stewardship). The permanent historical pointer stub at [spec-first-pilot.md](../spec-first-pilot.md) remains tracked so string citations in `lean/AcornVerif/Intent/Delegation.lean` and `lean/AcornVerif/Intent/Required.lean` (and historical entries in Git history for retired *lean/AcornVerif/Intent/OwnersLog.lean*) remain intact. All four mission-contract deliverables (`#213`, `#214`, `#215`, `#219`), `dayDeliverable`, `hashDeliverable` (awaiting executing-code implementation under `#184`), `frame2Deliverable`, and `r2a2CapDeliverable` follow this method under `./scripts/gate.sh`.

## Context

In Acorn's initial pilot (`#177`, originally called "spec-first" and renamed "intent-first"), the method was tested using `lean-intent` on three internal functions (`World.dayPhase`, `Rng.hash2`, and `Rng.hash3`) to verify whether formal records written from plain words would catch historical defects (`#154`/`#159` broken 20-tick day ratios and `#155`/`#161` bit-flip hash collisions).

The pilot exposed a fundamental mismatch in abstraction level:

1. The owner held no direct intent about internal agent-invented functions (`World.dayPhase` and the hash helpers); an assistant had to read the code first to propose world-level plain words, weakening the method's "specify before reading code" premise.
2. Sending the owner 13 fine-grained consequence questions (7 for day-and-night, 6 for hashing) spent owner attention on implementation details below owner intent.

## Decision

1. **Apply owner-level intent-first strictly at system contracts.** Owner-confirmed intent records govern Acorn's system contracts—Contracts 1–3, the Goal-Achievement Postcondition (Contract 4), Frame 2 (`frame2Deliverable`), and future top-level contracts such as the Regime-2 operational lifecycle (`#330`)—where the owner directly holds intent and implementations can evolve underneath.
2. **Divide authority explicitly at the contract boundary (refined by [ADR-0011](0011-mechanism-backed-autonomy-and-provenance-budget.md)).**
   - *Owner authority:* confirming plain-word restatements of system contracts, deciding genuine unsettled forks that change what the owner receives, and authorizing one-way doors or quality-for-cost trades (for instance, accepting no collision-rate bound over `2^192` hash inputs as accepted risk).
   - *Delegated engineering design:* everything below system contracts (such as the pilot's `AcornVerif.Intent.DayCycle.dayCycle` and `AcornVerif.Intent.Hash.hashes` records) is derived from the contracts, explicitly marked as decided on the owner's behalf (`agents-below-intent` in `lean/AcornVerif/Intent/Delegation.lean`), and never presented as owner intent.
3. **Require the `lean-intent` formal verification pipeline in `./scripts/gate.sh` (refined by [ADR-0010](0010-retire-owners-log-and-keep-formal-intent-checks.md)).** Every governed intent record undergoes: (1) formal record authoring from plain words; (2) machine-checked adequacy proofs (obligations O1–O5: well-formed, satisfiable via O2 and O2-before-running, refutable per property, no-op refusal, and model-freedom characterization); (3) independent blind formalization in a fresh isolated session (stdin closed, memories/hooks disabled, read-only ephemeral session, disclosing any ambient global instructions) with formal comparison; (4) mission-level owner confirmation recorded in Git, tracking issues, or ADRs (the original append-only *lean/AcornVerif/Intent/OwnersLog.lean* confirmation log was retired by [ADR-0010](0010-retire-owners-log-and-keep-formal-intent-checks.md)); and (5) executing-code implementation proofs with compiled-IR reachability (`AcornVerif.Intent.Executions`).
4. **Enforce through Acorn's own merge gate (`intent-check`), not Regula.** Regula's planned rule for `lean-intent` obligations (`rbeauchamp/regula#485`) was closed as not planned; `./scripts/gate.sh` originally enforced four `lean-intent` checks alongside *check-owners-log*, and since [ADR-0010](0010-retire-owners-log-and-keep-formal-intent-checks.md) enforces all three formal `lean-intent` checks (*implementation*, *required-theorems*, and *strict* execution) alongside the closed awaiting-implementation list in `lean/AcornTools/Intent.lean` (`expectedAwaiting_iff`).

## Rejected alternatives

- **Writing owner-confirmed intent records for every internal helper function:** Rejected after `#177` showed it consumes owner bandwidth on agent-invented details and forces code-reading before drafting owner words.
- **Polling the owner on every derived consequence individually:** Rejected; agents settle consequences below intent under explicit delegation and escalate only unsettled forks, one-way doors, and quality-for-cost trades.
- **Encoding `lean-intent` obligations inside Regula:** Rejected when `rbeauchamp/regula#485` was closed not planned; Acorn enforces them directly via `lean/AcornTools/Intent.lean`.
- **Treating synthetic O2 witnesses as implementation proofs:** Rejected; constructing a synthetic model (`AcornVerif.Intent.Hash.o2Model`) proves only satisfiability before running (`hashes_o2Run`) and keeps the executing-code proof explicitly open under `AcornVerif.Intent.Implementations.hashAwaiting` (`#184`).

## Consequences and negative-knowledge lessons

- **Defect-catching power verified:** `AcornVerif.Intent.BeforeFixes` proved that the pilot records would have rejected both historical bugs (`dayPhaseBefore_unfulfilled` for `#154`/`#159` and `hashes_refuses_before` / `hash2Before_keeps` for `#155`/`#161`), and `WorldConfig.admit` now rejects odd, short, and non-divisor day lengths (`#185`).
- **Library improvements adopted from the pilot:** Upgrading `lean-intent` added the `.bundle` shape for stateless function bundles (`dayCycle_o4`, `hashes_o4`), readable round-trip rendering, build-computed confirmation text hashing (used while the confirmation-log check was active before [ADR-0010](0010-retire-owners-log-and-keep-formal-intent-checks.md) retired it), and synthetic O2 model recipes.
- **Blind-reading discipline:** Independent blind readings follow Acorn's provider-neutral fresh-session independence standard (updated 2026-12-10 for `#286` Criterion 5 and aligned with [review-protocol.md](../review-protocol.md)): every blind reading or adversarial semantics audit is conducted by an uninvolved human reviewer or an independent fresh model session that took no part in drafting, fixing, advising, or author-side reviewing (with cross-provider readings welcomed whenever contributors or maintainers supply them rather than mandated). An independent fresh-session adversarial semantics audit of `#286` ran under this standard and returned **REVISE**; the resulting Option-A contract tightenings are landed and formally refuted in `AcornVerif.SemanticsRefutations`, with fresh-session Criterion 5 re-verification governing closure (see [the mission contract](../mission-contract.md#the-mission-contract)).
- **Historical pilot pointer compatibility:** `docs/spec-first-pilot.md` stays tracked as a compact pointer stub because `lean/AcornVerif/Intent/Delegation.lean` (and historical entries of retired *lean/AcornVerif/Intent/OwnersLog.lean* in Git history) cite `"docs/spec-first-pilot.md, The decisions made on the owner's behalf"`, and `lean/AcornVerif/Intent/Required.lean` cites `docs/spec-first-pilot.md` in its pilot blind-comparison reasons (`dayRequired`, `hashRequired`).

## References

- [Historical pilot pointer stub](../spec-first-pilot.md)
- [ADR-0010: Retire the owners' log while keeping formal lean-intent checks](0010-retire-owners-log-and-keep-formal-intent-checks.md) and [Delegation](../../lean/AcornVerif/Intent/Delegation.lean) (historical *lean/AcornVerif/Intent/OwnersLog.lean* preserved in Git history)
- [ADR-0011: Mechanism-backed autonomy, parameter provenance budget, and Tier-4 hardening](0011-mechanism-backed-autonomy-and-provenance-budget.md)
- [Intent-check gate tool](../../lean/AcornTools/Intent.lean)
- [Mission contract](../mission-contract.md)
