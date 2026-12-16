# Architecture decision records

Imagine inheriting a workshop full of custom-built robots where every workbench still holds crumpled drafts from failed prototypes alongside the blueprints you need today. To build well, you want clean, current blueprints on the workbench and a tidy cabinet of short engineering notes explaining why major design forks went one way instead of another—especially the hard lessons from approaches that did not work out.

This folder is that cabinet for [Acorn's mission](../../MISSION.md). Guided by Rich Sutton's Options and Knowledge architecture and the Alberta Plan, Acorn couples formal mathematical proofs in Lean with continual-learning agent design. Keeping lasting architectural forks, rejected alternatives, and negative-knowledge lessons here lets Acorn's main guides stay clear, current, and easy to read without losing institutional memory.

## Scope and immutable-record boundaries

Each record in this folder follows a strict scope boundary:

- **What belongs here:** Durable architectural and contract forks, rejected alternatives with their technical reasons, and major negative-knowledge lessons (such as why a retired benchmark rung, evaluation frame, or prototype agent failed).
- **What stays elsewhere:**
  - Durable owner-level governance decisions belong in this folder, mission-level intent lives in [MISSION.md](../../MISSION.md) and [the mission contract](../mission-contract.md), and historical confirmation records remain under `lean/AcornVerif/Intent/` and in Git history (the retired append-only *lean/AcornVerif/Intent/OwnersLog.lean* is preserved in Git history per [ADR-0010](0010-retire-owners-log-and-keep-formal-intent-checks.md)).
  - Immutable preregistered empirical studies and raw manifests live strictly under `docs/studies/`.
  - Routine edit-by-edit history and line-level review logs belong in Git commit history, not inside ADRs or normative guides.
- **Cross-ADR consistency audit:** Whenever creating or amending an ADR, audit every existing record in `docs/adr/` for refinements, partial overlaps, or supersessions and land the corresponding maintenance in the same pull request—updating earlier ADRs' status lines (for example "Accepted (refined by ADR-0009)" or "Superseded by ADR-0010"), reconciling any conflicting clauses with cross-links, and updating the Decision index below while retaining accepted ADRs as an append-only historical record rather than deleting them.
- **Verification hygiene:** `AcornDocument.check` audits every Markdown file in `docs/adr/`. Always italicize retired or deleted Lean symbols and paths (for example *LearnedStateAcorn.frame*) rather than backticking nonexistent declarations.

## Decision index

| Record | Title | Status | Primary guide |
|---|---|---|---|
| [ADR-0001](0001-four-mission-contracts-and-postcondition.md) | Four mission contracts and the stream-reward postcondition | Accepted | [Mission contract](../mission-contract.md) |
| [ADR-0002](0002-world-restart-vs-continuous-agent.md) | World restarts versus a never-reset continuous agent (Fork F3) | Accepted | [Mission contract](../mission-contract.md#fork-f3-the-world-may-restart-the-agent-never-does) |
| [ADR-0003](0003-exploring-agent-guarantees.md) | Probabilistic guarantees, horizons, and lapses for exploring agents (Fork F4) | Accepted | [Mission contract](../mission-contract.md#fork-f4-how-guarantees-for-exploring-agents-are-stated) |
| [ADR-0004](0004-intent-first-formal-specification-method.md) | Intent-first formal specification at system contracts | Accepted (refined by ADR-0010, ADR-0011, ADR-0012, ADR-0013) | [Mission contract](../mission-contract.md) |
| [ADR-0005](0005-rung-1-withdrawal-and-frame-1-retirement.md) | Rung-1 withdrawal, Frame-1 retirement, and negative knowledge | Accepted | [Review protocol](../review-protocol.md) |
| [ADR-0006](0006-four-layer-federated-architecture-and-frozen-v0-comparator.md) | Four-layer federated architecture and frozen v0 reference comparator | Accepted | [Architectural foundation](../architecture-foundation.md) |
| [ADR-0007](0007-two-stage-discovery-and-zero-run-policy.md) | Two-stage discovery certification, strict zero-run proofs, and three-band balance | Accepted (refined by ADR-0009, ADR-0011, ADR-0013) | [Prior-art review](../prior-art-review.md#prior-art-and-discovery) |
| [ADR-0008](0008-band-2-v2-plasticity-falsification-and-or4-pivot.md) | Band-2 v2 plasticity falsification and causal pivot to OR-4 | Accepted | [Roadmap](../roadmap.md) |
| [ADR-0009](0009-band-2-autopsy-and-read-only-phase-0-comparators.md) | Pre-bundled Band-2 autopsies, read-only unmodified Phase-0 comparators, and the no-parameter-promotion guard | Accepted (refined by ADR-0011, ADR-0013) | [CONTRIBUTING.md](../../CONTRIBUTING.md#phase-0-exploratory-falsification-sandbox) |
| [ADR-0010](0010-retire-owners-log-and-keep-formal-intent-checks.md) | Retire the owners' log while keeping formal lean-intent checks | Accepted (refined by ADR-0011, ADR-0012; escalation superseded by ADR-0013) | [AGENTS.md](../../AGENTS.md) |
| [ADR-0011](0011-mechanism-backed-autonomy-and-provenance-budget.md) | Mechanism-backed autonomy, parameter provenance budget, and Tier-4 hardening | Partially superseded by ADR-0013 | [Review protocol](../review-protocol.md) |
| [ADR-0012](0012-competence-matched-governance-and-technical-stewardship.md) | Competence-matched governance and cross-family technical stewardship | Superseded by ADR-0013 | [Review protocol](../review-protocol.md) |
| [ADR-0013](0013-radical-governance-simplification.md) | Radical governance simplification | Accepted | [Review protocol](../review-protocol.md) |
