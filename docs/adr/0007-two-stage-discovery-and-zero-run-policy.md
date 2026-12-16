# ADR-0007: Two-stage discovery certification, strict zero-run proofs, and three-band balance

## Plain-English overview

Imagine judging a new bridge design alongside a newly invented airplane wing. Before anyone sets foot on the bridge, structural engineers check every equation so the blueprints cannot hide a collapse—no amount of driving three test trucks across a miniature scale model can replace that proof. At the same time, an aircraft wing that looks flawless on paper still has to face real wind before anyone declares it ready to replace the fleet, and sensible designers test rough shapes in a disposable wind tunnel before spending a year writing formal stress proofs for a wing that stalls immediately.

To carry out [Acorn's mission](../../MISSION.md) in the spirit of Rich Sutton's Options and Knowledge architecture and the Alberta Plan, Acorn separates two questions that machine-learning projects routinely blur: *is the agent built right?* (settled strictly by machine-checked proofs and independent review, never by test runs) and *is it the right agent for real big worlds?* (settled only by controlled, pre-registered empirical runs). This record states the single unified rationale behind Acorn's zero-run development discipline, two-stage discovery certification, disposable external falsification sandboxes, and three-band balance.

## Status

Accepted (Band-2 autopsy and Phase-0 comparator rules refined by [ADR-0009](0009-band-2-autopsy-and-read-only-phase-0-comparators.md) and [ADR-0011](0011-mechanism-backed-autonomy-and-provenance-budget.md); further simplified by [ADR-0013](0013-radical-governance-simplification.md), which retires human-approval locks and budget caps on Band-2 diagnostics while preserving Band-1 zero-run proofs, Stage-1 two-blind-referee discovery certification, Three-Class parameter provenance, and Band-3 blind-world isolation). Operational rules are enforced in [prior art and discovery](../prior-art-review.md#prior-art-and-discovery), [A claim of discovery](../review-protocol.md#a-claim-of-discovery), [mission admission](../mission-admission.md), [AGENTS.md](../../AGENTS.md), and [CONTRIBUTING.md](../../CONTRIBUTING.md#scientific-evidence).

## Context

Three failure modes threaten a formally verified continual-learning research project:

1. **Empirical shortcut drift:** Allowing unit tests, benchmark scores, or tuning runs into pull-request acceptance quietly replaces universal proofs with finite test cases—even though public game suites can be solved by non-intelligent shortcuts (for example, Liew 2026 found all 25 public ARC-AGI-3 games reachable by non-intelligent strategies).
2. **Formal-sandbox mirages:** Proving theorems over simplified formal world classes without later blind empirical validation risks crowning an algorithm a "discovery" or overwriting the default agent with a mechanism that collapses on real continual streams.
3. **Ungrounded proof debt:** Conversely, stacking multi-week Lean 4 proof campaigns onto an unmeasured prototype architecture before checking whether the prototype even learns in realistic continual streams wastes months proving properties of a dead-end design.

## Decisions

1. **Strict zero-run Band-1 proof gate (`test_policy: forbid`).**
   - Every pull request, merge gate (`./scripts/gate.sh`), and proof claim is settled exclusively by Lean 4 proofs over executing code, Regula kernel replay, `lean-intent` strict execution linkage, and independent review.
   - Stepping the agent or any learner over percepts by any means (compiled binary, Lean evaluation without a kept theorem checking the result, or re-implementation in another language) is a *run* requiring explicit owner authorization (subject to the narrow off-repository read-only unmodified Phase-0 comparator and prospective pre-bundled Band-2 autopsy scopes defined in [ADR-0009](0009-band-2-autopsy-and-read-only-phase-0-comparators.md)); work on changes drives executables solely from the closed list in `.no-mistakes.yaml`.
   - Evaluation habits that try to return through specifications (success rates, picked thresholds, held-out splits) are rejected and restated as proof-shaped specifications (invariants, mistake measures, or symbolic regret/high-probability bounds).
2. **Unified executable-advance Discovery boundary and structural scope triggers.**
   - *Prior Art:* implementing, adapting, repairing, proving theorems about, or routinely wiring published algorithms.
   - *Interim Theory / Obstruction Results:* pure impossibility theorems, no-go bounds, baseline failure proofs, or abstract existence proofs unlinked to a new executable learner.
   - *Discovery:* a genuinely unpublished executable continual-learning algorithm or closed-loop algorithmic composition residing in executing Lean 4 code integrated into a runnable agent, overcoming a documented or proved failure across valid regimes of public prior art without essential domain-specific biases.
   - Diff structure automatically selects **Component Scope** (Universal Gates U1–U8) or **Compositional / Whole-Agent Scope** (U1–U8 plus strictly additive C1–C4). Universal zero-UNREAD clearance blocks discovery placement while any plausible predecessor with concrete mechanism overlap remains unread, and unanimous acceptance from **two independent blind referees** (with no post-round-3 accepted-risk waivers) is mandatory.
3. **Two-Stage Discovery Certification.**
   - *Stage 1 — Candidate (Formal) Discovery (PR merge, zero-run):* Unanimous two-blind-referee clearance of U1–U8 (plus C1–C4 when triggered) admits the submission as an isolated experimental or Track-B candidate on the [multi-axis Pareto frontier](../pareto-frontier.md) without overwriting the default baseline.
   - *Stage 2 — Validated Discovery (post-merge blind measured runs):* Head-to-head evaluation against the current baseline on unseen target worlds (ARC-AGI-3, Microduck, and sealed double-holdout worlds) under a public scoring protocol and wire interface. Advancing the real-world Pareto frontier upgrades a Stage-1 Candidate to Validated Discovery; separate Default Promotion triggers clean replace-and-delete consolidation. A Stage-1 Candidate dominated on real worlds is recorded honestly as Formal-Only / Empirically Superseded, signaling a formal modeling gap.
4. **Disposable external Phase-0 Exploratory Falsification Sandbox (Gate U8).**
   - Before any new discovery candidate enters multi-round blind refereeing or more than 500 lines of Lean, it must clear a pre-registered, disposable falsification sandbox strictly **outside** `acorn/` (`acceptance_standing: "none"`) checking: (a) scale plausibility at feature/state-bank width `M = 4,096`, (b) numeric sanity (`Binary32` or exact fixed-width arithmetic paired with `f64` shadow runs), (c) continual non-collapse beyond bespoke synthetic worlds, and (d) equal-budget compositional double-ablation dominance and real target-seam fidelity.
   - Owner-recorded Phase-0 clearance unlocks formalization and `lean-intent` Step 3 blind formalization, never pull-request acceptance or theorem thresholds. [ADR-0009](0009-band-2-autopsy-and-read-only-phase-0-comparators.md) grants standing read-only Acorn-comparator access in Phase-0 sandboxes for unlanded candidates strictly to unmodified `main` `wire-agent` builds under a closed positive stream allowlist on fresh seeds strictly disjoint from every tracked `docs/studies/*/seeds.txt`.
5. **Three-Band Balance (owner-approved 2026-12-07; refined by [ADR-0009](0009-band-2-autopsy-and-read-only-phase-0-comparators.md) and [ADR-0011](0011-mechanism-backed-autonomy-and-provenance-budget.md)).**
   - *Band 1 (Zero-Run Formal Proof):* 100% of PRs and merge gates, unchanged.
   - *Band 2 (Pre-Registered Baseline Diagnostic / Phase-0 Falsification):* Once a Layer-2 prototype discharges core mission contracts, run one pre-registered, owner-authorized (or bounded referee-cleared `"standing_refereed_adr0011"` under [ADR-0011](0011-mechanism-backed-autonomy-and-provenance-budget.md)) diagnostic on an immutable commit on the main branch (`docs/studies/<slug>/study-manifest.json` with `acceptance_standing: "none"`) before stacking further non-perf/non-CI agent-specific long-horizon proofs or `> 500`-LOC discovery formalizations. Never tune parameters against diagnostic worlds; publish negative results verbatim to triage which open research bottleneck (`OR-1`–`OR-5`) to attack next. Per [ADR-0009](0009-band-2-autopsy-and-read-only-phase-0-comparators.md) and [ADR-0011](0011-mechanism-backed-autonomy-and-provenance-budget.md), prospective Band-2 protocols declaring the clause pre-bundle one bounded post-run `hard-to-vary` autopsy budget inside the same authorization alongside the hardened Three-Class Parameter Provenance Taxonomy (Class A, strictly budgeted Class B, and permanently blocked Class C), cumulative circuit-breaker caps and orphan-study lock in `docs/studies/autonomous-budget.json`, mandatory PR tracking-issue provenance links, and staleness tracking across all declared study subject packages (`"subject_packages"`).
   - *Band 3 (Blind Stage-2 Certification):* Reserved strictly for milestone releases clearing Band 1 without Band-2 falsification, keeping blind target worlds completely uncontaminated.

## Rejected alternatives

- **Admitting unit tests or benchmark thresholds as PR acceptance evidence:** Rejected because finite test suites do not prove universal properties over world classes and encourage overfitting to public benchmarks.
- **Granting permanent Discovery status or replacing the default baseline on formal proof alone:** Rejected because formal world classes are stepping stones that can harbor modeling gaps until tested on unseen real worlds.
- **Permitting unlimited formalization of unmeasured prototype architectures:** Rejected under the Three-Band Balance because months of proof debt on a prototype that fails elementary continual plasticity delays genuine mission progress (directly demonstrated in [ADR-0008](0008-band-2-v2-plasticity-falsification-and-or4-pivot.md)).
- **Committing Phase-0 exploratory harnesses into `acorn/`:** Rejected to prevent test-harness creep and preserve Acorn's strict zero-run, pure-Lean repository boundary.

## Consequences and negative-knowledge lessons

- Acorn keeps 100% zero-run deductive integrity on every pull request while using Band-2 falsification and off-repo Phase-0 sandboxes to kill dead-end ideas cheaply before investing Lean proof effort.
- Separating Stage-1 credit ([challenge board](../challenge-board.md)), zero-run engineering axes ([Pareto frontier](../pareto-frontier.md)), and empirical Band-2/Band-3 studies (`docs/studies/`) prevents proof claims, architectural metrics, and empirical measurements from ever being conflated.

## References

- [Mission statement — Proof and measured runs](../../MISSION.md#proof-and-measured-runs)
- [Prior art and discovery](../prior-art-review.md#prior-art-and-discovery)
- [Review protocol — A claim of discovery](../review-protocol.md#a-claim-of-discovery)
- [Scientific evidence and Phase-0 sandbox](../../CONTRIBUTING.md#scientific-evidence)
- [ADR-0008](0008-band-2-v2-plasticity-falsification-and-or4-pivot.md)
- [ADR-0009](0009-band-2-autopsy-and-read-only-phase-0-comparators.md)
- [ADR-0011](0011-mechanism-backed-autonomy-and-provenance-budget.md)
