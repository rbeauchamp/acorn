# ADR-0011: Mechanism-backed autonomy, parameter provenance budget, and Tier-4 hardening

## Plain-English overview

Imagine running an autonomous research vessel charting open ocean currents. Every hull joint and rudder equation is proved mathematically before the ship ever leaves dry dock—no quick harbor lap replaces structural math. Yet if the shipyard director must wake up to hand-sign every scheduled sea trial and every factory setting inside a brand-new stabilizer fin, progress grinds to a halt waiting on rubber-stamp signatures. Conversely, if the ship's crew can freely tweak settings after every trial, hide failed trials in a drawer, shop for a friendlier safety inspector, or rewrite the shipyard's own safety manual whenever they think an edit "makes things stricter," the vessel quietly drifts off course into curve-fitting and unchecked self-modification.

This record solves both halves of that tension for [Acorn's mission](../../MISSION.md), guided by Rich Sutton's Options and Knowledge architecture and the Alberta Plan for artificial intelligence research. Every formal proof gate and every unseen final evaluation arena stays completely locked. On top of that foundation, Acorn replaces synchronous rubber-stamp sign-offs on bounded diagnostic runs and genuinely new causal-mechanism defaults with a strict, auditable, mechanism-backed autonomy system: hard cumulative circuit-breaker caps in a tracked budget file, a deterministic gate checker that blocks runaway studies or unbudgeted promotions, an immutable shared prompt for fresh-session referees whose every verdict—including rejections—posts directly to GitHub, a one-way emergency freeze switch anyone can pull on a single breach, and tighter protection around Acorn's mission, rules, targets, and trusted base with zero autonomous self-modification carve-outs.

## Status

Accepted (owner-confirmed 2026-12-12 on [#606](https://github.com/rbeauchamp/acorn/issues/606)).

- Refines [ADR-0009](0009-band-2-autopsy-and-read-only-phase-0-comparators.md) Decision 3 by replacing the flat zero-promotion ban with the hardened Three-Class Parameter Provenance Taxonomy (Class A, strictly budgeted Class B, and permanently blocked Class C) across all runtime, learner, and agent code and all non-discovery pull requests.
- Refines [ADR-0007](0007-two-stage-discovery-and-zero-run-policy.md) Decision 5 and [ADR-0009](0009-band-2-autopsy-and-read-only-phase-0-comparators.md) Decision 2 by introducing bounded standing referee-cleared Band-2 execution authorization (`owner_run_authorization: "standing_refereed_adr0011"`) governed by cumulative circuit-breaker caps and a deterministic orphan-study lock.
- Refines [ADR-0004](0004-intent-first-formal-specification-method.md) Decision 2 and [ADR-0010](0010-retire-owners-log-and-keep-formal-intent-checks.md) Decision 3 by codifying the 8-criterion decision-governance standard, the 3-axis reversibility and 4-tier authority model, and strict non-self-modification of meta-governance, trusted-base, target, findings, and study-governance paths (removing the legacy autonomous "strictly tightening" carve-out).
- Preserves Band-1 zero-run formal proofs (`policy: forbid` in `.no-mistakes.yaml`), `.no-mistakes.yaml`'s closed executable drive list, and Band-3 blind certification isolation (`#71`, ARC-AGI-3, Microduck, sealed holdouts) 100% intact.

## Context

After [ADR-0009](0009-band-2-autopsy-and-read-only-phase-0-comparators.md) and [ADR-0010](0010-retire-owners-log-and-keep-formal-intent-checks.md) landed, an end-to-end governance audit and adversarial red-team review (`#606`, closing Red-Team Findings 1.1–1.3, 2.1, 3.1–3.3, and 5.1–5.4) uncovered two coupled weaknesses:

1. **Synchronous rubber-stamp bottlenecks on bounded, mechanism-backed Tier-2 work:**
   - Every prospective Band-2 diagnostic pre-registration—even an exact apples-to-apples re-run on fresh SHA-256 seeds after a proved causal repair—required synchronous human sign-off before execution.
   - `ADR-0009` Decision 3's flat ban on promoting any constant touched by an off-repository check stalled principled new causal mechanisms (where a genuinely new structural term carries a physical or dimensionless default validated over a wide plateau and an independent out-of-family stream) alongside genuinely dangerous scalar hyperparameter retuning.
2. **Concrete structural gaps exposed by red-teaming Tier-4 protections:**
   - **Self-modification carve-out (Findings 1.1–1.2):** `CONTRIBUTING.md` ("Merge authority and trusted-base review") allowed autonomous agents to land `.github/CODEOWNERS`-guarded trusted-base changes under a self-judged "strictly tightening" carve-out, violating Proposer != Checker separation on meta-governance.
   - **Fast-path exposure of Tier-4 paths (Finding 1.3):** `.no-mistakes.yaml`'s `"no_surface_fast_path"` `"allow_paths"` previously admitted `MISSION.md`, `GOVERNANCE.md`, `SECURITY.md`, `CONTRIBUTING.md`, `docs/review-protocol.md`, `docs/prior-art-review.md`, `docs/adr/**/*.md`, `docs/studies/**/*.md`, `lean/AcornVerif/Targets/*.frame`, and (via overly wide `lean/AcornVerif/*/**/*.lean` and `"lean/AcornVerif/[^D]*.lean"` globs) `lean/AcornVerif/Targets/**`, `lean/AcornVerif/Landings*`, and `lean/AcornVerif/Challenge*.lean`, allowing Tier-4 changes to bypass full LLM Verify.
   - **Enumerated CODEOWNERS drift (Finding 2.1):** `.github/CODEOWNERS` enumerated individual ADR files rather than wildcarding `/docs/adr/`, and omitted `/docs/studies/`, `/docs/prior-art-review.md`, and a version-controlled referee prompt.
   - **Unchecked study-budget, seed-preimage, and orphan-study invariants (Findings 3.1–3.3):** No deterministic `./scripts/gate.sh` check verified cumulative Band-2/Class-B caps, freeze state, SHA-256 seed preimages, cross-study seed disjointness, immutable completed Band-2 raw manifests, or blocked a second Band-2 pre-registration while a prior study lacked `results.md` + `raw-manifest.sha256`.
   - **Unstated shared-credential boundary and referee-shopping exposure (Findings 5.1–5.4):** Single-account shared-credential CODEOWNERS limits were under-specified, referee prompts were ad-hoc rather than version-controlled, and nothing explicitly banned silently discarding a `"reject"` referee report to spawn another referee or laundering post-hoc tuned constants as "derivations" or "prior art."

## Decisions

### 1. The 8-criterion decision-governance standard

Every autonomous or human-confirmed engineering, research, or governance decision in Acorn is judged against eight structural criteria—four internal to the work itself and four external constraints enforced outside the proposing session:

- **Internal criteria (1–4):**
  1. **Deductive soundness first:** Reach the highest available rung of the 5-rung enforcement hierarchy (types, construction/derivation, exhaustive compiler checks, machine-checked universal proofs, derived guards); Band-1 zero-run Lean 4 proofs remain the sole correctness and PR acceptance gate.
  2. **Causal mechanism grounding:** Every change to an executing learner or architecture addresses a concrete proved defect or open research bottleneck (`OR-1`–`OR-5`), never score chasing or ad-hoc heuristic accumulation.
  3. **Explicit scope, assumptions, and caller-route accounting:** State every semantic domain, trusted boundary, residual risk, and caller route for any narrowed or removed guard honestly in the PR and tracked docs.
  4. **Reversibility and bounded resource cost:** Size compute, review, and rollback cost before execution.
- **External structural constraints (5–8):**
  5. **Proposer != Checker separation:** No same-session self-review. Independent fresh-session Referees run strictly from version-controlled [docs/referee-prompt.md](../referee-prompt.md), and **every** verdict (`"accept"`, `"revise"`, `"reject"`) posts directly and unedited to GitHub (banning silent re-spawns or referee shopping).
  6. **Epistemic and anti-overfitting hygiene:** Pre-registration on canonical per-bottleneck tracking issues (`#19`, `#17`, `#18`, `#15`, `#170`), unconditional verbatim negative/inconclusive logging, deterministic SHA-256 seed preimages, cross-study seed disjointness, `[c/2, 2c]` effective-quantity plateaus, and structurally distinct out-of-family *O*\_novel checks.
  7. **Strict non-self-modification of meta-governance, TCB, and targets:** Remove the autonomous "strictly tightening" carve-out on `.github/CODEOWNERS`-guarded TCB, governance, target, findings, and study-governance paths. Except for tripping the one-way emergency freeze switch (`"status": "active"` -> `"status": "frozen"`) or atomic Tier-2 counter increments inside referee-cleared Band-2/Class-B PRs, every edit to Tier-4 paths requires explicit human-owner confirmation recorded at a public GitHub URL and full `no-mistakes` LLM Review + LLM Verify (zero fast-path skipping).
  8. **Bounded blast radius, Async Decision Receipts, and fail-closed freeze switch:** Enforce hard cumulative circuit-breaker caps in `docs/studies/autonomous-budget.json`, record structured Async Decision Receipts (`"history"` entries linked to public GitHub URLs), and empower any agent or Referee to pull the one-way fail-closed freeze switch on any single breach.

### 2. Three-axis reversibility and four-tier authority model

Classify every proposed action along three independent reversibility axes:

- **Axis 1 (Git and code reversibility):** Cleanly revertible commits in non-Tier-4 code, proof, or documentation modules without mutating immutable records or external contracts.
- **Axis 2 (Bounded compute and kaizen risk):** Pre-capped local CPU/wall-clock spend whose worst-case loss is bounded compute time and zero epistemic or security harm.
- **Axis 3 (Irreversible epistemic, security, TCB, external, or multi-owner harm):** Contaminating blind Band-3 worlds, weakening proofs/gates/targets, altering meta-governance or TCB files, exposing vulnerabilities, promoting overfitted parameters without causal provenance, shipping external releases, or altering shared-infrastructure contracts.

Those three axes map cleanly to four authority tiers:

| Tier | Authority | Axis profile | Covered work |
|---|---|---|---|
| **Tier 1** | Routine autonomous | Axis 1 only | Zero-parameter-promotion code/proof fixes, CI/perf improvements, non-Tier-4 docs, and Band-1 zero-run PRs obeying [mission admission](../mission-admission.md) and [review protocol](../review-protocol.md) (`<= 3` stacked unreviewed dependent PRs). |
| **Tier 2** | Mechanism-backed bounded autonomous | Axis 1 + bounded Axis 2; zero Axis 3 | Referee-cleared Band-2 pre-registration & execution (`"standing_refereed_adr0011"`), pre-bundled Decision-2 autopsies, read-only unmodified `main` `wire-agent` Phase-0 comparators, and Class-A / strictly budgeted Class-B structural defaults—all bounded by `docs/studies/autonomous-budget.json` and `./scripts/gate.sh`. |
| **Tier 3** | Async owner checkpoint | Cap / WIP / deadlock boundary | Cumulative cap exhaustion (`counters == caps`), stacked unreviewed PR ceiling (`3`), or unresolved multi-round referee splits; autonomous Tier-2 spend pauses and posts a concise Async Decision Receipt for human-owner resolution. |
| **Tier 4** | Explicit human owner only (public GitHub URL required) | Axis 3 / one-way doors | Any meta-governance, TCB, `.github/CODEOWNERS`, `.no-mistakes.yaml`, target/frame/findings, or `MISSION.md` modification (no autonomous "strictly tightening" carve-out); Class-C promotions; raising caps, resetting counters, or unfreezing `"status": "frozen"`; Band-3 blind certification runs (`#71`, ARC-AGI-3, Microduck); Stage-2 Default Promotion; and external releases or repository visibility changes. |

### 3. Hardened Three-Class Parameter Provenance Taxonomy (refining ADR-0009 Decision 3)

This taxonomy applies across **ALL runtime, learner, and agent code (`packages/**`, `lean/Acorn/**`, `lean/Entry/**`, `lean/NativeApp/**`)** and **ALL non-discovery PRs** (prior-art, repair, architecture, and refactor PRs—as well as discovery PRs alongside **U7** and **U8**):

- **Class A (`0` budget, Tier 2):** Zero autonomous-budget consumption, verified by the Referee against the diff and canonical tracking issue:
  1. Closed-form mathematically derived constants, IEEE-754 structural constants (such as `Binary32` normal minimum `2^-126`), or exact algebraic identities established before empirical runs;
  2. Verbatim reuse of the **same semantic quantity** in the same subsystem already on `main` (never repurposing a constant from an unrelated quantity or subsystem); or
  3. Verbatim canonical constants from a READ published primary source **logged ex-ante on the canonical per-bottleneck tracking issue (`#19`, `#17`, `#18`, `#15`, or `#170`) before empirical runs begin**. Post-hoc paper-shopping (running sweeps first and hunting for a matching published number afterward) and derivation laundering (back-fitting a post-hoc algebraic formula to an empirically chosen number) are strictly forbidden and classified as breaches.
- **Class B (strictly budgeted, Tier 2):** Admitted **strictly** for new structural defaults inside a genuinely new or repaired causal mechanism (**never** scalar, capacity, width, or schedule retuning of existing constants), bounded by hard cumulative caps in `docs/studies/autonomous-budget.json` (`<= 2` new Class-B constants per PR, `<= 1` Class-B PR per OR bottleneck, `<= 3` Class-B constants and `<= 2` Class-B PRs total between owner checkpoints, `<= 6` Phase-0 batches and `<= 25` CPU-hours per OR bottleneck, `<= 3` stacked unreviewed dependent PRs), and requiring **ALL seven fail-closed gates**:
  1. **Numeric-parity fidelity:** `Binary32` + `f64` shadow parity audited by the Referee for unlanded Phase-0 candidates; exact disposable Lean clones inside a Decision-2 autopsy for repairs to landed learners (strictly banning unverified `f64` surrogates).
  2. **Committed immutable dossier and canonical OR ledger:** A committed `hard-to-vary` (EMPIRICAL mode) `VERIFIED 5/5` dossier plus `raw-manifest.sha256` under `docs/studies/class-b/<slug>/` (`acceptance_standing: "none"` for formal correctness), linked on `Computations on the agent:` to the canonical OR tracking issue (`#19`/`#17`/`#18`/`#15`/`#170`) where every candidate and comparator run beyond 0/1-step shape checks was logged verbatim (including negative, inconclusive, and abandoned batches).
  3. **Effective-quantity plateau dominance (`[c/2, 2c]`):** Each new Class-B constant's effective physical or dimensionless quantity (never a log/logit/reparameterized proxy masking a narrow perturbation) beats unmodified `main` across the full `[c/2, 2c]` plateau on bottleneck-manifesting streams.
  4. **Structurally independent out-of-family *O*\_novel:** A Referee-selected or owner-pool out-of-family test stream *O*\_novel with structurally distinct dynamics or topology (pure scale-only or inert-distractor transforms are disqualified).
  5. **Full Band-1 zero-run gate and **U7**:** Exact-head `./scripts/gate.sh` (plus `./scripts/verify-host-apps.sh` when triggered) and finite-word constant plausibility (**U7**), with zero tests or Band-1 runs.
  6. **Immutable fresh-session Referee audit:** Fresh uninvolved Referee invoked strictly via [docs/referee-prompt.md](../referee-prompt.md) whose every verdict (including `"reject"`) posts directly and unedited to GitHub (zero silent re-spawns or referee shopping).
  7. **Atomic budget accounting:** The same PR atomically increments `"counters"` (`"class_b_prs"`, `"class_b_constants"`, `"class_b_by_or"`) and appends a structured `"class_b_promotion"` receipt to `"history"` in `docs/studies/autonomous-budget.json` while `"status": "active"`.
- **Class C (Tier 4, permanently blocked autonomously):**
  - Any scalar, capacity, width, or schedule retuning of existing constants without a genuinely new causal mechanism;
  - Any constant failing `[c/2, 2c]` effective-quantity dominance over unmodified `main`;
  - Any Band-2-only fit lacking a structurally distinct independent *O*\_novel evaluation; or
  - Any promotion once any cumulative cap in `docs/studies/autonomous-budget.json` is reached or while `"status": "frozen"`.

### 4. Bounded standing Band-2 execution authorization (`"standing_refereed_adr0011"`)

Prospective Band-2 diagnostic studies may run under bounded Tier-2 standing authorization (`owner_run_authorization: "standing_refereed_adr0011"`) without synchronous owner approval when **all five** conditions hold:

1. **Active budget and atomic cycle increment:** `docs/studies/autonomous-budget.json` is `"status": "active"`, `"band2_cycles"` is strictly below `"max_band2_cycles"` (`2`), and the pre-registration PR atomically increments `"band2_cycles"` by `1` and appends a `"band2_pre_registration"` receipt (`"ref"`, `"url"`) to `"history"`.
2. **Deterministic orphan-study lock:** Zero prior Band-2 studies remain in `status: "pre_registered"`; any preceding Band-2 study must first land `status: "completed"` with committed verbatim `results.md` and valid `raw-manifest.sha256`.
3. **Hard compute, seed, isolation, and autopsy bounds:** The pre-registered `protocol.md` and `study-manifest.json` cap execution at `<= 160` core-hours and `<= 14` wall-clock hours, use deterministic SHA-256 seeds (`SHA-256("acorn/<slug>/r<protocol_revision>/seed-<00..N-1>")`) strictly disjoint from all prior `docs/studies/*/seeds.txt`, satisfy all eight `"stage2_isolation"` invariants with `acceptance_standing: "none"`, and pre-bundle at most one Decision-2 autopsy budget (`<= 120` runs, `<= 2` batches, `<= 4` CPU-hours).
4. **Gate and immutable fresh-session Referee clearance:** The pre-registration PR passes `./scripts/gate.sh`, hosted CI, and an immutable fresh-session Referee `"accept"` verdict posted directly to GitHub via [docs/referee-prompt.md](../referee-prompt.md) before merging to `main` and launching the off-repository run.
5. **Mandatory verbatim results closure:** Immediately after execution, verbatim `results.md`, `raw-manifest.sha256`, and `status: "completed"` land in a follow-up PR (releasing the orphan-study lock).

### 5. Deterministic gate enforcement, wildcard CODEOWNERS, and `.no-mistakes.yaml` hardening

1. **Deterministic `AcornTools` gate enforcement (`lean/AcornTools/Corpus/Studies.lean`, `lean/AcornTools/Corpus/Codeowners.lean`, `lean/AcornTools/Corpus/Hygiene.lean`):** Wired directly into `AcornCorpus.prepare` inside `./scripts/gate.sh` (`ownership-audit complete`) and standalone `corpus-audit`:
   - Strict closed-key JSON schema, positive cap sanity, valid `"status"` (`"active"` | `"frozen"`), non-empty `https://github.com/...` `"owner_checkpoint_url"`, counter-vs-cap bounds, and post-reset `"history"`-to-`"counters"` reconciliation on `docs/studies/autonomous-budget.json`.
   - Freeze enforcement: when `"status": "frozen"`, `"history"` must end with a `"freeze"` event and no new `"standing_refereed_adr0011"` study or `docs/studies/class-b/<slug>/` entry may enter after the freeze.
   - Band-2 manifest integrity: strict schema, `acceptance_standing: "none"`, all 8 `"stage2_isolation"` flags, closed `"owner_run_authorization"` syntax, deterministic `SHA-256("acorn/<slug>/r<protocol_revision>/seed-<i>")` preimage verification on `seeds.txt`, global cross-study seed disjointness across all tracked `docs/studies/*/seeds.txt`, valid `raw-manifest.sha256` format and pinned immutability on completed historical Band-2 studies (`v2-baseline-diagnostic`, `r2a2cap-v2-band2-diagnostic`), and the deterministic orphan-study lock (`<= 1` `"pre_registered"` Band-2 study repo-wide).
   - Class-B dossier integrity: every `docs/studies/class-b/<slug>/` directory must hold a valid `raw-manifest.sha256` plus at least one Markdown dossier and reconcile one-to-one with a `"class_b_promotion"` entry in `docs/studies/autonomous-budget.json`.
   - Governance CODEOWNERS enforcement (`AcornDocHygiene.checkGovernanceCodeowners`): deterministically verifies `.github/CODEOWNERS` covers every tracked file under `docs/adr/` and `docs/studies/` (including `docs/studies/autonomous-budget.json`), plus `docs/review-protocol.md`, `docs/prior-art-review.md`, and `docs/referee-prompt.md` (with `docs/referee-prompt.md` registered in `AcornDocHygiene.registeredTopLevelDocs`).
2. **Wildcard `.github/CODEOWNERS` coverage:** Replace the enumerated ADR list with `/docs/adr/ @rbeauchamp` and add `/docs/studies/ @rbeauchamp`, `/docs/prior-art-review.md @rbeauchamp`, and `/docs/referee-prompt.md @rbeauchamp` alongside existing TCB, target, landings, findings, audit-pin, ratchet/pin, and `/.agents/` rules.
3. **Narrow `.no-mistakes.yaml` companion amendment (Fork 2):**
   - Strip **all** Tier-4 governance, target, landings, findings, and study paths (`MISSION.md`, `GOVERNANCE.md`, `SECURITY.md`, `CONTRIBUTING.md`, `CODE_OF_CONDUCT.md`, `docs/review-protocol.md`, `docs/prior-art-review.md`, `docs/referee-prompt.md`, `docs/adr/**/*.md`, `docs/studies/**/*.md`, `lean/AcornVerif/Targets/**`, `lean/AcornVerif/Landings*`, `lean/AcornVerif/Challenge*.lean`) from `"no_surface_fast_path"` `"allow_paths"` (replacing overly broad `lean/AcornVerif/*/**/*.lean` and `"lean/AcornVerif/[^D]*.lean"` globs with explicit non-Tier-4 subdirs and prefix exclusions), forcing full `no-mistakes` LLM Review + LLM Verify on every Tier-4 touch.
   - Narrowly harmonize `.no-mistakes.yaml` instruction lines `290`, `302`, `314`, `322`, and `326` strictly to reference `ADR-0011`'s bounded off-repository standing Band-2 authorization (`"standing_refereed_adr0011"`) and committed Class-B dossiers under `docs/studies/class-b/` while keeping Band-1 zero-run (`policy: forbid`) and the closed executable drive list 100% locked.

### 6. One-way fail-closed freeze switch and honest residual-risk disclosure

- **One-way fail-closed freeze switch:** Any agent, coordinator, verifier, or Referee is authorized and required to immediately freeze `docs/studies/autonomous-budget.json` (`"status": "active"` -> `"status": "frozen"`, appending `{"event": "freeze", "ref": "<incident>", "url": "https://github.com/..."}` to `"history"`) upon observing any single breach of this record. Once frozen, `./scripts/gate.sh` deterministically rejects any new `"standing_refereed_adr0011"` study authorization or `docs/studies/class-b/` entry. Only the human owner—citing an explicit public GitHub confirmation URL in `"owner_checkpoint_url"` and appending an `"owner_checkpoint_reset"` entry to `"history"`—may unfreeze `"status"` back to `"active"` or reset counters.
- **Honest residual risks (`"RESIDUAL_IRREDUCIBLE"` / process-audited — never claiming cryptographic unforgeability):**
  1. **Single-account shared-credential CODEOWNERS boundary (`"RESIDUAL_IRREDUCIBLE"`):** Because Acorn currently operates as a single-owner repository whose agents authenticate under the owner's account, GitHub's CODEOWNERS rule cannot cryptographically separate human-owner actions from same-account agent actions. Acorn bounds—rather than pretends to eliminate—this residual risk via: (a) stripping all Tier-4 paths from `"no_surface_fast_path"` so full `no-mistakes` LLM Review + LLM Verify always run; (b) mandatory immutable fresh-session Referee verdicts posted to GitHub via [docs/referee-prompt.md](../referee-prompt.md); (c) mandatory public GitHub URLs on Tier-4 confirmations, freezes, and counter resets; and (d) automated retrospective Tier-4 diff alarms across the portfolio (Fork 4).
  2. **Off-repository local file-drawer completeness (`"RESIDUAL_IRREDUCIBLE"` / process-audited):** No repository check can intercept commands run in a disposable scratch directory outside Git ([CONTRIBUTING.md](../../CONTRIBUTING.md#what-counts-as-a-run), [verification](../verification.md#review-protocol-and-the-rule-on-runs)). This residual risk is bounded by ex-ante tracking-issue manifests on `#19`/`#17`/`#18`/`#15`/`#170`, deterministic SHA-256 seed preimages, structurally independent *O*\_novel, `[c/2, 2c]` effective-quantity plateaus, immutable Referee audits, and the one-way freeze switch upon any discovered omission.
  3. **Companion portfolio alignment (Fork 4):** Cross-repo hardening (`rbeauchamp/no-mistakes` repair-round instruction injection, `rbeauchamp/agents` 8-criterion / 3-axis universal instructions, `rbeauchamp/hard-to-vary` `lean-intent` alignment, and `rbeauchamp/portfolio-swarm` retrospective Tier-4 diff alarms and budget monitors) proceeds in parallel companion pull requests without expanding Acorn's trusted base.

## Rejected alternatives

- **Keeping `ADR-0009`'s flat zero-parameter-promotion ban and synchronous per-study owner sign-off:** Rejected because it creates rubber-stamp latency on apples-to-apples Band-2 re-runs and stalls genuine causal-mechanism defaults without improving epistemic safety beyond the 7-gate Class-B protocol.
- **Opening an unbudgeted autonomous parameter-promotion or Band-2 hill-climbing loop:** Rejected because without cumulative caps, `[c/2, 2c]` effective-quantity plateaus, independent *O*\_novel, and immutable Referee checks, autonomous loops drift into Band-2 generator overfitting.
- **Preserving the autonomous "strictly tightening" carve-out on TCB and governance files:** Rejected because allowing proposing agents to judge whether their own governance/TCB edits are "strictly tightening" violates Proposer != Checker separation and non-self-modification.
- **Claiming cryptographic unforgeability from single-account CODEOWNERS:** Rejected under Acorn's honest-evidence standard; single-account shared-credential limits are documented transparently as `"RESIDUAL_IRREDUCIBLE"` and bounded by layered process and retrospective controls.

## Consequences, caller-route accounting, and freeze triggers

- **Consequences:** Referee-cleared Band-2 diagnostics and principled new causal-mechanism defaults advance at Tier-2 speed within hard cumulative circuit-breaker caps (`<= 2` Band-2 cycles, `<= 2` Class-B PRs / `<= 3` constants total between owner checkpoints), while Tier-4 governance, TCB, targets, findings, and study records gain deterministic `./scripts/gate.sh` checks, wildcard CODEOWNERS protection, and full `no-mistakes` LLM Verify coverage.
- **Caller-route derivation for changed guards:**
  - *Removing Tier-4 paths from `"no_surface_fast_path"` `"allow_paths"` (`.no-mistakes.yaml`):* Strictly tightens enforcement; every PR touching any stripped path (`MISSION.md`, `GOVERNANCE.md`, `SECURITY.md`, `CONTRIBUTING.md`, `CODE_OF_CONDUCT.md`, `docs/review-protocol.md`, `docs/prior-art-review.md`, `docs/referee-prompt.md`, `docs/adr/**`, `docs/studies/**`, `lean/AcornVerif/Targets/**`, `lean/AcornVerif/Landings*`, `lean/AcornVerif/Challenge*.lean`) is refused by the fast-path predicate and routed through full `no-mistakes` LLM Verify rather than skipped.
  - *Removing the autonomous "strictly tightening" TCB/governance carve-out (`CONTRIBUTING.md`):* Strictly tightens enforcement; every route editing a `.github/CODEOWNERS` path (outside emergency `"active" -> "frozen"` freezes and referee-cleared Tier-2 budget increments) now requires explicit human-owner confirmation at a public GitHub URL.
  - *Refining `ADR-0009` Decision 3 into the Three-Class Parameter Provenance Taxonomy:* Every runtime/learner/agent constant route (`packages/**`, `lean/Acorn/**`, `lean/Entry/**`, `lean/NativeApp/**`) is partitioned exhaustively into Class A (ex-ante derived / same-quantity `main` reuse / ex-ante logged canonical paper constant), Class B (new causal mechanism clearing all 7 fail-closed gates + deterministic `autonomous-budget.json` caps), or Class C (refused autonomously; Tier-4 human owner required).
  - *Refining Band-2 execution authorization (`"standing_refereed_adr0011"`):* Every Band-2 pre-registration route either obtains explicit human-owner authorization (`"authorized_YYYY-MM-DD"`) or satisfies all deterministic `AcornStudyAudit.check` invariants (`"status": "active"`, atomic `"band2_cycles"` increment `< 2`, orphan-study lock `<= 1` `"pre_registered"` study, deterministic disjoint SHA-256 seeds, `"stage2_isolation"`, `acceptance_standing: "none"`) plus immutable fresh-session Referee `"accept"` via [docs/referee-prompt.md](../referee-prompt.md).
- **Mandatory freeze triggers (any single observed breach trips `"status": "frozen"` immediately):**
  1. Any Band-1 `policy: forbid` violation, unauthorized in-checkout executable drive, or evaluation-derived theorem bound;
  2. Any file-drawer omission of off-repository candidate/comparator runs beyond 0/1-step shape checks or missing `Computations on the agent:` tracking-issue link;
  3. Any silent discarding/re-spawning of a Referee report (referee shopping) or failure to post a `"reject"` / `"revise"` verdict to GitHub;
  4. Any reuse of tracked `docs/studies/*/seeds.txt` or contamination with excluded ARC-AGI-3 / Microduck / `#71` assets;
  5. Any Class-C retuning, post-hoc paper-shopping, derivation laundering, or unverified `f64` surrogate smuggled as Class A or Class B;
  6. Any attempt to bypass circuit-breaker caps, the orphan-study lock, or Tier-4 non-self-modification without an explicit human-owner public GitHub confirmation URL.

## References

- [Tracking issue #606](https://github.com/rbeauchamp/acorn/issues/606)
- [Autonomous budget ledger](../studies/autonomous-budget.json)
- [Canonical adversarial referee prompt](../referee-prompt.md)
- [Study and budget gate tool](../../lean/AcornTools/Corpus/Studies.lean)
- [CODEOWNERS governance gate tool](../../lean/AcornTools/Corpus/Codeowners.lean)
- [ADR-0004: Intent-first formal specification at system contracts](0004-intent-first-formal-specification-method.md)
- [ADR-0007: Two-stage discovery certification, strict zero-run proofs, and three-band balance](0007-two-stage-discovery-and-zero-run-policy.md)
- [ADR-0009: Pre-bundled Band-2 autopsies, read-only unmodified Phase-0 comparators, and the no-parameter-promotion guard](0009-band-2-autopsy-and-read-only-phase-0-comparators.md)
- [ADR-0010: Retire the owners' log while keeping formal lean-intent checks](0010-retire-owners-log-and-keep-formal-intent-checks.md)
- [Review protocol](../review-protocol.md)
- [Mission admission](../mission-admission.md)
- [Verification](../verification.md)
- [AGENTS.md](../../AGENTS.md), [CONTRIBUTING.md](../../CONTRIBUTING.md), [.github/CODEOWNERS](../../.github/CODEOWNERS), and [.no-mistakes.yaml](../../.no-mistakes.yaml)
