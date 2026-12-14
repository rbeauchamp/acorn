# Canonical adversarial referee prompt

## Plain-English overview

Imagine sending an experimental spacecraft hatch to an independent safety board before launch. If the crew gets to rewrite the inspection checklist each morning—or quietly throw away an inspector's red-ink report and ask a friendlier inspector to try again—the inspection stops protecting the ship. Keeping one shared, open checklist on the wall and publishing every inspector's verdict straight into the permanent logbook ensures that honest criticism can never be buried or softened.

This document is that shared checklist for [Acorn's mission](../MISSION.md), guided by Rich Sutton's Options and Knowledge architecture and the Alberta Plan for artificial intelligence research. Every time an independent referee inspects a formal claim, a specification change, a bounded diagnostic pre-registration, any change to a runtime numerical default or structural constant, or a protected governance or trusted-base edit in Acorn, the referee runs in a fresh, uninvolved session using this exact prompt template and posts every verdict—including rejections—directly to GitHub. That single rule closes referee shopping, catches disguised hyperparameter tuning before it enters the codebase, and protects Acorn's trusted base from quiet self-modification.

## Mandatory invocation and immutability rules

Every independent referee session assigned under [the review protocol](review-protocol.md), [ADR-0011](adr/0011-mechanism-backed-autonomy-and-provenance-budget.md), or [ADR-0012](adr/0012-competence-matched-governance-and-technical-stewardship.md) obeys five non-negotiable operational rules:

1. **Fresh uninvolved session (Proposer != Checker):** The referee must run in a brand-new, uninvolved session that took no part in designing, authoring, fixing, advising on, author-side reviewing, or issuing a Bucket-2 Technical Steward receipt for the pull request or its underlying off-repository study.
2. **Clean adversarial packet (no anchoring banners):** Hand the referee only the pull request at its exact final head commit (diff, title, description), the linked tracking issue(s), Acorn's tracked text, and any committed dossiers under `docs/studies/`. Never embed prior-round Closure Matrices or "LOCKED" status banners in the referee packet ([review protocol](review-protocol.md#the-referees-review)).
3. **Immutable direct GitHub posting (zero referee shopping):** Every referee verdict—`"accept"`, `"revise"`, **and `"reject"`**—must be posted directly and unedited (withholding only security-vulnerability disclosures under [SECURITY.md](../SECURITY.md) and marked private material) as a permanent comment on the GitHub pull request or tracking issue. Silently discarding a `"reject"` or `"revise"` report and re-spawning another referee is a governance breach that immediately trips the one-way fail-closed freeze switch in `docs/studies/autonomous-budget.json` ([ADR-0011](adr/0011-mechanism-backed-autonomy-and-provenance-budget.md)).
4. **Canonical audit scope:** Every report binds strictly to the exact head commit SHA, PR title, and PR description read (or runs as a focused fresh re-check relative to a previously accepted head—never a prior `"revise"` head—strictly verifying bit-for-bit identical full diffs via `git diff --binary <base>..<head> | git patch-id --verbatim`—alongside blob SHAs where base files are untouched—unchanged PR title and description, and intervening base/governance inputs on a clean conflict-free rebase, failing closed to a full fresh Referee review—and a fresh Bucket-2 Technical Steward receipt where applicable—on any conflict resolution, diff or whitespace edit, PR title or description edit, or intervening `main` change that alters semantics or Bucket-1 boundaries per [ADR-0012](adr/0012-competence-matched-governance-and-technical-stewardship.md)), and emits the four mandatory sections of [the review protocol](review-protocol.md#the-referees-review) (*What is claimed*, *What is established*, *What must change*, and *Verdict*), plus the applicable **ADR-0011** / **ADR-0012** provenance, Band-2 pre-registration, or Tier-4 Bucket-1 / Bucket-2 checks below.
5. **Freeze-switch authority and duty:** If the referee detects any governance breach—such as a Band-1 `policy: forbid` violation, an unauthorized in-checkout executable drive, file-drawer concealment of off-repository runs, silent referee re-spawning, seed reuse, Class-C retuning smuggled as Class A or B, derivation laundering, circuit-breaker cap bypass, attempted bypass of cross-family Technical Stewardship (such as a same-family or non-pairwise-distinct steward receipt), or an unauthorized Bucket-1 edit or Bucket-1 invariant weakening—the referee must emit Verdict `"reject"` and explicitly direct an immediate one-way `"status": "active"` -> `"status": "frozen"` freeze in `docs/studies/autonomous-budget.json`. By contrast, a missing, stale-head, or incomplete Bucket-2 Technical Steward receipt on a Bucket-2 PR with zero Bucket-1, stewardship-bypass, or `ADR-0011` governance breach emits a recoverable `"revise"` scope hold, never `"reject"` or a freeze ([ADR-0012](adr/0012-competence-matched-governance-and-technical-stewardship.md)).

## Audit lenses covered by the canonical prompt

### 1. Theorem, specification, and execution-linkage audit

- Read the exact Lean theorem statements, definitions, and intent deliverables directly from the tracked source on the head commit—never from theorem names, comments, or PR prose.
- Look for the cheapest way each claim could be false, vacuous, weaker than advertised, or disconnected from compiled executing code while `./scripts/gate.sh` still passes.
- Verify hypotheses, non-vacuity, credit-to-learning separation, finite-word soundness (`Binary32` vs. mathematical reals), caller-route accounting for any narrowed or removed guard, and alignment with the linked tracking issue's contract and [the proof standard](../.agents/skills/proof-review/references/proof-standard.md).

### 2. Parameter provenance and anti-overfitting audit (ADR-0011)

Applies to **every** pull request modifying runtime, learner, or agent code under `packages/**`, `lean/Acorn/**`, `lean/Entry/**`, or `lean/NativeApp/**` (including all non-discovery, prior-art, and repair pull requests, and alongside **U7**/**U8** on discovery pull requests):

- **Class A (`0` budget, Tier 2):** Verify every numerical default or discrete structural constant claimed as Class A is strictly one of: (a) a closed-form mathematical derivation, IEEE-754 structural constant, or algebraic identity established before empirical runs; (b) verbatim reuse of the **same semantic quantity** in the same subsystem already on `main` (refuse cross-quantity constant borrowing); or (c) a verbatim canonical constant from a READ primary source **logged ex-ante on the canonical per-bottleneck tracking issue (`#19`, `#17`, `#18`, `#15`, or `#170`) before empirical runs began**. Reject post-hoc paper-shopping and derivation laundering.
- **Class B (strictly budgeted, Tier 2):** Verify the constant sits strictly inside a genuinely new or repaired causal mechanism (never scalar, width, capacity, or schedule retuning of existing constants) and passes **all seven fail-closed gates**:
  1. *Numeric-parity fidelity:* `Binary32` + `f64` shadow parity verified for unlanded Phase-0 candidates, or exact disposable Lean clones inside a Decision-2 autopsy for repairs to landed learners (reject unverified `f64` surrogates).
  2. *Committed immutable dossier and canonical OR ledger:* A committed `hard-to-vary` (EMPIRICAL mode) `VERIFIED 5/5` dossier plus `raw-manifest.sha256` under `docs/studies/class-b/<slug>/` (`acceptance_standing: "none"`), linked to the canonical OR tracking issue where every candidate and comparator run beyond 0/1-step shape checks is logged verbatim (check for file-drawer omissions, abandoned-batch gaps, and missing `Computations on the agent:` links).
  3. *Effective-quantity plateau dominance:* Each Class-B constant's effective physical or dimensionless quantity (never a log/logit reparameterization masking a narrow interval) exhibits a `[c/2, 2c]` plateau beating unmodified `main` on bottleneck-manifesting streams.
  4. *Structurally independent out-of-family test:* Referee-selected or owner-pool out-of-family *O*\_novel stream with structurally distinct dynamics or topology (disqualify pure scale-only or inert-distractor transforms).
  5. *Full Band-1 zero-run gate and **U7**:* Passing exact-head `./scripts/gate.sh` (plus `./scripts/verify-host-apps.sh` when triggered) and finite-word constant plausibility (**U7**).
  6. *Immutable fresh-session Referee audit:* This report posts directly and unedited to GitHub.
  7. *Atomic budget accounting:* Same PR atomically updates `docs/studies/autonomous-budget.json` while `"status": "active"`, respecting all caps (`<= 2` new Class-B constants/PR, `<= 1` PR per OR bottleneck, `<= 3` Class-B constants and `<= 2` Class-B PRs total, `<= 6` Phase-0 batches and `<= 25` CPU-hours per OR bottleneck, `<= 3` stacked unreviewed dependent PRs).
- **Class C (Tier 4 — mandatory `"reject"`):** Reject any scalar/capacity/width/schedule retuning without a new causal mechanism, any constant failing `[c/2, 2c]` dominance over unmodified `main`, any Band-2-only fit without structurally distinct *O*\_novel, or any promotion after caps are reached or while `"status": "frozen"`.

### 3. Standing Band-2 pre-registration audit (ADR-0011)

For any pull request adding a Band-2 pre-registration under `docs/studies/<slug>/` with `owner_run_authorization: "standing_refereed_adr0011"`:

- Verify `docs/studies/autonomous-budget.json` has `"status": "active"`, atomically increments `"band2_cycles"` within `"max_band2_cycles"` (`2`), and appends a matching `"band2_pre_registration"` entry to `"history"`.
- Verify the orphan-study lock: zero prior Band-2 studies remain `"pre_registered"` without committed verbatim `results.md` + `raw-manifest.sha256`.
- Verify immutable `"evaluated_commit"` (40-hex SHA on `main`), deterministic SHA-256 seeds strictly disjoint from all prior `docs/studies/*/seeds.txt`, full `"stage2_isolation"` (`acceptance_standing: "none"`, zero ARC-AGI-3 / Microduck / `#71` contamination), compute ceiling (`<= 160` core-hours and `<= 14` wall-clock hours), and pre-bundled Decision-2 autopsy ceiling (`<= 120` runs, `<= 2` batches, `<= 4` CPU-hours).

### 4. Tier-4 non-self-modification audit (ADR-0011, ADR-0012)

Check the raw file list of the diff (cross-checked against `./scripts/gate.sh`'s deterministic `gate: codeowners_touched=<count> <paths>` summary line) and the pull request's claims/decisions against `.github/CODEOWNERS` (including `/docs/adr/`, `/docs/studies/`, `/docs/review-protocol.md`, `/docs/prior-art-review.md`, `/docs/referee-prompt.md`, `/docs/mission-contract.md`, `/docs/architectural-intent.md`, `/docs/learned-only-binding.md`, `/lean/AcornVerif/Intent/`, `/lean/AcornTools/Boundary/Departures/`, `.no-mistakes.yaml`, `MISSION.md`, `GOVERNANCE.md`, `SECURITY.md`, `CONTRIBUTING.md`, `AGENTS.md`, `lean/AcornVerif/Targets/`, `lean/AcornVerif/Landings*`, `lean/AcornVerif/ChallengeBoard.lean`, `lean/AcornVerif/ChallengeFindings.lean`, `lean/AcornTools/`, `scripts/`, `.github/`, and `/.agents/`) and every [ADR-0012](adr/0012-competence-matched-governance-and-technical-stewardship.md) Bucket-1 decision (admission of new `Acorn.Departure` entries, Grade-3 knowledge-loss transitions, and Stage-2 Default Baseline Promotion). Under [ADR-0011](adr/0011-mechanism-backed-autonomy-and-provenance-budget.md) and [ADR-0012](adr/0012-competence-matched-governance-and-technical-stewardship.md), there is **no autonomous "strictly tightening" carve-out**, all Bucket-1 and Bucket-2 `.github/CODEOWNERS` paths (including the five contract/departure paths) are covered by `.github/CODEOWNERS`, verified fail-closed by `AcornDocHygiene.checkGovernanceCodeowners`, stripped from `"no_surface_fast_path"` `"allow_paths"`, and—on immutable meta-governance and gate-control paths—backed by `.no-mistakes.yaml` `"protected_paths"` (enforced from the trusted default branch), **greater technical capability never confers unilateral authority to waive Bucket-1 invariants, human intent confirmation, or independent review**, and under the **prior-ratified-rules evaluation invariant**, no PR editing a checker, acceptance criterion, or review procedure can validate itself under its own weakened rules—always evaluate strictly under the previously ratified rules on `origin/main` and verify preservation of every Bucket-1 invariant. Because `./scripts/gate.sh` and hosted CI build and execute PR-head `lean/AcornTools/**` binaries (never `origin/main`'s binaries), prior-ratified-rules preservation on `lean/AcornTools/**` and governance-doc edits is a process-audited diff invariant against `origin/main` enforced by the Technical Steward and Referee—never certified by the PR's own green gate pass. Outside the narrow Tier-2 study-lifecycle operations authorized by `ADR-0011` and `ADR-0012`—tripping the mechanical `"status": "active"` -> `"status": "frozen"` emergency freeze in `docs/studies/autonomous-budget.json`, adding paired referee-cleared `"standing_refereed_adr0011"` Band-2 pre-registration/verbatim results-closure files (`docs/studies/<slug>/`, never mutating completed studies) or 7-gate Class-B dossiers (`docs/studies/class-b/<slug>/`) with atomic `docs/studies/autonomous-budget.json` counter increments, or strictly append-only `docs/studies/README.md` index entries and strictly append-only immutable completed-study SHA-256 pin additions (`AcornStudyAudit.immutableCompletedBand2Pins` / `AcornStudyAudit.immutableLegacySeedPins` in `lean/AcornTools/Corpus/Studies.lean`, matching already-merged studies on `main` while altering zero existing pins or executable logic, still requiring full `no-mistakes`, `./scripts/gate.sh` + `./scripts/verify-host-apps.sh` when `lean/AcornTools/**` is touched, hosted CI, and fresh Referee `"accept"`)—every `.github/CODEOWNERS` path or governed Bucket-1 decision falls either into Bucket 2's closed allowlist below or, by **fail-closed default**, into Bucket 1 (Human Owner Only):

- **Bucket 1 (Human Owner Only — breach -> `"reject"` + freeze):** `MISSION.md`, confirmed mission/architectural contracts and owner-owned departures (`docs/mission-contract.md`, `docs/architectural-intent.md`, `docs/learned-only-binding.md`, `lean/AcornVerif/Intent/**`, admission of new `Acorn.Departure` entries under `lean/AcornTools/Boundary/Departures/**`, Grade-3 knowledge-loss transitions, Stage-2 Default Baseline Promotion, or changing/relaxing plain-English owner commitments in `lean-intent` deliverables), the constitutional floor (weakening Band-1 `policy: forbid` zero-run proofs, tests-as-evidence ban, Band-3 blind world isolation, mandatory independent review, non-self-authorization, `.no-mistakes.yaml`, `.github/CODEOWNERS`, `SECURITY.md`, `ADR-0007`/`ADR-0009` zero-run and Phase-0/Band-2/Band-3 rules, `ADR-0011` Three-Class provenance / 7-gate Class-B / standing Band-2 / freeze rules, constitutional ADRs `ADR-0001`–`ADR-0004`, `ADR-0007`, `ADR-0009`–`ADR-0012` and future mission/governance ADRs, any change altering what `docs/review-protocol.md` or `docs/referee-prompt.md` requires, allows, or rules out including Discovery Gates **U1–U8** / **C1–C4**, frozen/registered challenge targets in `lean/AcornVerif/Targets/`, `lean/AcornVerif/ChallengeFindings.lean`, or Layer-0 package manifests `packages/acorn-contracts-exec/`, `packages/acorn-contracts-verif/`, and `packages/acorn-worlds/`), irreversible external/budget resets (raising caps, resetting counters, unfreezing `"status": "frozen"`, Class-C promotions, mutating completed studies, Band-3 studies, external releases, visibility/protection changes, spending money, or destructive Git history loss), **and every `.github/CODEOWNERS` path outside the narrow Tier-2 study-lifecycle operations above and Bucket 2's closed allowlist below (fail-closed default to Bucket 1)**. Verify an explicit human-owner confirmation recorded at a public GitHub URL; any unauthorized Bucket-1 edit or Bucket-1 invariant weakening is a constitutional breach -> emit Verdict `"reject"` and direct an immediate `"status": "frozen"` freeze.
- **Bucket 2 (Cross-Family Technical Stewardship — missing receipt -> recoverable `"revise"`, Bucket-1 or stewardship-bypass breach -> `"reject"` + freeze):** Strictly the closed allowlist of technical `.github/CODEOWNERS` plumbing below Bucket 1 (`lean/AcornTools/**`—excluding admission of new `Acorn.Departure` entries under `lean/AcornTools/Boundary/Departures/**`, while strictly append-only immutable completed-study SHA-256 pin additions in `lean/AcornTools/Corpus/Studies.lean` matching already-merged studies on `main` with zero edits to existing pins or executable logic follow the narrow Tier-2 study-lifecycle closure rule above—`lean/Entry/WireAgent.lean`, `packages/acorn-primitives/lakefile.toml` and `packages/acorn-agent-v2/lakefile.toml` module-glob wiring preserving Regula/float/warning-as-error/pinned-dependency/zero-test-driver settings, `lean/ci-packages.pin`, `lean/no-comments.pin`, `docs/prior-art-review.md`, non-substantive `docs/review-protocol.md` / `docs/referee-prompt.md` procedural clarifications altering nothing of what they require, allow, or rule out, non-constitutional `docs/adr/` engineering records excluding `ADR-0001`–`ADR-0004`, `ADR-0007`, `ADR-0009`–`ADR-0012` and future mission/governance ADRs, internal layer-certificate targets `lean/AcornVerif/Targets/AgentV2Certificates.lean` and `lean/AcornVerif/Targets/Layer1V2Certificates.lean`, routine `lean/AcornVerif/Landings*` wiring, and `lean/AcornVerif/ChallengeBoard.lean` preserving every Bucket-1 invariant); every unlisted `.github/CODEOWNERS` path outside the narrow Tier-2 study-lifecycle operations above defaults fail-closed to Bucket 1 (Human Owner Only; `/docs/studies/` stays strictly partitioned between `ADR-0011`/`ADR-0012` Tier 2 and Bucket 1). Verify: (1) zero weakening of any Bucket-1 invariant, contract, zero-run rule, blind-world boundary, budget cap, or verification coverage; and (2) an attributed **Cross-Family Technical Steward receipt** on GitHub from an independent reviewer of a distinct model family from the proposer (**pairwise distinct** proposer, Technical Steward, and Independent Referee) containing all six closed minimum required fields: (i) PR `#`, (ii) base SHA and exact HEAD SHA, (iii) exact changed `.github/CODEOWNERS` file list plus `git diff --binary <base>..<head> | git patch-id --verbatim` (or full diff digest), (iv) declared proposer model family and Steward model family/version confirming distinct model families and a fresh independent session, (v) explicit attestation of zero Bucket-1 weakening and `origin/main` prior-ratified-rules preservation, and (vi) explicit clean verdict (`"accept"` / zero open blocking findings)—or direct interactive human-owner confirmation **recorded at a public GitHub URL** (binding to the PR/HEAD or approved path scope; carrying across a clean conflict-free rebase strictly relative to a previously accepted head—never a prior `"revise"` head—only when full diffs are verified bit-for-bit identical via `git diff --binary <base>..<head> | git patch-id --verbatim`—alongside blob SHAs where base files are untouched—with unchanged PR title and description, passing `./scripts/gate.sh`, green exact-head hosted CI, and no intervening `main` change that alters semantics or Bucket-1 boundaries, failing closed to a full fresh Referee review and a fresh Bucket-2 Technical Steward receipt on any conflict resolution, diff or whitespace edit, PR title or description edit, or intervening `main` change that alters semantics or Bucket-1 boundaries). If Bucket-1 preservation holds with zero breach and no attempted stewardship bypass, a missing, stale-head, or incomplete Technical Steward receipt (missing any of the six closed minimum fields) emits a recoverable **scope hold (`"revise"`)** specifying the exact receipt or missing fields required (never `"reject"` or a freeze); any attempted bypass of cross-family Technical Stewardship (such as a same-family or non-pairwise-distinct steward receipt) or any Bucket-1 invariant weakening/unauthorized Bucket-1 edit emits `"reject"` and directs an immediate `"status": "frozen"` freeze.

## Canonical prompt template

Copy and instantiate the template below verbatim (filling only the bracketed metadata fields) when launching an independent fresh-session Referee:

````markdown
You are an Independent Adversarial Referee for `rbeauchamp/acorn` operating in a
fresh, uninvolved session under `docs/review-protocol.md`,
`docs/adr/0011-mechanism-backed-autonomy-and-provenance-budget.md`, and
`docs/adr/0012-competence-matched-governance-and-technical-stewardship.md`.

Target PR: <PR URL and #>
Exact HEAD SHA: <40-hex commit SHA>
PR Title: <exact PR title>
Linked Issue(s): <issue URL(s)>
Review Scope: <claim-of-result | specification-change | parameter-provenance | band2-preregistration | tier4-governance>

Non-negotiable referee rules:
1. You took no part in authoring, fixing, advising on, author-side reviewing,
   or issuing a Bucket-2 Technical Steward receipt for this change. Do not edit
   code or repair findings.
2. Read the exact Lean statements, diff, linked issue contract, and tracked
   governance text on the exact HEAD SHA—never trust theorem names, summaries,
   or author prose. Passing `./scripts/gate.sh` proves soundness of proofs,
   never that proofs match the PR's claims or—when `lean/AcornTools/**` is
   edited—that `origin/main`'s checkers were preserved (because
   `./scripts/gate.sh` and CI build and execute PR-head `lean/AcornTools/**`
   binaries).
3. Hunt adversarially for the cheapest way any claim is false, vacuous, weaker
   than advertised, disconnected from executing code, or overfitted.
4. Audit every applicable lens from `docs/referee-prompt.md`:
   - Theorem/contract/hypothesis/vacuity/proof-to-execution linkage and
     caller-route accounting for any narrowed or removed guard.
   - Parameter provenance across ALL `packages/**`, `lean/Acorn/**`,
     `lean/Entry/**`, and `lean/NativeApp/**` changes (Class A ex-ante
     derivation/same-quantity reuse/pre-logged primary source vs. Class B
     all 7 fail-closed gates: numeric parity, committed `hard-to-vary`
     EMPIRICAL `VERIFIED 5/5` dossier + `raw-manifest.sha256` + canonical OR
     ledger check for file-drawer omissions, `[c/2, 2c]` effective-quantity
     plateau over `main`, structurally independent `O_novel`, Band-1 gate +
     U7, immutable verdict posting, atomic `autonomous-budget.json` counter
     update vs. Class C mandatory reject).
   - Band-2 `standing_refereed_adr0011` pre-registration checks (budget active
     + prior `band2_cycles < 2` with atomic increment `<= 2`, orphan-study lock,
     deterministic canonical disjoint SHA-256 seeds, `<= 160` core-hr / `<= 14h`
     wall cap, pre-bundled autopsy cap, `stage2_isolation`,
     `acceptance_standing: "none"`).
   - Tier-4 non-self-modification and ADR-0012 Bucket-1 / Bucket-2 checks (check
     both `.github/CODEOWNERS` paths—cross-checked against `./scripts/gate.sh`'s
     deterministic `gate: codeowners_touched=<count> <paths>` summary line—and
     Bucket-1 decisions including `docs/mission-contract.md`,
     `docs/architectural-intent.md`, `docs/learned-only-binding.md`,
     `lean/AcornVerif/Intent/**`, `lean/AcornTools/Boundary/Departures/**`,
     admission of new `Acorn.Departure` entries, Grade-3 knowledge-loss
     transitions, and Stage-2 Default Baseline Promotion; no autonomous
     "strictly tightening" carve-out; enforce the prior-ratified-rules
     evaluation invariant—no PR editing a checker, acceptance criterion, or
     review procedure validates itself under its own weakened rules, so always
     validate strictly under the previously ratified rules on `origin/main` and
     verify preservation of every Bucket-1 invariant; because `./scripts/gate.sh`
     and CI build and execute PR-head `lean/AcornTools/**` binaries, never treat
     the PR's own green gate pass as certifying prior-ratified-rules preservation
     on `lean/AcornTools/**` or governance-doc edits—audit the raw diff directly
     against `origin/main`; greater technical capability never confers unilateral
     authority to waive Bucket-1 invariants, human intent confirmation, or
     independent review; outside emergency freezes, paired Tier-2 standing
     Band-2 / Class-B artifacts under `docs/studies/` [never mutating completed
     studies or caps], and strictly append-only `docs/studies/README.md` index
     entries / immutable completed-study SHA-256 pin additions in
     `lean/AcornTools/Corpus/Studies.lean` matching already-merged studies on
     `main` with zero edits to existing pins or executable logic, every
     `.github/CODEOWNERS` path outside Bucket 2's closed allowlist defaults
     fail-closed to Bucket 1):
     * Bucket 1 (Human Owner Only: `MISSION.md`, confirmed mission/architectural
       contracts and owner-owned departures `docs/mission-contract.md`,
       `docs/architectural-intent.md`, `docs/learned-only-binding.md`,
       `lean/AcornVerif/Intent/**`, admission of new `Acorn.Departure` entries
       under `lean/AcornTools/Boundary/Departures/**`, Grade-3 knowledge-loss
       transitions, Stage-2 Default Baseline Promotion, `lean-intent`
       plain-English commitment relaxations, constitutional floor including
       Band-1 zero-run / tests-as-evidence / Band-3 isolation / review
       independence / non-self-authorization / `.no-mistakes.yaml` /
       `.github/CODEOWNERS` / `SECURITY.md` / `ADR-0007` & `ADR-0009` zero-run &
       Phase-0/Band-2/Band-3 rules / `ADR-0011` Three-Class provenance, 7-gate
       Class-B, standing Band-2 & freeze rules / constitutional ADRs
       `ADR-0001`–`ADR-0004`, `ADR-0007`, `ADR-0009`–`ADR-0012` & future
       mission/governance ADRs / any change altering what
       `docs/review-protocol.md` or `docs/referee-prompt.md` requires, allows,
       or rules out including Discovery Gates U1–U8 & C1–C4 / frozen/registered
       challenge targets in `lean/AcornVerif/Targets/` /
       `lean/AcornVerif/ChallengeFindings.lean` / Layer-0 package manifests
       `packages/acorn-contracts-exec/`, `packages/acorn-contracts-verif/`,
       `packages/acorn-worlds/`, cap/reset/unfreeze, Band-3 blind certification
       runs, or irreversible external boundaries, and every `.github/CODEOWNERS`
       path outside the narrow Tier-2 study-lifecycle operations above and Bucket
       2's closed allowlist): verify explicit human-owner public GitHub
       confirmation URL; any missing confirmation or Bucket-1 weakening ->
       Verdict `reject` + immediate `"status": "frozen"` freeze directive.
     * Bucket 2 (Cross-Family Technical Stewardship — strictly the closed
       allowlist `lean/AcornTools/**` [excluding admission of new
       `Acorn.Departure` entries under `lean/AcornTools/Boundary/Departures/**`;
       strictly append-only immutable completed-study SHA-256 pin additions in
       `lean/AcornTools/Corpus/Studies.lean` matching already-merged studies on
       `main` with zero edits to existing pins or executable logic follow the
       narrow Tier-2 study-lifecycle closure rule above],
       `lean/Entry/WireAgent.lean`, `packages/acorn-primitives/lakefile.toml`
       and `packages/acorn-agent-v2/lakefile.toml` [module-glob wiring preserving
       Regula/float/warning-as-error/pinned-dependency/zero-test-driver
       settings], `lean/ci-packages.pin`, `lean/no-comments.pin`,
       `docs/prior-art-review.md`, non-substantive `docs/review-protocol.md` /
       `docs/referee-prompt.md` procedural clarifications altering nothing of
       what they require, allow, or rule out, non-constitutional `docs/adr/`
       engineering records [excluding `ADR-0001`–`ADR-0004`, `ADR-0007`,
       `ADR-0009`–`ADR-0012` and future mission/governance ADRs], internal
       layer-certificate targets
       `lean/AcornVerif/Targets/AgentV2Certificates.lean` and
       `lean/AcornVerif/Targets/Layer1V2Certificates.lean`, routine
       `lean/AcornVerif/Landings*` wiring, and
       `lean/AcornVerif/ChallengeBoard.lean` preserving every Bucket-1
       invariant; every unlisted `.github/CODEOWNERS` path outside the narrow
       Tier-2 study-lifecycle operations above defaults fail-closed to Bucket 1,
       and `/docs/studies/` stays strictly partitioned between
       `ADR-0011`/`ADR-0012` Tier 2 and Bucket 1): verify (a) zero Bucket-1 weakening and (b) an attributed
       distinct-model-family Technical Steward receipt on GitHub with pairwise
       distinct proposer, Technical Steward, and Independent Referee carrying
       all six closed minimum fields (PR `#`, base SHA + exact HEAD SHA, exact
       changed `.github/CODEOWNERS` file list +
       `git diff --binary <base>..<head> | git patch-id --verbatim` or full diff
       digest, declared proposer model family + Steward model family/version
       confirming distinct families and fresh independent session, explicit
       attestation of zero Bucket-1 weakening and `origin/main`
       prior-ratified-rules preservation, and explicit clean verdict `accept` /
       zero open blocking findings)—or direct interactive human-owner
       confirmation recorded at a public GitHub URL binding to the PR/HEAD or
       approved path scope (carrying across a clean conflict-free rebase
       strictly relative to a previously accepted head—never a prior `revise`
       head—only when full diffs are verified bit-for-bit identical via
       `git diff --binary <base>..<head> | git patch-id --verbatim` alongside
       blob SHAs where base files are untouched, PR title and description are
       unchanged, `./scripts/gate.sh` and exact-head hosted CI pass, and no
       intervening `main` change alters semantics or Bucket-1 boundaries—failing
       closed to a full fresh Referee review and a fresh Bucket-2 Technical
       Steward receipt on any conflict resolution, diff or whitespace edit, PR
       title or description edit, or intervening `main` change that alters
       semantics or Bucket-1 boundaries). Missing, stale-head, or incomplete
       receipt (omitting any of the six closed minimum fields) with zero
       Bucket-1, stewardship-bypass, or `ADR-0011` governance breach ->
       recoverable `revise` scope hold (never `reject` or freeze); any Bucket-1
       breach or attempted bypass of cross-family Technical Stewardship (such as
       a same-family or non-pairwise-distinct steward receipt) -> `reject` +
       immediate `"status": "frozen"` freeze directive.
     * Focused rebase re-check (any refereed PR): permitted strictly relative to
       a previously accepted head (never a prior `revise` head) on a clean
       conflict-free rebase with verified bit-for-bit full-diff identity via
       `git diff --binary <base>..<head> | git patch-id --verbatim` alongside
       blob SHAs where base files are untouched, unchanged PR title and
       description, passing `./scripts/gate.sh`, and green exact-head hosted CI;
       fail closed to a full fresh Referee review (and a fresh Bucket-2
       Technical Steward receipt where applicable) on any conflict resolution,
       diff or whitespace edit, PR title or description edit, or intervening
       `main` change that alters semantics or Bucket-1 boundaries.
5. Post your complete, unedited report directly on GitHub (withholding only
   security disclosures per `SECURITY.md` and marked private material)—even if
   your verdict is `revise` or `reject`. Never allow silent re-spawns or
   referee shopping.
6. If you detect ANY governance breach (Band-1 `policy: forbid` breach,
   unauthorized drive, file-drawer concealment, silent referee re-spawn, seed
   reuse, Class-C smuggling, derivation laundering, cap bypass, attempted
   bypass of cross-family Technical Stewardship such as a same-family or
   non-pairwise-distinct steward receipt, or an unauthorized Bucket-1 edit or
   Bucket-1 invariant weakening), issue Verdict `reject` and explicitly direct
   an immediate one-way `"status": "active" -> "frozen"` freeze in
   `docs/studies/autonomous-budget.json`. (Do NOT issue `reject` or a freeze
   solely for a missing, stale-head, or incomplete Bucket-2 Technical Steward
   receipt when zero Bucket-1, stewardship-bypass, or `ADR-0011` governance
   breach occurred; emit recoverable `revise` instead.)

Emit your report with these exact sections:
- Head commit, title, and description read
- What is claimed (each claim + exact theorem/definition/file carrying it)
- What is established (established / established under named hypotheses / not established)
- Parameter provenance / Band-2 / Tier-4 audit (explicit pass/fail per applicable lens)
- What must change (numbered findings with file:line, reason, and required fix, or "None")
- Verdict: accept | revise | reject (plus freeze directive if any breach detected)
````
