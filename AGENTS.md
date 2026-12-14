# Working on Acorn

[MISSION.md](MISSION.md) states Acorn's mission. The Alberta Plan and the Options
and Knowledge (OaK) architecture guide its work on continual learning and
planning in Lean. Every guide under `docs/` owns one clear topic, indexed in the
single-source [documentation map](README.md#documentation-map):
[design](docs/design.md) owns implementation coverage;
[prior-art review](docs/prior-art-review.md) owns technical admission and default
qualification; [learned-only binding](docs/learned-only-binding.md) owns departures;
[verification](docs/verification.md) owns gates, Regula, and
[decision contracts](docs/verification.md#decision-contracts);
[viewer specification](docs/viewer-ux.md) owns live-viewer UX and
[viewer ownership boundaries](docs/viewer-ux.md#viewer-ownership-boundaries);
[architectural intent](docs/architectural-intent.md) and
[architectural foundation](docs/architecture-foundation.md) own the modular 4-layer
federated and always-on live-upgrade target architecture;
[mission admission](docs/mission-admission.md) owns value-stream work tiers and
the five mission-solvency red lines; and [docs/adr/](docs/adr/README.md) owns
durable architectural and contract decision records.
Core calls select an explicit research profile. The prior-art register records
current qualification decisions.

Describe implemented behavior, proof hypotheses and research questions directly;
use citations for attribution and concrete results for claims. Omit affiliation
disclaimers and repeated assurances about what the project is not. Write the
README and public docs for a first-time reader: open every guide and ADR with a
warm, jargon-free plain-English overview connected to [MISSION.md](MISSION.md),
OaK, and the Alberta Plan before layering into technical specifications, and
define project terms such as research profile in plain English before relying on
them.

## Correct by construction

An ounce of math is worth a pound of computation. Identify semantics, state
invariants, hypotheses and implementation linkage before choosing work.
Prefer types making illegal states unrepresentable, derivation, exhaustive
compiler checks over closed types, universal proofs, then derived guards.
Enumerate every construction, deserialization (including checkpoint load), update
(including reset and retirement) and entry-point boundary; enforce the invariant
at each. Bounding an output alone does not bound stored state. Before removing
or narrowing any guard or refusal, derive every caller route that can reach the
guarded point through the owning system (callers, configuration fields, commands
and entry points, never only motivating examples) and state in the pull request
what happens on each route: refused by another contract, moved outside the
published contract with its consequence stated publicly, or fixed in the same
change. A caller precondition is insufficient if breaching it needs no attacker
and yields a wrong result under exit status 0.

Proofs must concern the executed definitions or a checked correspondence.
Distinguish finite-word arithmetic from mathematical integers, rationals and reals.
State concurrency, serialization, native, compiler and OS assumptions explicitly.
No custom axiom, sorry, unsafe/partial application definition, panic or unchecked
native replacement enters governed code. Reviewed tooling and the narrow C file-sync
primitive are explicit trust boundaries.

There are no scenario tests, and tests remain forbidden as correctness evidence
for Acorn pull requests, merge gates and proof claims. Counterexamples diagnose
missing invariants or contracts; close the whole defect class with a gate or
proof covering every instance, not only those found. Prefer structural/analytic proofs to
reflection. Before certified re-execution, estimate initial and recurring proof
cost beside the proposed observation and obtain an owner decision if it does
not cost clearly less. Difficulty proving a property does not make it empirical.

Mathematics comes first. Strict zero-run discipline governs Acorn pull requests,
merge gates and proof claims: a run of the agent, a study or any other evaluation
taken as an answer is the last resort, whatever its name: a measurement, a smoke
test or a diagnostic that only chooses a direction. What deterministic code does
at a fixed seed is a mathematical question. Before proposing a run, state the
question and why derivation or proof cannot answer it effectively and
efficiently, with the cost of each, and obtain the owner's authorization.
Stepping the agent or one of its learners over a sequence of percepts by any
means, whether the binary, evaluation inside Lean or a re-implementation in any
language, is a run. Proof search is computing a value that a theorem in the
pull request then checks, and nothing else is.
[What counts as a run](CONTRIBUTING.md#what-counts-as-a-run) gives the cases
and what every pull request lists of the computations made on the agent.
No step of work on a change starts a program that steps the agent or one of its
learners over percepts, whatever the step is for, unless the owner's
authorization for that run is stated in the change's intent;
[running a program](CONTRIBUTING.md#running-a-program) says where the
invocations that may be driven without that authorization are listed, and where
to read which files that such a run produced no step opens. Pre-formalization
feasibility checks of a new candidate discovery algorithm belong exclusively to
the disposable [Phase-0 exploratory falsification sandbox](CONTRIBUTING.md#phase-0-exploratory-falsification-sandbox)
strictly outside the repository, explicitly labeled as a falsification diagnostic
and never used as correctness or acceptance evidence. Per [ADR-0009](docs/adr/0009-band-2-autopsy-and-read-only-phase-0-comparators.md)
and [ADR-0011](docs/adr/0011-mechanism-backed-autonomy-and-provenance-budget.md),
off-repository Phase-0 sandboxes for unlanded candidates have standing
authorization strictly to invoke unmodified `main` `wire-agent` (exact immutable
commit SHA) as a read-only comparator under the closed positive stream allowlist
on fresh seeds strictly disjoint from every tracked `docs/studies/*/seeds.txt`,
prospective Band-2 protocols declaring the clause pre-bundle one bounded
post-run `hard-to-vary` autopsy budget (`<= 120` runs, `<= 2` batches, `<= 4`
CPU-hours, disjoint seeds, unconditional tracking-issue logging; pre-`ADR-0009`
completed studies still require explicit owner autopsy authorization) and may
execute under bounded referee-cleared standing authorization
(`"standing_refereed_adr0011"`) while `docs/studies/autonomous-budget.json` is
`"status": "active"` within its cumulative caps and orphan-study lock, every
runtime/learner/agent constant across `packages/**`, `lean/Acorn/**`,
`lean/Entry/**`, and `lean/NativeApp/**` (including all non-discovery PRs) obeys
the hardened Three-Class Parameter Provenance Taxonomy (Class A ex-ante
derivation / same-quantity `main` reuse / ex-ante logged canonical paper
constant on `#19`/`#17`/`#18`/`#15`/`#170`; strictly budgeted 7-gate Class B with
committed `docs/studies/class-b/<slug>/` dossiers and atomic
`docs/studies/autonomous-budget.json` increments; permanently blocked Class C
scalar retuning), any downstream pull request informed by off-repository runs
must link the canonical tracking-issue batch manifest(s) and verbatim logged
outcomes on `Computations on the agent:`, and any single governance breach
immediately trips the one-way `"status": "active"` -> `"status": "frozen"`
freeze switch; Band-1 proof authoring, pull-request preparation, and all
`no-mistakes` review, verification, and repair steps remain strictly bound by
zero-run and `.no-mistakes.yaml`'s closed drive list.

The habit of evaluation returns through specifications. When a specification
seems to need a run to check it, treat that first as a defect in the
specification and restate it as what the algorithm must maintain, as
[proof-shaped specifications](CONTRIBUTING.md#proof-shaped-specifications) says.

- Measure only irreducibly empirical claims with explicit scope, budget,
  uncertainty and prospective decision criteria.
- Label an unresolved empirical quantity, including a gap between prediction and
  observation, UNKNOWN with the reason deduction cannot settle it. Report
  measurements as observed with their run and configuration, and estimates as
  estimates, not bounds.
- Follow [scientific evidence guidance](CONTRIBUTING.md#scientific-evidence) for
  protocols and recordkeeping.
- A digest is a mutation detector, not correctness or scientific evidence.
- Do not rerun learning or promote defaults during ordinary engineering.
- Preserve original observations separately from presentations.

## Learned-only and research admission

Every hand-authored action-path bias requires its actual departure declaration,
except as [learned-only binding](docs/learned-only-binding.md) says of a state
mechanism submitted under the frame of a learned-state result.
Review checks each provenance declaration against the producing code. Source and
compiled ownership enforce the learned/host/handcrafted boundary and explicit
composition roots. The viewer observes telemetry and sends lifecycle stop only;
it cannot alter learning decisions.

Verify citations against the actual source before adding them. Paper-based code
and proofs must identify author, work, venue/year and exact equation, section or
theorem in Acorn's documentation (`docs/prior-art-review.md`, `docs/design.md`,
and `docs/verification.md`, all checked by `corpus-audit` via `AcornCorpus.prose`),
rather than adding comments in Lean files. Reproduce derivations
and explain material adaptations, their rationale, semantic consequences and
composition compatibility there. Fix defects found in prior art, with a characterization theorem or identity and
present-tense explanation. Do not replicate a known error for fidelity.
Implementing, repairing, proving, or routinely wiring a published algorithm is
prior-art work and is never called or counted as a [discovery](docs/roadmap.md#glossary);
pure impossibility or obstruction proofs sit outside discovery as Interim Theory /
Obstruction Results; [prior art and discovery](docs/prior-art-review.md#prior-art-and-discovery)
states the unified executable-advance definition (Component vs. Compositional /
Whole-Agent scope, universal zero-UNREAD clearance, and Two-Stage Discovery
Certification) and how work between them is judged.

Technical admission requires soundness, fit to the continuing setting, semantic
compatibility/nondegeneracy, affordable work/storage and sufficient specification.
Promotion requires separate prospective evidence and an explicit decision. Keep
negative and inconclusive evidence honest; exclusion is not a positive result.

Before any new discovery candidate enters multi-round blind refereeing or more
than 500 lines of Lean—and before any discovery pull request may pass **U8**—it
must clear a pre-registered, disposable
[Phase-0 exploratory falsification sandbox](CONTRIBUTING.md#phase-0-exploratory-falsification-sandbox)
strictly outside the repository and obtain an owner-recorded Phase-0 clearance
(explicitly labeled as a falsification diagnostic and never correctness or
acceptance evidence), checking (a) wall-clock and sample-efficiency plausibility
at target scale M = 4,096 (input/feature/state-bank width, never total parameter
count), (b) numeric sanity (`Binary32` or exact fixed-width integer/fixed-point
arithmetic, or owner-approved Binary64, paired with an `f64` shadow run), (c)
non-collapse across realistic non-stationary continual-learning streams beyond a
bespoke synthetic world, and (d) equal-budget compositional double-ablation
dominance and target-seam fidelity (mandatory whenever Compositional /
Whole-Agent Scope triggers). Sequence lean-intent Step 3 (independent blind
formalization) after algorithm viability and owner confirmation. Blind referees
judge discovery pull requests under the two-referee operational rubric in
[A claim of discovery](docs/review-protocol.md#a-claim-of-discovery) (Universal
Gates **U1–U8** plus additive **C1–C4** when triggered, zero-UNREAD clearance,
and no post-round-3 accepted-risk waiver); never embed prior-round Closure
Matrices or "LOCKED" banners inside manuscripts sent to blind referees. Stage-1
PR merge certifies **Candidate (Formal) Discovery** without overwriting the
default baseline; Stage-2 **Validated Discovery** and Default Promotion rely on
separate post-merge blind measured runs under Acorn's public-protocol /
blind-worlds certification boundary.

### Mission value-stream admission

Before opening an issue, branch, or pull request, classify the work under
[mission admission](docs/mission-admission.md) into `tier:1-mission` (direct
mission closure—next-generation `acorn-agent v2`, Phase-0-cleared discoveries,
executable contracts, and Frame 2; steady-state target `>= 60%`),
`tier:2-multiplier` (time-boxed quantified-ROI CI/tooling speedups, security,
or gate integrity with an explicit exit criterion; steady-state `<= 25%` unless
under an owner-approved sprint), or `tier:3-auxiliary` (viewer, Microduck,
frozen v0 / archived Rung-1 surfaces, non-blocking docs, or cosmetic refactors;
`0%` autonomous spend, explicit owner direction only) and verify all five hard
red lines (zero net unwired leaf growth in hot default build targets, zero
unauthorized frozen v0 or withdrawn Rung-1 expansion, zero hot-gate re-coupling
or unexplained Mathlib/CI regression, Phase-0 clearance and blind read-back
before formalization, and closure-first priority with active non-security WIP
capped at `<= 6`).

## Review and delivery

Use the shipped proof-review standard and acorn-pr-review for review-and-fix.
For that review, which the author runs, one independent reviewer is the
default; add a specialist only for a concrete uncertainty. It does not decide
when work is complete and discharges no review that Acorn requires. The
[review protocol](docs/review-protocol.md) does, for every author:
every pull request requires an independent review, chosen by what it claims or
changes and by whether it passed the maintainers' validation pipeline, never by
who wrote it. A pull request that claims a result, changes a specification, introduces or
modifies any runtime, learner, or agent numerical default or structural
constant under `packages/**`, `lean/Acorn/**`, `lean/Entry/**`, or
`lean/NativeApp/**`, introduces a `"standing_refereed_adr0011"` Band-2
pre-registration, or touches any Tier-4 `.github/CODEOWNERS` path or any
[ADR-0012](docs/adr/0012-competence-matched-governance-and-technical-stewardship.md)
Bucket-1 path or decision (including `docs/mission-contract.md`,
`docs/architectural-intent.md`, `docs/learned-only-binding.md`,
`lean/AcornVerif/Intent/**`, `lean/AcornTools/Boundary/Departures/**`,
admission of new `Acorn.Departure` entries, Grade-3 knowledge-loss
transitions, and Stage-2 Default Baseline Promotion) gets the
referee's review (one concise adversarial report invoked via
[docs/referee-prompt.md](docs/referee-prompt.md) on the exact final head,
title, and description, or two independent blind referees for a claim of
discovery); an ordinary change triggering none of those referee conditions
directly discharges the validation pipeline's review where it passed that
pipeline with green exact-head hosted CI and the pipeline's pull request body
appendix (retained across clean, conflict-free, patch-equivalent rebases onto
main with passing `./scripts/gate.sh` and green exact-head hosted CI), and gets
the short review where it did not. Any model reviewer must run in an independent fresh session that took no
part in writing, fixing, advising on, or issuing a Bucket-2 Technical Steward
receipt for the work (no same-session self-review),
and the applicable assignment rule determines when an uninvolved person is
eligible. Every review is bounded by
[three rounds of review](docs/review-protocol.md#three-rounds-of-review).
Use ux-review for viewer behavior or [viewer specification](docs/viewer-ux.md) changes, including
rendered-state inspection. The skills under .agents/skills are maintained
contributor interfaces.

Scoped Lean source files across `lean/` (including `lean/lakefile.lean`) and
local packages under `packages/` are governed by the `no-comments` ban
(`.no-comments.json`, `comment-ratchet.json` empty at `[]`, pinned in
`lean/no-comments.pin`): do not add `--`, `/- -/`, `/-- -/`, or `/-! -/`
comments to scoped `.lean` files. Follow the single-source
[documentation map](README.md#documentation-map) rather than adding Lean source
comments or duplicating content across guides:
- Route durable architectural and contract forks, rejected alternatives, and
  retired negative-knowledge lessons to [docs/adr/](docs/adr/README.md) instead
  of appending decision histories, date logs, or retired scars to
  `docs/design.md`, `docs/verification.md`, or `docs/prior-art-review.md`.
- Record current executing semantics, equations, and verification contracts in
  their single owning guide (`docs/design.md`, `docs/prior-art-review.md`,
  `docs/verification.md`, or `docs/viewer-ux.md`, automatically checked by
  `corpus-audit` via `AcornCorpus.prose`, and `viewer-audit` for
  `docs/viewer-ux.md`).
- Keep durable owner-level governance decisions in
  [docs/adr/](docs/adr/README.md) (and mission-level intent in
  [MISSION.md](MISSION.md) and [the mission contract](docs/mission-contract.md)),
  immutable empirical studies under `docs/studies/`, and routine edit-by-edit
  chronology and confirmation history in Git commit history (retired
  *lean/AcornVerif/Intent/OwnersLog.lean* is preserved in Git history; see
  [ADR-0010](docs/adr/0010-retire-owners-log-and-keep-formal-intent-checks.md)).
- **Competence-matched governance, two-bucket authority, and plain-English escalation ([ADR-0010](docs/adr/0010-retire-owners-log-and-keep-formal-intent-checks.md), [ADR-0011](docs/adr/0011-mechanism-backed-autonomy-and-provenance-budget.md), [ADR-0012](docs/adr/0012-competence-matched-governance-and-technical-stewardship.md)):**
  Put every decision with the most capable independent mind or checker at that
  level, keeping **zero** self-authorized "strictly tightening" carve-out:
  greater technical capability never confers unilateral authority to waive
  Bucket-1 invariants, human intent confirmation, or independent review, and no
  pull request editing a checker, acceptance criterion, or review procedure can
  validate itself under its own weakened rules (every pull request is validated
  strictly under the previously ratified rules on `origin/main` while preserving
  every Bucket-1 invariant—process-audited against `origin/main` by the
  Technical Steward and Independent Adversarial Referee on `lean/AcornTools/**`
  and governance-doc edits, since `./scripts/gate.sh` and CI execute PR-head
  `lean/AcornTools/**` binaries):
  - **Bucket 1 (Human Owner Only):** Confirm and escalate strictly in short,
    jargon-free plain English anchored to [MISSION.md](MISSION.md)—stating a
    clear recommendation and the concrete consequence of choosing otherwise—for
    mission, confirmed plain-English contracts, and owner-owned departures
    (`MISSION.md`, `docs/mission-contract.md`, `docs/architectural-intent.md`,
    `docs/learned-only-binding.md`, `lean/AcornVerif/Intent/**`, admission of
    new `Acorn.Departure` entries under `lean/AcornTools/Boundary/Departures/**`,
    Grade-3 knowledge-loss transitions, Stage-2 Default Baseline Promotion, or
    changing/relaxing plain-English owner commitments in `lean-intent`
    deliverables), the constitutional floor (weakening Band-1 `policy: forbid`
    zero-run proofs, the tests-as-evidence ban, Band-3 blind world isolation,
    mandatory independent review, non-self-authorization, `.no-mistakes.yaml`,
    `.github/CODEOWNERS`, `SECURITY.md`, `ADR-0007`/`ADR-0009` zero-run and
    Phase-0/Band-2/Band-3 rules, `ADR-0011` Three-Class provenance / 7-gate
    Class-B / standing Band-2 / freeze rules, constitutional ADRs
    `ADR-0001`–`ADR-0004`, `ADR-0007`, `ADR-0009`–`ADR-0012` and future
    mission/governance ADRs, any change altering what `docs/review-protocol.md`
    or `docs/referee-prompt.md` requires, allows, or rules out including
    Discovery Gates **U1–U8** / **C1–C4**, frozen/registered challenge targets
    in `lean/AcornVerif/Targets/`, `lean/AcornVerif/ChallengeFindings.lean`, or
    Layer-0 package manifests `packages/acorn-contracts-exec/`,
    `packages/acorn-contracts-verif/`, and `packages/acorn-worlds/`),
    irreversible external or budget resets (raising caps, resetting counters,
    unfreezing `"status": "frozen"` in `docs/studies/autonomous-budget.json`,
    Class-C promotions, mutating completed studies, Band-3 blind certification
    runs, external releases, visibility/protection changes, spending money, or
    destructive Git history loss), and every `.github/CODEOWNERS` path outside
    `ADR-0011`/`ADR-0012`'s narrow Tier-2 study-lifecycle operations below and
    Bucket 2's closed allowlist below (fail-closed default to Bucket 1). All
    Bucket-1 governance, contract, and departure paths (including
    `docs/mission-contract.md`, `docs/architectural-intent.md`,
    `docs/learned-only-binding.md`, `lean/AcornVerif/Intent/`, and
    `lean/AcornTools/Boundary/Departures/`) are covered in `.github/CODEOWNERS`
    (verified fail-closed with Bucket-1/Bucket-2 disjointness by
    `AcornDocHygiene.checkGovernanceCodeowners`), stripped from
    `"no_surface_fast_path"` `"allow_paths"`, backed by `.no-mistakes.yaml`
    `"protected_paths"` on immutable meta-governance/TCB paths (effective from the
    trusted default branch), and surfaced deterministically by
    `./scripts/gate.sh`'s `gate: codeowners_touched=<count> <paths>` summary.
    Every Bucket-1 change requires explicit human-owner confirmation at a public
    GitHub URL, full `no-mistakes` LLM Review + LLM Verify, exact-head
    `./scripts/gate.sh` + hosted CI, and a fresh-session Independent Adversarial
    Referee `"accept"`.
  - **Narrow Tier-2 Study-Lifecycle Closures (`ADR-0011`, `ADR-0012`):** Outside
    Bucket 1 and Bucket 2, emergency freeze flips (`"active"` -> `"frozen"`),
    paired referee-cleared `"standing_refereed_adr0011"` Band-2 pre-registrations
    and verbatim results closures (`docs/studies/<slug>/`), 7-gate Class-B
    dossiers (`docs/studies/class-b/<slug>/`) with atomic
    `docs/studies/autonomous-budget.json` counter increments, strictly
    append-only `docs/studies/README.md` index entries, and strictly append-only
    immutable completed-study SHA-256 pin additions
    (`AcornStudyAudit.immutableCompletedBand2Pins` /
    `AcornStudyAudit.immutableLegacySeedPins` in
    `lean/AcornTools/Corpus/Studies.lean`, matching already-merged studies on
    `main` while altering zero existing pins or executable logic) proceed
    without human rubber-stamping while remaining subject to full `no-mistakes`
    LLM Review + LLM Verify, exact-head `./scripts/gate.sh` (plus
    `./scripts/verify-host-apps.sh` when `lean/AcornTools/**` is touched),
    hosted CI, and fresh-session Independent Adversarial Referee `"accept"`.
    All executable `AcornTools`, `gate.sh`, rule, `.github/CODEOWNERS`,
    `.no-mistakes.yaml`, and mission-contract changes remain under full
    Bucket-1/Bucket-2 protection.
  - **Bucket 2 (Cross-Family Technical Stewardship):** Strictly the closed
    allowlist of technical `.github/CODEOWNERS` plumbing below Bucket 1
    (`lean/AcornTools/**`—excluding admission of new `Acorn.Departure` entries
    under `lean/AcornTools/Boundary/Departures/**`, while strictly append-only
    immutable completed-study SHA-256 pin additions in
    `lean/AcornTools/Corpus/Studies.lean` matching already-merged studies on
    `main` with zero edits to existing pins or executable logic follow the
    narrow Tier-2 study-lifecycle closure rule above—`lean/Entry/WireAgent.lean`,
    `packages/acorn-primitives/lakefile.toml` and
    `packages/acorn-agent-v2/lakefile.toml` module-glob wiring preserving
    Regula/float/warning-as-error/pinned-dependency/zero-test-driver settings,
    `lean/ci-packages.pin`, `lean/no-comments.pin`, `docs/prior-art-review.md`,
    non-substantive `docs/review-protocol.md` / `docs/referee-prompt.md`
    procedural clarifications altering nothing of what they require, allow, or
    rule out, non-constitutional `docs/adr/` engineering records excluding
    `ADR-0001`–`ADR-0004`, `ADR-0007`, `ADR-0009`–`ADR-0012` and future
    mission/governance ADRs, internal layer-certificate targets
    `lean/AcornVerif/Targets/AgentV2Certificates.lean` and
    `lean/AcornVerif/Targets/Layer1V2Certificates.lean`, routine
    `lean/AcornVerif/Landings*` wiring, and `lean/AcornVerif/ChallengeBoard.lean`
    preserving every Bucket-1 invariant)—every unlisted `.github/CODEOWNERS`
    path outside the narrow Tier-2 study-lifecycle closures above defaults
    fail-closed to Bucket 1 (Human Owner Only; `/docs/studies/` stays strictly
    partitioned between `ADR-0011`/`ADR-0012` Tier 2 and Bucket 1). Bucket-2 edits require
    zero Bucket-1 weakening (any weakening or uncertainty fails closed to the
    human owner in plain English), full `no-mistakes` LLM Review + LLM Verify,
    exact-head `./scripts/gate.sh` + hosted CI, an attributed
    distinct-model-family **Technical Steward receipt** on GitHub satisfying
    `ADR-0012` §2's six closed minimum fields (PR `#`, base/HEAD SHAs, changed
    `.github/CODEOWNERS` list + verbatim patch-id/diff digest, declared distinct
    proposer and Steward model families confirming fresh session, explicit
    Bucket-1/`origin/main` preservation attestation, and clean verdict)—or
    direct interactive human-owner confirmation **recorded at a public GitHub
    URL**—and a fresh uninvolved Independent Adversarial Referee
    `"accept"` via [docs/referee-prompt.md](docs/referee-prompt.md) (with
    **pairwise distinct** proposer, Technical Steward, and Independent Referee,
    posting every verdict including `"reject"` directly to GitHub; missing,
    stale-head, or incomplete steward receipt with zero Bucket-1 or `ADR-0011`
    governance breach and no attempted stewardship bypass -> recoverable
    `"revise"` scope hold; any Bucket-1 breach or attempted bypass of
    cross-family Technical Stewardship, such as a same-family or
    non-pairwise-distinct steward receipt -> `"reject"` + immediate
    `"status": "frozen"` freeze). Never drag
    the owner into low-level Lean predicate mechanics, technical path-list
    rubber-stamping, commit-hash bookkeeping, or court-reporter decision logs
    when Git history, [MISSION.md](MISSION.md), and
    [docs/adr/](docs/adr/README.md) carry human intent.
Name files and modules for their current role; rename or remove artifacts named
for a retired implementation.
Fix authorized concrete defects, preserve unrelated work and ask before materially
broader scope or new follow-up issues. Prefer small coherent changes over rewrites.
Apply [performance engineering](docs/performance-engineering.md) to performance-sensitive work; preserve proofs and
admission predicates. Do not replace unresolved proof obligations with measurements.

Provision pinned Lean/Mathlib v4.36.0, Regula, lean-intent, OpenSSL 3, GNU coreutils, ShellCheck and a C
compiler first. On supported merge-gate platforms (`Darwin-arm64` and `Linux-x86_64`),
run `./scripts/gate.sh provision` from the repository root to provision all pinned
dependencies together (including `no-comments` and ShellCheck `0.11.0`). A fresh
worktree on another host (or manual provisioning) has no `lean/.lake` dependencies;
run `./scripts/shellcheck.sh provision` and
`(cd lean && lake exe cache get && lake build Mathlib regula/lint regulaInterface leanIntentBridge leanIntentNative)`
there before verifying.
Then run the complete command in the actual Git checkout:

```sh
./scripts/verify.sh
```

- Each run is bounded by a hard 360-second process-group SIGKILL deadline,
  including the cold project build when outputs are cold. The merge gate runs
  `./scripts/verify.sh build-executing` first, under its own deadline, so there
  the cold build and the checks no longer share one.
- No override, grace period, partial pass, missing check or cached acceptance
  substitutes for a pass.
- Every discovered module and native entry retains compilation and
  source/compiled/route admission.
- Mathlib umbrella imports are forbidden; import specific dependencies.

Sign commits and keep `LICENSE` as Acorn's copyright and license notice (do not
add per-file MIT headers to Lean sources under the `no-comments` policy;
existing non-Lean notices such as `lean/os/checkpoint-sync.c` stay). The merge
gate, `./scripts/gate.sh`, which the no-mistakes pipeline runs on the exact
proposed head before a pull request opens, runs the same command and, outside
`verify.sh`'s deadline under individual hard deadlines, the Regula audit
`./scripts/regula.sh`, lean-intent's three checks (implementation,
required-theorems, and strict execution; `lean/AcornTools/Intent.lean`), the
check of each [registered target](docs/roadmap.md#glossary)'s pinned frame
(`lean/AcornTools/Frame.lean`), the pinned `no-comments` ratchet check
(`.no-comments.json`, `comment-ratchet.json`, `lean/no-comments.pin`), plus the
local deterministic `gate: codeowners_touched=<count> <paths>` summary check
(`acorn-gates codeowners-touched`); GitHub
runs those verification, Regula, lean-intent, frame, and `no-comments` checks on
a pull request's head commit when it is opened or
reopened and at every push to it (`.github/workflows/verify.yml`), bounded by
explicit job and step `timeout-minutes` limits with per-phase
`$GITHUB_STEP_SUMMARY` timings and `::warning::` budget alerts. Resolve required checks,
signature/PR protections and review conversations before merging; never bypass
protections. Record actual results and material limits in one concise PR.
Proof/module counts describe scope, not correctness. Successful raw logs need
no permanent receipt. Optional diagnostics are not ordinary acceptance substitutes.

- Every maintained source belongs to a library of `lean/lakefile.lean` or of a
  declared local workspace package under `packages/`, or to one explicit
  ownership inventory.
- Shared specification and analysis definitions remain where proofs use them.
- A missing file fails verification; it never selects a smaller suite.
- No release, repository creation, visibility change, external submission or
  scientific campaign follows from permission to prepare or merge code. Before
  creating a public-bound repository or its first commit, show the owner the
  exact local tree and wait for explicit approval.
- Keep local run state and credentials and private or proprietary material out
  of commits.
- Use [SECURITY](SECURITY.md) for vulnerability reporting.
