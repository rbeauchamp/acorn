# Review protocol

## Plain-English overview

Imagine a workshop building navigation instruments for an ocean crossing. An automated gauge can confirm that every bolt is tight and every calculation adds up, yet no gauge can tell whether a builder quietly redrew the chart so an unfinished compass looks ready to sail. That is why a finished piece never leaves the bench on the builder's own say-so: someone who had no hand in making or patching it inspects the finished work with fresh eyes and asks whether it truly delivers what it promises.

That same discipline guards [Acorn's mission](../MISSION.md), guided by Rich Sutton's Options and Knowledge architecture and the Alberta Plan for artificial intelligence research. Building an agent that keeps learning smoothly from one unbroken stream of experience requires trust in both everyday craftsmanship and genuine scientific breakthroughs. Every proposed change therefore goes through an independent review—no matter who wrote it—and work is never considered complete until both the automated checks and that review are clean on the exact final version and the change is accepted into the project.

The kind of review depends on what the change actually claims or alters, never on who submitted it:

- **Routine housekeeping and maintenance changes**—cleanup, speed improvements, support tools, or clear documentation edits that make no new scientific claim, alter no runtime numerical defaults or structural constants, and do not change specifications, standing diagnostic pre-registrations, or protected governance or mission-boundary rules—follow a lighter path. When such a change passes the maintainers' standard automated review-and-verification process cleanly, that independent check is enough; otherwise an uninvolved reviewer reads it directly to confirm it does only what it says, keeps the project's written records accurate, and makes no hidden claim or change that belongs with a referee.
- **New scientific claims, specification changes, runtime default or constant changes, standing diagnostic pre-registrations, and protected governance or mission-boundary edits** receive a thorough, skeptical reading from an independent referee who had no part in building, fixing, advising on, or acting as technical steward for the work. The referee looks for the simplest way a claim could be false, overfitted, or narrower than advertised, even when every automated check passes.
- **Claims of an original discovery** face the highest bar: two independent referees examine the work without seeing each other's reports until both are filed, checking that the method genuinely runs inside the real agent, learns continually from one unbroken stream of experience, goes beyond earlier published work, and clears every discovery requirement before earning candidate credit—while keeping separate real-world measurement on unseen environments for after the change enters the project.

To keep reviews thorough without stalling forever, every review stops after three rounds: minor leftover worries can be recorded openly as accepted risk on non-discovery changes, whereas serious or hard-to-undo flaws, observed failures, and every requirement for a claimed discovery are never waived. Details that could expose a security weakness are always kept off public pages and handled privately until resolved. The sections below state the exact rules governing every review.

## Scope and definitions

One protocol governs every pull request, whoever wrote it: an outside
contributor, an agent they direct, the owner or one of the organization's
agents. It decides when work is complete. No statement by an author decides
that, and neither does a passing gate or the verdict of a reviewer the author
chose.

The maintainers are the owner and the organization's agents
([triage and response](../CONTRIBUTING.md#triage-and-response)); a human maintainer is the owner
or another person granted maintainer authority on the repository. The
maintainers' validation pipeline is the
no-mistakes pipeline that the maintainers run on a change, configured by
`.no-mistakes.yaml`. Its reviewer, a model that the maintainers configure and
never one that an author chooses for a pull request, reads the change; the
pipeline's fixers repair what the review finds, and the pipeline runs the
merge gate on the commit, pushes it and opens or updates the pull request.

## Which review a pull request gets

Every pull request requires an independent review under this protocol, and
never by a reviewer the author chose; any model reviewer must run in an
independent fresh session that took no part in writing, fixing, advising on, or
issuing a Bucket-2 Technical Steward receipt for the work (no same-session
self-review), and the applicable assignment rule determines when an uninvolved
person is eligible. Which review
a pull request gets is decided by what it claims or changes and by whether it
passed the maintainers' validation pipeline, never by who wrote it or by how
its author describes it:

- a pull request that claims a result, is a specification change, introduces or
  modifies any runtime, learner, or agent numerical default or structural
  constant under `packages/**`, `lean/Acorn/**`, `lean/Entry/**`, or
  `lean/NativeApp/**` (requiring fresh-session Referee provenance classification
  under [ADR-0011](adr/0011-mechanism-backed-autonomy-and-provenance-budget.md)—covering
  Class-A verification, 7-gate Class-B audit, and Class-C refusal regardless of
  author framing or discovery status), introduces a Tier-2 standing Band-2
  pre-registration (`"standing_refereed_adr0011"`), or touches any Tier-4
  `.github/CODEOWNERS` path or any
  [ADR-0012](adr/0012-competence-matched-governance-and-technical-stewardship.md)
  Bucket-1 path or decision—including confirmed contracts and departure rules
  (`docs/mission-contract.md`, `docs/architectural-intent.md`,
  `docs/learned-only-binding.md`, `lean/AcornVerif/Intent/**`, and
  `lean/AcornTools/Boundary/Departures/**`), admission of new `Acorn.Departure`
  entries, Grade-3 knowledge-loss transitions, and Stage-2 Default Baseline
  Promotion, as well as Bucket-2 paths and narrow Tier-2 study-lifecycle
  closures under
  [ADR-0011](adr/0011-mechanism-backed-autonomy-and-provenance-budget.md) and
  [ADR-0012](adr/0012-competence-matched-governance-and-technical-stewardship.md)—gets
  the referee's review (one concise, strictly adversarial independent referee
  report invoked via [the canonical referee prompt](referee-prompt.md) on the
  exact final head, title, and description—or two independent blind referees
  for a claim of discovery), whatever else holds of it, whether it passed the
  validation pipeline or not;
- an ordinary change—one that triggers none of the referee's review conditions
  above—that passed the maintainers' validation pipeline directly discharges
  [the validation pipeline's review](#the-validation-pipelines-review), and no
  short review, separate independent referee session, or redundant manual
  assignment or essay comment is required;
- an ordinary change—one that triggers none of the referee's review conditions
  above—that did not pass the validation pipeline gets
  [the short review](#the-short-review).

A pull request claims a result when it claims to complete or advance a
[challenge](roadmap.md#glossary), or an issue that asks for a proof or a
[discovery](roadmap.md#glossary), or when it claims learning or discovery.
It is a specification change when it adds or changes the statement of a theorem
about the agent, which is a theorem that says what the executed agent or one of
its learners does, or when it adds or changes a specification, which is a
statement of what is to be established, such as a registered target, a pinned
frame, an intent record (`lean/AcornVerif/Intent/**`), a decision contract, the
[mission contract](mission-contract.md), [architectural intent](architectural-intent.md),
[learned-only binding](learned-only-binding.md), an issue's contract, or the
[viewer specification](viewer-ux.md). Every other pull request (such as
infrastructure, performance, chore, tooling, refactor, or documentation changes
that claim no scientific, challenge, or specification-contract result, introduce
or modify no runtime, learner, or agent numerical default or structural
constant under `packages/**`, `lean/Acorn/**`, `lean/Entry/**`, or
`lean/NativeApp/**`, introduce no `"standing_refereed_adr0011"` Band-2
pre-registration, and touch no `.github/CODEOWNERS` path (Bucket-1, Bucket-2,
or narrow Tier-2 study-lifecycle) and no
[ADR-0012](adr/0012-competence-matched-governance-and-technical-stewardship.md)
Bucket-1 path or decision—including `docs/mission-contract.md`,
`docs/architectural-intent.md`, `docs/learned-only-binding.md`,
`lean/AcornVerif/Intent/**`, `lean/AcornTools/Boundary/Departures/**`,
admission of new `Acorn.Departure` entries, Grade-3
knowledge-loss transitions, and Stage-2 Default Baseline Promotion) is an
ordinary change.

A pull request passed the maintainers' validation pipeline only when a run of
it that the maintainers started reached its successful final outcome for the
pull request's exact head commit (or for an earlier commit from which the pull
request's exact head is a clean, conflict-free, patch-equivalent rebase onto
main with verified zero patch diff change, passing local `./scripts/gate.sh`,
and green exact-head hosted CI), the checks GitHub registers on that exact head
included, the run's reviewer read the change and the run's review ended with no
finding open that blocks under
[three rounds of review](#three-rounds-of-review), the run's reviewer meets the
rule of no same-session self-review that the single-maintainer interim
provision below states (the run's own fixers counted among the sessions that
fixed the work), the pipeline's generated pull request body appendix is
present, and no human or external edit materially altered the pull request's
claims after the pipeline completed. A run that pushed the head but whose
checks on GitHub failed or have not finished has not passed. What the run's
review covers of the pull request's title and description is as
[the validation pipeline's review](#the-validation-pipelines-review) says. Who
wrote the pull request is no part of this condition.

The maintainers decide which review a pull request gets at triage, from the
pull request's head, title and description, and decide it again at every push
and at every edit of its title or description. In doubt whether a pull request
triggers the referee's review, it gets the referee's review.

An author may run a review of their own on any pull request, with a reviewer
of their choice, as [AGENTS](../AGENTS.md#review-and-delivery) and the review
skills under .agents/skills describe. It helps the work and discharges nothing
of this protocol, for any pull request.

For a referee's review or a short review, the review this protocol requires is
posted as a comment on the pull request for the exact head commit, title and
description that its reviewer read, beside a comment that records its
assignment from a reviewer assigned under the rule of assignment below. For
[the validation pipeline's review](#the-validation-pipelines-review) on a
pipeline-passed ordinary change,
passing the maintainers' validation pipeline with green exact-head hosted CI
and the pipeline's pull request body appendix directly discharges the review
without a separate manual assignment comment, essay comment, or independent
referee session, provided no external edit materially alters the pull request's
claims after the pipeline completes.

Private material is a private path, a private record or personal data. A
posting that this protocol requires on the pull request, whether a referee's
report, a short review, the validation pipeline's pull request body appendix or
findings, a ruling or a record of accepted risk, may withhold private material,
besides what the security-vulnerability rule below keeps off the pull request.
Each withheld part is marked in the posting as withheld, with its kind, one of
those three, and the posting still shows each finding, the verdict and what
was done about each finding.

## The gate on the exact head

GitHub runs the gate on a pull request's head commit and shows the job's result
on the pull request, where the contributor and the maintainers see the same
result. What the absence of a run or a failed run says of the checks is under
[working on code and proofs](../CONTRIBUTING.md#working-on-code-and-proofs). Before
a merge, the maintainers confirm the gate's pass on that exact head commit, by running
`./scripts/gate.sh` on it ([merge authority](../CONTRIBUTING.md#triage-and-response)). A result
on an earlier head counts for nothing.

## The referee's review

**Who the referee is.** The maintainers assign the referee (and for a short review,
the reviewer). The author never does, and an author's request for a reviewer or
against one, in the pull request or anywhere else, has no weight: the
maintainers neither take nor pass over a reviewer because of it. Outside the
cases covered by the single-maintainer interim provision below, each referee's
review and each short review (including every one once Acorn has more than one
human maintainer, any fallback review when the interim designation cannot
apply, and the second referee on a claim of discovery) receives an individual
maintainer-led assignment:

- the referee is an independent fresh model session or an uninvolved person.
  Whom this admits for work a person did with no model is the maintainers'
  call;
- the referee took no part in the work: it did not write it, fix it, advise on
  it, review it for the author, or issue a Bucket-2 Technical Steward receipt
  for it ([ADR-0012](adr/0012-competence-matched-governance-and-technical-stewardship.md));
- where the author is one of the maintainers, another of them assigns: an
  agent other than the one that did the work, or a human maintainer;
- the assignment is written on the pull request: who assigned, and whether the
  referee is an independent fresh model session or a person.

**Single-maintainer interim provision.** While
Acorn has only one human maintainer, independent human maintainer cross-checking
on every pull request is unavailable. During this single-maintainer phase,
the referee's review and the short review remain mandatory wherever
[which review a pull request gets](#which-review-a-pull-request-gets) gives
them (by an independent fresh model session that took no part in writing,
fixing, advising on, or issuing a Bucket-2 Technical Steward receipt for the
work, or an uninvolved person where the general rule
above admits one), with the same depth, exact head commit binding, findings, and
verdict of accept, revise or reject, plus exact-head `./scripts/gate.sh` and
any blind specification read-back required at merge under
[triage and response](../CONTRIBUTING.md#triage-and-response). Under this provision, the reviewer
configured for the maintainers' validation pipeline gives a referee's review or
a short review by standing owner designation when it reads the pull request in
an independent fresh session as that review requires, standalone against the
exact pull request head, title and description, and when all of the following
hold:

- an assignment comment is written on the pull request recording the owner's
  standing single-maintainer designation, that the designated reviewer ran in
  an independent fresh session, and the exact head commit;
- the reviewer's report or short review for that exact head commit, title and
  description is posted on the pull request, unedited except for any redaction
  required by the security-vulnerability rule below and any private material
  withheld under the rule on private material above (and for a claim of
  discovery, withheld and posted together with the second referee's report under
  the discovery rule below);
- **no same-session self-review:** the designated reviewer runs in an
  independent fresh session that took no part in writing, fixing, advising on,
  or issuing a Bucket-2 Technical Steward receipt for the work (no
  cross-provider or cross-family mandate applies to the designated referee or
  short reviewer; Bucket-2 Cross-Family Technical Stewardship separately
  requires a distinct model family from the proposer under
  [ADR-0012](adr/0012-competence-matched-governance-and-technical-stewardship.md)).
  Earlier review findings and reports issued strictly in its designated referee
  or reviewer role (under Findings and revision below or in validation-pipeline
  review rounds on revised commits) do not disqualify fresh review sessions from
  re-reading revised commits (and an author may relay the designated reviewer's
  unedited report), whereas reusing an authoring, fixing, author-side review,
  advice, or Bucket-2 Technical Steward session disqualifies the review and
  requires another independent fresh session or an uninvolved person under the
  general rule above;
- for a claim of discovery requiring two referees, this standing designation
  supplies at most one independent referee and never substitutes for the second
  independent referee assigned under the general rule above.

A run of the validation pipeline is not such a reading: it reads a change
against the intent that the run was given, and its review is
[the validation pipeline's review](#the-validation-pipelines-review), which
never stands in for a referee's review or a short review.

A review qualifying under this provision enters
[When work is complete](#when-work-is-complete) once it is clean, alongside the
passed exact-head `./scripts/gate.sh` and merge.

**Restoration of full maintainer-led assignment.** Once Acorn has more than one
human maintainer, this single-maintainer standing designation retires and the
general per-PR maintainer-led assignment rule above governs every referee's
review and short review on its own. From then on the owner's standing
designation of the validation pipeline's configured reviewer serves only the
validation pipeline's review. As before, outside pull requests merge only on the
owner's word, and any change loosening protections or removing checks merges
only on the owner's recorded confirmation.

A review by anyone who was not assigned under the applicable rule of this
protocol, from any account, is an ordinary comment. It is welcome as
criticism and discharges nothing.

**What the referee reads, and against what.** The maintainers give the referee
the pull request at its head commit, the issue it names, any committed dossiers
under `docs/studies/`, and Acorn's tracked text, invoking the referee in a fresh
uninvolved session strictly via the version-controlled
[canonical adversarial referee prompt](referee-prompt.md)
([ADR-0011](adr/0011-mechanism-backed-autonomy-and-provenance-budget.md),
[ADR-0012](adr/0012-competence-matched-governance-and-technical-stewardship.md)).
Manuscripts, proposals and briefs sent to a blind referee must never embed
prior-round Closure Matrices or "LOCKED" banners: the referee reads the claims,
derivations and code on their own merits without prior-round closure tables or
frozen-status framing. The author addresses the referee only on the pull request,
except on a finding that discloses a security vulnerability, where the private
route given under the report below is the only one. The review is
adversarial: for each claim the referee looks for the cheapest way it could be
false, or weaker than the pull request says, while every check passes. It reads
the claims against the issue's contract, against Acorn's
[proof standard](../.agents/skills/proof-review/references/proof-standard.md),
which includes its questions on credit to learning, against
[ADR-0011](adr/0011-mechanism-backed-autonomy-and-provenance-budget.md) and
[ADR-0012](adr/0012-competence-matched-governance-and-technical-stewardship.md)
(parameter provenance Class A/B/C across all `packages/**`, `lean/Acorn/**`,
`lean/Entry/**`, and `lean/NativeApp/**` changes, standing Band-2
pre-registration checks, strict non-self-modification under Bucket-1
human-owner authority vs. Bucket-2 Cross-Family Technical Stewardship with
pairwise distinct proposer, Technical Steward, and Independent Referee and zero
autonomous "strictly tightening" carve-out, the prior-ratified-rules evaluation
invariant—no pull request editing a checker, acceptance criterion, or review
procedure validates itself under its own weakened rules, so every pull request
is evaluated strictly under the previously ratified rules on `origin/main` while
preserving every Bucket-1 invariant (process-audited directly against
`origin/main` by the Technical Steward and Independent Adversarial Referee on
`lean/AcornTools/**` and governance-doc edits, since `./scripts/gate.sh` and
hosted CI build and execute PR-head `lean/AcornTools/**` binaries)—and the rule
that greater technical
capability never confers unilateral authority to waive Bucket-1 invariants,
human intent confirmation, or independent review), and against
[AGENTS](../AGENTS.md). It reads the Lean statements themselves, not their names
or the description. The referee does not repair the work. On any pull request
triggering the referee's review under
[which review a pull request gets](#which-review-a-pull-request-gets), this
independent referee review runs once on the exact final head, title, and
description (paired with blind specification read-back under
[triage and response](../CONTRIBUTING.md#triage-and-response) when introducing
or editing a specification), without redundant pre-gate referee passes; the
report stays concise and strictly adversarial, focusing on theorem statements
versus the issue contract, hypotheses and vacuity, proof-to-execution
linkage, and the applicable `ADR-0011` / `ADR-0012` audit lenses.

**The report.** Every referee report—whether its verdict is `"accept"`,
`"revise"`, **or `"reject"`**—is posted directly and unedited (withholding only
security-vulnerability disclosures and marked private material) as a permanent
comment on the pull request, and stays there. Silently discarding a `"reject"`
or `"revise"` report to spawn another referee (referee shopping) is a
governance breach that immediately trips the one-way fail-closed freeze switch
in `docs/studies/autonomous-budget.json`
([ADR-0011](adr/0011-mechanism-backed-autonomy-and-provenance-budget.md)).
The report names the head commit it read, counts only for that commit
and for the pull request's title and description as it read them, and has
four parts (plus the applicable `ADR-0011` / `ADR-0012` provenance / Band-2 /
Tier-4 audit lines from [docs/referee-prompt.md](referee-prompt.md)):

- what is claimed: each claim of the pull request, with the theorem,
  definition or text that is to carry it;
- what is established: for each claim, whether it is established, established
  under hypotheses that the report names, or not established, and which
  statement was read to say so;
- what must change: the findings, each with its place, its reason and what
  would correct it;
- a verdict: accept, revise or reject.

A report that restates the gate's result is no report. The gate shows that
proofs are sound; it does not show that they are proofs of what is claimed.

A finding that discloses a security vulnerability is not written out on the
pull request. The referee reports it through the private route that
[SECURITY](../SECURITY.md) names, and what is said of it afterwards goes by that
route too: the author's answer, any objection and the maintainers' ruling.
While such a finding is open, no text on the pull request says what the
vulnerability is or where it is, whoever writes it and wherever it stands:
not the title, not the description or any section of it, and so not the
commit message that the description becomes, and not a comment, a review or
a reply. The pull request says only that a finding of that kind is open, or
that it is closed. This rule comes before every sentence of Acorn's tracked
text that asks for or describes what is written on a pull request. What the
pull request template and the guides ask an author to record there, such as
each place found, a finding accepted or a computation made, is recorded for
such a finding in the private report, until the process that
[SECURITY](../SECURITY.md) sets out makes it public. The report is not clean
until that finding is closed. Whether a finding discloses a security
vulnerability is the maintainers' call: one that they judge does not is
written out, answered and ruled on on the pull request like any other, and
nothing else is kept off the pull request under this rule. The same holds
for a short review and its reviewer.

**Findings and revision.** The findings written out in the report go back to
the author on the pull request. The author answers each of them there, by a
change to the work or by a reasoned objection, and each stays open until the
referee withdraws it or the maintainers rule on it in writing on the pull
request. A finding that discloses a security vulnerability goes back, is
answered and is ruled on in the same way, by the private route and not on
the pull request. After a push, or an edit
of the pull request's title or description, the pull request has no clean
report until the referee has read it again and reported: the rule covers
every field of a pull request that becomes part of the merged commit's
message or states a claim (where exact-head full review remains the default,
while a clean, conflict-free rebase relative to a previously accepted head—never
a prior `"revise"` head—onto main with verified bit-for-bit identical full diffs
via `git diff --binary <base>..<head> | git patch-id --verbatim`—alongside blob
SHAs where base files are untouched—unchanged pull request title and
description, passing `./scripts/gate.sh`, and green exact-head hosted CI
permits a focused fresh referee re-check strictly on patch equivalence,
unchanged title and description, and changed base or governance inputs, failing
closed to a full fresh review—and a fresh Bucket-2 Technical Steward receipt
where applicable—on any conflict resolution, diff or whitespace edit, title or
description edit, or intervening main change that alters semantics or Bucket-1
boundaries per
[ADR-0012](adr/0012-competence-matched-governance-and-technical-stewardship.md)).
This repeats until the report is clean or the author withdraws: after the report's
third round, the referee reads the pull request again only as
[three rounds of review](#three-rounds-of-review) allows, and that section
says which findings still keep the report from being clean. A report is clean
when its verdict is accept and no finding is open. An
author may withdraw at any time; the pull request is then closed. A verdict of
reject says that no revision can make the claim good (or that a Bucket-1,
cross-family Technical Stewardship bypass, or `ADR-0011` governance breach
occurred under
[ADR-0011](adr/0011-mechanism-backed-autonomy-and-provenance-budget.md) and
[ADR-0012](adr/0012-competence-matched-governance-and-technical-stewardship.md)):
the pull request is closed, and new work is a new pull request. By contrast, a
missing, stale-head, or incomplete Bucket-2 Technical Steward receipt on a
Bucket-2 pull request with zero Bucket-1 or `ADR-0011` governance breach (and
no attempted bypass of cross-family Technical Stewardship) is a recoverable
scope hold yielding a verdict of revise—never a terminal reject or mandatory
freeze—keeping the pull request open while the required receipt is supplied and
verified on the exact head
([ADR-0012](adr/0012-competence-matched-governance-and-technical-stewardship.md)).

### A claim of discovery

A pull request that claims a discovery in the sense of [prior art and discovery](prior-art-review.md#prior-art-and-discovery) (or any pull request on which a single assigned referee intends to propose discovery placement) requires **two independent blind referees**, each assigned by the rule above. Neither sees the other's report before filing its own: each files with the maintainers, who post both unedited on the pull request once they hold both. If a single referee assigned to a non-claim pull request intends to propose discovery placement, it files privately with the maintainers without posting so a second blind referee is assigned and both reports post together unedited. Manuscripts and briefs handed to blind referees must never contain prior-round Closure Matrices or "LOCKED" banners. For the rationale behind Acorn's zero-run Stage-1 certification, disposable Phase-0 falsification, and post-merge Stage-2 validation, see [ADR-0007](adr/0007-two-stage-discovery-and-zero-run-policy.md) and its refinements [ADR-0009](adr/0009-band-2-autopsy-and-read-only-phase-0-comparators.md) and [ADR-0011](adr/0011-mechanism-backed-autonomy-and-provenance-budget.md); for Frame-1 retirement and preserved referee criteria, see [ADR-0005](adr/0005-rung-1-withdrawal-and-frame-1-retirement.md); and for retiring the append-only owners' log while keeping formal `lean-intent` checks and mission-level owner escalation, see [ADR-0010](adr/0010-retire-owners-log-and-keep-formal-intent-checks.md).

Every discovery submission packet handed to blind referees carries a **6-field submission manifest**: (1) tracking-issue Phase-0 clearance reference (referencing the external protocol digest); (2) exact-head `./scripts/gate.sh` pass record; (3) `Acorn.Departure` diff; (4) Frame-2 (or single-seam) comparator module paths; (5) experience-free, stopped-learning, and D6 comparator theorem names; and (6) the author's READ/UNREAD primary-source table. Each referee files a structured report naming: exact head commit, title and description read, triggered structural scope (**Component**, **Compositional / Whole-Agent**, or **N/A**), full prior-art search log (READ and plausible UNREAD sources), per-gate matrix (**U1–U8**, plus **C1–C4** whenever triggered; when rendered in a U1–U8 matrix, sound non-claim Prior Art pull requests grade discovery-only gates **U3** and **U8** **N/A**, and pure `lean/AcornVerif/` Interim Theory / Obstruction pull requests grade **U1**, **U3**, and **U8** **N/A**), **Classification** (**Discovery**, **Prior Art**, **Interim Theory / Obstruction**, **Unresolved**, or **Rejected**), and **Verdict** (accept, revise, or reject). Each gate is graded strictly **PASS**, **FAIL**, **UNRESOLVED**, or **N/A** (where explicitly permitted) with file, line, theorem, and primary-source citations.

#### Universal Gates (U1–U8 — Stage 1 Zero-Run OaK and Bitter-Lesson Discovery Rubric)

- **U1. Executing Module and Gate Integrity:** (1) Resides in an executing Lean 4 module passing `AcornTools.Boundary.Audit` (zero `sorry`, custom axioms, `unsafe`, `partial`, or `noncomputable`) and executes inside the runnable baseline binary or an admitted executable Frame-2 `Kernel.Agent` target (Frame 1 is retired from the active build; see [ADR-0005](adr/0005-rung-1-withdrawal-and-frame-1-retirement.md)). (2) `./scripts/gate.sh` passes on the exact head commit. (3) Every agent or learner computation satisfies [what counts as a run](../CONTRIBUTING.md#what-counts-as-a-run) with zero unauthorized runs. **FAIL** if abstract, placed only in `lean/AcornVerif/` bypassing executing-module isolation, unintegrated dead code, missing exact-head gate pass, or any unaccounted run (graded **N/A** only when rendering a non-claim pure `lean/AcornVerif/` Interim Theory / Obstruction pull request in a U1–U8 matrix).
- **U2. Continuing-Setting and Resource Invariants:** All seven invariants are proved of executing code: (1) single unbroken stream, batch size 1; (2) no stored-experience replay under [ADR-0005](adr/0005-rung-1-withdrawal-and-frame-1-retirement.md#d2-stream-purpose-test-no-stored-experience-replay) D2's purpose test over all reachable streams (learned-model planning over bounded query states per Contract 3 sentence 1 and PAR-14 is permitted provided raw transitions/rewards are never stored or replayed as training data; a fixed observation window is designed state, never learned state); (3) no target network; (4) no agent or episode memory resets (distinguishing forbidden resets from bounded per-unit replacement per PAR-11 and option-boundary trace release per PAR-7/PAR-17); (5) fixed bounded memory (`O(d)` or declared sub-quadratic / owner-admitted parameter budget `O(P)` relative to feature width with proved width constraint—never unconstrained quadratic blowup) and bounded per-step work (`O(active)` or declared bounded `O(P)`); (6) executing numeric soundness (`Binary32` or exact fixed-width integer/fixed-point arithmetic, or explicitly owner-approved Binary64); and (7) **temporal uniformity** ([mission contract](mission-contract.md#contract-3-invariants-of-learning-from-one-stream) Contract 3 sentence 3: no burn-in, staged-freeze, or explore-then-freeze phases—every learning or planning mechanism operating on some step operates on every step). **FAIL** on any unproved clause, unbounded growth, quadratic blowup, broken temporal uniformity, disguised replay, or unapproved Binary64; **UNRESOLVED** if D2 stream-purpose status cannot be determined.
- **U3. Cold-Start Non-Vacuity and Credit-to-Learning:** (1) Universal capability theorem over a quantified world class derived strictly from cold start in either (a) deterministic form across every seed admitted by the agent interface (no cherry-picked seed subset) or (b) stochastic proof-shaped form ([proof-shaped specifications](../CONTRIBUTING.md#proof-shaped-specifications), Fork F4: symbolic finite-time expected regret/error bound or symbolic high-probability `AllBut` bound for every failure probability delta in `(0, 1)`, with any ideal-draw premise as an explicit hypothesis, never an axiom). For single-subsystem model or planning operator components, **U3** requires universal executing-code contraction/soundness from cold start plus universal capability or approximation separation over the quantified world class against the public/zero operator class and experience-free/stopped-learning stubs (plus end-to-end online convergence whenever online weight estimation is claimed). (2) The goal is stated strictly in terms of world-defined rewards, world outcomes, or accuracy of emitted predictions against true world cumulants/returns—poseable unchanged to an unseen agent without encoding the submitted agent's exact trajectory in the goal or a history-recording world state ([ADR-0005](adr/0005-rung-1-withdrawal-and-frame-1-retirement.md#self-grading-and-trajectory-encoding-goals)). (3) The theorem fails when the credited mechanism is removed or replaced by an experience-free stub ([proof standard](../.agents/skills/proof-review/references/proof-standard.md#credit-to-learning)). (4) Memoryless, reward-only (where perceiving is claimed), and fixed-store/stopped-learning shortcuts are formally excluded.
- **U4. Primary-Source Novelty, Extent, and Zero-UNREAD Clearance:** Prior art covers any publicly available primary source predating the submission (papers, preprints/arXiv, theses, technical reports, equation-bearing talks/slides, public code). (1) Every plausible predecessor is inspected in full (READ with author, venue/date, and equation/algorithm/theorem locators, or an author-released full-equation preprint/appendix). (2) Not equivalent to prior art under reparameterization, change of representation, or finite-word discretization. (3) Passes Acorn's extent test ([prior art and discovery](prior-art-review.md#prior-art-and-discovery)): a genuinely new, load-bearing mechanism (not a slight tweak or bug/clamp/init/rail repair) overcoming a documented or formally proved failure across the valid parameter regimes of its closest predecessors. (4) **D6 public-solver check:** if any READ public method already solves the claimed world class under the same information, setting, and resource assumptions, the submission formally establishes what capability or resource barrier it crosses beyond that public solver. **UNRESOLVED** (blocking discovery) if any plausible predecessor with concrete equation- or mechanism-level overlap remains UNREAD; **FAIL** (reclassify as Prior Art) if equivalent, slight tweak, repair, non-load-bearing, or dominated/matched by a public solver without crossing a stated barrier.
- **U5. OaK Generality and Domain-Independence:** (1) Executing code contains zero world-specific geometry, task-index constants, or hidden environment answers. (2) Every hand-authored action-path bias is declared in `Acorn.Departure` (or candidate-local manifest once `#304` lands), with zero domain-specific biases essential to the claimed discovery (domain-general rails/hyperparameters under `Acorn.Departure.learnerParameters` are permitted when audited under **U7**). Full `Acorn.Departure` rules apply across the entire action path; no exemption covers an authored bias or fixed non-learned memory table ([ADR-0005](adr/0005-rung-1-withdrawal-and-frame-1-retirement.md#c4-learning-rule-versus-hand-authored-memory) C4).
- **U6. Bitter-Lesson Simplicity and Lean Subtractive Hygiene:** Apply the **Subtractive Necessity Test** to every distinct sub-mechanism, stateful register family, feedback channel, stateless transform stage, or switch added beyond the baseline: necessity is established by a Lean 4 theorem or formal counterexample showing removal or disabling breaks either the core capability separation (**U3**/**C3**) or a mission/setting/numeric soundness invariant (**U2**/**U7**)—never a tautological invariant naming the component itself. Inseparable equations of one mathematical coupling law are ablated as one unit, whereas distinct optional mechanisms, extra register families, separate stages, or switches each require Lean subtractive necessity. Zero dead profile flags, legacy fallback switches, or uncleaned patch layers. *(External Phase-0 subtractive ablation is strictly an upfront falsification filter, never pull-request acceptance evidence here.)*
- **U7. Constant Plausibility and Finite-Word Sanity:** (1) All constants, rails, margins, and horizons are representable in the admitted executing numeric type (`Binary32`, exact fixed-width integer/fixed-point arithmetic, or owner-approved Binary64), with finite-word rounding/overflow soundness proved over Lean's executing numeric model. (2) Constants stay in plausible dynamic ranges (no subnormal traps, extreme floors, or astronomical wake-up horizons rendering online adaptation practically dead on realistic streams, unless mathematically required and explicitly owner-approved).
- **U8. Pre-Formalization External Phase-0 Clearance:** (1) Regardless of Lean line count or review round, the pull request cites an **owner-recorded Phase-0 clearance** (recorded on the tracking issue prior to formalization and lean-intent Step 3, or at maintainer triage before blind referee assignment for unsolicited external fork pull requests, referencing the external pre-registered protocol digest covering [Phase-0 criteria (a)–(d)](../CONTRIBUTING.md#phase-0-exploratory-falsification-sandbox)). The 500-line / multi-round rule governs when work must pause, never an exemption for smaller discovery pull requests; unsolicited external fork pull requests arriving without prior clearance pause at maintainer triage to record Phase-0 clearance before blind referee assignment. (2) The computation disclosure attests that zero theorem thresholds, world families, or bounds were fitted from Phase-0 outcomes, keeping Phase-0 strictly outside `acorn/` and never citing it as correctness or acceptance evidence.

#### Structural Trigger and Compositional Anti-Inflation Gates (C1–C4)

Gates **C1–C4** activate automatically (regardless of author framing) whenever **any** of four objective structural conditions holds: (1) all constituent mechanisms are public prior art (or prior-art repairs) and the submission claims discovery via their closed-loop coupling; (2) the submission modifies a producer subsystem's update law or introduces/alters a new bidirectional cross-subsystem coupling interface across two or more distinct continual-learning subsystems outside any single pinned or existing seam (whereas read-only consumption of an already-computed published scalar by one new component without altering the producer stays in Component Scope); (3) the submission introduces a whole-agent (`Kernel.Agent`) architecture competing outside a single baseline seam; or (4) the submission relies on a prerequisite baseline-learner change landed specifically to supply a co-designed coupling interface for this submission (closing two-PR split-staging across staged baseline-interface changes).

- **C1. Unpublished Closed-Loop Coupling Law:** (1) Stated as an explicit, compact mathematical rule or interface (not ad-hoc glue). (2) Clears **U4**'s READ/UNREAD prior-art and extent audit—not a public architecture or standard composition (standard Dyna, Option-Critic, Horde-to-TD feed, Actor-Critic, textbook feature-to-planner wiring). **Hybrid and Monolithic Track B clause:** If a triggered submission introduces both an unpublished component and a new coupling (or a `Kernel.Agent` over a standard coupling), **C1** passes if either the coupling clears **U4** or (for a `Kernel.Agent` over a standard coupling) the unpublished component clears **U4** while **C4** enforces Frame-2 external comparators; if a Frame-2 `Kernel.Agent` triggered solely by trigger (3) is a monolithic single-mechanism architecture rather than a multi-subsystem composition, **C1** and **C2** are **N/A** (alongside multi-constituent coupling ablations **C3**(1)–(2)) while full **U1–U8**, **C3**(3) (non-learning and **U4**(4) D6 public-solver separation), and **C4** remain active.
- **C2. Non-Fabricated Compositional Obstruction Crossed:** Overcomes a concrete mechanism-level failure arising under naive/standard coupling satisfying at least one anti-fabrication criterion: **(i) Externally Documented:** derived or characterized as a concrete failure mechanism in a READ public primary source predating the work, or in an independently reviewed/owner-accepted entry of `docs/prior-art-review.md` or `docs/baseline-assessment.md` (never self-seeded by the same author or campaign), and linked to **C3**; **OR (ii) Formally Proved Across All Valid Regimes of Sound Naive Wiring:** proved in Lean 4 over sound (single-component defects/rails repaired) published wiring quantified universally over every admissible non-degenerate parameter regime. *(Hybrid clause: substitute any unpublished constituent with its closest sound prior-art baseline AND test open-loop/uncoupled wiring. Monolithic Track B clause: if a Frame-2 `Kernel.Agent` triggered solely by trigger (3) is a monolithic single-mechanism architecture, **C1** and **C2** are **N/A** and multi-constituent coupling ablations **C3**(1)–(2) are **N/A**, while full **U1–U8**, **C3**(3) (non-learning and **U4**(4) D6 public-solver separation), and **C4** remain active.)*
- **C3. Strict Non-Decomposable Lean 4 Separation (Double Ablation):** Under **U3**(1), on **one shared, non-decomposable world class and goal** (forbidding both disjoint-union padding and parallel-channel product goals whose sub-goals factor onto independent observation/action slices), Lean 4 proves the composed executing agent meets the contract while all three ablation classes fail it: (1) uncomposed constituents; (2) sound naive/published wiring failing across **all** admissible non-degenerate parameter configurations (even when **C2**(i) cites an externally documented baseline obstruction, **C3**(2)'s naive-wiring comparator must repair independent single-component baseline defects such as `#268` or a fixed default step size and quantify universally over admissible parameters); and (3) non-learning and **U4**(4) D6 public-solver comparators. *(Hybrid and Monolithic Track B clauses per **C2**: for a monolithic single-mechanism Frame-2 `Kernel.Agent` triggered solely by trigger (3), **C3**(1)–(2) are **N/A** while **C3**(3) remains active.)*
- **C4. Submission-Frame Integrity and Promotion-Time Consolidation:** (1) Uses **Frame 2** (co-designed / whole-agent Track B / Mode A per [architectural intent](architectural-intent.md) and [architectural foundation](architecture-foundation.md), with active Track-B target definitions pinned on the hot gate by `packages/acorn-contracts-verif/AcornContractsVerif/Targets/TrackBRung.frame`), where all world classes, goals, resource contracts, and ablation comparators are contract-owned external agents evaluated through the outer `Kernel.World` / `Kernel.Agent` loop with zero internal store-overwrite hooks in author-editable code (direct baseline-binary replacements under consolidation satisfy **C4**(1) whenever all ablation comparators are contract-owned external agents; retired Frame 1 is no longer an active submission frame, per [ADR-0005](adr/0005-rung-1-withdrawal-and-frame-1-retirement.md)). (2) Every action-path bias is declared in `Acorn.Departure` ([learned-only binding](learned-only-binding.md)). (3) **Promotion-time consolidation (Two-Stage Discovery, [ADR-0007](adr/0007-two-stage-discovery-and-zero-run-policy.md)):** at Stage-1 technical admission, new candidates enter cleanly as isolated competing Track B `Kernel.Agent` or experimental targets without overwriting the default baseline or piling Franken-switches onto the baseline step loop; only upon Stage-2 Default Promotion ([default promotion and demotion](prior-art-review.md#default-promotion-and-demotion)) does a consolidation pull request replace and remove superseded baseline mechanisms cleanly with zero dead profile flags or parallel legacy branches.

#### Two-Referee Aggregation, Split Verdicts, and Stage-2 Transition

1. **Unanimous Stage-1 Certification:** Stage-1 **Candidate (Formal) Discovery** status is awarded if and only if both blind referees independently record **PASS** (or explicitly permitted **N/A**) on every applicable gate, **Discovery** classification, and a clean verdict of accept on the exact head commit.
2. **Scope-Split and Any-UNRESOLVED Rules:** If referees split on structural scope, the maintainers rule on the objective code-level trigger in writing and any referee who omitted **C1–C4** completes **C1–C4** before final aggregation. If either referee records **UNRESOLVED** (such as a plausible UNREAD predecessor under **U4**/**C1** or unresolved D2 replay under **U2**), discovery status is withheld as **Unresolved** until resolved; pausing to retrieve and read a named UNREAD source does not consume a review round.
3. **Classification-Split Handling (No Cross-Editing):** Conflicting reports are never edited to agree. If both referees confirm technical soundness (**U1–U3**, **U5–U7** **PASS**, or explicitly permitted **N/A** on **U3** for sound non-claim Prior Art pull requests and on **U1** and **U3** for pure `lean/AcornVerif/` Interim Theory / Obstruction pull requests, with **U8** **N/A** where permitted for either) while disagreeing on novelty or scope classification, discovery status is not awarded. The author may answer a verifiable factual error (the maintainers rule in writing on that exact factual point and any re-read is strictly confined to it, never cross-editing subjective judgments to match the other referee), or reclassify the pull request honestly as **Prior Art** or **Interim Theory / Obstruction** so sound code and proofs merge with both reports preserved.
4. **Stage-2 Empirical Validation (Separate From PR Merge):** Upgrading a Stage-1 **Candidate (Formal) Discovery** to **Validated Discovery**—and any subsequent Default Promotion replacing the baseline agent—occurs strictly post-merge under the public-protocol / blind-worlds Pareto evaluation described in [prior art and discovery](prior-art-review.md#prior-art-and-discovery), [default promotion and demotion](prior-art-review.md#default-promotion-and-demotion), and [ADR-0007](adr/0007-two-stage-discovery-and-zero-run-policy.md), never during PR merge.

## The short review

The maintainers assign the reviewer of an ordinary change that did not pass
the validation pipeline by the rule of
assignment above, as they assign a referee, and write the assignment on the
pull request. The reviewer reads the change at its head commit, adversarially,
against what the description says the change does and against Acorn's rules
([AGENTS](../AGENTS.md)), asking three things:

- does the change do what its description says, and nothing else;
- does it leave Acorn's tracked text true;
- does it claim or change anything that calls for the referee's review.

The short review is one comment on the pull request, and stays there. A
comment counts as the short review only if it names the head commit it
read and states, in a line each, the three things it checked: that the change
does what its description says and nothing else; that it leaves Acorn's
tracked text true; and that it claims or changes nothing that calls for the
referee's review. Then it gives its findings, each with its
place, its reason and what would correct it, or says that it has none, and a
verdict of accept, revise or reject. A comment that gives only a verdict, or
only that there are no findings, does not count, and the pull request has no
clean review until one that does is posted. Findings and revision go as they do for a referee's
report: the author answers each finding written out in the review on the pull
request, such a finding stays open until the reviewer withdraws it or the
maintainers rule on it there, a finding that discloses a security
vulnerability is answered and ruled on by the private route and not on the
pull request, and after a push, or an edit of the pull request's title or
description, it has no clean review until the reviewer has read it again.
After the short review's third round, the reviewer reads the pull request
again only as [three rounds of review](#three-rounds-of-review) allows, and
that section says which findings still keep the review from being clean.
A short review is clean when it counts, its verdict is accept and no finding
is open.

## The validation pipeline's review

For an ordinary change (one that triggers none of the referee's review
conditions in [which review a pull request gets](#which-review-a-pull-request-gets)),
passing the maintainers' validation pipeline (`no-mistakes`: review, verify,
document, lint, and pull request steps) directly discharges this protocol's
review without a separate independent referee session, short review, or
redundant manual assignment or essay comment when all of the following hold:

- the maintainers' validation pipeline run reached its successful final
  outcome, with no finding open that blocks under
  [three rounds of review](#three-rounds-of-review) and with every finding
  raised in an earlier run or round whose failure would be serious or hard to
  undo, or that has been observed, closed or shown not to apply to that head;
- the pipeline's reviewer meets the rule of no same-session self-review that
  the single-maintainer interim provision above states: it ran in an
  independent fresh session that took no part in writing or fixing the change
  (the run's own fixers included) and did not review it or advise on it for its
  author (reviews issued strictly as the validation pipeline's reviewer do not
  disqualify fresh review sessions on revised commits);
- every check GitHub registers on the pull request's exact head commit
  (including the merge gate and required workflow checks) has passed;
- the validation pipeline's pull request body appendix is present on the pull
  request; and
- no human or external edit has materially altered the pull request's claims
  after the validation pipeline completed.

Minor wording inaccuracies in pipeline-generated pull request descriptions on
ordinary pull requests are an accepted risk covered by the pipeline's
pull request step and automated draft-hygiene verification rather than a
separate standalone fresh-session reading. If a post-pipeline edit materially
alters the pull request's claims—or turns it into a claim of a result, a
specification change, or any other referee-review trigger under
[which review a pull request gets](#which-review-a-pull-request-gets)—the pull
request no longer discharges review under this section and is reclassified under
[which review a pull request gets](#which-review-a-pull-request-gets).

**Patch-equivalent clean rebase.** A clean, conflict-free rebase onto main
after the maintainers' validation pipeline has already passed retains the
validation pipeline's review without requiring a redundant pipeline re-run or
independent referee session, provided that: (1) the rebased commit has verified
zero patch diff change relative to the commit that passed the validation
pipeline; (2) local `./scripts/gate.sh` passes on the rebased head; and
(3) every check GitHub registers on the rebased exact head has passed. After
any other push—such as new commits, conflict resolution that alters the patch,
or edits changing the diff—the pull request has not passed the validation
pipeline until a run of it reaches its successful final outcome for the new
head, and until then it gets the review that
[which review a pull request gets](#which-review-a-pull-request-gets) gives a
pull request that did not pass it.

The validation pipeline's review is clean when every condition above holds on
the exact head commit (or its verified patch-equivalent clean rebase) and no
finding that discloses a security vulnerability is open; any such finding is
reported, answered and ruled on by the private route, as for a referee's
report, and the review is not clean while it is open.

## Three rounds of review

Every review under this protocol, the referee's report, the short review and
the validation pipeline's review alike, stops after three rounds. A round is
one reading of the pull request by the reviewer at one head commit, with the
report, review or findings it gives; the validation pipeline's rounds are
counted over every run of it on the change. After the third round, a finding
blocks only when its failure would be serious or hard to undo, or when it has
been observed: it happened, or running code reproduced it.
[What counts as a run](../CONTRIBUTING.md#what-counts-as-a-run) and
[running a program](../CONTRIBUTING.md#running-a-program) apply to such code as to any other.
Every other finding still open after the third round is recorded on the pull
request as accepted risk, with its reason, and is no longer open; a verdict of
revise that rests only on such findings does not keep a review from being
clean—**except for discovery certification**: Stage-1 discovery certification
under [A claim of discovery](#a-claim-of-discovery) never waives any discovery
gate (**U1–U8**, or **C1–C4** when triggered) as post-round-3 accepted risk.
Any discovery gate still open after the third round blocks discovery
certification permanently for that pull request; post-round-3 accepted-risk
conversion may permit merging only if the pull request reclassifies out of
discovery (for example, as Prior Art or Interim Theory / Obstruction) and meets
all non-discovery admission rules. After the third round no further full review is made: the reviewer
reads the pull request again only to check a change that closes a finding
that still blocks, or to cover a changed head, title, description or claim,
and such a reading raises only findings that block. Whatever the route, a
pull request merges only once every finding raised in any run or round of
review on it or on its change, whose failure would be serious or hard to
undo, or that has been observed, is closed or shown not to apply to the head
that merges. Where the author and the reviewer disagree whether a finding
blocks under this rule, the maintainers rule on it in writing on the pull
request, or by the private route for a finding that discloses a security
vulnerability.

## When work is complete

Work under the referee's review is complete when its pull request has merged
and, on the head commit that merged and for the title and description it
merged with, each referee's report is clean (exact-head full report, or an
exact-head focused fresh-referee re-check over a clean conflict-free rebase of a
previously accepted head—never a prior `"revise"` head—with verified bit-for-bit
identical full diffs via
`git diff --binary <base>..<head> | git patch-id --verbatim`—alongside blob
SHAs where base files are untouched—and unchanged pull request title and
description, failing closed to a full fresh review—and a fresh Bucket-2
Technical Steward receipt where applicable—on any conflict resolution, diff or
whitespace edit, title or description edit, or intervening main change that
alters semantics or Bucket-1 boundaries per
[ADR-0012](adr/0012-competence-matched-governance-and-technical-stewardship.md))
and the gate has passed. Work
under the short review is complete when its pull request has
merged and, on the head commit that merged and for the title and description
it merged with, its short review is clean and the gate has passed. Work under
the validation pipeline's review is complete when its pull request has merged
and, on the head commit that merged and for the title and description it
merged with, that review is clean and the gate has passed.

Until then the work is submitted, under review or accepted by its referees,
its reviewer or the validation pipeline's review, and nothing calls it
complete: not its description, a commit message, a comment, or its author's
last message. A description says what the work
claims. An issue's own section on completion or acceptance says what is to be
established, and its line on the gate names one check; whether a pull request
has established it is decided here.

The owner's merge and the review of changes to the trusted base—including the
Bucket-1 human-owner vs. Bucket-2 Cross-Family Technical Stewardship split
under
[ADR-0012](adr/0012-competence-matched-governance-and-technical-stewardship.md)—are
as [triage and response](../CONTRIBUTING.md#triage-and-response) states them;
this protocol changes neither. No pull request merges before the review this
protocol gives it is clean: each referee's report, the short review or the
validation pipeline's review (plus the public human-owner confirmation URL for
Bucket-1 edits or the attributed cross-family Technical Steward receipt—or
direct interactive human-owner confirmation recorded at a public GitHub URL—for
Bucket-2 trusted-base edits, where required by
[ADR-0012](adr/0012-competence-matched-governance-and-technical-stewardship.md)
outside `ADR-0011`/`ADR-0012`'s narrow Tier-2 study-lifecycle closures—including
emergency freezes, paired Band-2 / Class-B artifacts under `/docs/studies/`,
strictly append-only `docs/studies/README.md` index entries, and strictly
append-only immutable completed-study SHA-256 pin additions in
`lean/AcornTools/Corpus/Studies.lean` matching already-merged studies on `main`
with zero edits to existing pins or executable logic).

## What the protocol does not promise

No date is promised for an assignment, a report, a short review or a merge;
the target for a first response is in
[triage and response](../CONTRIBUTING.md#triage-and-response). The protocol is a written rule
that no check of the gate executes, a referee or a reviewer can be wrong, and
no rule can see whether the three lines of a short review were written after
reading or copied as a formula. Likewise, single-account shared-credential
CODEOWNERS enforcement, off-repository local file-drawer completeness, and PR-head
execution of `lean/AcornTools/**` binaries under `./scripts/gate.sh` and hosted
CI (with all `ADR-0012` Bucket-1 contract/departure paths and Bucket-2 allowlist
entries now covered in `.github/CODEOWNERS`, verified fail-closed by
`AcornDocHygiene.checkGovernanceCodeowners`, stripped from
`"no_surface_fast_path"` `"allow_paths"`, backed on immutable meta-governance
and gate-control paths by `.no-mistakes.yaml`
`"protected_paths"` effective from the trusted default branch, and surfaced
deterministically by `./scripts/gate.sh`'s `gate: codeowners_touched` line) are
explicitly disclosed `"RESIDUAL_IRREDUCIBLE"` / process-audited boundaries bounded by layered
verification, diff audits against `origin/main`, immutable referee posting, and
the one-way freeze switch in `docs/studies/autonomous-budget.json`
([ADR-0011](adr/0011-mechanism-backed-autonomy-and-provenance-budget.md),
[ADR-0012](adr/0012-competence-matched-governance-and-technical-stewardship.md),
[verification](verification.md#review-protocol-and-the-rule-on-runs)).
