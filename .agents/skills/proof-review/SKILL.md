---
name: proof-review
description: Review Acorn diffs and PRs against proofs, typed invariants, and compiler contracts. Supplies the repository scoring standard; never requests scenario tests.
---

# Proof review

Use this standard for Acorn reviews. When `acorn-pr-review` loads it as a
scoring standard, apply these criteria inside that workflow; do not launch a
second review or simplification cycle. A referee, or a reviewer assigned
under the review protocol to give a short review, uses it as
[referee's review](#referees-review) below says. The validation pipeline's
reviewer gives the review that [the validation pipeline's
review](../../../docs/review-protocol.md#the-validation-pipelines-review) describes,
not a referee's report or a short review.

## Scoring and relevant context

Read [AGENTS](../../../AGENTS.md) for the engineering policy and
[references/proof-standard.md](references/proof-standard.md) for the review
questions and invalid findings. Apply the relevant guarantees in
docs/verification.md and use the prior-art and scientific evidence guidance when
the changed behavior touches those contracts. Credit the actual mechanism;
distinguish proven, observed, assumed, bounded and unresolved claims.

## Standalone review

1. Establish the requested diff, review scope, and whether fixes are authorized.
   Read [references/review-lenses.md](references/review-lenses.md) and run the
   applicable prompts against the actual diff. Inspect only the owners
   and supporting context relevant to their assigned guarantees. Validate each
   finding against its source and report all dispositions; scope belongs to the
   owner, and findings must not be silently deferred.
2. A report-only request ends with findings. With authorized fixes, close each
   accepted finding at the highest layer that reaches it and name that layer.
3. After fixes, read [references/repair-and-verification.md](references/repair-and-verification.md).
   Simplify the repaired surface, preserving refinement types, exhaustive matches,
   private fields, proof/gate owners, and useful rationale. Run the prescribed
   verification for the affected guarantees; do not infer behavior preservation
   from reading the diff or re-pin an unintended dynamics change.

The verification requirements in `AGENTS.md` remain authoritative. For proof, compiler or verification-documentation changes, report the observed
compiler-backed Lean theorem counts with their scope. Missing required
verification leaves the work incomplete; CI is not evidence that local proofs ran.

Report concrete findings with location, reason and needed correction, plus
material verification limits. For a review that the author runs, no separate
review ledger or evidence record is required, and one independent reviewer
serves a PR; further reviewers or repair passes need a specific unresolved
question. Successful scratch output is disposable.

## Referee's review

A referee whom the maintainers assign under the
[review protocol](../../../docs/review-protocol.md) applies this
standard report-only and adversarially, invoked in a fresh uninvolved
session via [the canonical referee prompt](../../../docs/referee-prompt.md).
For each claim of the pull request, look for the cheapest way it could be
false, or weaker than the pull request says, while every check passes. Read
the Lean statements themselves, with their binders, hypotheses and the
definitions they unfold, not their names or the description. Read the claims
against the issue's contract. Ask the questions on
[credit to learning](references/proof-standard.md#credit-to-learning) of
every claim that the agent learned something. Read the pull request's list
of computations against
[what counts as a run](../../../CONTRIBUTING.md#what-counts-as-a-run).
Under [ADR-0011](../../../docs/adr/0011-mechanism-backed-autonomy-and-provenance-budget.md),
[ADR-0012](../../../docs/adr/0012-competence-matched-governance-and-technical-stewardship.md),
and [the canonical referee prompt](../../../docs/referee-prompt.md), also
run the applicable provenance, Band-2, and Bucket-1/Bucket-2 governance checks
whenever in scope:
classify every introduced or modified runtime, learner, or agent numerical
default or structural constant under `packages/**`, `lean/Acorn/**`,
`lean/Entry/**`, or `lean/NativeApp/**` (Class-A verification, 7-gate
Class-B audit, or mandatory `"reject"` for Class C regardless of author
framing or discovery status); audit `"standing_refereed_adr0011"` Band-2
pre-registrations against `docs/studies/autonomous-budget.json` and the
orphan-study lock; evaluate every change to `.github/CODEOWNERS` paths or
governed Bucket-1 decisions strictly under the previously ratified rules on
`origin/main` (process-auditing PR-head `lean/AcornTools/**` and governance-doc
diffs directly against `origin/main`, with zero autonomous "strictly tightening"
carve-out)—outside `ADR-0011`/`ADR-0012`'s narrow Tier-2 study-lifecycle
operations (emergency `"active" -> "frozen"` freeze, paired standing Band-2
pre-registration/results-closure files without mutating completed studies,
7-gate Class-B dossiers with atomic budget increments, or strictly append-only
`docs/studies/README.md` index entries and immutable completed-study SHA-256
pin additions in `lean/AcornTools/Corpus/Studies.lean` matching already-merged
studies on `main` without altering executable predicates or existing pins),
verify Bucket-1 paths and fail-closed unlisted `.github/CODEOWNERS` paths carry
explicit human-owner confirmation recorded at a public GitHub URL, and verify
Bucket-2 closed-allowlist technical plumbing carries zero Bucket-1 weakening
plus a valid current-head 6-field cross-family Technical Steward receipt with
pairwise-distinct proposer, Steward, and Referee (or direct public human-owner
confirmation); emit a recoverable `"revise"` scope hold for a missing,
stale-head, or incomplete Bucket-2 steward receipt with zero Bucket-1 or
governance breach and no attempted stewardship bypass; and emit Verdict
`"reject"` directing an immediate `"status": "active"` -> `"status": "frozen"`
freeze in `docs/studies/autonomous-budget.json` on any Bucket-1 breach,
attempted cross-family stewardship bypass, or `ADR-0011` governance breach. Do
not repair the work. Report a finding that discloses a security vulnerability
through the private route `SECURITY.md` names, and say in the report only
that a finding of that kind is open; the report is not clean until it is
closed. What is said of that finding afterwards, the author's answer, an
objection, your reply or the maintainers' ruling, goes by that route too,
and whether a finding is of that kind is the maintainers' call. The report
counts for the head commit and for the pull request's title and description
as you read them.

Write the report in the form the protocol and
[the canonical referee prompt](../../../docs/referee-prompt.md) give: the
head commit, title, and description read; what is claimed; what is
established, claim by claim, with the statement read; the applicable
`ADR-0011` / `ADR-0012` parameter provenance, Band-2 pre-registration, Bucket-1/Bucket-2
non-self-modification, and governance-breach checks; what must change, each
finding with its place, its reason and the correction it needs; and a
verdict of accept, revise or reject (plus a freeze directive if any
governance breach is detected). Every verdict—including `"reject"`—must post
directly and unedited to GitHub (withholding only security disclosures and
marked private material, and filing with the maintainers for paired unedited
posting on discovery claims as below; never discarded for referee shopping).
A report that restates the gate's result is no report. For any pull request
claiming discovery—or if you
intend to propose discovery placement on a non-claim pull request, in which case
file privately with the maintainers without posting so a second blind referee is
assigned—apply [A claim of discovery](../../../docs/review-protocol.md#a-claim-of-discovery):
verify the 6-field blind submission manifest, grade Universal Gates **U1–U8**
plus triggered Compositional Gates **C1–C4** (when rendering a U1–U8 matrix,
grading **U3** and **U8** **N/A** on sound non-claim Prior Art pull requests
and grading **U1**, **U3**, and **U8** **N/A** on pure `lean/AcornVerif/`
Interim Theory / Obstruction pull requests), record the complete
READ/UNREAD prior-art search log and D6 public-solver check, check compositional
non-decomposability, and enforce zero post-round-3 accepted-risk waiver on
discovery gates. The report reaches the pull request as a comment and is kept
there: post it there, except for a pull request that claims a discovery (or
where you propose discovery placement), where each of the two referees files its
report with the maintainers, who post both unedited once they hold both.

A reviewer assigned to an ordinary change—one triggering none of the
[review protocol](../../../docs/review-protocol.md#which-review-a-pull-request-gets)
referee conditions—that did not pass the maintainers' validation pipeline
gives the protocol's short review with the same standard.
Read the change at its head commit, adversarially, against what its
description says and against `AGENTS.md`, asking the
protocol's three things: does the change do what it says and nothing else,
does it leave Acorn's tracked text true, does it call for the referee's
review. File one comment with the head commit read; a line for each of the
three things you checked; the findings, or that there are none; and a
verdict of accept, revise or reject. A comment with only a verdict, or only
that there are no findings, does not count as the review. A finding that
discloses a security vulnerability goes by the private route, as for a
referee's report, and the comment says only that one is open.

Maintain this skill under `.agents/skills/`.
