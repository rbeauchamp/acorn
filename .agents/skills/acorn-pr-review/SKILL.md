---
name: acorn-pr-review
description: Review and fix an Acorn diff or PR using its proof standards and proportionate independent review. Use for review-and-fix or pre-PR quality passes that the author runs, not read-only reviews and not the review that the review protocol assigns.
---

# Review and fix

Use the repository [proof-review standard](../proof-review/SKILL.md). Correctness
comes from the actual types, executable definitions and proofs; no scenario tests.
Apply current `AGENTS.md` for verification, merge authority and record retention.

This is the review an author runs on their own change, with a reviewer the
author chooses. It discharges nothing of the
[review protocol](../../../docs/review-protocol.md), for any pull
request. There
[which review a pull request gets](../../../docs/review-protocol.md#which-review-a-pull-request-gets)
says which review the pull request gets: the referee's review invoked via
[the canonical referee prompt](../../../docs/referee-prompt.md) (for any
claim of result, specification change, introduction or modification of any
runtime, learner, or agent numerical default or structural constant under
`packages/**`, `lean/Acorn/**`, `lean/Entry/**`, or `lean/NativeApp/**`
requiring provenance audit under
[ADR-0011](../../../docs/adr/0011-mechanism-backed-autonomy-and-provenance-budget.md),
Tier-2 `"standing_refereed_adr0011"` Band-2 pre-registration, or any
`.github/CODEOWNERS` path or
[ADR-0012](../../../docs/adr/0012-competence-matched-governance-and-technical-stewardship.md)
Bucket-1/Bucket-2 governed decision) or the short review (for an ordinary change
triggering none of those referee conditions that did not pass the validation
pipeline), each from a reviewer assigned under the protocol's rule of
assignment (with that rule governing when an uninvolved person is eligible
and how the single-maintainer standing designation applies), or the
maintainers' validation pipeline's review for a pipeline-passed ordinary
change that triggers none of those referee conditions. Any
model reviewer must run in an independent fresh session that took no part
in writing, fixing, advising on, or issuing a Bucket-2 Technical Steward
receipt for the work (no same-session self-review).
That review—a referee's report or short review comment on the pull request,
or the validation pipeline's review for a pipeline-passed ordinary
change—decides whether the work is accepted. Never report work as complete
on the strength of this review.

1. Identify the intended diff, relevant callers and claimed behavior. Preserve
   unrelated changes. Follow changed guarantees to their actual enforcement and
   execution, including assumptions and admission/write paths. Read
   [repository bindings](references/repository-bindings.md) when those domains apply.
2. Use one independent read-only reviewer for the PR. Give it the diff, user intent
   and relevant instructions, without steering it toward expected findings.
   Cover correctness, proof adequacy, documentation and error paths together.
   Add a specialist only for a named question the review cannot resolve; do not
   run a fixed set of agents or repeated full passes.
3. Validate concrete findings, fix authorized defects and verify affected owners.
   Have the reviewer recheck a substantial or uncertain repair; a routine edit
   needs proportionate verification, not another full review. Disclose unresolved
   findings or larger scope choices instead of silently deferring them.
4. Simplify the changed code while fixing it: reuse existing owners, remove dead
   work and needless indirection, preserve invariants and useful rationale. This
   is part of implementation/review, not a separate trio of review jobs.
5. Run the local checks required by `AGENTS.md`. Report what changed, meaningful
   verification and any material limits in the PR, with the list of every
   computation made on the agent that
   [what counts as a run](../../../CONTRIBUTING.md#what-counts-as-a-run) asks
   for. Do not create a charter, coverage matrix, ledger, attestation,
   transcript or verification archive for this review. A referee's report is
   not such a record: it is a comment on the pull request and is kept.

Missing proof/checks or unresolved blocking defects leave the PR unready. A clean
review is not a universal correctness claim, and it is not completion: the
review protocol decides when work is complete. Git and the PR are the engineering
record; scratch and successful raw logs are disposable. Maintain this skill
under `.agents/skills/`.
