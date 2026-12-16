---
name: ux-review
description: Review Acorn viewer UX against docs/viewer-ux.md. Use for requested viewer UX reviews and whenever viewer UX or its normative spec changes, not for general documentation or code review. Read-only unless fixes are requested.
---

# UX review

Review the viewer whenever its presentation, displayed-data semantics, controls,
lifecycle behavior, or normative specification (`docs/viewer-ux.md`) changes.
Unrelated documentation, code comments, plans, handoffs, and skill edits do not
trigger this workflow. Review their accuracy under the applicable code or
proof-review lens.

A newcomer from Sutton, Javed, and the Oak Lab team should see within ten seconds
what the system is, what it is trying to do, and how it is doing.
Inspect the rendered page to assess that first experience.

A headline or summary metric must answer the question shown with it. Check that
a trivial or non-learning agent does not already score near its maximum, and
confirm with the owner what a high score is meant to show before presenting it
as the answer.

## Standard and evidence

`docs/viewer-ux.md` is normative for the viewer. Read its relevant clauses and
[references/review-standard.md](references/review-standard.md) for repository
invariants and design references. A violated spec or repository rule is a defect;
a preference where both are silent is explicitly design judgment.

Inspect the actual rendered build at the affected sizes. Choose the inspection
by what it needs to show. The [capture guidance](references/capture-evidence.md)
covers the browser checks for both paths.

- **Default review.** Use the exact stopped-viewer recipe in
  [Driving the viewer](../../../.no-mistakes.yaml). Its child is `false`, so
  pressing Start exercises failure handling without stepping a learner.
  Keep the required stopped and fault checks even when live inspection is
  authorized. Report any unobserved states explicitly.
- **Owner-authorized design inspection.** A running map, a populated score or
  an earlier buffered frame can expose layout and interaction problems that
  the empty page cannot. If the change's intent records the owner's explicit
  authorization, inspect only the runs, controls and states that authorization
  covers. Follow [Running a program](../../../CONTRIBUTING.md#running-a-program)
  and the runbook's startup, file, memory and shutdown rules. A request for a
  redesign or a screenshot alone grants no permission to step a learner.

Use these observations to refine the interface. Keep them separate from
zero-run PR validation, proofs and claims about learning. See the
[review prompts](references/review-workflow.md) for the relevant UX questions.
One reviewer can cover them together; there is no fixed nine-agent review,
capture manifest or repeated full pass.

Validate findings against the rendering, DOM and applicable spec. Distinguish a
spec violation from design judgment. If fixes are authorized, make them and
recheck the affected rendering and gates. Report concrete findings, remaining
uncertainty and useful screenshots in the PR; successful capture scratch is
disposable. A read-only request ends with the findings.

The viewer may supervise lifecycle as INV-1 permits, but must not influence
agent decisions. Preserve unknown values and named windows, source traceability,
fault visibility, and zero client JavaScript (INV-2). Do not introduce scenario tests,
new studies, or a visual-regression harness to close a UX review.

Maintain this skill under `.agents/skills/`.
