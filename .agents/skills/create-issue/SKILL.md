---
name: create-issue
description: Draft or publish an Acorn GitHub issue with mission context, evidence and verifiable completion criteria. Use for issue-writing requests, not implementation or PR creation.
---

# Create an Acorn issue

Produce an issue a contributor can complete from a fresh session. Capture the
reasoning and constraints that affect decisions; scale detail to the work. A
small defect may need only a few paragraphs. For research, cross-module work or
an explicitly comprehensive handoff, read [handoff guidance](references/handoff.md).

## Establish the work

Confirm the target repository from the checkout/remote and the user's request.
Inspect relevant existing issues and PRs to avoid duplicating work; distinguish
an existing issue to update from a related one with different scope. Resolve
only consequential ambiguity with the user. An issue-writing request authorizes
its requested publication, not implementation, a study or additional issues.
Honor draft-only requests.

Before drafting or publishing any Acorn issue, enforce the
[Mission Value-Stream Admission Gate](../../../docs/mission-admission.md):

1. Classify the work into exactly one Value-Stream Tier—`tier:1-mission`
   (direct mission closure: `acorn-agent v2`, Phase-0-cleared discoveries,
   executable contracts, and Frame 2), `tier:2-multiplier` (time-boxed
   quantified-ROI CI/tooling speedups, security, or gate integrity—must include
   an explicit, measurable exit criterion), or `tier:3-auxiliary` (viewer,
   Microduck, frozen v0 / archived Rung-1 surfaces, non-blocking docs, or
   cosmetic refactors)—and apply the corresponding `tier:*` label on
   publication.
2. Check all six hard technical solvency red lines: zero net unwired leaf
   (Bucket E) growth in hot default build targets (name the live mission root
   importing any new hot Lean module in the same PR or a linked `<= 7`-day
   closing PR), zero frozen v0 or withdrawn Rung-1 expansion, zero hot-gate
   re-coupling or unexplained Mathlib/CI regression, Phase-0 clearance before
   `> 500` lines of discovery Lean and blind specification read-back before
   stacking proofs on new or edited contracts, closure-first priority with active
   non-security WIP `<= 6`, and Band 1/2/3 balance.
3. Keep `tier:3-auxiliary` low-priority (prefer `tier:1-mission` and
   quantified-ROI `tier:2-multiplier` unless an auxiliary fix is genuinely
   valuable, fixes a build break, or is explicitly requested).
4. Match the repository's structured issue templates under
   `.github/ISSUE_TEMPLATE/` (including `mission_feature.yml` for feature,
   architecture, and engineering work; blank issues are disabled in
   `.github/ISSUE_TEMPLATE/config.yml`).

Explain the concrete contribution to [Acorn's mission](../../../MISSION.md):
continual learning, representation, prediction, control, planning, or an
enabling correctness/resource requirement. Use current
[design](../../../docs/design.md), [frontier](../../../docs/frontier.md)
and [admission register](../../../docs/prior-art-review.md) only where relevant.
Prefer one bounded issue; propose a split or project when independently
completable outcomes or dependencies justify it. Do not create them unasked.

## Ground and bound the issue

Inspect the actual source/proof owners behind decision-bearing claims. Record the
baseline commit and durable source links. Separate implemented facts, observed
behavior, deductions, hypotheses and unknowns. Read theorem hypotheses and
execution linkage; a name or passing check does not establish the intended
property. Verify paper citations against primary sources, with precise sections
or equations where the algorithm depends on them. If evidence is unavailable,
name the gap instead of inventing a diagnosis or citation. A Regula rule ID
refers to the Regula release pinned in `lean/lakefile.lean` unless the statement
names another; that release publishes no rule pages, so cite its README or
`specification/README.md` at its tag where a statement needs the rule's text, as
the [Regula skill](../regula/SKILL.md) states.

Define the outcome, scope, remaining design decisions, relevant owners and
observable completion criteria. Preserve the user's accepted constraints and
rationale without requiring the prior conversation. Link canonical repository
policy rather than copying it; include the concrete verification obligations
that determine this issue's completion. Follow current [AGENTS](../../../AGENTS.md)
and [scientific evidence guidance](../../../CONTRIBUTING.md#scientific-evidence).
When drafting a contributor [challenge](../../../docs/roadmap.md#glossary)
([challenges guide](../../../docs/challenges.md),
[challenges for outside contributors and agents](../../../CONTRIBUTING.md#challenges-for-outside-contributors-and-agents)),
apply the challenge label with exactly one kind label (`challenge:discovery` or
`challenge:target`) and the relevant subject labels (`subject:proof`,
`subject:contract`, `subject:world`, `subject:prior-art`); never state that a
target challenge must have a registered target, that a discovery challenge needs
no proof, or that a landed challenge of either kind is by that fact a discovery.
Do not solve the implementation or run a learning campaign to write the issue.

## Publish and finish

Check the draft as a fresh-session handoff: can the next contributor locate the
evidence, tell facts from open questions, choose the permitted next action and
recognize completion? Remove irrelevant headings, repeated policy and speculative
requirements. Review the body for private material before publishing.

Use the available GitHub connector or CLI; prefer `gh-axi` when installed, with
`gh` as a fallback. Send multiline Markdown through a structured body argument
or a UTF-8 body file. Apply only justified, existing metadata. Read back the
published issue and verify its repository, title, full body and requested
metadata. If creation returns ambiguously, look for the created issue before
retrying; if unresolved, retain the draft and report the uncertainty rather
than risk duplicates. Finish with the issue link, or the complete draft when
publication was not requested. Stop before starting the issue's work.
