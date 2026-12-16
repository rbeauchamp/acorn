---
name: acorn-pr-review
description: Review and fix an Acorn diff or PR using its proof standards and proportionate independent review. Use for review-and-fix or pre-PR quality passes that the author runs, not read-only reviews and not the review that the review protocol assigns.
---

# Review and fix

Use the repository [proof-review standard](../proof-review/SKILL.md). Correctness comes from the actual types, executable definitions, and proofs—never scenario tests. Apply current `AGENTS.md` for verification, merge authority, and record retention.

This is the review an author runs on their own change, with a reviewer the author chooses. It discharges nothing of the [review protocol](../../../docs/review-protocol.md) for any pull request. There, [which review a pull request gets](../../../docs/review-protocol.md#which-review-a-pull-request-gets) assigns:

- **the referee's review** via [the canonical referee prompt](../../../docs/referee-prompt.md) (for any PR matching triggers (1)–(6) in [which review a pull request gets](../../../docs/review-protocol.md#which-review-a-pull-request-gets): any claim of result, specification/target/landings/Layer-0 contract-package change, runtime/learner/agent numerical default or structural constant change under `packages/**`, `lean/Acorn/**`, `lean/Entry/**`, or `lean/NativeApp/**`, any `docs/studies/**` edit including `docs/studies/README.md`, Band-2 studies, and Class-B dossiers, any `Acorn.Departure`, `lean/AcornVerif/ChallengeFindings.lean`, or `lean/AcornVerif/ChallengeBoard.lean` edit, or any verification gate, checker, CI (`.github/**`), Lake/Regula/no-comments/pin config, C/zero-JS/wire/IO-loop/viewer/audit-pin trust-boundary (`lean/os/**`, `lean/Acorn/Host/ZeroJs.lean`, `lean/Acorn/Host/Wire/**`, `lean/Entry/WireAgent.lean`, `lean/Acorn/Host/Forever.lean`, `lean/Entry/Forever.lean`, `lean/Acorn/Host/AuditPins.lean`, `lean/Acorn/Host/Viewer/**`, `lean/Acorn/Host/Telemetry/**`, `lean/NativeApp/Viewer.lean`), or top-level mission/governance/security/skill/`docs/adr/**` edit per [ADR-0013](../../../docs/adr/0013-radical-governance-simplification.md); two blind referees for discovery claims);
- **the validation pipeline's review** directly for an ordinary change triggering none of those conditions that passed `no-mistakes` with green exact-head CI and the pipeline PR body appendix; or
- **the short review** for an ordinary change that did not pass the validation pipeline.

Every model reviewer runs in an independent fresh session that took no part in writing, fixing, or advising on the work (no same-session self-review). That protocol review—never this author-side pass—decides when work is accepted. Never report work as complete on the strength of this review.

1. Identify the intended diff, relevant callers, and claimed behavior. Preserve unrelated changes. Follow changed guarantees to their actual enforcement and execution, including assumptions and admission/write paths. Read [repository bindings](references/repository-bindings.md) when those domains apply.
2. Use one independent read-only reviewer for the PR. Give it the diff, user intent, and relevant instructions without steering toward expected findings. Cover correctness, proof adequacy, documentation, and error paths together. Add a specialist only for a concrete unresolved question.
3. Validate concrete findings, fix authorized defects, and verify affected owners. Have the reviewer recheck a substantial or uncertain repair; a routine edit needs proportionate verification, not another full pass. Disclose unresolved findings or scope choices instead of silently deferring them.
4. Simplify the changed code while fixing it: reuse existing owners, remove dead work and needless indirection, and preserve invariants and rationale.
5. Run the local checks required by `AGENTS.md`. Report what changed, meaningful verification, material limits, and the computation list required by [what counts as a run](../../../CONTRIBUTING.md#what-counts-as-a-run). Do not create separate charters, coverage matrices, or verification archives; Git and the PR are the record, and referee reports stay as PR comments.

Missing proof/checks or unresolved blocking defects leave the PR unready. Maintain this skill under `.agents/skills/`.
