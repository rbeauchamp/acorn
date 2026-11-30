---
name: Target challenge
about: Propose or specify a target challenge with a fixed Lean theorem or Regula decision contract about existing code
title: ""
labels: ["challenge"]
---

This issue proposes a [target challenge](https://github.com/rbeauchamp/acorn/blob/main/docs/roadmap.md#glossary) (`challenge:target`): work establishing a fixed Lean 4 statement about existing executing Acorn code, or a frozen Regula decision contract, serving [MISSION.md](https://github.com/rbeauchamp/acorn/blob/main/MISSION.md). For work asking for a new runnable Lean 4 algorithm or closed-loop algorithmic composition Acorn does not have together with its proof, use the Discovery challenge template instead. Landing a target challenge is not by that fact a discovery ([prior art and discovery](https://github.com/rbeauchamp/acorn/blob/main/docs/prior-art-review.md#prior-art-and-discovery)). Filing this issue creates a proposal labelled `challenge` only; the owner applies `challenge:target` (and any optional subject labels) separately once the contract is exact and accepted.

<!-- Write each paragraph and each list item on a single line. Replace every HTML comment prompt below with exact issue-specific content. -->

## Problem and mission relevance

<!-- State the proof gap, contract gap, world model, or prior-art obligation this challenge addresses, how it serves Acorn's mission (MISSION.md), and the baseline commit and source modules inspected. -->

## Challenge contract

- Proposed kind and subjects: `challenge:target` (applied by the owner on acceptance); optional subject labels (`subject:proof`, `subject:contract`, `subject:world`, `subject:prior-art`) — <!-- list proposed subject labels or "none" -->.
- Baseline commit: <!-- exact `main` commit SHA (`git rev-parse HEAD`) to branch from and verify against -->.
- Registered targets: <!-- once the owner has registered them, list each registered target name (such as `AcornVerif.Targets.Json.parse_complete`) and its file under `lean/AcornVerif/Targets/`, with landings recorded in `lean/AcornVerif/Landings.lean` ([step 5](https://github.com/rbeauchamp/acorn/blob/main/docs/challenges.md#step-5-do-the-work)); to propose a statement, write the exact Lean 4 theorem signature(s) over the executed definition here without editing `lean/AcornVerif/Targets/`; write "none" for a target challenge with no registered target -->.
- Decision contract or other part that is not a statement to prove: <!-- exact Regula decision contract (`lean/Acorn/**/Decisions.lean`, `lean/AcornVerif/**/Decisions.lean`) or other frozen requirement in this issue; write "none" when the registered targets are the whole contract -->.
- Module touch-set: <!-- closed list of files the pull request may add or modify (include `lean/AcornVerif/Landings.lean` when registered targets are used) -->; exclude `lean/AcornVerif/Targets/` and trusted-base paths listed in [.github/CODEOWNERS](https://github.com/rbeauchamp/acorn/blob/main/.github/CODEOWNERS) unless explicitly required.
- Audit-pin invariance: <!-- state whether the three `C-AC5` mutation-audit pins in `lean/Acorn/Host/AuditPins.lean` must remain unchanged -->.
- Verification gate: `./scripts/gate.sh` passing on the exact pull request head (see [working on code and proofs](https://github.com/rbeauchamp/acorn/blob/main/CONTRIBUTING.md#working-on-code-and-proofs) and [step 7 of the challenge guide](https://github.com/rbeauchamp/acorn/blob/main/docs/challenges.md#step-7-run-the-gate)).
- Judging and recording of results: Acceptance follows [how acceptance is decided](https://github.com/rbeauchamp/acorn/blob/main/docs/challenges.md#how-acceptance-is-decided) and the [review protocol](https://github.com/rbeauchamp/acorn/blob/main/docs/review-protocol.md); landed challenges are credited on the [challenge board](https://github.com/rbeauchamp/acorn/blob/main/docs/challenge-board.md) per [what the board counts](https://github.com/rbeauchamp/acorn/blob/main/docs/challenges.md#what-the-board-counts); and counterexamples showing a statement is false are reported on the issue ([step 3](https://github.com/rbeauchamp/acorn/blob/main/docs/challenges.md#step-3-read-the-contract)).
- Working rules and pull request contents: Follow [AGENTS.md](https://github.com/rbeauchamp/acorn/blob/main/AGENTS.md), [instructions for agents](https://github.com/rbeauchamp/acorn/blob/main/docs/challenges.md#instructions-for-agents), and the rule on runs in [what counts as a run](https://github.com/rbeauchamp/acorn/blob/main/CONTRIBUTING.md#what-counts-as-a-run) and [running a program](https://github.com/rbeauchamp/acorn/blob/main/CONTRIBUTING.md#running-a-program) (closed list of permitted invocations in [.no-mistakes.yaml](https://github.com/rbeauchamp/acorn/blob/main/.no-mistakes.yaml)). Pull requests use the [pull request template](https://github.com/rbeauchamp/acorn/blob/main/.github/pull_request_template.md) and list every item in [step 8 of the challenge guide](https://github.com/rbeauchamp/acorn/blob/main/docs/challenges.md#step-8-open-the-pull-request).
