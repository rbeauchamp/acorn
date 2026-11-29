---
name: Challenge
about: Propose or specify a self-contained challenge with a frozen Lean theorem, algorithm requirement, or Regula decision contract
title: ""
labels: ["challenge"]
---

<!-- An Acorn challenge is a self-contained unit of work toward Acorn's mission (MISSION.md) whose contract is an exact Lean theorem about an executable Acorn definition, a new runnable Lean algorithm with its proof, or a Regula decision contract, to be established with `./scripts/gate.sh` passing (see docs/challenges.md, docs/roadmap.md#glossary, and CONTRIBUTING.md#challenges-for-outside-contributors-and-agents); a referee reads a pull request for it against the whole contract, and it is accepted as docs/review-protocol.md states. Every accepted challenge carries exactly one kind label (`challenge:discovery` or `challenge:target`) and may carry subject labels (`subject:proof`, `subject:contract`, `subject:world`, or `subject:prior-art`). Either kind can have registered targets—Lean definitions of type `Prop` under `lean/AcornVerif/Targets/`, where a change is the owner's to make, listed in `lean/AcornVerif/Targets/Registry.lean` under this issue's number—and a target challenge can have none. Completing a challenge of either kind is not by that fact a discovery (docs/prior-art-review.md#prior-art-and-discovery). Write each paragraph and each list item on a single line. -->

## Problem and mission relevance

<!-- State what capability, algorithm gap, proof gap, contract, world model, or prior-art step this challenge addresses, how it serves Acorn's mission (MISSION.md), and the baseline commit and source modules inspected. -->

## Challenge contract

<!-- Freeze the exact contract, without weakening the statement. Lean's kernel and `./scripts/gate.sh` decide whether a theorem is proved and whether the gate's checks pass; a referee reads the pull request against the whole contract, the module touch-set included, which no check reads. The review protocol in docs/review-protocol.md decides when a pull request for it is accepted. -->

- Kind and subjects: <!-- proposed kind: `challenge:discovery` (new runnable Lean algorithm with its proof) or `challenge:target` (proof of a fixed statement about existing code); optional subjects: `subject:proof`, `subject:contract`, `subject:world`, `subject:prior-art`. The owner applies the accepted labels once the contract is exact. -->
- Registered targets: <!-- once the owner has registered them, the name of each registered target to prove, such as `AcornVerif.Targets.Json.parse_complete`, and its file. To propose a statement, write the exact Lean 4 theorem signature(s) over the executed definition here; a proposer does not add files under `lean/AcornVerif/Targets/`. To prove a registered target, state a theorem whose statement is the registered target, using the contract's definitions from the target's module, and add its entry to the list in `lean/AcornVerif/Landings.lean` (see docs/challenges.md, steps 3 and 5). Write "none" for a challenge with no registered target -->
- Decision contract or other part that is not a statement to prove: <!-- the exact Regula decision contract (`lean/Acorn/Decisions.lean`, `lean/AcornVerif/Decisions.lean`) or other change to establish, which stays frozen in this issue; write "none" where the registered targets are the whole contract -->
- Module touch-set: <!-- closed list of files the pull request may modify (such as the modules that hold the implementation or proofs in `lean/Acorn/` or `lean/AcornVerif/`, `lean/AcornVerif/Landings.lean` for a challenge with registered targets, `lean/Acorn/Decisions.lean`, `lean/AcornVerif/Decisions.lean`, `docs/` or `site/`); exclude `lean/AcornVerif/Targets/` and the trusted-base files in `.github/CODEOWNERS` unless explicitly required -->
- Audit-pin invariance: <!-- state whether the three `C-AC5` mutation-audit pins in `lean/Acorn/Host/AuditPins.lean` must remain unchanged -->
- Verification gate: `./scripts/gate.sh` passing on the exact pull request head (see the gate requirements in CONTRIBUTING.md).
