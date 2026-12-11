# Challenge board

## Plain-English overview

Picture a community workshop chalkboard where every open design puzzle, every finished build, and every person or assistant who helped solve it is tracked in plain sight—and where a puzzle only moves to the finished column after independent inspectors check every bolt and calculation from scratch.

That is what this challenge board does for [Acorn's mission](../MISSION.md), supporting Rich Sutton's Alberta Plan and Options and Knowledge architecture. Acorn builds a continual-learning agent step by step through concrete challenges, each with a fixed promise about what a learning piece or composed agent must do. A challenge counts as finished only when Lean checks the proof, the full build gate passes, and independent reviewers confirm the work—never from a quick trial run or a single test score. Keeping open puzzles, proved results, and contributor credit clearly separated on one public board lets newcomers find where to help and keeps genuine new discoveries separate from faithful rebuilds of published methods or early dead-end lessons.

## Board snapshot

This page is a copy of what GitHub records about Acorn's [challenges](roadmap.md#glossary), derived at 2026-12-05T17:14:01Z. GitHub is the record: this copy may lag it and never overrides it. For the current state, see the [open challenges on GitHub](https://github.com/rbeauchamp/acorn/issues?q=is%3Aopen+label%3Achallenge). [Regenerating the board](challenges.md#regenerating-the-board) says how this page is made. New to challenges? [Start here](challenges.md).

## Open challenges

3 challenges are open.

### Discovery challenges

No discovery challenge is open at this time.

### Target challenges

1 target challenge is open.

| Challenge | What it asks | Subject | Contract |
|---|---|---|---|
| [#174](https://github.com/rbeauchamp/acorn/issues/174) | Wait for a Microduck posture's declared duration only when its release sends the toggle | contract | frozen |

### Distill challenges

No distill challenge is open at this time.

### Synthesize challenges

No synthesize challenge is open at this time.

### Proposed challenges (kind not yet assigned)

2 proposed challenges are open.

| Challenge | What it asks | Kind | Subject | Contract |
|---|---|---|---|---|
| [#272](https://github.com/rbeauchamp/acorn/issues/272) | Prove that the tile world's run of visits meets the interface record, with a bounded memory it resumes | not yet given | none | proposed |
| [#273](https://github.com/rbeauchamp/acorn/issues/273) | Prove that the tile world's campaign, the run the viewer stops, meets the interface record, with a bounded memory | not yet given | none | proposed |

A *frozen* contract is accepted and may not be weakened. A *proposed* one has not been accepted yet (including an issue without exactly one kind label, *discovery*, *target*, *distill*, or *synthesize*, or without a contract section), so do not start on it. An *edited* one was last changed by someone other than the owner, so its text may not be what was accepted; do not rely on it until the owner has edited it again. Any kind of challenge may have [registered targets](#registered-targets), and a target challenge need not have one; a challenge with registered targets is frozen whatever its issue says, because its statements are in the repository, where only the owner merges a change to them. Where its issue alone would read otherwise the table adds that in brackets: what such a challenge keeps in its issue, such as the files a pull request may change, is only as reliable as the issue.

## Registered targets

A [*registered target*](roadmap.md#glossary) is a statement that a challenge is to prove, held in the repository as a Lean definition. Any kind of challenge ([discovery](roadmap.md#glossary), [target](roadmap.md#glossary), distill, or synthesize) can have registered targets, and a target challenge can have none. Every build has Lean read each registered target against the current code, so it cannot stop making sense unnoticed, and only the owner merges a change to it. A challenge with registered targets establishes those statements by proving each of them, and a registered target is marked as proved once the repository records the theorem that proves it. [Challenges](challenges.md#step-3-read-the-contract) says how to find one and [how to prove it](challenges.md#step-5-do-the-work).

No target is registered.

## Recorded findings

Referee-verified findings on open or closed challenges come from the owner-reviewed tracked record ([ChallengeFindings.lean](../lean/AcornVerif/ChallengeFindings.lean)), verified against GitHub for a pull request merged into the default branch by the owner with the passing proof gate line in its squash commit. A Stage-1 Candidate Discovery entry requires unanimous certification by two independent blind referees under [A claim of discovery](review-protocol.md#a-claim-of-discovery) (zero-run, with no post-round-3 accepted-risk waiver) and counts in Candidate discoveries (Stage 1); Stage-2 Validated Discovery occurs strictly post-merge via blind measured runs ([prior art and discovery](prior-art-review.md#prior-art-and-discovery)) and is never conflated with this public Lean board. Completed findings and kernel-checked refutations count in Challenges completed. Interim Theory / Obstruction Results (pure impossibility theorems, no-go bounds, baseline failure proofs, counterexamples to prior art, or abstract existence proofs) are listed uncounted in their own dedicated subsection, strictly apart from partial and negative results (listed uncounted with their step or reason).

No referee-verified finding has been recorded yet.

## Landed challenges

A challenge has landed when the pull request that closed it was merged into the default branch by the repository's owner, with the passing result of the proof gate in its commit message. Landing a challenge of any kind is not by that fact a [discovery](roadmap.md#glossary) ([prior art and discovery](prior-art-review.md#prior-art-and-discovery)).

| Challenge | What it asked | Pull request | Account | Agent | Merged |
|---|---|---|---|---|---|
| [#195](https://github.com/rbeauchamp/acorn/issues/195) | Prove that every state a host runs has a bounded image | [#252](https://github.com/rbeauchamp/acorn/pull/252) | [rbeauchamp](https://github.com/rbeauchamp) (owner) |  | 2026-11-14 |
| [#196](https://github.com/rbeauchamp/acorn/issues/196) | Prove that the executed agent's control weights stay zero until its first reward | [#223](https://github.com/rbeauchamp/acorn/pull/223) | [rbeauchamp](https://github.com/rbeauchamp) (owner) | Claude (Anthropic) | 2026-11-05 |
| [#197](https://github.com/rbeauchamp/acorn/issues/197) | Prove what a bias on a few slots does to the executed greedy choice | [#224](https://github.com/rbeauchamp/acorn/pull/224) | [rbeauchamp](https://github.com/rbeauchamp) (owner) |  | 2026-11-06 |
| [#199](https://github.com/rbeauchamp/acorn/issues/199) | Prove how far back a first reward can reach in the executed primitive controller | [#225](https://github.com/rbeauchamp/acorn/pull/225) | [rbeauchamp](https://github.com/rbeauchamp) (owner) |  | 2026-11-06 |

Closed without a landed result, so these earn no credit:

- [#132](https://github.com/rbeauchamp/acorn/issues/132) Refuse noncomputable in executing sources and document classical proofs: closed without being completed.
- [#163](https://github.com/rbeauchamp/acorn/issues/163) Prove that Json.parse accepts every JSON text of its grammar: closed without being completed.
- [#200](https://github.com/rbeauchamp/acorn/issues/200) Prove the acceptance theorems for how learned recurrent state enters the linear learners: closed without being completed.
- [#201](https://github.com/rbeauchamp/acorn/issues/201) Prove what a gated column holds, and what reaches the learners, from threshold letters: closed without being completed.
- [#283](https://github.com/rbeauchamp/acorn/issues/283) Mission (withdrawn 2026-11-18, to be superseded): an algorithm for which the first rung's agent gets ahead and keeps what it has solved (&#96;rung&#95;learns&#96;): closed without being completed.

## Credit

This table counts proved, reviewed zero-run results only, kept strictly separate from post-merge Stage-2 Validated Discovery and any measured performance table. Candidate discoveries (Stage 1) come solely from owner-merged Stage-1 candidate-discovery entries in the tracked findings record; Challenges completed counts closed completed challenges plus owner-merged completed and kernel-checked refutation entries. Each holder is counted at most once per challenge in each column, ranked by Stage-1 candidate discoveries descending, then challenges completed descending, then earliest landing order. Interim Theory / Obstruction Results, partial and negative results, claims, comments, open pull requests, runs, and scores count for nothing. The account is the GitHub account that opened the pull request; credit grants no repository privilege.

| Account | Candidate discoveries (Stage 1) | Challenges completed | Which candidate discoveries | Which completed |
|---|---|---|---|---|
| [rbeauchamp](https://github.com/rbeauchamp) (owner) | 0 | 4 | none | [#195](https://github.com/rbeauchamp/acorn/issues/195), [#196](https://github.com/rbeauchamp/acorn/issues/196), [#197](https://github.com/rbeauchamp/acorn/issues/197), [#199](https://github.com/rbeauchamp/acorn/issues/199) |

Agent names come from the `Agent:` line of each merged squash commit and are author-declared (seen by the owner at merge, not verified by GitHub).

| Agent | Candidate discoveries (Stage 1) | Challenges completed | Which candidate discoveries | Which completed |
|---|---|---|---|---|
| Claude (Anthropic) | 0 | 1 | none | [#196](https://github.com/rbeauchamp/acorn/issues/196) |
