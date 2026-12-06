# Confirmation of the interface record

## Overview

Every world an AI agent inhabits—whether a tile grid, an interactive puzzle in ARC-AGI-3, or an embodied robot like Microduck—needs a clean, honest boundary between the world and the agent. That boundary sits at the base of [Acorn's mission](../../../MISSION.md): building a formally verified continual-learning agent guided by Rich Sutton's *Big World Hypothesis*, *one continuous experience stream*, *Options and Knowledge (OaK)*, and the *Alberta Plan for AI Research*. If a harness can secretly whisper the world's hidden state to the agent, override its actions, fabricate its rewards, or wipe its memory behind the scenes, then any claim of genuine continual learning collapses.

**Contract 1** is Acorn's universal interface rulebook for every world the agent runs in. In plain words, it guarantees four things:

1. **A clean, honest loop:** At each step, the world sends the agent only its public observation and scalar reward, the world makes at least one action from its fixed action vocabulary available, and the agent answers with one of the actions currently available.
2. **State-dependent available actions (Obligation 24 update):** Each world fixes its full vocabulary of actions in advance, and at each step it chooses a non-empty subset to make available—so a constant-action world like the tile world and a state-varying ARC-AGI-3 game that offers only `RESET` at game over both fit the exact same interface, while a broken world that reaches a dead-end state with zero available actions is ruled out.
3. **No peeking and no back-channel tampering:** Everything the agent learns comes strictly from observations and rewards. No host, viewer, or tool can alter what the agent sees, override the action it chose, replace the world's dynamics, or overwrite or reset the agent's memory—even when the world itself restarts. The viewer can only ask the run to stop, and a run that keeps receiving a stop request must eventually stop.
4. **One interface across every world:** The tile world, every ARC-AGI-3 game, and Microduck all meet this single interface without special cases.

Everything below is the exact formal Lean record of Contract 1, how it was revised under Obligation 24 to match the owner's 2026-11-20 wording for state-dependent action availability, how both the historical blind reading and the fresh unpublished Obligation 24 blind reading tested it, and which machine-checked theorems enforce it.

---

This file is the confirmation file of the intent record of contract 1 of Acorn's mission contract, the interface every world meets. It names the record's revision, gives the restatement the owner confirmed with the owner's answers, and gives the status of every consequence of the record that its explanation cannot show, with the reason for each decision made on the owner's behalf. The record, its adequacy proofs, and its consequences are Lean declarations, checked by Acorn's merge gate, `./scripts/gate.sh`, and so are both the historical blind readings (`lean/AcornVerif/Intent/WorldInterfaceBlindReading.lean`, `lean/AcornVerif/Intent/WorldInterfaceBlindCases.lean`) and the Obligation 24 unpublished blind reading and comparison (`lean/AcornVerif/Intent/WorldInterfaceBlindReading24.lean`, `lean/AcornVerif/Intent/WorldInterfaceBlindCompare24.lean`); this file states nothing a theorem proves except by naming the theorem.

## The record's revision

- Record: `AcornVerif.Intent.WorldInterface.worldInterface`, in `lean/AcornVerif/Intent/WorldInterface.lean`, with its consequences and explanation, `AcornVerif.Intent.WorldInterface.worldInterfaceExplained`, in `lean/AcornVerif/Intent/WorldInterfaceConsequences.lean`.
- Deliverable: `AcornVerif.Intent.Decisions.worldInterfaceDeliverable`, declared under lean-intent's confirmation check, and listed in the merge gate's closed list of deliverables awaiting an implementation (`AcornIntentCheck.awaiting` in `lean/AcornTools/Intent.lean`), since no theorem yet proves the executing code against it (the fifth step of rbeauchamp/acorn#213).
- Revision status (**Confirmed 2026-12-05 — Obligation 24 adopted**):
  - Prior confirmed revisions in `lean/AcornVerif/Intent/OwnersLog.lean` (`AcornVerif.Intent.Decisions.ownersLog`): `contract-1-origin` (2026-11-03), `contract-1-restatement` (2026-11-03, Lean v4.35.0, pre-squash commit `74b1f68e20b2ff27b9bdd0bc864dfda4cee5bbe6`), and `contract-1-restatement-r2` (2026-11-21, Lean v4.36.0 commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, owner answer `"confirmed"`).
  - Current Obligation 24 revision (`rbeauchamp/acorn#286`): sealed strictly locally (unpublished) at pre-rebase GPG-signed commit `244eb14c48cfd9046b237383e7cc6458072b575f` prior to launching the fresh zero-tool blind reading (`WorldInterfaceBlindReading24.lean`), wired into `AcornVerif.Intent.Required.worldInterfaceRequired` against `WorldInterface.BlindReading24.worldInterface24Blind` (`Compare24.deferredStop_separates`, `Compare24.theirs_implies_mine`), and **confirmed by the owner on 2026-12-05** (`contract-1-restatement-r3` in `OwnersLog.lean`, owner reply `"confirmed"`, Lean v4.36.0 commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, exact revision rendering `1,231` lines, SHA-256 `d74ded098b5d65f5f28921b175d81dea790d3a6bc6182767939e7d03aecfd389`). This revision replaces `fixedActions` with `someActionAvailable` to match the owner-confirmed 2026-11-20 wording of Sentence 2, replaces `rulesOutChangingActions` with `rulesOutNoAvailableActions` and `allowsChangingActions`, and keeps `AcornVerif.Intent.WorldInterface.System` 100% unchanged.

## The restatement the owner confirmed

The owner holds Acorn's intent at the level of the research of Rich Sutton, Khurram Javed and Oak Lab and of the OaK architecture. On 2026-11-03, in conversation with the agent supervising the owner's projects, the owner confirmed the initial plain restatement of all four contracts (`"yes, and ensure that each contract has citations and links to their sources"`). On 2026-11-20, after the 2026-11-18 audit of the four contracts against the published research and ARC-AGI-3's action model, the owner confirmed the reworded Sentences 2 and 7 recorded in `docs/mission-contract.md` ("Contract 1: the interface every world meets" and "The owner's confirmation of 2026-11-20"). Without its citations and labels, the 2026-11-20 owner-confirmed restatement reads:

1. Each step, the world sends the agent an observation and a scalar reward, and the agent answers with one of the actions the world makes available.
2. Each world has a set of actions that is fixed in advance, and at each step the world makes some of them available. *(Changed 2026-11-18, confirmed by the owner 2026-11-20.)*
3. Any further signal a world provides, such as a task signal, is part of the observation.
4. The observation need not reveal the world's state, and the world generates the reward outside the agent's direct control.
5. Everything the agent learns comes from these signals, never from the world's internal variables.
6. No host, viewer or tool writes what the agent learns or decides; the viewer can only stop it.
7. A world may restart, between attempts or by its own rules, as part of its own dynamics, and a restart may be the agent's own action, as ARC-AGI-3's RESET is; nothing outside the agent (a host, a viewer, a tool or a world's restart) resets the agent's memory or restarts the agent. *(Changed 2026-11-18, confirmed by the owner 2026-11-20.)*
8. Every world Acorn runs (the tile world, each ARC-AGI-3 game and the Microduck) meets this one interface.

The owners' log (`AcornVerif.Intent.Decisions.ownersLog`) records the historical 2026-11-03 origin (`contract-1-origin`), 2026-11-03 Lean v4.35.0 attachment (`contract-1-restatement`), 2026-11-21 Lean v4.36.0 confirmation (`contract-1-restatement-r2`), and the 2026-12-05 Obligation 24 confirmation (`contract-1-restatement-r3`, owner reply `"confirmed"`, SHA-256 `d74ded098b5d65f5f28921b175d81dea790d3a6bc6182767939e7d03aecfd389`). lean-intent's check decides that a logged answer is a declared owner's and names the exact revision rendering; it does not check that the owner spoke the recorded words or that a derived consequence informally follows from the restatement. Both are trusted, with this file and the history of the change that committed them.

## Whose reading the record is

The initial record was written from the 2026-11-03 restatement and lean-intent's record module after reading the executing interface's types (`Acorn.Features.Interface`, `Acorn.Features.Percept`) and the verification kernel (`AcornVerif.Kernel`), and none of the host's runs; the record module imports nothing of Acorn's executing code (only `AcornContractsVerif.LeanIntentBridge`). The Obligation 24 revision updated Clause 4 (`fixedActions` to `someActionAvailable`) and its paired consequences from the 2026-11-20 owner-confirmed restatement and Obligation 24 in `docs/mission-contract.md`, keeping `System` unchanged, and was sealed locally at pre-rebase commit `244eb14c48cfd9046b237383e7cc6458072b575f` before launching the unpublished Obligation 24 blind reading.

## Consequences shown with the record

Each consequence the explanation shows holds of the record by the theorem named in `AcornVerif.Intent.WorldInterface`. Each consequence that rules out a system rules out that one system beside its neighbour, the system that differs only in what it attacks and meets the record; the class each stands for is ruled out, wherever its intervention gives a result other than the faithful run's at a step a run takes (or reaches a dead-end state with no available action), by the property its `_fails` theorem uses: `seesObservation` (`handsState`), `keepsOwnMemory` (`resetsAtRestart`, `hostWritesMemory`), `worldGetsAnswer` (`hostOverridesAction`), `getsWorldReward` (`rewardFromMemory`), `someActionAvailable` (`stopsAtDeadEnd`), `worldMovesByItself` (`hostRestarts`), and `viewerCanStop` (`neverStops`). Where the restatement settles it:

| Consequence | Theorem | Settled by |
|---|---|---|
| every step a run takes is the closed loop of the world and the agent | `runIsClosedLoop_holds` | sentences 1, 5, 6 and 7 |
| what hosts, viewers and tools send changes nothing but whether the run goes on | `inputsOnlyStop_holds` | sentence 6 |
| the run `handsState`, which hands the agent the world's state its observation hides, is ruled out | `rulesOutHandingState_holds` (neighbour `shrouded_meets`) | sentences 1, 3 and 5 |
| the run `resetsAtRestart`, which resets the agent's memory when the world restarts, is ruled out | `rulesOutResetAtRestart_holds` (neighbour `attempts_meets`) | sentence 7 |
| the run `hostWritesMemory`, in which a host writes the agent's memory, is ruled out | `rulesOutHostWritingMemory_holds` (neighbour `base_meets`) | sentence 6 |
| the run `hostOverridesAction`, in which a host hands the world another action, is ruled out | `rulesOutOverridingAction_holds` (neighbour `base_meets`) | sentence 6 |
| the run `rewardFromMemory`, which gives the agent a reward taken from its own memory, is ruled out | `rulesOutRewardFromMemory_holds` (neighbour `holdsOne_meets`) | sentences 1 and 4 |
| the run `stopsAtDeadEnd`, whose world reaches a state with no action available, is ruled out | `rulesOutNoAvailableActions_holds` (neighbour `resetOnlyAtGameOver_meets`) | sentence 2 ("at each step the world makes some of them available") |
| a world's available actions may change from state to state, as in an ARC-AGI-3 game that makes RESET its only available action at game over | `allowsChangingActions_holds` (witness `resetOnlyAtGameOver_meets`, reaching game over by `resetOnlyAtGameOver_reaches_one`) | sentence 2 (2026-11-20 Obligation 24 wording) |
| the run `hostRestarts`, in which a host restarts the world outside its dynamics, is ruled out | `rulesOutOutsideRestart_holds` (neighbour `attempts_meets`) | sentence 7 |
| the run `neverStops`, which goes on whatever the viewer sends, is ruled out | `rulesOutUnstoppable_holds` (neighbour `base_meets`) | sentence 6 |
| some system that meets the record has a world whose observation shows nothing of its state | `hiddenState_holds` | sentence 4 |
| some system that meets the record has a world whose observation tells its states apart | `wholeState_holds` | sentence 4, whose "need not" lets an observation show the whole state |
| a world may restart by its own rules while the agent keeps its memory | `restartsByOwnRules_holds` | sentence 7 |
| a world may restart on an action of the agent's, as ARC-AGI-3's RESET does | `restartByAction_holds` | sentence 7 |
| some system that meets the record has an agent that keeps nothing of what it is given | `keepsNothing_holds` | sentence 5, which says where what the agent learns comes from and does not ask it to learn anything |
| the viewer may stop a run before its first step | `stoppedBeforeFirstStep_holds` | sentence 6 |
| a host may stop a run without the viewer asking | `hostMayStop_holds` | sentence 6, which forbids hosts to write what the agent learns or decides, and stopping is neither |

## Decided on the owner's behalf

The restatement leaves these open below the owner's level. Each was decided by the agent that carried out the work, unless another role is named, for the reason given; none is the owner's.

- **The run can take its first step** (the property `canBegin`). Some outside input lets the run take a step from the world's start and the agent's initial memory. Reason: every sentence of the restatement speaks of what happens at a step, so a system that can take none says nothing of the interface, and placing `canBegin` in `props` (with `dom := []`) avoids vacuous `Fulfilled` truth on systems whose only input is `stopRequest` (`Compare24.dom_vacuity_separates`).
- **The viewer's stop takes effect eventually, not at once** (the property `viewerCanStop`). If the viewer keeps asking the run to stop, it stops at that step or a later one. Both the historical blind reading and the Obligation 24 blind reading asked a stop request to stop the run at once; `Compare.deferredStop` separates them (`Compare.deferredStop_meets_mine`, `Compare.deferredStop_fails_theirs`, `Compare24.deferredStop_separates`). Reason: sentence 6 says what the viewer can do, not how soon, and Acorn's campaign harness reads stop requests at attempt boundaries.
- **A host may stop a run without the viewer asking** (the consequence `hostMayStop`, proved by `hostMayStop_holds`). The Obligation 24 blind reading added `continuesWithoutStop` requiring every non-stop input to continue (`Compare24.hostStops_separates`). Reason: sentence 6 forbids hosts from writing what the agent learns or decides, and stopping a run (for example at an attempt cap or campaign end) is neither.
- **At every reached state, at least one action from the world's fixed action type is available** (the property `someActionAvailable`, replacing `fixedActions` under Obligation 24). Reason: Sentence 2 as confirmed on 2026-11-20 fixes the world's action vocabulary `Act : Type` in advance and has the world make some of those actions available at each step; scoping non-emptiness to `w.Reaches` matches every other per-step clause (`seesObservation`, `getsWorldReward`, `answersAvailable`, `worldGetsAnswer`, `worldMovesByItself`, `keepsOwnMemory`), rules out dead-end states with zero available actions even if the run stops there (`stopsAtDeadEnd_fails`), admits state-dependent subsets such as ARC-AGI-3's `RESET`-only game-over state (`resetOnlyAtGameOver_meets`, `allowsChangingActions_holds`), and does not spuriously reject unreachable values of `State`.
- **The agent's own answer may return its memory to its initial value** (the consequence `ownAnswerMayReturnToInitial`, proved by `ownAnswerMayReturnToInitial_holds`). Sentence 7 as reworded on 2026-11-18 and confirmed on 2026-11-20 now states explicitly that Contract 1 governs what happens *outside* the agent (`keepsOwnMemory`), while what the agent's own step may do with its memory belongs to Contract 3 Sentence 4 (`OneStream.neverResetsItself`).
- **Off-answer behavior of `applied`, `moved`, and `kept` is unconstrained.** `worldGetsAnswer`, `worldMovesByItself`, and `keepsOwnMemory` constrain those hooks at the action and memory the agent's answer actually produces on taken steps, rather than for arbitrary unused arguments `a` or `m'`, matching the historical blind settlement (`Compare24.appliedOffAnswer_separates`, `Compare24.movedOffAnswer_separates`, `Compare24.keptOffAnswer_separates`).
- **The subject's type (`AcornVerif.Intent.WorldInterface.System`) and shape (`.value`).** Unchanged from the 2026-11-03 record: deterministic state machine with rational rewards, one agent decision per step, explicit host-interposition hooks, and plain `.value` shape (`worldInterface_o4`) so constant observations, rewards, or answers remain admitted.
- **Sentence 8 (`EveryWorldMeets`) and initial memory.** Unchanged: Sentence 8 is carried as the record's scope across worlds (`EveryWorldMeets`), and initial memory before the first step is governed by `docs/learned-only-binding.md`.

## The Obligation 24 unpublished blind reading

To test the Obligation 24 revision independently before publishing it or updating `OwnersLog.lean`, the revised `WorldInterface.lean` and `WorldInterfaceConsequences.lean` were sealed strictly locally at pre-rebase GPG-signed commit `244eb14c48cfd9046b237383e7cc6458072b575f` (zero pushes, zero PRs) before running a fresh blind formalization session.

- **Isolation and audit disclosure:** Executed in a fresh, isolated, zero-tool subagent session (`blind-formalizer` on `gemini-4-neon-xhigh`), which received only the 2026-11-20 eight-sentence plain restatement, the unchanged `System` type definition (`lines 11-48`), and `LeanIntent/Record.lean` in its prompt. Execution-log audit confirmed `send_message` only—zero file-read, search, list, shell, or web tool calls—and the Obligation 24 draft was strictly unpublished locally (`244eb14c`). **Honest single-provider caveat:** this blind session ran on the same model family as the author (unlike the historical 2026-11-03 blind reading below, which used OpenAI's `gpt-6-astra` via `codex-cli 0.166.0`).
- **Elaboration:** `lean/AcornVerif/Intent/WorldInterfaceBlindReading24.lean` (`AcornVerif.Intent.WorldInterface.BlindReading24.worldInterface24Blind`) elaborated **100% verbatim** under `lake --offline build --wfail` (zero characters changed, zero warnings).
- **Proved comparison (`lean/AcornVerif/Intent/WorldInterfaceBlindCompare24.lean`, namespace `AcornVerif.Intent.WorldInterface.Compare24`):** Every system meeting `worldInterface24Blind` unconditionally meets `worldInterface` (`theirs_implies_mine`, proving `someActionAvailable` directly from `hasContinuingInput`, `continuesWithoutStop`, and `agentAnswersAvailable`). Conversely, `mine_implies_theirs_of` proves that the remaining differences are accounted for completely by the already-settled Contract 1 boundaries below, and **zero new owner-level forks** were surfaced.

| Comparison point | Proved theorem(s) | Disposition |
|---|---|---|
| Obligation 24 Sentence 2 (state-dependent `available` with non-empty reached actions) | `theirs_implies_mine`, `resetOnlyAtGameOver_meets_both`, `stopsAtDeadEnd_fails_both` | **Exact convergence:** both records admit `resetOnlyAtGameOver` and refuse `stopsAtDeadEnd`. |
| Immediate vs. eventual viewer stop | `deferredStop_separates`, `mine_not_theirs` | Kept eventual `viewerCanStop` (already settled in original Contract 1 record for attempt-boundary stops). |
| Host stopping without viewer request (`hostMayStop` vs. `continuesWithoutStop`) | `hostStops_separates` | Kept `hostMayStop` allowed (already settled in original Contract 1 record). |
| Universal off-answer pass-through on `applied`/`moved`/`kept` vs. evaluated at `answer` | `appliedOffAnswer_separates`, `movedOffAnswer_separates`, `keptOffAnswer_separates` | Kept evaluated at `answer` (only the step's actual action/memory affect any run). |
| `dom := [hasContinuingInput]` vs. `dom := []` with `canBegin` in `props` | `dom_vacuity_separates` | Kept `dom := []` so `Fulfilled` is never vacuously true on a system whose only input is `stopRequest`. |

## The historical 2026-11-03 blind reading

OpenAI's `gpt-6-astra`, through the Codex command line (`codex-cli 0.166.0`) at reasoning effort `xhigh`, read the 2026-11-03 restatement twice in fresh ephemeral sessions (record + 34 concrete cases) before any reply was read. The verbatim historical blind record lives in `lean/AcornVerif/Intent/WorldInterfaceBlindReading.lean` (`AcornVerif.Intent.WorldInterface.OwnerIntent.worldInterfaceIntent`), and the 34 concrete cases live in `lean/AcornVerif/Intent/WorldInterfaceBlindCases.lean` (`Cases.c1` to `Cases.c34`).

- Because the historical blind record required the old 2026-11-03 `FixedActionSet`, `Compare.theirs_mine` still holds unconditionally against the Obligation 24 `worldInterface` (`worldInterfaceIntent.Meets w → worldInterface.Meets w`), while `Compare.deferredStop` and `Compare.wrongOffRun` continue to separate them (`Compare.mine_not_theirs`).
- Under Obligation 24's state-dependent `someActionAvailable`, the three cases in `WorldInterfaceBlindCases.lean` whose available action sets vary cleanly across states (`Cases.c3`, `Cases.c30`, and `Cases.c34`—where the historical reading had left case 34 open and rejected cases 3 and 30 under the old fixed-everywhere wording) now meet `worldInterface` (`Cases.c3`, `Cases.c30`, `Cases.c34`), while all 31 other verdicts remain unchanged.

## Assumptions that remain

- The plain words of the record, its explanation, and this file are trusted, not proved.
- The shape `.value`, by which O4 asks nothing (`worldInterface_o4`), is trusted; above.
- lean-intent's degenerate-subject and trivial-witness checks do not cover a subject in a higher universe (`rbeauchamp/lean-intent#43`), so no check of theirs was run; `every_world_served` establishes constructively that any world offering a single everywhere-available action (such as `RESET`) is served by a faithful run meeting `worldInterface`, and `worldInterface_pairs` establishes every `OPair`.
- That the owner gave each recorded confirmation as its source says, and that each consequence recorded as derived follows from the restatement, are trusted; lean-intent's check decides neither.
- No consequence rests on an external tool, so nothing was measured.
- The 2026-12-05 Obligation 24 blind reading ran on the same model family (`gemini-4-neon-xhigh`) under the workspace single-model policy, so `#286` criterion 5's independent cross-provider reading of the revised definitions remains open.
- That the tile world, the ARC-AGI-3 games, and Microduck meet the record is not yet proved (`rbeauchamp/acorn#213`, Obligation 13).
