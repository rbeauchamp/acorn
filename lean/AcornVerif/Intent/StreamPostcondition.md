# Confirmation of the Mode-B stream-reward postcondition record (`streamPostcondition`)

## Overview

Imagine judging whether an AI agent is truly learning over its entire life in an unfamiliar world—not just pulling off a lucky score on one hand-picked attempt, and not coasting on a fixed trick. Suppose the agent starts cold and plays continuously across a whole horizon of steps, collecting a scalar reward at every tick. To count as *genuinely achieving goals* under [Acorn's mission](../../../MISSION.md)—guided by Rich Sutton's *Big World Hypothesis*, *one continuous experience stream*, *Options and Knowledge (OaK)*, and the *Alberta Plan for AI Research*—the agent must earn more total lifetime reward over its whole stream than three tough shortcuts:

1. **A memoryless agent** that keeps nothing of its experience from step to step;
2. **A blindfolded agent** (in three-rival mode, on worlds where seeing matters) that reads only its reward and ignores observations; and
3. **An equally bounded agent that stops learning early**, carrying the same memory/resource limit but counterfactually freezing its learning at a cutoff before the horizon.

On top of out-earning those shortcuts over the whole stream, the agent must solve a goal early enough to leave room for later checks, keep solving what it has solved (up to a declared lapse budget for exploration) while the problem stays the same, and be able to solve it again if the problem drifts away and later returns.

**`streamPostcondition`** is Acorn's formal Lean rulebook (Mode B) for that lifetime stream-reward promise, superseding the legacy Mode A per-attempt `untilPaid` postcondition on Rung 2+ classes. Everything below records the exact Lean formalization (`streamPostcondition`), its proved consequences and adequacy theorems, the independent blind formalization (`streamPostconditionBlind`) and our machine-checked bidirectional comparison—including **one genuine owner-level fork** caught by the blind reading on whether goal states must pay positive reward, positive reward must occur only at goal states, or both—along with the honest Step-3 isolation disclosure and remaining assumptions.

---

This file is the confirmation document for Acorn's Mode-B stream-reward postcondition intent record `streamPostcondition` (`rbeauchamp/acorn#286`, `docs/mission-contract.md` Obligations 22, 25, 27, and 28). It names the record and its revision status, gives the plain-word postcondition restatement formalized by this record, highlights the owner-level fork surfaced by the blind comparison, tabulates proved consequences and adequacy theorems, explains every decision made on the owner's behalf, reports the independent Step-3 blind reading (including every exact minimal elaboration fix) together with its machine-checked bidirectional comparison, and states the assumptions that remain. The record, its adequacy proofs, its consequences, and the blind reading and comparison are Lean declarations checked by Acorn's build and merge gate; this file states nothing a theorem proves except by naming the theorem.

## The record's revision

- Record: `AcornVerif.Intent.StreamPostcondition.streamPostcondition`, in `lean/AcornVerif/Intent/StreamPostcondition.lean` over subject type `AcornVerif.Intent.StreamPostcondition.StreamTrial`, with consequences in `lean/AcornVerif/Intent/StreamPostconditionConsequences.lean` and Mode-A/Mode-B mission-theorem separation in `lean/AcornVerif/Intent/MissionTheorem.lean`.
- Blind reading and comparison: `AcornVerif.Intent.StreamPostcondition.BlindReading.streamPostconditionBlind` in `lean/AcornVerif/Intent/StreamPostconditionBlindReading.lean`, and exact conditional bridges plus bidirectional separating witnesses in `lean/AcornVerif/Intent/StreamPostconditionBlindCompare.lean` (`AcornVerif.Intent.StreamPostcondition.Compare`).
- Confirmation status: **Awaiting owner confirmation and `OwnersLog.lean` adoption (`rbeauchamp/acorn#286`, Obligations 22, 25, 27, 28).** `streamPostcondition` is not yet registered as a `LeanIntent.Deliverable` in `lean/AcornVerif/Intent/Decisions.lean` or logged in `lean/AcornVerif/Intent/OwnersLog.lean`; registration and log append follow owner resolution of the goal-to-reward fork below and confirmation of the unified `#286` packet.

## The restatement formalized by this record

On 2026-11-03 the owner confirmed the postcondition restatement and forks F-A and F-B (`docs/mission-contract.md`, "The owner's confirmation of 2026-11-03"). On 2026-11-17 the owner settled horizon-bounded retention with allowed lapses (`#248`). On 2026-11-20 the owner confirmed the updated Sentences 3 and 5 widening the comparison to all three rival kinds over plain total stream reward up to the horizon. On 2026-11-30 the owner confirmed the Mode-B design (`totalStreamReward` over deduplicated `counted`, `ComparisonMode.twoRivals` vs `.threeRivals`, and counterfactual freezing `FreezesOnTrial` under a contract-supplied `WithinBound`). Without citations or labels, the six plain-word sentences read:

1. What the agent pursues is reward, the world's scalar signal.
2. In every class Acorn proves, reaching a member's goal reaches the agent as reward. The class states its whole reward function, how reward is aggregated and how long attempts last, so that a lemma can show, for the agents compared and on the attempts counted, that one agent earns more reward than another exactly when it solves more members. A promise about reward and a promise about members solved are then the same statement, in both directions.
3. Over its one stream up to the class's horizon, the agent earns more reward in total across the class than each of these could: an agent that keeps nothing of its experience; an agent that reads at most its reward; and an agent within the stated bound that, from a time the class states relative to its horizon, stops changing what the contract declares it has learned.
4. Once it has solved a problem, it keeps solving it while that problem stays the same; beyond its capacity it may give up what it no longer needs, but it keeps the ability to learn it again.
5. Success is measured as reward summed over the agent's whole stream up to the class's horizon. On classes in visits, separation, retention and the count of lapses are lemmas toward that promise. A bound on how long learning takes comes next.
6. Nothing is promised about optimal behaviour or about success on a first encounter.

## Owner-level fork surfaced by the blind comparison

The independent blind formalization caught **one genuine mission-level fork** directly in Sentence 2 ("reaching a member's goal reaches the agent as reward"):

### Fork S1 — Goal-to-reward direction (`rewardMatchesGoal` vs `blindGoalReachesAsReward`)

- **`streamPostcondition` (`rewardMatchesGoal`)** currently writes **`0 < reward → goal = true`** along the learner's pre-horizon run: positive reward can occur *only* at goal states (blocking non-goal shaping rewards), **but** it allows a goal state to pay `0` reward (`unpaidGoalTrial_meets_mine`, `unpaidGoalTrial_fails_theirs` in `StreamPostconditionBlindCompare.lean`, where `rewardOnlyLearner` achieves `hit0` at `t = 1` with `goal = true` and `reward = 0`).
- **`streamPostconditionBlind` (`blindGoalReachesAsReward`)** writes the opposite implication **`goal = true → 0 < reward`** on reachable states: reaching a goal *always* pays positive reward, **but** it allows positive reward on non-goal states (`shapingRewardTrial_meets_theirs`, `shapingRewardTrial_fails_mine`, where non-goal state `ask0` pays `+1` reward on step `0`).

**Three choices for the owner:**
1. **Option A (keep `0 < reward → goal = true`):** Forbid positive reward outside goal states, accepting that some goal states may pay `0` (as long as enough goal states pay to beat all rivals).
2. **Option B (switch to `goal = true → 0 < reward`):** Guarantee every reachable goal pays positive reward, accepting non-goal shaping rewards.
3. **Option C (require both directions — Recommended: `0 < reward ↔ goal = true` on counted members before the horizon, or both `0 < reward → goal = true` on pre-horizon runs and `goal = true → 0 < reward` on reachable/pre-horizon goal states):** Guarantees both that reaching a goal *always* reaches the agent as positive reward (ruling out `unpaidGoalTrial`) and that positive reward never leaks onto non-goal states (ruling out `shapingRewardTrial`). Note that `streamBase` (`twoPhaseTrial`) and `twoRivalsRewardOnlyTrial` already satisfy both directions.

A second, narrower technical difference—horizon-unbounded counterfactual freezing (`FreezesOnTrial`) vs. horizon-bounded stopping (`blindStopsLearningFrom`, separated only when `WithinBound` admits a rival that freezes during `[stopStep, horizonSteps)` and thaws at `t ≥ horizonSteps` while excluding its permanently frozen twin)—is documented below and surfaced as a secondary check (`thawingTrial_separates_stoppingRival`).

## Whose reading the record is

`streamPostcondition` and `StreamPostconditionConsequences` were written on 2026-11-30 from the owner-confirmed 2026-11-20 restatement and 2026-11-30 Mode-B design decisions. `lean/AcornVerif/Intent/StreamPostcondition.lean` imports only `AcornVerif.Intent.Postcondition` plus `Mathlib.Algebra.Order.Field.Rat` and `Mathlib.Tactic.NormNum` (zero executing `Acorn` declarations).

## Consequences and adequacy theorems

The following consequences are proved in `AcornVerif.Intent.StreamPostcondition` (`lean/AcornVerif/Intent/StreamPostcondition.lean` and `lean/AcornVerif/Intent/StreamPostconditionConsequences.lean`):

| Consequence | Theorem | Settled by |
|---|---|---|
| the learning agent keeps something of its experience (`¬ KeepsNothing w.agent`) | `streamLearnerKeepsSomething_holds` | sentence 3 (rival 1) |
| the learning agent does not counterfactually freeze at `stopStep` (`¬ FreezesOnTrial w w.agent w.stopStep`) | `streamLearnerNotFreezes_holds` | sentence 3 (rival 3) and shared `WithinBound` |
| in `.threeRivals` mode, the agent does not act as a reward-only agent (`¬ RunsAsRewardDriven w w.agent`, `¬ RewardDriven w.agent`) | `streamThreeRivalsNotRewardDriven_holds`, `streamThreeRivals_refuses_rewardDriven` | sentence 3 (rival 2) |
| in `.threeRivals` mode, perceiving decides the class stream-reward promise (`PerceivingDecidesPromise`, with `PerceivingDecidesPromise.actions_differ`) | `streamThreeRivalsPerceivingDecidesPromise_holds` | sentence 3 (rival 2) and Contract 2 (e) |
| the class counts at least one member (`w.counted ≠ []`) | `streamCountsSomeMember_holds` | sentence 3 (strict reward inequality) |
| both attempt length and horizon are positive (`0 < w.length ∧ 0 < w.horizon`) | `streamHorizonPositive_holds` | sentences 3 and 5 (`stopStep < horizonSteps`) |
| allowed lapses leaving no room before the horizon cannot meet the record | `stream_unmet_of_lapses`, `streamRulesOutTooManyLapses_holds` | sentence 4 |
| the agent solves some counted member early enough to leave more than `lapses` later attempts before `horizon` | `streamLearnerSolvesInTime_holds` | sentences 4 and 5 |
| duplicate counted members (`streamDuplicateCounted`), cutoff at/past horizon (`streamLateCutoff`), no goal (`streamNoGoal`), and unbounded learner (`streamUnbounded`) are each ruled out | `streamRulesOutDuplicateCounted_holds`, `streamRulesOutLateCutoff_holds`, `streamRulesOutNoGoal_holds`, `streamRulesOutUnbounded_holds` | sentences 2–5 |
| in `.twoRivals` mode (non-(e) classes), a reward-only learner may meet the record (`twoRivalsRewardOnlyTrial`) | `streamTwoRivalsAllowsRewardOnly_holds` | Contract 2 (e) separation from "big" |

Adequacy obligations proved in `lean/AcornVerif/Intent/StreamPostcondition.lean`:
- `streamPostcondition_o2` (`O2 streamPostcondition`)
- `streamPostcondition_o2Run` (`O2Run streamPostcondition`, witnessed by `streamBase`)
- `streamPostcondition_o3` (`O3 streamPostcondition`, refuting every one of the 11 clauses)
- `streamPostcondition_o4` (`O4 streamPostcondition`)
- `streamPostcondition_o5_widest` (`O5 streamPostcondition .widest`) and `streamPostcondition_not_o5_eq` (`¬ O5 streamPostcondition .eq`)
- `streamPostcondition_pairs` (`OPair (Pair.whole streamPostcondition c) (fun _ => True)` for every `c ∈ streamPostcondition.props`)

## Decided on the owner's behalf

Below the owner's level, the agents made the following design choices:

- **Subject type (`StreamTrial`) and shape (`.value`).** Bundles the world class, deduplicated `counted`, `length`, `horizon`, `lapses`, `stopStep`, `mode : ComparisonMode`, contract-supplied `WithinBound`, and `agent` in `Type 1`, declared `.value` (`streamPostcondition_o4`).
- **All 11 clauses in `props` (`dom := []`).** Keeps `streamPostcondition.Fulfilled` non-vacuous on malformed setups (`dom_split_fulfilled_lateCutoff` shows `streamPostconditionBlind.Fulfilled streamLateCutoff` holds vacuously under split `dom`/`props`, whereas `streamPostcondition.Fulfilled streamLateCutoff` is false).
- **Two-mode switch (`ComparisonMode.twoRivals` vs `.threeRivals`).** Reflects Contract 2 Sentence 4 that condition (e) is separate from "big": `.threeRivals` enforces the reward-only rival comparison (implying `PerceivingDecidesPromise`), while `.twoRivals` omits only the reward-only rival on non-(e) rungs.
- **Plain unclipped stream sum (`totalStreamReward`).** Sums `(w.member i).reward (w.stateAt A i t)` across all `t ∈ List.range (w.length * w.horizon)` and `i ∈ w.counted`, dropping Mode A's `total` / `untilPaid` clipping.
- **Extensional `RunsAsRewardDriven` vs structural `blindReadsAtMostReward`.** `StreamPostcondition.lean` proves `beatsRewardOnly_iff_runsAsRewardDriven`, and `StreamPostconditionBlindCompare.lean` proves `beatsRewardOnly_iff_blindReadsAtMostReward` (for every nonempty `w.counted`, via `rewardOnlyShadow`), showing the rival-beating clauses are **logically equivalent** despite the agent-predicate gap (`obsStoringRewardAgent_separates`).
- **Retention over all `i : w.Index` and re-stabilization after drift (`streamKeepsSolving`, `streamLearnsAgain`).** Quantifying over all `i : w.Index` enforces retention on every member of the class (not only `w.counted`), and `streamLearnsAgain` requires re-solving within `lapses + 1` attempts after *any* later return `n' ≥ n` to the solved attempt's start state through `horizon`, not only contiguous drift-free prefixes (`driftForgetTrial_separates_learnsAgain`).
- **Counterfactual freezing on `counted` (`FreezesOnTrial`).** Models the third rival via `FreezesAfterMemory` from `w.memoryAt B i w.stopStep` onward (declaration-free extensional freezing, since `StreamTrial` does not carry a separate learned-vs-working memory partition on `Agent.Memory`; Obligations 21 and 25 track executed-agent partition declarations).

## The second, blind reading

An independent Step-3 blind formalization was run for `streamPostcondition`.

**Honest Step-3 isolation disclosure:**
- **Session & tool audit:** Executed in a fresh, isolated subagent session (`5abc20cb-607e-44d7-a497-c5b9cc42cba0`, `blind-formalizer`, `gemini-4-neon-xhigh`). Transcript inspection verified **`1` tool event (`send_message` reply transport only)**—zero file reads, directory listings, searches, shell commands, or web fetches. The session received only prompt-inline material: the plain-word postcondition Sentences 1–6 (with Mode-B 2026-11-30 refinements), the `StreamTrial` / `ComparisonMode` / `Member` / `Agent` type definitions, and `LeanIntent/Record.lean`.
- **Prior public commit caveat (per `intent-first` Step 3 item 3):** `lean/AcornVerif/Intent/StreamPostcondition.lean` was already committed and published on `main` on `2026-11-30` prior to this Step-3 session. Local files-on-machine and provider tools were completely closed (only `send_message` was called to deliver the reply), while the prior public repository publication is disclosed honestly as weakening pre-publication isolation.
- **Single-model caveat:** Ran on the same model family (`gemini-4-neon-xhigh`) under the workspace single-model policy; no cross-family model check was available.

### Minimal elaboration fixes (zero semantic change)

`lean/AcornVerif/Intent/StreamPostconditionBlindReading.lean` (`AcornVerif.Intent.StreamPostcondition.BlindReading.streamPostconditionBlind`) required exactly **three single-token mechanical elaboration fixes** to compile under `lake build --wfail` (changing zero mathematical meaning; line 124's trailing `end` closes `@[expose] public section` and was kept verbatim):

1. Line 11: `WorldInterface.Member` → `Postcondition.Member` (`Member` is declared in `AcornVerif.Intent.Postcondition`, not `WorldInterface`).
2. Line 97: `WorldInterface.Member` → `Postcondition.Member` (same qualified type name in `vocab`'s `"BlindReachable"` entry).
3. Line 115: `(A : Agent w.Obs w.Act)` → `(_ : Agent w.Obs w.Act)` (unused binder name under `linter.unusedVariables` with `--wfail`; definitionally identical type).

### Proved bidirectional comparison

`lean/AcornVerif/Intent/StreamPostconditionBlindCompare.lean` (`AcornVerif.Intent.StreamPostcondition.Compare`) proves that neither record implies the other (`mine_not_theirs` via `unpaidGoalTrial`, `theirs_not_mine` via `shapingRewardTrial`) and characterizes the **exact symmetric difference** via two conditional bridges (`mine_implies_theirs_of` and `theirs_implies_mine_of`) covering 100% of clauses:

| Difference | Formal Theorems | Classification & Disposition |
|---|---|---|
| **(a) Goal-to-reward direction:** `rewardMatchesGoal` (`0 < reward → goal = true`) vs `blindGoalReachesAsReward` (`goal = true → 0 < reward` on `BlindReachable` states) | `unpaidGoalTrial_meets_mine`, `unpaidGoalTrial_fails_theirs` (`mine_not_theirs`); `shapingRewardTrial_meets_theirs`, `shapingRewardTrial_fails_mine` (`theirs_not_mine`) | **Genuine owner-level fork (Fork S1 above):** recommend Option C (require both directions so goals always pay positive reward and non-goal states never pay positive shaping reward). |
| **(b) Retention scope & drift re-learning:** `streamKeepsSolving` (`∀ i`, one `lapsed` list) and `streamLearnsAgain` (`∀ i`, re-stabilization at any `n' ≥ n`) vs `blindKeepsSolvingBoundedLapses` (`∀ i ∈ counted`, per-window filter) and `blindResolvesWithinLapsesPlusOne` (`∀ i ∈ counted`, contiguous prefix from `n`) | `streamKeepsSolving_implies_blind`, `streamLearnsAgain_implies_blind`; separated in converse by `uncountedForgetTrial_separates_keepsSolving` and `driftForgetTrial_separates_learnsAgain` | `streamPostcondition` is strictly stronger and faithfully captures Sentence 4's re-learning after temporary drift; keep `streamKeepsSolving` and `streamLearnsAgain`. |
| **(c) Stopping-rival freeze horizon:** horizon-unbounded `FreezesOnTrial` vs horizon-bounded `blindStopsLearningFrom` (`w.stopStep + k < w.horizonSteps`) | `freezesOnTrial_implies_blindStopsLearningFrom`, `beatsBlindStopping_implies_beatsFreezing`; separated by `thawingRival_blindStops`, `thawingRival_not_freezes`, `thawingTrial_separates_stoppingRival` | Secondary check: `blindStopsLearningFrom` additionally rules out rivals that stay frozen until `horizonSteps` and thaw only after the horizon when `WithinBound` excludes their permanently frozen twin. Under natural memory/codec bounds, a rival frozen through `horizonSteps` can remain frozen forever; flag cleanly in `#286` packet. |
| **(d) `dom` vs `props` split:** `dom := []` (all 11 clauses in `props`) vs 4 setup clauses in `dom` and 7 in `props` | `dom_split_fulfilled_lateCutoff` (`streamPostconditionBlind.Fulfilled streamLateCutoff ∧ ¬ streamPostcondition.Fulfilled streamLateCutoff`) | Agent-decided internal choice: keep `dom := []` so `Fulfilled` never accepts malformed trials vacuously. |
| **(e) Reward-only rival:** `RunsAsRewardDriven` / `RewardDriven` vs structural `blindReadsAtMostReward` | `blindReadsAtMostReward_implies_rewardDriven`, `blindReadsAtMostReward_implies_runsAsRewardDriven`, `obsStoringRewardAgent_separates`; **clause equivalence** `beatsRewardOnly_iff_blindReadsAtMostReward` (via `rewardOnlyShadow`) | Behaviorally equivalent on every nonempty `w.counted` (`beatsRewardOnly_iff_blindReadsAtMostReward`): zero semantic divergence on the record! |
| **Shared identical clauses** (`counted.Nodup`, `stopStep < horizonSteps`, `lapses + 1 < horizon`, `WithinBound w.agent`, `KeepsNothing` rival, `solves_early_enough`) | `mine_implies_theirs_of`, `theirs_implies_mine_of` | Exact agreement. |

## Assumptions that remain

- **No learned-vs-working-memory partition inside `StreamTrial`:** Both `streamPostcondition` and `streamPostconditionBlind` note that `Agent.Memory` in `StreamTrial` is an opaque type with no separate `learned` vs auxiliary/working-memory projection; `FreezesOnTrial` therefore freezes all memory evolution after `stopStep`. Declaring the executed agent's learned state partition remains tracked under Obligations 21 and 25 (`ExecutedKeepsOnly.lean`).
- **Plain words and confirmation trust boundary:** The plain words of `streamPostcondition` and this file are trusted, not proved.
- **Universe level `Type 1` (`lean-intent#43`):** Because `StreamTrial` carries its own types and lives in `Type 1`, lean-intent's `Type 0` degenerate-subject and trivial-witness classes do not apply directly (`rbeauchamp/lean-intent#43`). Non-vacuity and anti-triviality are proved directly via `streamPostcondition_o2`, `streamPostcondition_o2Run`, `streamPostcondition_o3`, `streamPostcondition_not_o5_eq`, `streamPostcondition_pairs`, `streamLearnerKeepsSomething_holds`, `streamLearnerNotFreezes_holds`, `streamThreeRivalsNotRewardDriven_holds`, and `streamThreeRivalsPerceivingDecidesPromise_holds`.
- **Deterministic world model and finite `counted`:** `StreamTrial` models deterministic worlds over a finite `counted` list; stochastic / shared-draw extensions remain tracked under Obligation 15 and Frame 2 (`Frame2.md`).
- **Step-3 isolation caveats:** Disclosed above—`StreamPostcondition.lean` was published on `main` on `2026-11-30` prior to the isolated blind run, and the blind run used the same model family (`gemini-4-neon-xhigh`).
- **Sources:** `docs/mission-contract.md` (Postcondition restatement, confirmations of 2026-11-03, 2026-11-17, 2026-11-20, and 2026-11-30, Obligations 22, 25, 27, 28), `lean/AcornVerif/Intent/StreamPostcondition.lean`, `lean/AcornVerif/Intent/StreamPostconditionConsequences.lean`, `lean/AcornVerif/Intent/StreamPostconditionBlindReading.lean`, and `lean/AcornVerif/Intent/StreamPostconditionBlindCompare.lean`.
