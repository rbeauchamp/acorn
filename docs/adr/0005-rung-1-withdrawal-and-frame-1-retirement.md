# ADR-0005: Rung-1 withdrawal, Frame-1 retirement, and negative knowledge

## Plain-English overview

Early scientific experiments often teach their most valuable lessons by showing how an evaluation test can be accidentally gamed. Imagine building an obstacle course to test whether a rescue robot learns from its camera, only to discover that a blindfolded robot memorizing footsteps from a single reward beep passes the exact same test—and that the bolt-on slot meant for adding memory modules requires freezing the entire old chassis so tightly that nobody can ever modernize its wheels.

To keep [Acorn's mission](../../MISSION.md) aligned with Rich Sutton's Options and Knowledge architecture and the Alberta Plan, Acorn retired both its first-generation concealed-target benchmark rung and its first-generation pinned-baseline learned-state submission frame. This record preserves every durable negative-knowledge lesson from those retirements—including the anti-replay and anti-gaming referee criteria carried forward into Acorn's current review protocol—so future contributors never repeat the same traps.

## Status

Accepted. Rung-1 baseline witnesses (`#230`–`#232`, `#256`, `#270`, `#297`) were closed and archived under *lean/AcornRung1Archive/* in the architectural solvency pivot. Frame 1 (`#295`, `#320`) was retired off the hot verification gate in `#572` in favor of agent-polymorphic Frame 2 (`packages/acorn-contracts-verif/AcornContractsVerif/Targets/TrackBRung.frame`), and the former Frame-1 guides (*docs/learned-state-frame.md* and *docs/learned-state-check.md*) were retired with verbatim historical copies preserved in Git history.

## Context

In Acorn's initial verification phase, two tracks targeted the frozen first-generation grid-world agent (*acorn-baseline* *v0*):

1. **Rung 1 (`#230`–`#232`, `#283`):** proving separation and retention over concealed targets in 7-step visits of one deterministic grid world (seed 1, side 64, no deer or food, primitive research profile).
2. **Frame 1 (`#295`, `#320`):** an attribution frame (*pinned-baseline single-seam Mode B*) allowing contributors to attach a sensor-word state mechanism to frozen *v0* and prove seven statements (*AcornVerif.LearnedState.Acorn.Complete*) certifying that the assembled agent met a goal while *v0* alone, memoryless rules, and store-overwritten copies failed.

Both tracks produced formally proved insights that exposed why neither could serve as Acorn's long-term discovery vehicle.

## Decisions and negative-knowledge lessons

### 1. Mission #283 withdrawal and Rung-1 closure

1. **The reward-only loophole (*rung_twin*, `replay_dominates`).** Because every member of Rung 1 had one hidden target and started every visit from one identical state with one shared success signal, Acorn proved in Lean that *every* agent on Rung 1 has a reward-only twin (*rung_twin*) solving the exact same members on the exact same visits—and in any single-reference-world class with a success signal, a signal-only replayer dominates every agent (`replay_dominates`, `rival_separates`). A flag-only replayer with zero learned values met withdrawn discovery mission `#283`'s target *rung_learns* (horizon 864, 144 lapses, advantage before visit 288) with zero lapses (*replay_solver*, *flag_solver*). Mission `#283` was therefore withdrawn immediately, and Contract 2 gained **condition (e)** (*perceiving is needed*) as an explicit prerequisite for any rung claiming learning from observations.
2. **Insufficient small-share margin and below-capacity scale.** Rung 1's sharpest proved covering bound is 49 members (*feasibleFind_covered_sharp*, attained by a fixed walk) out of 147–392 members (*witness_mission*, *rung_members*), giving an experience-free share between an eighth and a third—above Contract 2's 10% small-share requirement (`SmallShare 10`). At full *v0* capacity (`455,844,664` bits via *standard_width*), the capacity counting bound would bite only beyond tens of millions of slots, so Rung 1 stayed far below capacity and proved only the legacy 1-rival Mode-A comparison rather than Mode-B stream reward.
3. **Diagnostic findings preserved from frozen *v0* (archived in *lean/AcornRung1Archive/*).**
   - *Exploration vs. learning separation:* Pre-reward exploration alone (*cold_actions*, *rung_finds*) solved 102 of 147 targets within 72 visits without any weight update, proving finding says nothing about post-reward learning.
   - *First-reward credit and lock interference:* Within the first 1,000 decisions (before feature-bank unit maturity clears retired slots: *young_ineligible*), first-reward credit reached the visit's start frame (*rung_credit*) and repeated the rewarded south step on 7 second-step targets (*second_step_repeats*). However, two-step lock theorems (*rung_door*, *rung_lock*, *rung_lock_keeps* in *lean/AcornRung1Archive/CurrentOnePlace.lean* and *lean/AcornRung1Archive/CurrentNextVisit.lean*) proved that whenever the next visit's start frame shares word slots with a later frame and lacks enough distinct slots of the first frame, the more recent action's fresher trace overrides the start action and causes departure; sufficiently separated frames retain both steps.
   - *Single-feature obstruction vs. causal flip (`#296`):* Settled in *lean/AcornRung1Archive/CurrentStateFeatureUse.lean*: on nested two-step lock frames with zero cumulants and enough shared slots, adding a single state slot or state word across 8 tilings cannot flip the first post-reward decision (*single_slot_obstruction*, *rung_lock_single_word_obstruction*), whereas on separated grid-interface percepts a 1-bit experience-driven state feature causally flips the action away from both base agent and explorer (*single_slot_refutation*, *single_word_refutation*).
   - *Solvency pivot:* Further Rung-1 *v0* witness expansion (`#230`–`#232`, `#256`, `#270`, `#297`) was closed and archived off the hot verification gate so effort concentrates on Frame 2 and Layer-2 agents.

### 2. Why Frame 1 (`#295` / `#320`) was retired and what Frame 2 fixed

Frame 1 evolved through two major revisions plus `#361` before retirement exposed four structural flaws:

1. **Revision 1 failure (store-overwrite gaming).** Revision 1 let contributors edit the agent's step and supply their own description of what the step did when learner stores were overwritten. An independent blind attack broke Revision 1 completely: Lean's kernel checked all four revision-1 statements for a proposed step emitting identical actions and predictions in every world simply by misbehaving on overwritten stores, hiding cues from replacement rules, and posing a self-grading goal.
2. **Revision 2 & `#361` limitations (necessary, never sufficient).** Revision 2 locked the baseline agent (`Option 1`) behind a 2,147-declaration hash pin (*lean/AcornVerif/Targets/LearnedStateAcorn.frame*), expanded the requirements to seven statements `(a)`–`(g)` over sensor-word extension (32-word headroom proved in `Acorn.Handcrafted.Grid.frame_room`), and `#361` added exploratory-flag verdict exemptions while restricting Frame 1 to the primitive profile. Even then:
   - *Self-grading and hand-written loopholes persisted:* Frame 1 admitted goals that graded the agent against its own exact run (*AcornVerif.LearnedState.recognizer*, with one-way separation *AcornVerif.LearnedState.Result.separated* whose converse failed in retired *AcornVerif.LearnedStateRefusals.lean* via *separation_without_result*), finite lookup-table mechanisms, unrealistic synthetic observations, and separate failure witnesses padded across unrelated worlds—forcing 8 qualitative referee questions (C1–C8) to carry the real burden.
   - *Store-overwriting non-monotonicity:* Retired *AcornVerif.LearnedState.Small.overwriting_more_can_restore* proved on the small witness that overwriting *both* prediction and control stores could restore a goal that overwriting either store alone broke (`(e)` and `(f)` held while `(g)` failed).
   - *Monolithic coupling and pin churn:* Pinning frozen *v0* broke the 2,147-declaration frame hash whenever any baseline learner changed, prevented co-designed multi-subsystem architectures, and depended on monolithic host plumbing (`#320`) that never landed—leaving zero complete Frame-1 submissions ever achieved.
   - *Departure-register exemption creep:* Exempting Frame-1 mechanisms from `Acorn.Departure` shifted bias verification away from machine-checked boundary audits into subjective review.
3. **What Frame 2 fixed.** Active **Frame 2** (`packages/acorn-contracts-verif/AcornContractsVerif/Frame2.lean` and `packages/acorn-contracts-verif/AcornContractsVerif/Targets/TrackBRung.frame`, owner-confirmed in `lean/AcornVerif/Intent/Frame2.md` and Git history—previously also logged in retired *OwnersLog.lean* before [ADR-0010](0010-retire-owners-log-and-keep-formal-intent-checks.md)—`#325` and `#508`) replaces Frame 1 with:
   - *Contract-owned external comparators with zero internal overwrite hooks:* All rivals—experience-free, reward-only, externally harness-frozen `freezeWindowAt` rivals (freeing the rival's `Within` budget from freeze-clock overhead), public solvers (`PublicSolverClass`), uncomposed constituents, sound naive wirings (`NaiveWiringCoversDistinct`), and clocked, percept-routed, and percept-gated (`.selectedOnly`) uncoupled constituent routers (`IsConstituentUncoupledRouter`)—live outside author-editable code.
   - *Non-decomposable shared world classes:* Parallel-channel factorization guards (`ParallelChannelFactorization` and polymorphic/stochastic counterparts) and non-interference/relabeling invariants close disjoint-union padding and product-channel evasion.
   - *Agent-polymorphic integration:* Competing continual-learning agents and learned-state mechanisms integrate natively through `PolyInterface`, `Kernel.Agent`, and the capability-locked `Acorn.Wire` binary pipe without touching frozen *v0*.
   - *Unified deterministic and stochastic regimes:* Deterministic `∀ seed`, fixed-tolerance high-probability (`HighProbSpec`), `δ`-indexed non-collapsing PAC (`PacHighProbResult`), and finite-time expected regret (`ExpectedRegretSpec`) schemas.
   - *Full departure enforcement:* Every action-path bias across the entire agent is governed by `Acorn.Departure` with zero Frame-1 exemption.

## Frame-1 referee criteria preserved in Frame 2 and the review protocol

Deleting *docs/learned-state-frame.md* and *docs/learned-state-check.md* retires Frame 1's submission workflow while preserving three core referee criteria still referenced by [A claim of discovery](../review-protocol.md#a-claim-of-discovery):

### D2 stream-purpose test (no stored-experience replay)

Referenced by [Review protocol gate U2](../review-protocol.md#a-claim-of-discovery). Whether a submission stores or replays experience is determined by **what kept data is used for and when** across **all reachable streams** (not only the worlds of the submitted family), never merely by data layout or whether past inputs could theoretically be reconstructed:

- **Stored experience (forbidden):** Keeping past observations, actions, or rewards to be learned from later or more than once—regardless of buffer size (including a short n-step rollout or trajectory buffer), encoding, or whether the delayed learning update waits on a branch no family world triggers. Each environment interaction may yield at most one direct learning update when it arrives.
- **Permitted non-replay structures (when not kept for later or repeated training updates):**
  1. *Agent state:* A compact recurrent summary of history, or a fixed-size sliding window of recent observations/actions kept strictly as input state (*designed state*, never credited as learned state, per the owner's 2026-11-21 clarification).
  2. *One-step TD carryover and eligibility traces:* Caching the previous step's features/prediction/target to complete one online temporal-difference update, and decaying eligibility traces summarizing past feature vectors.
  3. *Learned long-term structures:* Weights, per-weight meta-learned step sizes, and learned transition models used for online model-based planning (a "model" that is actually a raw log of past transitions replayed as training data fails the same purpose test).
- **Referee verdict:** Over all reachable streams, the submission is classified as *stored experience* (fails U2), *not stored experience*, or *unresolved* (blocks discovery status until settled).

### Self-grading and trajectory-encoding goals

Referenced by [Review protocol gate U3](../review-protocol.md#a-claim-of-discovery). Lessons from Frame 1's *recognizer* loophole establish that a task goal must be stated strictly in terms of world-defined rewards, world outcomes, or accuracy of emitted predictions against true world cumulants/returns—poseable unchanged to an unseen agent without encoding the submitted agent's exact trajectory, internal state, or a history-recording world state. (Exempting exploratory steps only through a fixed frame-level verdict rule does not grade the agent against itself unless the step condition tests *which* steps explored.)

### C4 learning-rule versus hand-authored memory

Referenced by [Review protocol gate U5](../review-protocol.md#a-claim-of-discovery). Under Frame 1, referee question C4 distinguished learned state from hand-authored memory by judging over all reachable streams whether any part of the mechanism changes via a learning rule during experience (beyond merely leaving its initial value once) and whether goal satisfaction fails when that part is held at its starting value. With Frame 1 retired, no exemption removes state mechanisms from `Acorn.Departure`: full `Acorn.Departure` rules govern the entire action path, and no fixed non-learned memory table or authored bias enters without an explicit departure declaration.

### What decides nothing

Carried forward across all Acorn reviews: an unauthorized run of the agent, a benchmark score, a count of theorems or lines of code, elapsed development time, the author's own assertion, the author's own reviewer, or `./scripts/gate.sh` passing alone never decides a scientific or discovery claim.

## References

- [Review protocol — A claim of discovery](../review-protocol.md#a-claim-of-discovery)
- [Mission contract](../mission-contract.md)
- [Frame 2 intent record](../../lean/AcornVerif/Intent/Frame2.md) and [ADR-0010](0010-retire-owners-log-and-keep-formal-intent-checks.md) (historical *lean/AcornVerif/Intent/OwnersLog.lean* preserved in Git history)
- Archived Rung-1 and Frame-1 Lean modules under *lean/AcornRung1Archive/*
- Active Frame-2 pin: `packages/acorn-contracts-verif/AcornContractsVerif/Targets/TrackBRung.frame`
