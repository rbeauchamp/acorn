# Confirmation of the concealed small-share world-class record (`bigClass10`)

## Overview

Imagine testing whether an AI agent can genuinely learn from its own experience by placing it in front of ten identical locked doors, only one of which hides a prize. On its very first visit, no robot—no matter how clever—can tell which door is the right one, because every door looks the same until the prize is found. An agent that keeps nothing of its experience can guess right on at most 1 out of 10 worlds (10%), whereas a continual learner tries doors, remembers what it discovers, and keeps unlocking the right door on every attempt that follows.

That test sits at the heart of [Acorn's mission](../../../MISSION.md): building a formally verified continual-learning agent guided by Rich Sutton's *Big World Hypothesis*, *one continuous experience stream*, *Options and Knowledge (OaK)*, and the *Alberta Plan for AI Research*. Before Acorn can claim that a learner beats memoryless shortcuts on a world class, the class itself must satisfy a fair set of preconditions—otherwise a tiny or leaking world lets a blind script look smart without learning a thing.

**`bigClass10`** is Acorn's formal Lean rulebook for a single-situation *concealed, 10%-small-share* world class (Contract 2, conditions (a)–(c) and Sentence 6). In plain words, it asks every qualifying world class to guarantee five things:

1. **Every goal is reachable:** From the start of every attempt in every member world, some short sequence of actions reaches the goal before the attempt ends.
2. **Goals stay genuinely hidden until found:** Until an agent actually reaches a member's goal, every member in the class looks and pays identically to a single shared reference world—so no agent can peek at the answer ahead of time.
3. **Guessing without memory wins at most 10%:** On every attempt, any agent that keeps nothing of its experience solves at most one-tenth of the nonempty counted members (strictly tightening the earlier "fewer than all" bound, which a 2-door coin flip could satisfy at 50%).
4. **Success is observable:** One consistent reading of what the agent perceives (its observation and reward) tells at every step whether the goal has been met, so learning is actually possible.
5. **Attempts recur cleanly:** Every attempt begins again from the member's starting state, giving temporally coherent experience across recurring visits while the agent carries its memory forward.

Everything below records the exact Lean formalization of these five rules (`bigClass10`), its proved consequences and adequacy theorems, the independent zero-tool blind formalization (`bigClass10Blind`) and our machine-checked proof that the two records are **logically equivalent** (`bigClass10.Meets w ↔ bigClass10Blind.Meets w`), the honest Step-3 isolation disclosure, the owner's 2026-12-05 confirmation (historically registered in *OwnersLog.lean*, retired by [ADR-0010](../../../docs/adr/0010-retire-owners-log-and-keep-formal-intent-checks.md) with history preserved in Git), the Step-5 executable discharge on `Acorn.Host.World.step` (`bigClass10Implementation`, `#214`), and the choices and assumptions that remain.

---

This file is the confirmation document for Acorn's parameterized small-share Contract 2 intent record `bigClass10` (`rbeauchamp/acorn#286`, `docs/mission-contract.md` Obligation 32). It names the record and its revision status, states the plain-word Contract 2 clauses formalized by this record, tabulates its proved consequences and adequacy theorems, explains each decision made on the owner's behalf, reports the independent Step-3 blind reading together with its machine-checked bidirectional comparison, and states the assumptions and open obligations that remain. The record, its adequacy proofs, its consequences, and the blind reading and comparison are Lean declarations checked by Acorn's build and merge gate; this file states nothing a theorem proves except by naming the theorem.

## The record's revision

- Record: `AcornVerif.Intent.BigClass.bigClass10` (abbreviation for `bigClassWithShare 10`), in `lean/AcornVerif/Intent/BigClass.lean` over subject type `AcornVerif.Intent.Postcondition.Trial` in `lean/AcornVerif/Intent/Postcondition.lean`, with consequences and explanation `AcornVerif.Intent.BigClass.bigClass10Explained` in `lean/AcornVerif/Intent/BigClassConsequences.lean`.
- Deliverable and checks: `AcornVerif.Intent.Decisions.bigClass10Deliverable` (`lean/AcornVerif/Intent/Decisions.lean`), `AcornVerif.Intent.Required.bigClass10Required` (`lean/AcornVerif/Intent/Required.lean`), `AcornVerif.Intent.Implementations.bigClass10Implementation` (`lean/AcornVerif/Intent/Implementations.lean`, recording executing `Acorn.Host.World.step` through `AcornVerif.Intent.BigClassImplementation.bigClass10View`, discharging `rbeauchamp/acorn#214` and closing umbrella `rbeauchamp/acorn#178`), and `AcornVerif.Intent.Executions.acornCoreRunsBigClass10` (`lean/AcornVerif/Intent/Executions.lean`, proving `«acorn-core»` reaches `Acorn.Host.World.step` in compiled IR).
- Blind reading and comparison: `AcornVerif.Intent.BigClass.BlindReading.bigClass10Blind` in `lean/AcornVerif/Intent/BigClassBlindReading.lean`, and bidirectional equivalence plus clause-level comparisons in `lean/AcornVerif/Intent/BigClassBlindCompare.lean` (`AcornVerif.Intent.BigClass.Compare`).
- Confirmation status (**Confirmed 2026-12-05**): Historically recorded in *lean/AcornVerif/Intent/OwnersLog.lean* (*AcornVerif.Intent.Decisions.ownersLog*, retired by [ADR-0010](../../../docs/adr/0010-retire-owners-log-and-keep-formal-intent-checks.md) and preserved in Git history) as `bigClass10-origin` and `bigClass10-restatement` (owner reply `"confirmed"`, 2026-12-05, Lean v4.36.0 commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, exact revision rendering `1,193` lines, SHA-256 `7b67ff5c2c265f6be72dc8e22cf312ca32af8238ad0a3be578c68aebff1f4d35`).

## The restatement formalized by this record

On 2026-11-03 the owner confirmed Contract 2's plain restatement as a whole (`docs/mission-contract.md`, "The owner's confirmation of 2026-11-03"). On 2026-11-20 the owner reviewed the 2026-11-18 updates, confirmed conditions (b), (d1)–(d5), and (e), declined to weaken condition (c) from "a small share" to "fewer than all", and reworded Sentence 5 so Acorn stops calling a class concealed until its small share is proved. On 2026-11-30 the owner confirmed the parameterized `SmallShare` design with default bound `≤ 1/10` (`10%`, `defaultShareDenom = 10`, `frozenShareAtMost 10` / `bigClass10`).

Within Contract 2, `bigClass10` formalizes the single-situation concealed small-share and learnability preconditions—conditions (a), (b), (c) at `≤ 1/10`, and Sentence 6—which read in plain words:

- **(a)** Every goal can be reached from where its attempt starts. This does not rule out traps: an action may still lead somewhere the goal can no longer be reached.
- **(b)** Until a member's goal is first reached, nothing the agent perceives tells that member from any other member of its situation whose goal the same actions have not reached either. A miss can tell: not reaching a goal can show that the member is not one whose goal those actions reach. (Single-situation specialization: one reference world conceals all members.)
- **(c)** An agent that keeps nothing from its experience solves only a small share of the class on any attempt—parameterized by `denom ≥ 2` and instantiated at the owner-confirmed default `1/10` (`≤ 10%` of the nonempty counted members).
- **Sentence 6:** Each class must also let the agent learn: success must show in what the agent perceives, and experience must be coherent enough over time for continued learning to pay (realized for visit classes by recurring attempts starting from each member's start state).

The remaining parts of Contract 2—multi-situation observable separation (`ObservableSituatedClass`, Obligation 17), capacity-exceeding conditions (d1)–(d5) (`ResourceGap`, `NeverFinished`, `StationaryBigCampaign`, `BigScalingFamily`, Obligations 18–20 and 26), and condition (e) that perceiving is needed (`PerceivingDecides`, `PerceivingDecidesPromise`, Obligation 27)—sit in kernel verification contracts and `streamPostcondition` rather than inside `bigClass10`.

## Whose reading the record is

`bigClass` was written earlier from Contract 2's 2026-11-03 restatement over `AcornVerif.Intent.Postcondition.Trial`. On 2026-11-30, following the owner's confirmation of the parameterized `SmallShare` (`≤ 1/10`) measure, the agents added `frozenShareAtMost`, `frozenShareSmall10`, `bigClassWithShare`, `bigClass10`, the 10-door witness `tenDoors`, the adequacy proofs `bigClass10_o2` through `bigClass10_pairs`, and the `bigClass10` consequences (`doors_fails_bigClass10`, `noFrozenSolvesMoreThanTenth_holds`, `firstAttemptAtMostTenth_holds`). `lean/AcornVerif/Intent/BigClass.lean` and `BigClassConsequences.lean` import only `AcornVerif.Intent.Postcondition` / `PostconditionConsequences` (reaching `LeanIntentBridge` and zero executing `Acorn` declarations).

## Consequences and adequacy theorems

The following consequences are proved in `AcornVerif.Intent.BigClass` (`lean/AcornVerif/Intent/BigClass.lean` and `lean/AcornVerif/Intent/BigClassConsequences.lean`):

| Consequence | Theorem | Settled by |
|---|---|---|
| every `bigClass10` class satisfies the legacy fewer-than-all `bigClass` record | `bigClassWithShare_implies_bigClass` | condition (c) strengthening (`≤ 1/10` implies `< n`) |
| no agent that keeps nothing of its experience solves more than a tenth of the counted members on any attempt (`10 * solvedCount B n ≤ counted.length`) | `noFrozenSolvesMoreThanTenth_holds` | condition (c) at `1/10` |
| on its first attempt, *every* agent—learning or not—solves at most a tenth of the counted members (`10 * solvedCount A 0 ≤ counted.length`) | `firstAttemptAtMostTenth_holds` | conditions (b) and (c) via `script` / `script_meets` |
| the 10-door concealed class `tenDoors` meets `bigClass10` (1 of 10 = 10%) | `tenDoors_meets_bigClass10` | constructive witness of (a)–(c) and Sentence 6 |
| the 2-door class `base` (`doors`) fails `bigClass10` (1 of 2 = 50% > 10%) despite meeting legacy `bigClass` | `doors_fails_bigClass10`, `rulesOutTwoDoors_holds10` (vs `doors_big`) | condition (c) at `1/10` |
| no agent keeping nothing solves all counted members, and the class counts at least one member | `noFrozenAgentSolvesAll_holds10`, `hasCountedMember_holds10` | condition (c) |
| `unreachable` (goals never met), `revealing` (door shown before trial), `sameDoor` (one fixed answer solves all), `hidden` (goal invisible in percepts), and `stuck` (attempts never return to start) are each ruled out | `rulesOutUnreachableGoals_holds10`, `rulesOutShownGoals_holds10`, `rulesOutOneAnswer_holds10`, `rulesOutHiddenSuccess_holds10`, `rulesOutNoRecurrence_holds10` (and `bigClass10_o3`) | conditions (a), (b), (c), and Sentence 6 |
| `bigClass` and `bigClass10` (`bigClassWithShare`) each constrain the world class alone—invariant under replacing `Trial.agent`, `total`, `horizon`, and `lapses`—and admit an experience-free agent in `Trial.agent` | `reads_class` (legacy `bigClass`), `reads_class_withShare`, `reads_class10` (`bigClass10`), plus existential witnesses `agentMayKeepNothing_holds10` and `tenDoors_meets_bigClass10` (whose `agent` is `always tenZero`) | Contract 2 is a precondition on the class, not the learner |

Adequacy obligations proved in `lean/AcornVerif/Intent/BigClass.lean`:
- `bigClass10_o2` (`O2 bigClass10`)
- `bigClass10_o2Run` (`O2Run bigClass10`, witnessed by `tenDoors List.sum 1`)
- `bigClass10_o3` (`O3 bigClass10`, refuting each of the 5 clauses via `unreachable`, `revealing`, `sameDoor`, `hidden`, `stuck`)
- `bigClass10_o4` (`O4 bigClass10`)
- `bigClass10_o5_widest` (`O5 bigClass10 .widest`) and `bigClass10_not_o5_eq` (`¬ O5 bigClass10 .eq`)
- `bigClass10_pairs` (`OPair (Pair.whole bigClass10 c) (fun _ => True)` for every `c ∈ bigClass10.props`)

## Decided on the owner's behalf

The Contract 2 clauses leave the following structural details below the owner's level. Each choice was made by the agents carrying out the work; none is claimed as an owner decision beyond the 2026-11-30 confirmation of the `1/10` default denominator:

- **Subject type (`AcornVerif.Intent.Postcondition.Trial`) and shape (`.value`).** Reuses `Trial` (carrying `Obs`, `Act`, `Index`, `member`, `counted`, `length`, `total`, `horizon`, `lapses`, `agent`) in `Type 1`, declared as `.value` (`bigClass10_o4`), because dependent fields and constant-observation worlds cannot satisfy `.bundle`'s non-constancy O4 obligation. `Trial`'s `total`, `horizon`, `lapses`, and `agent` fields are unconstrained by `bigClass10` and are constrained instead by the postcondition record.
- **All five clauses in `props` (`dom := []`).** Keeping `dom := []` ensures `bigClass10.Fulfilled` never accepts invalid classes vacuously (matching `bigClass`, `worldInterface`, `oneStream`, and `frame2`).
- **Single-situation concealment via one reference world (`goalsConcealed`).** States (b) as the existence of one reference world `R : Member w.Obs w.Act` matching every member `i` for every agent `A` until `i`'s goal is first met. `AcornVerif.Intent.BigClass.Compare.concealed_implies_goalsConcealed` proves that over every class with a nonempty counted list, this existential reference-world formulation is logically equivalent to pairwise run-level indistinguishability (`Concealed`).
- **Attempt-length boundary (`acts.length < w.length`).** Because `Trial.attemptTimes n` inspects the `w.length` states `w.length * n + 0, ..., w.length * n + (w.length - 1)`, a sequence of `k < w.length` actions from the start of an attempt visits state `w.length * n + k`, which lies inside that attempt.
- **Universal quantification over all `i : w.Index` for (a), (b), and Sentence 6, vs. `w.counted` for (c).** Reachability, concealment, observable success, and recurring attempts hold of every member `i : w.Index`, while the `1/10` share bound counts solved members in `w.counted`.
- **No `w.counted.Nodup` clause inside `bigClass10` itself.** Neither `bigClass10` nor `bigClass10Blind` adds `w.counted.Nodup` (it is enforced by `countedDistinct` in `boundedPostcondition` and `streamCountedDistinct` in `streamPostcondition`). In isolation, without `w.counted.Nodup`, duplicating unsolved members in `w.counted` can inflate `w.counted.length` to satisfy `10 * k ≤ w.counted.length`; this agent-decided omission was retained as-is when `bigClass10` was confirmed on 2026-12-05 (with deduplication enforced in the composed postcondition records).

## The second, blind reading

An independent Step-3 blind formalization was run for `bigClass10`.

**Honest Step-3 isolation disclosure:**
- **Session & tool audit:** Executed in a fresh, isolated, zero-tool subagent session (`blind-formalizer`, `gemini-4-neon-xhigh`). Execution-log inspection verified **`0` tool events (`[]`)**—zero file reads, directory listings, searches, shell commands, or web fetches. The session received only prompt-inline material: the plain-word Contract 2 sentences (a)–(c) (at `1/10`) and Sentence 6, the `Trial` / `Member` / `Agent` / `KeepsNothing` type definitions, and `LeanIntent/Record.lean`.
- **Prior public commit caveat (per `intent-first` Step 3 item 3):** `lean/AcornVerif/Intent/BigClass.lean` (including `bigClass10`) was already committed and published on `main` on `2026-11-30` prior to this Step-3 session. Local files-on-machine and provider tools were completely closed (`0` tool calls), while the prior public repository publication is disclosed honestly as weakening pre-publication isolation.
- **Single-model caveat:** Ran on the same model family (`gemini-4-neon-xhigh`) under the workspace single-model policy; no cross-family model check was available.

### Verbatim elaboration and proved bidirectional comparison

`lean/AcornVerif/Intent/BigClassBlindReading.lean` (`AcornVerif.Intent.BigClass.BlindReading.bigClass10Blind`) elaborated in Lean **100% verbatim** with **zero characters modified** from the blind reply (zero Lean comments, zero warnings under `lake build --wfail`).

`lean/AcornVerif/Intent/BigClassBlindCompare.lean` (`AcornVerif.Intent.BigClass.Compare`) proves that `bigClass10` and `bigClass10Blind` are **logically equivalent on every subject `w : Trial`**:

- `mine_implies_theirs`: `∀ w : Trial, bigClass10.Meets w → bigClass10Blind.Meets w`
- `theirs_implies_mine`: `∀ w : Trial, bigClass10Blind.Meets w → bigClass10.Meets w`
- `meets_iff`: `∀ w : Trial, bigClass10.Meets w ↔ bigClass10Blind.Meets w`
- `fulfilled_iff`: `∀ w : Trial, bigClass10.Fulfilled w ↔ bigClass10Blind.Fulfilled w`

Every ambiguity logged by the blind formalizer is accounted for below:

| Blind Ambiguity / Difference | Formal Result & Disposition |
|---|---|
| 1. All members (`∀ i : w.Index`) vs counted members (`∀ i ∈ w.counted`) | Both records quantify (a), (b), and Sentence 6 over all `i : w.Index` and restrict the `1/10` share count to `w.counted`. Agreement. |
| 2. Feasibility (`goalsReachable` from every attempt start vs `Feasible` from `(w.member i).start`) | `goalsReachable_implies_feasible` holds unconditionally; `feasible_and_recurring_implies_goalsReachable` gives the converse under `attemptsRecur`. Alone (without `attemptsRecur`), `trapAfterFirst_feasible_not_goalsReachable` separates the two clauses on `trapAfterFirst`. Under the full record, they are equivalent. |
| 3. Concealment (`goalsConcealed` via existential reference world `R` vs pairwise `Concealed`) | `goalsConcealed_implies_concealed` holds unconditionally; `concealed_implies_goalsConcealed` constructs the canonical history-tree reference world `R` via `Classical.choose` whenever `0 < w.counted.length` (supplied by `SmallShare10`). Alone (without `SmallShare10`), `emptyObsTrial_concealed_not_goalsConcealed` separates the two clauses when `w.Obs = Empty`. Under the full record, they are equivalent. |
| 4. Small share (`frozenShareSmall10` with `2 ≤ 10` vs `SmallShare10` without `2 ≤ 10`; both omit `w.counted.Nodup`) | `frozenShareSmall10_iff_smallShare10` proves exact equivalence since `2 ≤ 10` holds identically. Absence of `w.counted.Nodup` in `bigClass10` itself was retained as-is when `bigClass10` was confirmed on 2026-12-05 (with deduplication enforced in the composed postcondition records). |
| 5. Success shows (`successShows` vs `SuccessShows`) | `successShows_iff` proves exact equivalence (binder order only). |
| 6. Recurring attempts (`attemptsRecur` vs `RecurringAttempts`) | `attemptsRecur_iff` proves exact equivalence (binder order only). |
| 7. `IntentRecord` structure (`Shape.value Trial`, `dom := []`, 5 `props`) | Complete agreement on shape, `dom := []`, and 5-clause partition (`fulfilled_iff`). |
| 8. Subject-type expressivity limits (deterministic `Member`, finite `counted`, arbitrary `Agent.Memory`, unused `Trial` fields) | Shared structural boundary of `Trial`, documented under Assumptions below. |

Zero defects were found in `bigClass10` by the blind comparison.

## Assumptions that remain

- **Plain words and confirmation trust boundary:** The plain words of `bigClass10`, `bigClass10Explained`, and this file are trusted, not proved; historical `bigClass10-restatement` (SHA-256 `7b67ff5c2c265f6be72dc8e22cf312ca32af8238ad0a3be578c68aebff1f4d35`) is preserved in Git history after [ADR-0010](../../../docs/adr/0010-retire-owners-log-and-keep-formal-intent-checks.md) retired *OwnersLog.lean* and `lean-intent`'s confirmation check while retaining the `implementation`, `required`, and strict `execution` checks in `./scripts/gate.sh`.
- **Universe level `Type 1` (`lean-intent#43`):** Because `Trial` carries its own types and lives in `Type 1`, lean-intent's `Type 0` degenerate-subject and trivial-witness classes do not apply directly (`rbeauchamp/lean-intent#43`). Non-vacuity and anti-triviality are proved directly via `bigClass10_o2`, `bigClass10_o2Run`, `bigClass10_o3`, `bigClass10_not_o5_eq`, `bigClass10_pairs`, `noFrozenSolvesMoreThanTenth_holds`, `firstAttemptAtMostTenth_holds`, and `rulesOutTwoDoors_holds10`.
- **Single-situation scope and `cued_not_smallShare10` scope:** `bigClass10` covers single-situation concealed small-share classes (`(a)–(c)` at `1/10` and Sentence 6). Multi-situation observable separation (`ObservableSituatedClass`, Obligation 17), capacity bounds `(d1)–(d5)` (Obligations 18–20 and 26), and perceiving-needed `(e)` (Obligation 27) are formalized separately. In particular, the kernel theorem `cued_not_smallShare10` (`lean/AcornVerif/CuedDoors.lean`) rules out the specific 4-member kernel class `cuedSituated` (2 of 4 = 50% > 10%), not every possible cued-door class with a larger door count (clarifying the shorthand `"cued-door classes"` in `bigClass10Explained`).
- **Duplicate entries in `w.counted`:** `bigClass10` itself does not require `w.counted.Nodup`; when composed with `boundedPostcondition` or `streamPostcondition`, `countedDistinct` / `streamCountedDistinct` enforces deduplication.
- **Deterministic world model and arbitrary agent memory:** `Trial` models deterministic members and places no computability or resource bound on `Agent.Memory` inside condition (c) (which makes the upper bound on `KeepsNothing` agents *stronger*, since it bounds even unbounded memoryless agents).
- **Scope boundary of the `#214` executable discharge (`bigClass10Implementation`):** `AcornVerif.Intent.Implementations.bigClass10Implementation` (backed by `AcornVerif.Intent.BigClassGridTerrain` and `AcornVerif.Intent.BigClassImplementation`) discharges `bigClass10Deliverable` on executing `Acorn.Host.World.step` (`worldStep_meets_bigClass10`, with anti-triviality refutations `bigClass10View_refutes_const`, `bigClass10View_no_const_impl`, `bigClass10View_nonConstant`, `bigClass10View_refutes_wrongDone`, `bigClass10View_no_wrongDone_impl`, and `bigClass10View_nonConstant_wrongDone`, claimed on `«acorn-core»` by `AcornVerif.Intent.Executions.acornCoreRunsBigClass10`) with Acorn's real concealed-target goal `Goal.find` and unmodified `CurrentGridWorld.percept .complete` over a `WorldConfig.admit`-admitted flat-grass configuration (`bigClassConfig`: `baseScale = 2^90`, `seed = 2`, `side = 1024`, `deerCap = 0`, `foodCap = 0`, `4,056` duplicate-free annulus targets at `7 <= |dx| + |dy| <= 45`, `10 * 364 = 3,640 <= 4,056`), rather than procedural `WorldConfig.standard` terrain with obstacles, deer, and food.
- **Step-3 isolation caveats:** Disclosed above—`BigClass.lean` was published on `main` on `2026-11-30` prior to the zero-tool blind run, and the blind run used the same model family (`gemini-4-neon-xhigh`), so `#286` criterion 5's independent cross-provider reading remains open under the workspace single-model policy.
- **Sources:** `docs/mission-contract.md` (Contract 2 restatement, confirmations of 2026-11-03, 2026-11-20, 2026-11-30, and 2026-12-05, Obligation 32), `lean/AcornVerif/Intent/BigClass.lean`, `lean/AcornVerif/Intent/BigClassConsequences.lean`, `lean/AcornVerif/Intent/BigClassBlindReading.lean`, `lean/AcornVerif/Intent/BigClassBlindCompare.lean`, `lean/AcornVerif/Intent/BigClassGridTerrain.lean`, `lean/AcornVerif/Intent/BigClassImplementation.lean`, and historical *lean/AcornVerif/Intent/OwnersLog.lean* in Git history (`bigClass10-origin`, `bigClass10-restatement`; retired by [ADR-0010](../../../docs/adr/0010-retire-owners-log-and-keep-formal-intent-checks.md)).
