# ADR-0001: Four mission contracts and the stream-reward postcondition

## Plain-English overview

Suppose you want to hire an explorer to navigate vast, unfamiliar territories and prove beforehand that the explorer truly learns from experience rather than relying on lucky guesses or hidden cheat sheets. Before building the explorer, you need to write down four crystal-clear rules: what the explorer can sense and do at each step, what makes a territory genuinely too large for simple memorization, what strict learning habits the explorer must obey on every single step, and what counts as genuinely succeeding at goals over a lifetime.

In pursuit of [Acorn's mission](../../MISSION.md), guided by Rich Sutton's Options and Knowledge architecture and the Alberta Plan, this record captures the durable contract forks that define Acorn's four formal mission contracts. Rather than settling for benchmark scores on a handful of test levels or loosening definitions to match early toy proofs, Acorn fixes four explicit contracts at the top of the project and progressively climbs a ladder of world classes toward big worlds.

## Status

Accepted. Authoritative owner confirmations and delegation entries live in append-only `lean/AcornVerif/Intent/OwnersLog.lean` and the companion confirmation records `lean/AcornVerif/Intent/WorldInterface.md`, `lean/AcornVerif/Intent/BigClass.md`, `lean/AcornVerif/Intent/OneStream.md`, and `lean/AcornVerif/Intent/StreamPostcondition.md`. Current normative text lives in [the mission contract](../mission-contract.md).

## Context

Acorn's mission couples discovering, implementing, and coherently composing continual-learning algorithms into one verified, runnable agent. The published literature behind the Alberta Plan and the Big World Hypothesis sets the research direction—one continuous experience stream, bounded per-step resources, temporal uniformity, and reward maximization—but leaves open several formalization forks needed to state machine-checked Lean 4 theorems:

- How to express "achieves goals" formally when optimal policies are impossible in big worlds.
- How to separate concealment, perceptual necessity, and resource-relative bigness so early stepping-stone proofs are never mislabeled as big-world results.
- What constitutes an agent's memory and learned parameters under resumption and stopping-learner comparisons.
- How to bridge legacy single-attempt reward counting to full stream-sum comparisons against multiple rival classes.

## Decisions

1. **Four system-level contracts.** Owner-level intent is anchored at four contracts: Contract 1 (the world interface), Contract 2 (what makes a class of worlds concealed, perceiving-dependent, and big), Contract 3 (invariants of learning from one unbroken stream), and Contract 4 (the goal-achievement postcondition). All internal design choices sit below these four contracts and are owned by engineering design unless they cross an owner-level fork.
2. **Fork F-A (reward-term postcondition with bidirectional goal linkage).** The postcondition is stated in scalar reward terms, while attempt goals remain a countable proof instrument. In Mode-A attempt-counted classes, each class proves a bidirectional lemma (`rewardCountsMembers`, e.g., `classReward_eq`) showing that one agent earns more reward than another if and only if it solves more members. For Mode-B stream-reward classes with binary goal instrumentation (Fork S1 Option C), `rewardMatchesGoal` ties positive per-step reward bidirectionally to goal achievement along the learner's pre-horizon run (`0 < reward ↔ goal = true`) while permitting non-positive non-goal penalties and internal cumulants, leaving purely scalar continuing worlds without binary goals for a future pure-reward record.
3. **Fork F-B (staged learning-time promise).** Lifetime reward over the unbroken stream is the target; Acorn proves an eventual advantage before a stated horizon first, followed by a bound on how long learning takes as a function of the class.
4. **Fork F2 (strict separation of concealed, big, and perceiving-needed).**
   - Conditions (a)–(c) define a *concealed* class: feasibility (a), concealment until first goal reach allowing observable situations and informative misses (b), and *only a small share* solved by any experience-free agent (c). The owner explicitly rejected weakening condition (c) to "fewer than all", keeping the small-share requirement (`SmallShare 10`, at most 10% of nonempty counted members, plus `VanishingShare` for scaling families). Consequently, the archived first grid-world class (exact maximum 49 of 147–392 members, at least an eighth) is not called concealed.
   - Conditions (d1)–(d5) define a *big* class relative to a stated bound on **both** memory and per-step work (replacing the earlier memory-only count): beyond the bound along every path (d1), no shortcut solution fits (d2), never finished against a bounded learner that stops learning before the horizon (d3), capacity dependence when the bound is relaxed (d4), and a scaling family indexed by the bound (d5). Following the size-relative formulation of the Big World Hypothesis, a big world need not change exogenously by itself; exogenous world change joins later rungs.
   - Condition (e) (*perceiving is needed* against agents whose effect is driven by clock and reward alone) is separate from bigness and mandatory whenever a rung claims learning from observations beyond reward.
5. **Contract 1 & Contract 3 precision.**
   - Worlds fix their action set in advance and expose a nonempty available subset each step (`someActionAvailable`), accommodating games such as ARC-AGI-3 where available actions vary by state.
   - Contract 3 enforces strict invariants with no exceptions: each arriving experience yields at most one direct learning update (`learnsOnArrival`, `learnCount ≤ 1`), with online model-based planning and short-term credit updates (such as eligibility traces) permitted in the same step; temporal uniformity is universal (an agent that learns or plans on some step does so on every step); selective low-utility feature/unit turnover (such as generate-and-test or continual backpropagation) is distinct from forbidden agent-level `Update.reset`; and a fixed observation window kept as agent state is *designed state* (never credited as learned state), whereas a buffer drawn from for later or repeated training updates is forbidden stored experience.
   - Decision-read memory (`#249`): Contract 3 reads the memory that the agent's decisions read (excluding host evaluator session statistics that no decision reads).
   - Open-ended learned-memory definition: what an agent has *learned* is the part of its memory outlasting the moment and changed by experience—including values, policy, model, constructed features, and meta-parameters such as step sizes, explicitly not a closed list—declared by the contract for each ladder agent and never chosen by the agent itself.
6. **Mode-B stream-reward postcondition and three rival classes.** The confirmed postcondition measures plain unclipped reward summed over the whole stream up to the horizon (`streamPostcondition`, `ModeBMission`) against three rival classes: (1) agents that keep nothing of their experience (`ExperienceFree`), (2) agents driven by at most reward (`FeedbackDriven` / `RunsAsDriven`, required in `.threeRivals` mode on condition-(e) classes), and (3) equally resource-bounded agents that counterfactually stop changing their declared learned state at a pre-horizon cutoff (`FreezesFrom` / `FreezesOnClass` / `FreezesOnTrial`, chosen over trajectory-only `StopsLearningAt`). No separate postcondition clause targets storing and replaying experience: Contract 3 forbids experience replay directly, and class conditions (e) and (d) exclude pure route memorizers.

## Rejected alternatives

- **Weakening condition (c) to "fewer than all" to fit legacy Lean structures:** Rejected because a class of `k + 1` doors where one fixed action solves `k` meets "fewer than all" while allowing a memoryless policy to solve nearly the entire class.
- **Calling conditions (a)–(c) "big":** Rejected because (a)–(c) never mention the agent's resource budget, contradicting the relational Big World Hypothesis.
- **Counting capacity by mutable memory bits alone:** Rejected because a memory-only bound admits an agent that recomputes or encodes arbitrary static tables per step; `(d1)`–`(d5)` bind both memory and per-step work (with `ResourceBudget` accounting for mutable memory, static parameters, and per-step work).
- **Closed four-item list for "what an agent has learned":** Rejected because published continual-learning methods also learn meta-parameters (per-weight step sizes) and auxiliary learned vectors (such as off-policy emphasis/correction weights).
- **Using trajectory-only constancy (`StopsLearningAt`) for stopping rivals:** Rejected as primary comparator because it checks constancy along one realized path rather than counterfactual inability to keep learning across continuations, and collapses under empty declarations (`nothing_stops`).
- **Adding a postcondition clause against storing and replaying experience:** Rejected because *historian_actions* proves no action-extensional postcondition can distinguish an agent from one that silently logs every percept; replay is ruled out by Contract 3 and memorization by world-class bigness.

## Consequences and negative-knowledge lessons

- Early single-situation grid-world classes remain valuable stepping stones (Mode-A `Mission`), but Acorn's prose and theorems strictly distinguish Mode-A lemmas from the confirmed Mode-B stream-reward promise.
- Every contract intent record (`worldInterface`, `bigClass10`, `oneStream`, `streamPostcondition`) is now discharged on executing code (`#213`, `#214`, `#215`, `#219`), while full cross-slot capacity-rung campaigns (`#276`), executed work-to-binary correspondence (`#90`), and cross-provider blind readings (`#286` criterion 5) remain explicitly tracked as open obligations rather than silently assumed.

## References

- [Mission contract](../mission-contract.md)
- [Owners' log](../../lean/AcornVerif/Intent/OwnersLog.lean)
- [Mission statement](../../MISSION.md)
- [ADR-0002](0002-world-restart-vs-continuous-agent.md), [ADR-0003](0003-exploring-agent-guarantees.md), [ADR-0004](0004-intent-first-formal-specification-method.md), [ADR-0005](0005-rung-1-withdrawal-and-frame-1-retirement.md)
