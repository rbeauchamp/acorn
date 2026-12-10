# Design and scope

Acorn studies how an agent can keep learning predictions, representations and
temporally extended behavior from a single stream of experience. This page
introduces the running system; the [prior-art review](prior-art-review.md) gives
the detailed assumptions and adaptations of each mechanism, and the
[architectural foundation](architecture-foundation.md) records the planned modular
evolution from the current single-package realization to a 4-layer federated and
always-on architecture.

## The learning loop

OaK's architecture is introduced in Richard Sutton's
[RLC 2025 talk](https://oaklab.ai/posts/the-oak-architecture). The
[Amii overview](https://www.amii.ca/videos/oak-architecture-rich-sutton-rlc2025)
describes the FC-STOMP progression: feature construction, subtasks, options,
models and planning. Acorn implements the components described below.

A world supplies an observation and a reward. The agent turns the observation
into features, updates its predictions and action values, and chooses an action.
That action changes the world and supplies the next experience. Learning continues
across task attempts without replaying past observations.

In the `ranked` configuration, these mechanisms work together:

1. **Features** encode properties of the observation for the learners. Acorn
   combines authored input channels with a bank of generated projections.
2. **Predictions** estimate future signals such as task reward. A **general value
   function (GVF)** specifies a signal to predict, a policy and a horizon; Acorn
   uses a fixed collection of questions about the policy it follows.
3. **Subtasks** attach goals to candidate behaviors. Ranked learned feature
   weights supply the ranking used to choose them.
4. **Options** are policies that can act over several steps. A higher-level
   controller chooses between primitive control and an option, and can interrupt
   an option using learned value estimates. An exploratory run that an option's
   own draw begins also interrupts it. An option that is not executing
   still learns its policy from each action the agent takes, and its model from
   the steps on which the agent chose as that option would.
5. **Models and planning.** Each option's model predicts the reward the option
   collects and which of a small ranked set of features will be active when it
   stops. Planning applies the current higher-level action values to those
   predicted features and moves the option's value toward the result, at the
   current feature vector and at recently seen ones, without replaying stored
   experience.

Exact update order belongs to
[the agent driver](../lean/Acorn/Handcrafted/Agent.lean). The complete OaK
feedback loop, general learned state and learned prediction questions remain
outside this implementation; see [the frontier](frontier.md).

### The interface between the agent and a world

The agent is written against an **interface**, not against one world. An interface
is what a world fixes ([`Interface`](../packages/acorn-contracts-exec/AcornContracts/Interface.lean)): the shape of the
symbol array the feature generator samples; which prediction signals the world
supplies and at which horizons; how many primitive actions it accepts; and how many
words one observation carries at most. Everything the agent stores is sized by these.
The interface also declares the first channel of the agent's prediction feedback
words (`Interface.reserved` checks wrapping `UInt64` distance `(channel - feedback).toNat < layout.length` over `layout = .g99 :: signals`), and the world's [timing](#the-time-a-world-declares); `Interface.timing` indexes the agent's types, so worlds differing in timing produce distinct agent types.

Each step the world delivers one **percept**: a **frame** and the reward of the
preceding transition. A frame has three parts, one for each kind of learner input:

- **words**, opaque pairs of a channel and a 64-bit value, which the coder hashes
  into features;
- **symbols**, an array of 64-bit codes that the generated projection features
  sample. Every interface declares its shape and every frame fills it. The
  interface design's requirement R1, that a world may supply no symbol array, is
  deferred until its feature-construction semantics is decided;
  [issue #175](https://github.com/rbeauchamp/acorn/issues/175) tracks it. A world with
  only words can lay those words' codes over symbol positions, as the grid world does
  with its task context. The [Microduck](https://github.com/pollen-robotics/microduck) world's symbols are its depth zones, and for a
  body with no depth sensor its frames fill every position with one constant, so every
  generated unit is constant there;
- **signals**, one number per prediction question the world declares.

A frame also carries the world's declared subtask potentials, which only the
`spatial` comparison reads, and whether the preceding transition achieved the
installed goal. That achievement event is departure
[D8](learned-only-binding.md#d8--achievement-event--step-10): it forces an
option's stopping decision to end, for the executing option and for the stored
off-policy trajectory of every other option, and the coder does not read it.
Nothing else is in a percept.
The agent answers with one action, a number below the interface's action count
([`Agent.act`](../lean/Acorn/Handcrafted/Agent.lean)).

The modules that compose the agent import no world: the boundary audit refuses a
world-independent agent module that imports a host module. In every world one
frame activates at most a number of features fixed by the interface and the
feature configuration (`Agent.frame_length`).

### The two parts of a step

A step has two parts ([definitions](../lean/Acorn/Handcrafted/StepParts.lean)).
`Agent.choose` advances the clock, encodes the percept's frame and selects; its
result holds the decision. `Chosen.learn` completes the step from that result:
off-policy learning of the options that are not executing, primitive credit, the
prediction demons and the tester. In `PredictionControl`
(`lean/Acorn/Handcrafted/PredictionControl.lean`), prediction feedback is read
before updating the demons, host gain is observed after all consumers use its
previous value, and attempt boundaries alone do not clear this state.
`Agent.retire` (`lean/Acorn/Handcrafted/Agent.lean`) runs no tester in frozen
profiles, and in learning profiles runs it only after all frame consumers on the
frame's own unit outputs. Saturating episode counters (`EpisodeTrace`,
`TemporalControl.Episodes` in `lean/Acorn/Handcrafted/AgentEpisodes.lean`) track
activation creation and consumption (continuation, free dispatch, and same-slot
end/start replacement) without storing experience or proof history at runtime,
and enforce `TemporalControl.ExecutingUnlinked` structurally on every `Agent`,
`AgentImage`, and admitted checkpoint (no executing option slot holds a
`following` link, and in frozen mode no skill slot holds one;
`CurrentCheckpoint.admitPayload_refuses_unlinked`,
`CurrentCheckpoint.loadCandidate_refuses_unlinked`):
terminal credit (`TemporalControl.closeOption`) records no episode, the common
`TemporalControl.finish` boundary records it once, and an option is recorded as
executing on the frame it drew even when its draw began an exploratory run taking
control at the next frame (`TemporalControl.option_episodes`). A **step order**
([`StepOrder`](../packages/acorn-contracts-exec/AcornContracts/Timing.lean)) is part of an agent's construction and
selects one of three steps.

Under `learn-then-act`, the default, both parts run before the world receives the
action. `Agent.act_parts` proves that the two parts then compose to `Agent.act`,
for every agent state and percept, in every world.

Under `plan-after-act` the host releases the action after the first part, and the
second part runs after the world's transition. Selection runs no planning, and
the planning of a free boundary is the first work of the second part
(`TemporalControl.planAfter`): the same planning function, on the meta-controller
after that decision's on-policy credit. This is a different step
([PAR-19](prior-art-review.md#par-19--planning-after-the-action)). It differs from
the default at a free dispatch only: a step whose decision records no meta
decision is the executed step, with the same next agent and the same decision
(`Agent.actOrdered_undrawn`), and every free dispatch records one
(`TemporalControl.atBoundary_meta`). With no planning selected the two orders are
one step for every agent state and percept (`Agent.actOrdered_unplanned`), and so
one trajectory in every world that waits for the agent
(formerly proved in retired *AcornVerif.StepParts.loop_unplanned*): the deferred planning then writes the
diagnostic planning errors only (`TemporalControl.planFree_cleared`), where a free
dispatch has already written zero (`TemporalControl.select_cleared`).

Under `act-then-learn` the host also releases the action after the first part, and
the first part makes every draw of the step and takes no reward word
([definitions](../lean/Acorn/Handcrafted/DrawFirst.lean)). Its dispatch,
`TemporalControl.drawFirst`, has no reward parameter, so two percepts with one
frame and two reward words give the same decision, the same temporal state and
the same record of owed writes (`Agent.choose_reward`): no draw reads a learner
write of the reward. The first part does read the frame's achievement event
([D8](learned-only-binding.md#d8--achievement-event--step-10)), on which an
executing option ends, and in the grid world the reward word is a function of
that event (`StepResult.reward_completion`); so the action is not independent of
the event. The second part makes the
writes of selection that read the reward, from that record
(`TemporalControl.settle`): the owed meta reward and, on a served step whose run
held no option, the advance of the deferred meta clock; or the terminal credit of
an option that closes, the on-policy credit of the meta decision, and the
settlement, the start and the first credit of an option that starts; or the
credit of a continuing option. Then it plans, as under `plan-after-act`, and makes the
updates that follow selection in every order. This is a third step
([PAR-20](prior-art-review.md#par-20--acting-before-learning)). It is the step of
`plan-after-act`, with the same next agent and decision, on every percept whose
decision starts no option, unless an option closes at a free dispatch under the
discounted criterion (formerly *AcornVerif.DrawFirst.actThenLearn_planAfterAct*). It
can differ in those two cases and in no other. Both executed dispatches were formerly unified in one
specification, *AcornVerif.DrawFirst.dispatchForm*, which read its mode in two
places, for every state, frame and reward word
(*AcornVerif.DrawFirst.selectWithOperations_form*,
*AcornVerif.DrawFirst.drawFirst_form*, retired off the hot verification gate). The two orders need not differ at each
instance of those cases: in a frozen profile a free dispatch that starts an
option gave one result in both (formerly *AcornVerif.DrawFirst.boundaryForm_frozen*).
The two places:

- An option that starts draws its first action from its own frozen policy as the
  preceding step left it, after the assignment refresh
  (formerly *AcornVerif.DrawFirst.drawBoundary_start*). Under the other orders it draws
  after the terminal credit, the meta credit, the settlement and the invocation
  start (formerly *AcornVerif.DrawFirst.dispatchMeta_start*). The writes of the start are
  one function in every order, `TemporalControl.startOption`
  (`TemporalControl.settle_started`), and the drawn decision is the input that
  this difference changes.
- Under the discounted criterion the terminal credit of an option that closes
  follows the assignment refresh, as it does under the differential criterion in
  every order. The refresh has to precede the draws, and the credit reads the
  reward. The refresh retains the original owner of a slot that it replaces, and
  that owner takes no credit. Where the closing option is kept and the meta draw
  selects it again, the state that `TemporalControl.startOption` is given can
  differ as well, by this difference.

What each draw of the first part reads, by the operation that makes it:

| Draw | What it reads | Statement |
|---|---|---|
| A served exploration step | Its action repeats the action of its run and consumes no draw. The values the decision reports are read from the controllers | `TemporalControl.serve_frame` |
| A primitive draw | The persistent draw from the primitive controller, with the weights the agent held before the percept and the exploration rate this step's schedule has advanced to | `TemporalControl.choosePrimitive_snapshot`, `TemporalControl.select_keeps` |
| A continuing option | The option's own policy, frozen at the decision's frame from the option the agent held before the percept; selection writes no learner and no objective before it | `Skill.decide_policy`, `Skill.step_drawn`, `TemporalControl.prepare_lifecycle` |
| The meta draw of a free dispatch, `learn-then-act` | The meta-controller after the assignment refresh and after this frame's planning | `TemporalControl.atBoundary_meta` |
| The meta draw of a free dispatch, `plan-after-act` | The meta-controller after the assignment refresh and before this frame's planning | `TemporalControl.atBoundary_unplanned` |
| The meta draw of a free dispatch, `act-then-learn` | The meta-controller after the assignment refresh and before this frame's planning; no write that reads the reward precedes it | formerly *AcornVerif.DrawFirst.drawBoundary_meta*, *AcornVerif.DrawFirst.drawBoundary_unplanned* |
| The first action of an option that starts, `learn-then-act` and `plan-after-act` | The option's own policy after the terminal credit and the settlement that this percept causes | `Skill.beginTemporal_policy`, formerly *AcornVerif.DrawFirst.dispatchMeta_start* |
| The first action of an option that starts, `act-then-learn` | The option's own frozen policy in the state after the assignment refresh and the meta draw, before every write that reads the reward | formerly *AcornVerif.DrawFirst.drawBoundary_start* |

Each row names statements about the operation that makes the draw. Which operation
a step calls is the definition of selection; `TemporalControl.select_keeps` and
`TemporalControl.select_unplanned` are the statements here about every branch of
it. Under `act-then-learn` the rows of the served step, the primitive draw and
the continuing option hold as they do under `plan-after-act`, on every step whose
decision starts no option and that does not close an option at a free dispatch
under the discounted criterion: there the draw-first dispatch followed by the
owed writes is selection (formerly *AcornVerif.DrawFirst.selectWithOperations_settle*).
On the other steps those draws are made by the same operations, which is read
from `TemporalControl.drawFirst` and `TemporalControl.drawBoundary` and is not a
theorem.

The next paragraphs compare `learn-then-act` with `plan-after-act`. Under
`act-then-learn` the meta draw reads what it reads under `plan-after-act`
(formerly *AcornVerif.DrawFirst.drawBoundary_unplanned*), and each write these paragraphs
place in the first part is in the second part, after the action. The first action
of an option that starts is the exception these paragraphs do not cover for
`act-then-learn`: the list above gives what it reads.

The meta draw is the one draw that reads the meta-controller, and the order
changes what it reads. The decision keeps the frozen snapshot that the draw was
made from, and the order changes every later read of that snapshot. The first
part has three:

- the settlement of an option that starts takes its stopping estimate from the
  snapshot (`TemporalControl.dispatchMeta`, `Skill.settleTemporal`);
- under the differential criterion, the terminal credit of the option that
  closes takes the snapshot's value of the drawn meta action
  (`TemporalControl.atBoundary`, `TemporalControl.closeOption`);
- the on-policy credit of the meta decision forms its error and stores its lag
  from that same value (`TemporalControl.learnMeta`, `Controller.policyStep`);
  the paragraph below that begins "The deferred planning has a consequence"
  gives the consequence of the lag.

The second part has one: the off-policy learning of every option that is not
executing compares against a stopping estimate that is read from the snapshot
(`TemporalControl.stoppingEstimate`, `TemporalControl.followOptions`,
`Skill.followTemporal`). The decision also reports the snapshot's values and
probabilities to an observer (`Agent.observe`). Two closings in the first part
read the meta-controller itself, as the current value function, which under
`plan-after-act` holds no planning of this frame: the model of the option that
closes under the differential criterion (`Skill.endTemporal`) and the model of a
stored trajectory that the settlement stops (`Skill.stopFollowing`).
`TemporalControl.takeoverValue` uses the same stopping estimate on a served step
only. That step records no meta decision (`TemporalControl.serve_undrawn`), so
the estimate is read from the decision's own meta values and the current rate,
and the two orders are one step there (`Agent.actOrdered_undrawn`).

So the first action of an option that starts can read different weights under
the two orders, also when the meta draw selects the same option. For an option
that is not executing, the stopping decision of its stored trajectory and the
stopping value that a stop credits to its policy (`Skill.stopFollowing`) can
differ under the two orders at a frame that records a meta decision. No theorem
states the difference of one of these reads: each follows from the definitions
named, with the two statements of the snapshot (`TemporalControl.atBoundary_meta`,
`TemporalControl.atBoundary_unplanned`).

The deferred planning has a consequence for the next credit of the
meta-controller. The on-policy credit of a decision stores the value of the drawn
meta action, read from the decision's snapshot, as the controller's lag
(`Controller.valuesStep_lag`). Planning writes weights and leaves the lag
unchanged (`planning_lags`), and the next credit forms its error from the lag.
Under `learn-then-act` this frame's planning precedes the snapshot the lag is
read from. Under `plan-after-act` it follows, at the same feature vector, so the
next credit's error is formed from a value that planning has since changed.

The assignment refresh precedes the draws in every order; with learned subtasks it
is a function of the Demon-0 weights and the objectives the step started from, and
of no part of the percept (`TemporalControl.select_assigns` for selection,
and formerly *AcornVerif.DrawFirst.drawFirst_assigns* for the draw-first dispatch). Under
`plan-after-act` the first action of an option that starts still reads weights
that this percept's reward has changed, so that order is not a complete "act,
then learn". `act-then-learn` is: the option learner has a credit that takes the
drawn decision as an input (`Skill.optionCredit`, `Skill.creditTemporal`, with
`Skill.optionStep_credit` and `Skill.stepTemporal_credit`), and the terminal
credit and the settlement follow the action.

In every order the first part writes neither the primitive controller nor a
prediction demon (`Agent.choose_keeps`), so the reward of a percept reaches those
two in the second part. The second part draws nothing from the action generator
(`Chosen.learn_rng`); its tester draws from the feature generator's own stream.

The host protocol releases the action between the parts as one pass
([definitions](../packages/acorn-worlds/AcornWorlds/Attempt.lean)). For every callback and input,
that pass gives what both parts followed by the release give: on acceptance the
same committed stage, and on a refusal the same refusal with the same learned
stage (`DecisionInput.chooseOwned_release`). The two native loops of an attempt
are proved against one pure fold, `Attempt.complete`, which applies the whole
step of the callbacks once for each pass, in order, and ends at the first
refusal: every value that either loop returns, from every world token, agrees
with the fold in its run state and outcome, or in its refusal
(`runAttemptSteps_complete`, `runReleasedSteps_complete`,
`runAttempt_complete`). A refusal of an action holds the stage of the refused
pass, and the agreement fixes it. The fold reaches the attempt of that pass from
the start in accepted passes (`Attempt.Reaches`), that attempt is not finished
and senses an input, and the stage is the whole step of the callbacks, the first
part and then the second, applied once to that input
(`Attempt.complete_learned`). A refusal of an observation holds no stage. So the
second part runs exactly once on a refused pass in both loops. These are
statements of partial correctness: they concern the values a loop returns, and
they use no hypothesis on the clock or the observer. The order of effects, the
observer's own effects, the terminal frame, the resource counters and the
reported durations are outside them. A campaign reports the error of a refusal
and returns no agent, in every order.

### The generator's words at a greedy decision

One action generator serves both exploration and the choice among tied actions
([definitions](../packages/acorn-primitives/AcornPrimitives/Policy.lean)). The *candidates* of a frozen policy are the
actions whose values are within the tie window of the largest
(`PolicySnapshot.candidates`). A greedy draw runs the ordered size-one reservoir over
the candidates, which reads one word for each of them and picks one of them, or the
first action when there is none (`reservoir`, `reservoir_nonempty`). It then draws one
more word for each action that is not a candidate, a bounded draw that selects nothing,
and keeps the reservoir's pick. So every greedy decision draws exactly as many words as
there are actions, nine on the grid: the generator it leaves is the generator stepped
once for each action, whatever the values (`PolicySnapshot.greedy_rng`). The action is
the reservoir's pick over the candidates, read from the first of those words
(`PolicySnapshot.greedy_action`); the words after the candidates' do not enter it.

The count is fixed because how many actions tie follows the values, and anything that
changes the values (a learned state mechanism, a schedule, a rule) would otherwise move
where the generator stands at every later decision, and so whether each later decision
explores. With the count fixed, the generator that a persistent draw
(`PolicySnapshot.drawPersistent`) leaves, the exploratory run it commits and its flag
`PersistentDecision.explored`, true when it begins a run, are the same for any two
policies with one exploration rate, from one generator
(`PolicySnapshot.drawPersistent_rate`); so are the generator and the flag
`PolicyDecision.explored` of the plain draw that the meta-controller and the options
make (`PolicySnapshot.draw_rate`). Each draw takes its flag from its branch word and,
when it does not explore, takes as its action the reservoir's pick over the candidates
(`PolicySnapshot.drawPersistent_decision`, `PolicySnapshot.draw_decision`); the
discarded words enter neither. When every action is a candidate no word is discarded,
and the greedy draw is the reservoir over every action (`PolicySnapshot.greedy_full`,
`PolicySnapshot.drawPersistent_full`, `PolicySnapshot.draw_full`). That is the case of
a controller at rest, whose values are all zero words, so the explorer's decisions
before a first reward read one word for each action through the reservoir
(`Explorer.step_eq`), and the theorems on its actions (`cold_actions`, `quiet_actions`,
`rung_finds`) rest on that reading.

A word drawn and discarded is charged as one reservoir step (`reservoirDraw`): its
operations, a bounded draw and the pick kept, are those a reservoir step names, and the
bound of a greedy draw counts one reservoir step for each action
(formerly *AcornVerif.Resource.Twin.greedyCosted_within* in the retired frozen-v0 work twins).

### The work of the first part

The accounting of the work of frozen v0's first part of a step was historically bounded by a function of
the world's interface, the feature configuration and the dimension of the feature
space, for every agent state and every percept, under the two orders whose first part
is selection, `learn-then-act` and `plan-after-act`
(formerly in retired *lean/AcornVerif/Resource/StepWork.lean*,
*AcornVerif.Resource.Twin.chooseSelected_work*, and *choose_work* for the default
order; those unwired frozen-v0 work twins and the orphaned *AcornContractsVerif.Resource.Work*
helper module were pruned off the hot verification gate while the executing `Acorn.Costed` and
site-polymorphic `Acorn.CostedWith` definitions and laws in `AcornContracts.Cost` remain live).
Those historical theorems bounded the accounting of the first part's twin; none of them was a
bound of the executed first part's work. The first part runs from the step's entry
until `Agent.choose` returns, including the construction of its `Chosen` value; the
world receives the action after the second part under `learn-then-act`, and between the
two parts under `plan-after-act` and `act-then-learn`. The deadline of a world on a wall
clock needs a bound of the executed work before the action is released; under
`learn-then-act` that work also includes the second part, whose bound is part of
[obligation 7](mission-contract.md#open-obligations), the executed work bound. Reading
the twin's bound as a bound of the executed first part rests on four things no theorem
yet establishes, each part of that obligation:

- that a cost model in word operations counts the segments of the executed code:
  formerly *choose_words* bounded the accounting charged at a cost model `words` under
  *SiteBounds* `words κ`, which stated only `words site ≤ κ site` for every site, and
  the segment rule described below is the intended reading of `words`, part of no
  checked statement (formerly *AcornVerif.Resource.Twin.SiteBounds*, *choose_words*);
- the compiler's erasure of a costed definition's work, described below;
- the cost discipline of the costed definitions of the learner, of a learner's record,
  of the controllers' predictions, clear, release, snapshot, derived rate and updates
  listed below, of the frozen policy and of its exploration, of the encoding of a frame,
  of an option model's input, ranked features, prediction and updates, of the prediction
  demons' bank step, of an option's rate,
  potential, start, termination decision, step, credit, frozen policy and termination,
  of its operations with its model, of one slot's share of a followed frame, and of the
  following of the option table with the rates, the value function and the stopping
  estimate it computes, described below;
- the correspondence of the twins of selection, among them the controllers' initial
  value and reset, with the executed definitions: the twins'
  charges were compared with the compiled call multisets of one build by a one-time
  inventory, an observation that no gate repeats.

**What is counted.** Work is an accounting in a cost model (`Acorn.Costs`, an abbreviation for `Acorn.CostsOf Acorn.Site`), whose intended reading is
a count of the operations of the compiled definitions: each visit of a loop costs `Site.visit`, and each **site** (`Acorn.Site` in [`Cost`](../packages/acorn-contracts-exec/AcornContracts/Cost.lean), a closed 92-constructor enumeration for the baseline agent), a stretch of
code whose work is a constant of the compiled code, costs its own constant. The parameterized wrapper `Acorn.CostedWith` (with `Acorn.CostsOf`, `Acorn.CostSite`, and `CostedWith.mapSite`, where `Acorn.Costed` abbreviates `Acorn.CostedWith Acorn.Site`) lets new modules charge local site types and compose into `Costed` without editing `Acorn.Site`. The bound holds for every assignment of costs to
sites. The intended reading of what each charge counts is its **segment** of the
operations the compiled code runs during one call of a bounded part (the first part from step entry until `Agent.choose` returns, including building `Chosen`, and the second part from `Chosen.learn` entry until it returns) or of a costed definition's own call, defined once here (owned in code by [`Cost`](../packages/acorn-contracts-exec/AcornContracts/Cost.lean)):

- the **trace** is the flat sequence of word operations the compiled code runs during one call of a bounded part or costed definition, with any callee operation placed at its own trace position;
- the **charge points** are `Costed.op` at the value it charges, `Costed.charge` before the computation it wraps, each loop combinator or scan's `Site.visit` before every element's step (or callback) and pass-end `Site.visit` after its last element, `Costed.prepend`'s `Site.read` after building the vector and before the pass over it, and a costed recursion's charges before each descent and on return when the level works after returning;
- each operation belongs to the segment of the first charge point at or after it (and operations after the last charge point belong to that last one), partitioning the trace by position alone so a site's segment can include unnamed operations or named operations can land in an earlier stacked charge's segment.

Under this reading, `words site` gives the largest word-operation count of any segment at a charge point of a site. *SiteBounds* (formerly *AcornVerif.Resource.Twin.SiteBounds*) stated only `words site ≤ κ site` for every site—a relation between two cost models rather than a proved bound on executed work—and tying `words` to actual code segments belongs to [obligation 7](mission-contract.md#open-obligations). A `Site.visit` segment of the SwiftTD loops (`NumericState.learnFirstLoopGoCosted`, `NumericState.learnSecondLoopGoCosted`, `NumericState.planWeightsGoCosted`) can include a whole element (and, in the first loop, a prune), and the first visits of the second and planning loops can include the operations named by `Site.secondOpen` and `Site.planOpen`. Every segment of the first part and of each costed definition's own call is constant-bounded in the operations counted: any loop whose trip count depends on configuration or state runs inside a combinator or a costed recursion (charging on descent and on return when working after return, as `Library.fillVacant` counts its return pass), leaving inside a segment only five constant-bounded loops—the 3 options and their slots, the 4 meta actions, the 32 projection samples including the return of `Library.sum` (1 pass), the at most 15 doublings of `rankExponentFrom`, and the at most 33 steps of `Portable.pow`. Allocation, reference
counting, the copy of a shared array when it is written
([#84](https://github.com/rbeauchamp/acorn/issues/84)), the copy of an array into a larger
buffer when a push outgrows its capacity, whose length depends on the state, the one-time
initialization of a closed term, which the compiled code builds once for the process
and then reads, cache behaviour and time are not counted, and no unit is a second, a byte, or a processor instruction.

**How the count follows the executed code.** The learner's executed definitions are
the values of their costed definitions ([`Cost`](../packages/acorn-contracts-exec/AcornContracts/Cost.lean)):
`NumericState.step` is the value of `NumericState.stepCosted`, and so are the
prediction, both loops, a trajectory's start, a terminal step, a planning step, a
release, a retirement, the ordered sums and the fresh transient record. So are the
functions of a frozen policy: its ordered maximum, candidates, reservoir, greedy draw,
nominal masses, draw and mean (`AcornPrimitives.Policy`), the consistency test of off-policy learning,
which compares the nominal masses with the behaviour's one word at a time by a scan
(`PolicySnapshot.consistent`, `Costed.vectorEq`), and its persistent draw and served masses
(`AcornPrimitives.Exploration`). So are a learner record's entry, retirement and credit
(`Managed.apply`, `Managed.retire`, `Managed.credit`), a controller's predictions, clear,
release, snapshot and derived rate and its updates `Controller.creditStep`, `valuesStep`,
`stopStep`, `terminal`, `retire`, `plan`, `policyStep`, `persistentStep`, `startStep`,
`step`, `smdpStep`, `closeStep` and `backupStep` with the tree-backup error
(`Controller.backupError`) and an action's mass (`PolicySnapshot.mass`), and a learner's
normalized step-size sum. So is the prediction demons' bank step of the second part
(`DemonBank.step`): each demon's error and cumulant are put before a copy of the rest of
the bank's (`Costed.prepend`), so its bound
(formerly *AcornVerif.Resource.Twin.demonBankStepCosted_within*) grows with the square of the
number of demons; with the capacity of the dimension in place of the active set's length
it is a function of the configuration
(formerly *AcornVerif.Resource.Twin.demonBankStepCosted_within_capacity*). An option's operations
(`AcornPrimitives.Options`) are also values of their costed definitions: its start
(`Skill.beginOption`), termination decision
(`Skill.decideOption`), step (`Skill.optionStep`), the credit of a drawn decision
(`Skill.optionCredit`), frozen policy (`Skill.frozenPolicy`) and termination
(`Skill.terminateOption`, which also clears `following := none` when learning
as defense-in-depth, `Skill.terminateOption_unlinked`,
`Skill.endTemporal_unlinked`). An option's rate has a costed resolution
(`ConsumerRate.resolveCosted`), whose value is the plain resolution at the values of its
callback (`ConsumerRate.resolveCosted_val`). The termination's bound is a function of the
configuration; the others grow with the active set's length, and with the capacity of the
dimension in its place they are functions of the configuration too
(formerly *AcornVerif.Resource.Twin.beginOptionCosted_within_capacity*,
*decideOptionCosted_within_capacity*, *optionStepCosted_within_capacity*,
*optionCreditCosted_within_capacity*, *frozenPolicyCosted_within_capacity*). An option's
operations with its model (`AcornPrimitives.Temporal`) are also values of their costed definitions,
for every model operations record, whose type takes the model's start, step, terminal step,
stop and restart as costed operations (`OptionModelOps`): its start (`Skill.beginTemporal`),
step (`Skill.stepTemporal`), the credit of a drawn decision (`Skill.creditTemporal`), end
(`Skill.endTemporal`), the stop and the settling of its stored trajectory
(`Skill.stopFollowing`, `Skill.settleFollowing`, `Skill.settleTemporal`), a start whose
first action is drawn (`Skill.startTemporal`) and its off-policy following
(`Skill.startFollowing`, `Skill.followTemporal`). Their bounds were proved at the record the
agent runs (`modelOperations`), which supplies the model's costed start, step, terminal
step, stop and restart. Each bound grows with the active set's length, and with the capacity of the
dimension in its place each is a function of the configuration
(formerly *AcornVerif.Resource.Twin.beginTemporalCosted_within_capacity*,
*stepTemporalCosted_within_capacity*, *creditTemporalCosted_within_capacity*,
*endTemporalCosted_within_capacity*, *stopFollowingCosted_within_capacity*,
*settleFollowingCosted_within_capacity*, *settleTemporalCosted_within_capacity*,
*startTemporalCosted_within_capacity*, *startFollowingCosted_within_capacity*,
*followTemporalCosted_within_capacity*). An option's potential (`Interest.potential`) is also
the value of its costed definition, which for a learned option tests its feature slot's
membership in the frame by a scan (`Assignment.potential`, `Costed.mem`), and so is one
slot's share of a followed frame (`followSlot`), which reads the potential and updates the
option's policy and model off-policy. Both
bounds grow with the active set's length, and with the capacity of the dimension in its
place the slot's is a function of the configuration
(formerly *AcornVerif.Resource.Twin.potentialCosted_within*,
*AcornVerif.Resource.Twin.followSlotCosted_within_capacity*). The following of the option
table (`TemporalControl.followOptions`) is the value of its costed definition too
(`TemporalControl.followOptionsCosted`). Where options learn, it computes the stopping
estimate, the options' rate source and the value function
(`TemporalControl.stoppingEstimate`, `TemporalControl.skillRate`,
`TemporalControl.valueFunction`), each the value of a costed definition that counts the
controllers' derived rates and the stopping comparison it reads
(`TemporalControl.primitiveRate`, `TemporalControl.metaRate`), and then maps each slot's
share in table order (`Costed.mapFinIdx`). Its bound is those three, the map's work at one
slot's share for each of the table's slots and the state's record, and with the capacity of
the dimension in place of the active set's length it is a function of the configuration
(formerly *AcornVerif.Resource.Twin.followOptionsCosted_within*,
*AcornVerif.Resource.Twin.followOptionsCosted_within_capacity*). The twins of the meta
rate, the options' rate source and the value function that selection reads were adapters
checked against these costed definitions (formerly *AcornVerif.Resource.Twin.metaRate_costed*,
*AcornVerif.Resource.Twin.skillSource_costed*,
*AcornVerif.Resource.Twin.valueFunction_costed*). The generated C of the definitions without
work and of these is equal up to renaming, apart from the order of one constant's load in
the stopping estimate (where `TemporalControl.stoppingEstimateCosted` without a drawn meta
decision loads the meta-action count after calling `metaRate`, whereas the uncosted code
loaded it before) and of the parallel moves into a join point in three callers
(`TemporalControl.choosePrimitive`, `TemporalControl.serve`, `TemporalControl.stepOption`),
plus `Acorn.Handcrafted.TemporalProfile` no longer emitting the unused compiled
`Interest.potential` match splitter previously generated by unfolding the uncosted
definition, an observation of one build recorded here (owned in [`Cost`](../packages/acorn-contracts-exec/AcornContracts/Cost.lean)). A
controller's initial
value and reset (`Controller.initial`, `Controller.resetAction`) are not costed yet and
formerly had twins
(*AcornVerif.Resource.Twin.controllerInitial*, *AcornVerif.Resource.Twin.resetAction*).
The encoding of a frame is also the value of its costed
definition (`Agent.frame`), and so are the words
the coder reads (`Agent.words`, where `Agent.wordsCosted` reads the stored predictions'
words from the cache, computes their feedback words with `feedbackWordsCosted`, and
prepends the frame's words with `Costed.append`—formerly accounted separately in
*AcornVerif.Resource.Twin.wordsBound* and *AcornVerif.Resource.Twin.wordsCosted_within*—and
where compiled `feedbackWords` builds each feedback word before its recursive call and
conses it on the return, so `feedbackWordsCosted` charges the word before the descent and
a visit on the return, plus a visit at the end), each generated unit's projection and output (`Bank.activations`), the tiled and
imprinted features and their concatenation, the first-occurrence filtering with its
builder's empty value and finish (`unique`), and the frame of the current bank
(`FeatureRuntime.encodeCurrent`, `EncodingFrame.compute`). So are an option model's input
with its age slot inserted (`modelInput`, `insert`), its ranked features
(`RankedFeatures.active`, `RankedFeatures.input`, `RankedFeatures.indicator`,
`RankedFeatures.occupied`), the rows' expected values (`Transition.expectedAt`), the
ranked values (`ValueFunction.rankedValues`), the predicted outcome's values
(`Transition.outcomeValues`), the look-ahead (`Transition.lookahead`), the comparison
value of a policy (`comparisonValue`) and the model's prediction (`Model.predict`). So are
an option model's start, step, terminal step, stopped trajectory and restart
(`Model.begin`, `Model.step`, `Model.terminal`, `Model.stop`, `Model.restart`), its
transition part's (`Transition.begin`, `Transition.step`, `Transition.terminal`,
`Transition.stop`, `Transition.restart`), the outcome of a terminal frame
(`Transition.outcome`) and a learner's stopped and restarted trajectories
(`Managed.stopTrajectory`, `Managed.restartTrajectory`). `Transition.updateRows` keeps its plain
form beside its costed form `Transition.updateRowsCosted`, and
`Transition.updateRows_costed` states that the plain form is the costed form's value at
updates that do no work of their own. A costed
definition's work is a type former and a proof, which the compiler erases, so the
definition compiles to the code of its value. That
erasure is a trust assumption on the compiler: a comparison of the generated C of each
costed definition and its callers with that of the same definitions written without
work found them equal up to the renaming of the definitions and their local variables
and, in four callers of the policy's functions (`TemporalControl.choosePrimitive`,
`TemporalControl.serve`, `TemporalControl.serveDraw`, `Skill.followTemporal`), the
order of the parallel moves into a join point, and in two callers of the encoding's
first-occurrence builder (`NumericState.resumable`, `Checkpoint.presence`), the name of
the specialization of their fold, and in the off-policy following of an option
(`Skill.followTemporal`), which reaches the model's restart, a costed operation,
through nested tests of consistency and liveness where the code without work passed the
restart's arguments to a join point that tested consistency again, with the same calls in
the same order, and in the consistency test of the frozen policy
(`PolicySnapshot.consistent`), whose costed form allocates the closure of the equality of
raw words after it reads the nominal masses where the code without work allocated it
before, an observation of one build each that no gate repeats. The loops the costed definitions' bounds count are therefore the
loops that run, under that assumption and one discipline that no theorem states,
because Lean gives a pure term no operational meaning. Every function a combinator
takes is costed, so its work is counted: the steps of a fold, the operation of a map,
of a filtering map and of a flattening map, whose results' elements are charged as
well, the tests of a search (`Costed.findIdx?`) and a filter, the continuation of a
sequence and the arms of a branch (`Costed.ite`) and of a dependent branch, whose arms
read the condition's proof (`Costed.dite`); a scan of a list, a vector or an array (its
listing, a drop, a length, the indices or numbers below a count, a numbering, a join, an
element put before a vector, a reversal, an integer sum, a membership test, the equality of
two vectors) is charged its row with no function to count, the membership test of a list
(`Costed.mem`) and the equality of two vectors (`Costed.vectorEq`) one comparison for each
visit as well, and an element put before a vector (`Costed.prepend`) one read of the
element. The two comparing scans take no equality instance: the membership test compares
numbers below 2^32 and the equality of vectors raw binary32 words, so each comparison is
of one word. The costed type has only
the instances that do-blocks need, so no derived map applies a callback outside the
count.
The complete list of uncosted entry points of [`AcornContracts.Cost`](../packages/acorn-contracts-exec/AcornContracts/Cost.lean) is all values a costed definition passes in (via either `CostedWith` or its `Site`-specialized `Costed` wrappers): the value of `Costed.pure` / `CostedWith.pure`; the site and value of `Costed.op` / `CostedWith.op`; the site of `Costed.charge` / `CostedWith.charge`; the count and element of `Costed.replicate` / `CostedWith.replicate`; the initial accumulator and collection of `Costed.foldl` / `CostedWith.foldl` and `Costed.foldlArray` / `CostedWith.foldlArray`; the collection of `Costed.map` / `CostedWith.map`, `Costed.filter` / `CostedWith.filter`, `Costed.filterMap` / `CostedWith.filterMap`, `Costed.flatMap` / `CostedWith.flatMap`, `Costed.length` / `CostedWith.length`, `Costed.reverse` / `CostedWith.reverse`, `Costed.sum`, and the term site and collection of `CostedWith.sum`; the collection and start of `Costed.zipIdx` / `CostedWith.zipIdx`; both lists of `Costed.append` / `CostedWith.append`; the element and vector of `Costed.prepend` / `CostedWith.prepend`; the element and list of `Costed.mem` / `CostedWith.mem`; both vectors of `Costed.vectorEq` / `CostedWith.vectorEq`; the vector of `Costed.mapVector` / `CostedWith.mapVector`, `Costed.mapFinIdx` / `CostedWith.mapFinIdx`, and `Costed.toList` / `CostedWith.toList`; the array of `Costed.findIdx?` / `CostedWith.findIdx?` and `Costed.arrayToList` / `CostedWith.arrayToList`; the count and list of `Costed.drop` / `CostedWith.drop`; the count of `Costed.range` / `CostedWith.range`, `Costed.finRange` / `CostedWith.finRange`, and `Costed.ofFn` / `CostedWith.ofFn`; the condition of `Costed.ite` / `CostedWith.ite` and of `Costed.dite` / `CostedWith.dite` and its decision (`Costed.bind` / `CostedWith.bind`, `Costed.attach` / `CostedWith.attach`, and `CostedWith.mapSite` take no uncosted runtime value parameters — `mapSite`'s site map appears only in the erased propositional work field); and the terms a costed definition evaluates in its own body between combinators (its `let` values, its branch conditions, and the scrutinees of its matches). Each must be computed without a costed definition and with no loop except those listed above as left inside a segment, whose trip counts are bounded by constants of the code (at most 3 options or ranked slots, 4 meta actions, 32 projection samples plus the sample-sum pass, at most 15 ranked-width doublings, and at most 33 steps of `Portable.pow`); every other loop must run in a combinator or a costed definition, and each path of a recursion must pass a charge (and a level that works after its recursive call returns must charge there). The combinators themselves cannot enforce this: `Costed.pure` and `CostedWith.op` accept any value, the learner's step among them, without charging its inner work. Globally outside `AcornContracts.Cost`, `lean/AcornTools/Native/RuntimeResources.lean` enforces the closed-subset `CostedWith` ban—covering constructor/`Pure.mk`/`Acorn.CostedWith.instPure` escapes, `.candidateExec` `pure`, bare or partially applied `CostedWith.op`/`Costed.op`, and the closed forbidden set of linear primitives and non-allowlisted container indexing inside `CostedWith.op`/`Costed.op` arguments—alongside per-package IR/C budgets ([the verification guide](verification.md#build-and-source-inventory)); for frozen baseline `Costed.pure` uses, `CostedWith.op` arguments outside that closed denylist/unfolding boundary, and the uncosted value arguments of the other combinators above, the discipline remains checked by reading and IR/C budgets.

Each loop is charged the passes of its runtime implementation, with one visit for each pass's end (`Library.control`). One 27-row table in `Acorn.Library` (`Library.passes`) states the passes of every library loop that costed code and the twins run, each row recording the compiled implementation (a csimp theorem, compiler attribute, or structural recursion) so changing a row updates every bound that uses it:

| Row | Passes | Compiled implementation & loop structure |
| --- | ---: | --- |
| `Library.foldl` | 1 | List.foldl: one structural loop |
| `Library.foldlArray` | 1 | Array.foldl via Array.foldlMUnsafe: one loop |
| `Library.map` | 2 | List.map via List.mapTR (List.map_eq_mapTR): loop then List.reverse |
| `Library.replicate` | 1 | Vector.replicate / Array.replicate via runtime lean_mk_array: one loop |
| `Library.findIdx` | 1 | Array.findIdx? via Array.findIdx?.loop: one loop |
| `Library.vectorMap` | 1 | Vector.map / Array.map via Array.mapM (Array.mapMUnsafe): one loop |
| `Library.ofFn` | 1 | Vector.ofFn / Array.ofFn via Array.ofFn.go: one loop |
| `Library.mapFinIdx` | 1 | Vector.mapFinIdx / Array.mapFinIdx via Array.mapFinIdxMUnsafe: one loop |
| `Library.filter` | 2 | List.filter via List.filterTR (List.filter_eq_filterTR): loop then List.reverse |
| `Library.filterMap` | 2 | List.filterMap via List.filterMapTR (List.filterMap_eq_filterMapTR): loop then Array.toList over kept items |
| `Library.flatMap` | 2 | List.flatMap via List.flatMapTR (List.flatMap_eq_flatMapTR): outer loop then Array.toList of results (`Library.flatMapResult` counts each inner result) |
| `Library.flatMapResult` | 2 | Elements of one List.flatMapTR result: Array.appendList (List.foldl) pushes each, then Array.toList reads each |
| `Library.length` | 1 | List.length via List.lengthTR (List.length_eq_lengthTR): one loop |
| `Library.contains` | 1 | List.contains / List.elem: one loop |
| `Library.range` | 1 | List.range via List.range.loop: one loop |
| `Library.finRange` | 1 | List.finRange / List.ofFn via Fin.foldr: one loop |
| `Library.toArray` | 2 | List.toArray via List.toArrayImpl: List.length then List.toArrayAux |
| `Library.toList` | 1 | Array.toList / Vector.toList via Array.toListImpl (Array.foldr): one loop |
| `Library.reverse` | 1 | List.reverse / List.reverseAux: one loop |
| `Library.vectorEq` | 1 | Vector equality (array equality) via Array.instDecidableEqImpl (Array.instDecidableEq_csimp / Array.isEqv): one loop |
| `Library.append` | 2 | List append via List.appendTR (List.append_eq_appendTR): List.reverse of first list then List.reverseAux |
| `Library.vectorAppend` | 1 | Vector append (Array.append) via Array.foldl (Array.foldlMUnsafe) over the second array: one loop |
| `Library.drop` | 1 | List.drop (Init.Data.List.Basic, which no csimp replaces): structural recursion over dropped elements |
| `Library.dropLast` | 3 | List.dropLast via List.dropLastTR (List.dropLast_eq_dropLastTR): List.toArray (2), Array.pop, then Array.toList (1) |
| `Library.zipIdx` | 3 | List.zipIdx via List.zipIdxTR (List.zipIdx_eq_zipIdxTR): List.toArray (2), then Array.foldr (1) |
| `Library.sum` | 1 | Integer List.sum (List.foldr) specializing at Lean.Omega.IntList.sum (Init.Omega.IntList): structural recursion rather than List.foldrTR |
| `Library.fillVacant` | 2 | Acorn's vacant-slot fill recursion over held positions: descent pass then return pass placing each slot before the rest |

The 92 constructors of `Acorn.Site` partition every charged constant stretch in the step:

- **Generic loop & memory primitives (3):** `Site.visit` (loop control: test, advance, branch), `Site.sumTerm` (one ordered sum addition and term read), `Site.read` (stored element read into a constructed list/vector or initial fold accumulator).
- **SwiftTD & normalized-step learner core (19):** `Site.firstOpen` (first loop entry: take worklist, empty eligible list), `Site.firstElement` (one first-loop index read and prune test), `Site.prune` (clear nine registers and swap-remove entry), `Site.firstClose` (store pruned worklist as eligible list), `Site.secondOpen` (second loop entry: overshoot test, scale, complement), `Site.secondElement` (one second-loop element), `Site.stepClose` (TD error and store of prediction and accumulator), `Site.zeroTransient` (fresh transient record excluding zero vectors), `Site.beginClose` (store new trajectory's anchor prediction and accumulator), `Site.terminalClose` (terminal TD error and step result), `Site.planOpen` (planning step error, finiteness test, scale), `Site.planElement` (one planning weight write), `Site.clearRegisters` (nine registers cleared for one index), `Site.releaseClose` (empty eligible list after release), `Site.retire` (clear retired registers, zero weight, re-anchor step size), `Site.normalizedOpen` (normalized step-size sum emptiness, endpoints, result), `Site.normalizedTerm` (one normalized log step size), `Site.rateTerm` (one learner contribution to derived exploration rate), `Site.rateClose` (exploration rate projection with fresh-feature fallback or annealed rate).
- **Managed learners, shared-error controllers & policy sampling (21):** `Site.managedEntry` (managed learner record and next phase after entry), `Site.creditRestart` (row credit pending-restart test), `Site.learnerError` (caller-formed error or target across terminal credit, stopped/closed span, tree backup, ranked row, or deviation), `Site.creditClose` (shared-error store of rows, taken row, lags), `Site.valuesOpen` (shared-error on-policy error), `Site.controllerClose` (controller store after row updates), `Site.planClose` (planned row store and planning error), `Site.compare` (two-value comparison and selection), `Site.candidate` (action value test against tie threshold), `Site.tieThreshold` (maximum less tie window), `Site.reservoirDraw` (one bounded draw and reservoir pick), `Site.probability` (one action's nominal mass), `Site.probabilitiesOpen` (policy exploration mass, greedy mass, tie threshold), `Site.uniform` (one bounded action draw via `Features.uniformAction` and the multiply-high mapping `Rng.Xoshiro256.nextBelow`, where `2^64 % 9 = 7` leaves 7 of the 9 grid actions with one extra preimage even under a uniform 64-bit source word), `Site.drawClose` (policy branch draw and decision store), `Site.explorationBegin` (persistent draw's branch, duration, action draws, decision store), `Site.policyOpen` (duration discount powers for frozen decision, duration credit, or closed span), `Site.snapshot` (frozen policy snapshot store), `Site.expectedTerm` (policy mean term, widened addition, tie test), `Site.expectedClose` (policy mean weighted sum, narrowing, saturation), `Site.feedbackWord` (one prediction bucket/horizon/channel feedback word).
- **Encoding & active-feature maintenance (7):** `Site.sampleTerm` (one sample term of generated unit projection), `Site.activation` (generated unit output from projection), `Site.hashFeature` (one sensor/unit/model-age word hashed to feature slot), `Site.imprint` (generated unit output test and feature slot), `Site.uniqueAdd` (raw feature admission into unique encoding), `Site.insert` (membership test and append of absent active-set index), `Site.write` (one vector element write).
- **Ranking, objective table & option models (16):** `Site.position` (ranked position lookup for feature slot), `Site.productTerm` (ranked weight read times expected value), `Site.project` (prediction admitted as expected feature value), `Site.outcomeValue` (one meta action's value of predicted outcome), `Site.prediction` (option model prediction record), `Site.deviation` (one meta action's discounted outcome deviation and residual), `Site.modelClose` (option model record after learner updates), `Site.assignmentPotential` (assignment feature slot before membership test), `Site.declaredPotential` (declared potential read from frame), `Site.lookAhead` (planning look-ahead backed-up target and result), `Site.backupClose` (backup prediction cache and planning error store), `Site.initialState` (fresh learner rails and record excluding vectors), `Site.rankCandidate` (one unit's Demon-0 weight check and feature slot for ranking), `Site.rankWidth` (ranked width search of at most 15 doublings), `Site.install` (slot objective install, cache, and closing owner), `Site.assignmentTable` (slot-stable objective table over 3 slots and at most 3 ranked candidates).
- **Demon bank (2):** `Site.demonOutput` (demon learner record and projected prediction prepended to bank, plus absolute error), `Site.demonClose` (demon bank output record of learners, predictions, errors, cumulants).
- **Temporal selection, skill lifecycle & top-level step (24):** `Site.decide` (option termination tests: goal, duration, stopping comparison), `Site.beginOption` (started invocation activation and continuation records), `Site.optionStep` (step/credit learning test, shaped cumulant, activation advance, skill record), `Site.terminateOption` (terminal cumulant and stopping value), `Site.stopFollowing` (stopped trajectory stopping error and skill record), `Site.settleFollowing` (settled trajectory shaped cumulant and skill record), `Site.startFollowing` (followed trajectory restart test, link, skill record), `Site.followStep` (followed frame restart test, age advance, link, skill record), `Site.unlinkSlot` (slot executing test and unlinked skill record, or sourceless slot unlinking), `Site.followTable` (followed table learn test and executing slot with state record), `Site.planBoundary` (planning boundary work count, search-control advance, result), `Site.prepare` (rate schedule advance and credit gap discounted reward), `Site.serve` (served step run, interruption, decision record), `Site.choosePrimitive` (primitive draw occupancy and decision record), `Site.refreshFree` (free dispatch records around refresh), `Site.planFree` (free boundary planning state and write-back), `Site.drawMeta` (meta draw generator write), `Site.closeOption` (ending option slot and event record), `Site.learnMeta` (owed meta span and write-back), `Site.dispatchMeta` (meta action mapped to option, value function, records), `Site.stepOption` (stepped option occupancy and decision record), `Site.atBoundary` (free boundary closing record and event), `Site.select` (selection branch tests and phase write), `Site.choose` (agent clock advance and chosen value record).

The other definitions of the first part are not costed yet. Each formerly had a twin that
carried its work beside its value (retired off the hot verification gate alongside
*packages/acorn-contracts-verif/AcornContractsVerif/Resource/Work.lean*, while modern Layer-0
cost accounting uses `Acorn.CostedWith` in
[`AcornContracts.Cost`](../packages/acorn-contracts-exec/AcornContracts/Cost.lean)):
the twin's value is the executed definition's, by definitional unfolding, by
induction on the same recursion (formerly *rankedRun_val*), or, where the definition builds
its result through a private constructor and proofs, by reading. A value theorem
does not tie a twin's work to the executed code, since a twin of the same value with
less work would satisfy it. For those definitions the bound is a bound of the twins'
accounting; reading it as a bound of the executed code needs the correspondence of
each twin's charges with the definition's compiled calls, which the one-time inventory
observed in one build and no theorem states.
Where a twin charged the work of a costed definition, it read that definition's adapter:
a twin whose value is the executed definition's and whose work is the bound proved of the
costed definition, which a theorem of each adapter checked (for example formerly
*AcornVerif.Resource.Twin.step_costed*, *AcornVerif.Resource.Twin.managedApply_costed*,
*AcornVerif.Resource.Twin.draw_costed*, *AcornVerif.Resource.Twin.frame_costed* and
*AcornVerif.Resource.Twin.predict_costed*, retired with the frozen-v0 work twins off the hot gate). Which adapters a twin read was named in those retired frozen-v0 `AcornVerif.Resource` modules.

**What bounds each loop.** The frame's active features are at most
`tilings × (words + questions) + units` (`Agent.frame_length`). Every other loop is
bounded by the type of its collection or by an invariant every agent state carries:
each admitted learner has at most as many eligible traces as its dimension has slots
(`AcornVerif.CurrentFeatureConsumers.managed_capacity`, with `ensemble_reset` clearing
all register and knowledge words at a retired slot while preserving shared aggregates,
`readers_capacity` noting discounted model aliases overcount work safely without
omitting stored learners, `ensemble_capacity`, and `AcornVerif.CurrentAgent.SafePath` /
`learner_storage` bounding aggregate eligibility across finite prefixes), and a stored
frame of planning has at most as many features as the dimension has slots
(`AcornVerif.CurrentLearner.active_cardinality`). No loop of the first part is
unbounded by the configuration. Several terms scale with the capacity of the feature
space rather than with the frame:

- the unique encoding writes one membership flag for every slot on every frame;
- a learner's first loop visits its eligible traces, bounded only by the capacity;
- a start or a terminal credit builds a zero register vector over every slot for
  each learner: the costed definition (`TransientState.zeroCosted`) charges two, one
  of each register type, and the compiled code of one build was observed to build one
  array that all nine registers share; a fresh option writes every slot of each of its
  learners;
- a changed feature ranking rebuilds a lookup table over every slot;
- planning's stored frame is bounded only by the capacity, because a frame read from
  a checkpoint image is admitted at any length up to it.

The ranked width enters as its square in the rows' predictions and as its cube in
the forgetting of changed positions after a reranking. The width itself is a search
of at most 15 doublings, charged the site `rankWidth` at each evaluation the compiled
code makes: twice for a row input; once for the ranked dimension of each update of a
transition part, at its start, step, terminal credit and stop; once for each
forgetting of its rows; once for each retirement of a deviation learner's column; and
once each for a ranking's lookup table, an empty ranking, a fresh transition part,
the ranked slots, the changed positions, the occupied positions and an indicator.

The first part under `act-then-learn`, the second part in each order and the memory
of the agent state are not bounded here. The second part runs stretches outside the
costed definitions. In the second part, the operations of those stretches belong to the
segment of the next charge of a costed definition, or of the part's last charge, so the
second part's segments are not yet bounded by constants of the code and its bound is part
of [obligation 7](mission-contract.md#open-obligations), the executed work bound.
`DemonRecords.observe` is one such stretch: a loop over the channels of the demons'
lifetime records, whose trip count depends on the configuration, with no charge point.
The value an interrupted option's span closes toward (`TemporalControl.takeoverValue`) is
another: it reads the stopping estimate, a potential and a termination decision, values of
costed definitions, with no charge point of its own. That is why the claim that every
segment is bounded by a constant of the code is limited to the first part and to each
costed definition's own call. For the detached updates in `packages/acorn-primitives/AcornPrimitives/FeatureConsumers.lean`, `Controller.creditStepCosted` (`packages/acorn-primitives/AcornPrimitives/Sarsa.lean`)
already executes `detachedUpdateCosted` (which, like `detachedUpdate`, reads slot `index` and
temporarily overwrites slot `index` with the next slot's element via `takeOut`; see
[performance engineering](performance-engineering.md#lean-implementation-practices)), whereas the
uncosted `detachedUpdate` called by option-table updates in `TemporalControl` and `DrawFirst` is
not yet the value of `detachedUpdateCosted`, so those callers' counts do not yet follow
`detachedUpdateCosted`; converting them is part of obligation 7.

### The time a world declares

A world declares its **timing** in its interface
([`Timing`](../packages/acorn-contracts-exec/AcornContracts/Timing.lean)). A `synchronized` world takes one transition
for each action and waits for it. A `wallClock` world moves while the agent
computes, and declares the length of one **action cycle** and a **latency**, a
positive number of cycles. The grid world declares `synchronized`
(`Grid.interface_timing`), and its attempt loops take each transition as one call
of the world's step function.

The Microduck's host reads its pace from its interface by its type. A host of the
Microduck's world starts only with the proof that its interface declares, in its timing,
the pace the host starts at (`Idle.start`, `Loop.start`), and no transition changes the
pace, so every reachable host, and the host of every stage of its loop, holds the pace
that the interface declares (`Reached.declared`, `Idle.declared`, `Awaiting.declared`,
`Stage.declared`). The pace is read from the interface, not from a second constant.

Every entry of the grid's host runs only the grid world, by its type, and takes each
transition as one call of the world's step function. Of these entries, the campaign of a
construction (`AgentConstruction.runCampaign`), which the native campaign, the viewer and
the mutation audit call, takes the proof that the grid's interface declares
`synchronized`, so it cannot be called while that interface declares a wall clock. The
general entry `Host.runCampaign`, the ANSI demo `Host.runAnsi`, the random baseline
`Host.runRandomBaseline` and the run of visits `Host.runVisitDecisions` take no such proof:
their modules do not import the module of the grid's interface.

For a wall-clock world the two numbers get their meaning from functions of the
declaration, of an origin and of instants. An instant is a reading of a host's
monotonic clock in nanoseconds, a natural number, so the arithmetic is exact; it is a
type of its own, so a count of cycles cannot stand where an instant is expected.
Cycle `index` starts at `Pace.boundary origin index`. The deadline of the action of
the percept of that cycle is `Pace.deadline origin index`, the start of the cycle
`latency` cycles later. `Pace.meets` is the verdict on the instant an action is
released at: true exactly when the release falls in a cycle before the one the
deadline starts (`Pace.meets_index`), which is when no cycle from that one on has
begun at the release (`Pace.meets_begun`). `Pace.first` is the first cycle that
starts at or after an instant (`Pace.first_starts`, `Pace.first_least`), and less
than one cycle after an instant that is not before the origin (`Pace.first_within`).

**A missed deadline is a fault during which the preceding action holds, until it
lapses.** A `Force` is an action in force, with the instant from which the world's
default replaces it, if the world has one: its **lapse**. A world whose actions stay
in force until the next release has no lapse. A `Standing` is what a host of a
wall-clock world holds between two events: the force of the last release and the
percept, if any, whose action is not released yet. `Pace.outcome` gives what holds
at an instant for a standing, in a world with a declared default: the action that
the force names at the instant, which is its action before the lapse and the default
from it (`Pace.outcome_action`, `Force.named_lapse`), and whether a fault holds. A
fault holds exactly while a percept awaits its action at or after its deadline
(`Pace.outcome_fault`). For one step, in which a percept is sensed with a preceding
force and its action is released at some instant (`Standing.during`; an action is in
force after the instant of its release):

- a fault holds exactly from the deadline to the release (`Pace.step_fault`);
- at every instant of the fault at which the preceding force has not lapsed, the
  preceding action is in force (`Pace.step_holds`). A force with no lapse has lapsed
  at no instant, so in a world whose actions do not lapse the preceding action holds
  through the whole fault;
- from the lapse of the preceding force, the fault has the world's default
  (`Pace.step_lapsed`);
- after the release the outcome follows the chosen force: its action until its lapse,
  and the default from it (`Pace.step_action`);
- no instant has a fault exactly when the release meets the deadline
  (`Pace.step_faultless`).

These hold for every instant of release, so in that step the force of a late action
is the one that counts after its late release. With a cycle of 200 ms, a latency of one cycle, the action
of cycle 0 released at 250 ms and no lapse, the fault holds from 200 ms to 250 ms
with the preceding action in force, and the chosen action is in force after 250 ms.

When the earlier of two actions is released at or after the start of its percept's
cycle and the later one meets its deadline, for percepts `span` cycles apart, the
later release is less than `span + latency` cycles after the earlier one
(`Pace.met_gap`).

These are statements about the functions. A host of a wall-clock world computes its
verdicts with `Pace.outcome`; the pure transitions of the Microduck's host do, and the
executable `microduck-host` (`Acorn.Host.Microduck.Driver`) runs them on the monotonic
clock, through the loop of `Acorn.Host.Microduck.Loop`, which counts every release at or
after its deadline. Nothing here states that a world keeps in force the action that a
standing names.

Operation in real time needs three more parts. The first and the third are built:

- a driver of a host loop for a world on a wall clock, which reads the declared timing and
  counts a missed deadline as a fault: `microduck-host`
  (built under closed [issue #95](https://github.com/rbeauchamp/acorn/issues/95);
  world-class formalization tracked in
  [#173](https://github.com/rbeauchamp/acorn/issues/173) and
  [#236](https://github.com/rbeauchamp/acorn/issues/236));
- a bound of the work of each part of a step, begun in
  [the work of the first part](#the-work-of-the-first-part), which states what is proved
  and on what it rests;
- the exact save and restore of the agent: the [checkpoint](#checkpoints) holds every
  field of the agent's state, and loading the bytes a save writes returns the state that
  was saved (`CurrentCheckpoint.load_saved`).

The agent adds its own prediction feedback words, one per prediction question, on
consecutive channels from the one the interface declares (`Interface.reserved`),
and a frame cannot carry a word on one of those channels (`Frame.clear`): the
frame type holds a proof that none of its words does, so each world's adapter
proves it where it builds a frame. No word of a world then shares a channel with
a feedback word (`feedbackWords_reserved`, `Agent.words_disjoint`). This separates
channels, not features: two words on different channels can still hash to one
feature slot, as any two hashed words can. `predictionBucket` computes each
feedback word's value by division, saturation, multiplication, floor, and
byte-cast; standard native float operations including floor and cast retain their
explicit runtime trust boundary, while the bucket index upper bound
(`predictionBuckets`) does not assume float accuracy. The slot hash mixes a tiling's salt before a
word's channel enters, so two words with one value have one hash exactly when their
channels differ by the XOR of their mixed salts (`Rng.hash3_eq_iff`): the condition goes
through the mixer at the seed, not through the XOR of salt and channel alone. The
[hash proofs](../lean/AcornVerif/CurrentHashes.lean) refute, one input each, the aliasings
that a hash of the XOR of its first two words would give the slot map, the tiled coder, the
goal cue, the terrain fields and the generator's samples, and `unit_tag_tiling` records the
exact boundary left by `Rng.hash3`: when `0x1D < config.tilings.toNat`, `unitFeature` hashes
the same words as `tiledFeatures` for channel `0x1D` and the unit's number in tiling `0x1D`
(the standard configuration has 8 tilings).

### The demonstration world

The grid world is one instance of the interface
([`Grid.interface`](../lean/Acorn/Handcrafted/GridWorld.lean)): a symbol array of
131 positions, ten signals after the agent's own reward question, nine actions, at
most 413 words, feedback channels from `0x50` and the timing `synchronized`. Of those words
the grid adapter emits at most 381 (`Grid.sensorWords_length`). The other 32 (`Grid.seatWords`)
are room for words that a state mechanism, a memory of the stream kept beside the agent, adds
to an observation, and every observation the adapter builds leaves that room (`Grid.frame_room`).
Its adapter builds each percept
from the host's observation and the preceding result. `Agent.grid_inputs` in
[the host binding](../lean/Acorn/Host/AgentInterface.lean) states, for every
agent state, observation and reward word, that the coder's words and symbols, the
prediction signals and the declared potentials the agent receives are exactly the
values of the host's channel, signal and potential definitions, and
`Agent.callbacks_act` that under the default step order the host's step is the
interface agent's step on that percept. `Grid.sensorWords_clear` discharges the feedback-channel condition for
every grid frame.

The historical correspondence proofs (formerly *lean/AcornVerif/GridCorrespondence.lean*, retired off the hot verification gate) compared the
grid instance with the agent as it was composed directly over the host observation.
They kept that composition as a frozen reference that no executing module imports:
the definitions of commit `d3bc6e0` for construction, the encoding frame, the local
transition, the full decision and the host's step, with the step of the options' off-policy
questions left out of its completion boundary, since the agent no longer holds them
([PAR-18](prior-art-review.md#par-18--off-policy-questions), retired). Formerly *act_eq* and
*callback_eq* stated that, for every agent state, observation, reward word and
achievement flag, the host's step returns the same action, decision and next state
as the reference; *initial_eq* stated the same for construction. Restoration has no
frozen reference, since restoration is exact (`Agent.restore_exact`) and the restore of
that commit started the option models, primitive credit, the
rate schedule and every process-local reference afresh. The reference does not freeze the
storage beneath the composition. The
core types take the action count as a parameter that the grid sets to nine, where
they held the constant nine before, and the reference calls the executed selection,
option, model and planning definitions.

The world supplies a local 11 × 11 sensory patch, energy, inventory and a task
description. Its nine actions are four directions, wait, harvest, craft axe,
craft boat and eat. The authored curriculum combines survival, collection,
navigation and crafting goals. Task reward is 1 on achievement and 0 otherwise.
The task description does not provide an action-effect model to the learner.
See [observations](../packages/acorn-worlds/AcornWorlds/Observation.lean), [actions](../packages/acorn-worlds/AcornWorlds/Action.lean), [tasks](../packages/acorn-worlds/AcornWorlds/Task.lean), [procedural terrain](../packages/acorn-worlds/AcornWorlds/Terrain.lean), [world state](../packages/acorn-worlds/AcornWorlds/WorldState.lean), [world observation](../packages/acorn-worlds/AcornWorlds/WorldObservation.lean), and [the curriculum](../packages/acorn-worlds/AcornWorlds/Curriculum.lean). Across those host world definitions: `Goal.find` shares `.reach`'s `GoalFamily` and hashes fixed cue `Rng.hash3 5 0 0` (`packages/acorn-worlds/AcornWorlds/Task.lean`), while `Action.fromIndex` (`≥ 9` -> `.eat`) and `TileKind.fromCode` (`≥ 7` -> `.ore`) provide total legacy fallbacks; `floor32` preserves `±0`, `±∞`, and `NaN` payloads (`floor32_exceptional`) with exponent carries handled by `assemble32`, `@[noinline] def castWord` (`packages/acorn-worlds/AcornWorlds/Terrain.lean`) maps any `NaN` to quiet `NaN` `0x7ff8000000000000` (mapped to `0` by `Conversion.toI64`) so the compiler cannot fold a `NaN` cast into a cached integer past the resource audit, `lattice` scales an upper 32-bit hash word by `2^-32` and can round to `1.0` (no `< 1` bound is claimed), and `terrain` XORs the seed with `0xe1e0e1e000000001` (elevation), `0xe1e0e1e000000002` (moisture), `7` (tree/forest dither), and `9` (stone/ore dither); `World.occupancy` (`packages/acorn-worlds/AcornWorlds/WorldObservation.lean`) indexes food then deer into a coordinate `Std.TreeMap`, coalescing duplicates into `(Bool × Bool)` presence bits without RNG draws or mutation; and `World.taskObservation` and `World.Attained` (`packages/acorn-worlds/AcornWorlds/WorldState.lean`) compute elapsed survive duration via saturating `Nat` subtraction `world.time.toNat - world.goalStart.toNat` while *world.time* wraps modulo `2^64`.

### What the world guarantees

A world is one output of the generator: the seed fixes the terrain, the two
reach targets and every pseudo-random stream. Its properties come in two tiers.
A universal property is a theorem about the generator, true for every seed. A
selecting property is a fact about one seed's world that is not a theorem about
every seed: it may hold for one seed and fail for another. A certificate decides
it for a given seed, as
[the next section](#what-a-certificate-establishes-about-one-seed) describes.

The properties below are universal: proved of the executed definitions, for
every seed, side, world and action, under the hypotheses each row names. None of
them shows that a goal can be achieved.

| Property | What is proved | Theorems |
|---|---|---|
| Where the reach targets are | Goals 3 and 7 are the reach goals. Each target lies in a fixed square window around the center of the box: within the near radius (12 to 40 tiles) for goal 3 and the far radius (24 to 120 tiles) for goal 7. The generator places them by a hash of the seed and never reads the terrain. | `reach_targets` |
| The goal box is inside the world | A reach goal is met within three tiles of its target on both axes. For a side of at least 54, every such position is inside the box the body moves in; the standard configuration admits sides from 64. | `goal_box_in_world`, `standard_goal_boxes` |
| One target coordinate over seeds | Each value of a window is one target coordinate on ⌊2⁶⁴ / m⌋ or one more of the 2⁶⁴ seeds, where m is the window's width. This counts seeds: it is a distribution only for a seed drawn uniformly, and it says nothing about two coordinates jointly. | `coordinate_seed_count`, `hash2_injective` |
| Reaching reads position only | A reach goal is satisfied exactly when the body is in the goal box, whatever the inventory and the time. | `reach_satisfied_iff`, `reach_goal_iff` |
| Survive goals do not depend on the policy | From a goal's installation, every action sequence whose steps the world accepts satisfies a survive goal exactly when its length has reached the required duration. For every agent, each tick of an attempt that acts reports completion exactly when the attempt's step count has reached that duration. An attempt acts only below its cap, so one whose cap is below the duration never reports completion. That an attempt with a sufficient cap ends achieved at exactly that step is argued from these per-step statements and the attempt's stopping rule; no theorem composes them over the attempt loop. Assumes that the 64-bit clock does not wrap. | `survive_actions`, `survive_tick` |
| Tools and gold are never lost | No world step removes an owned axe or boat or lowers gold. A craft goal or a gold goal achieved once is therefore reported achieved by the first world step of every later visit, whatever was done in between. Wood, stone and food can be spent, so the other collect goals have no such guarantee. | `step_retains`, `absorbing_revisit` |
| Energy | Of any N steps, at most (4N + 2000) / 24 are exhausted: steps on which the body cannot pay for its action and rests. Of any N successive moves at most (2N + 21) / 22 are, so at least 2727 of 3000 moves are paid for. That a move is paid for does not show that the body changed position. | `trace_exhausted`, `moves_exhausted`, `moves_paid_at_cap` |
| Where the terrain refuses | The generator refuses a position exactly when, at one of its four octave scales (the base scale doubled zero to three times), the binary32 quotient of a coordinate of the position by the scale is positive infinity or a finite value of at least 2⁶³ − 1. The saturating signed 64-bit cast of that quotient's floor then produces the last coordinate, which has no successor. The seed enters no refusal. The effective kind of a tile and an entry into it are refused at exactly the same positions. | `terrain_isOk`, `tileKind_isOk`, `enterable_isOk` |
| Which paid actions are refused | A paid action reads the terrain of at most one tile. A move reads the tile one step ahead when that tile is in the box, a harvest reads the tile that the body faces, in the box or not, and waiting, crafting and eating read none. The effect of the action is refused exactly when the terrain refuses that tile, and the paid action exactly when, in addition, the energy pays the cost of the action; an action that the energy does not pay for rests the body and is accepted. A move never overflows a coordinate, because the body is in the box. | `performAction_isOk`, `payAndAct_isOk` |
| Passability is static | Whether the body may enter a tile depends on the tile's generated terrain and on the boat, and on nothing else: not harvesting, regrowth or time. A mountain tile is never enterable, and a water tile exactly when the body owns a boat. A step leaves the body where it is or moves it one tile in one of the four directions, never onto a mountain and never onto water without a boat. | `enterable_static`, `mountain_closed`, `water_needs_boat`, `step_adjacent`, `step_terrain` |
| The spawn | The spawn search follows a spiral whose schedule contains every tile of the box, and one application of its rule reports an early exit only at a walkable tile with two trees within four tiles; the search returns the best-scoring candidate it holds, which need not be the candidate that triggered the early exit. Either the spawn is a walkable tile whose trees plus stone within four tiles are at least two; or no tile of the box is walkable with two trees within four tiles, and the spawn is a walkable tile whose trees-plus-stone score no scored tile of the box exceeds, or the center of the box when no tile is walkable. The first case holds whenever some tile of the box is walkable with two trees within four tiles; it bounds trees plus stone, so two trees near the spawn are not guaranteed. A scored tile is a walkable one whose two counts were not refused, and a refused terrain or count evaluation refuses the search. Holds whenever the search returns a spawn, which it does for every seed on every admitted configuration (`admissible_selectSpawn_isOk`). | `selectSpawn_post`, `spawn_of_rich`, `spawn_walkable`, `spiral_covers`, `considerSpawn_contract`, `countKindNear_eq`, `admissible_selectSpawn_isOk` |
| Admission and reachable non-refusal | Admitted signed 64-bit coordinates enter `coordinateFloat` (`coordinateFloatWord`) with exact signed ingress and a single binary32 rounding (`coordinateIngress_exact`, `coordinateFloat_eq`). `WorldConfig.admit` admits a `RawWorldConfig` iff `0 < side ≤ 2⁶³ − 5` (`RawWorldConfig.maxSide`), `0 < dayLength` with `8 ∣ dayLength` and `dayLength ∣ 2⁶⁴` (the sufficient domain of `acornDay_fulfils`, ensuring `World.dayPhase` fulfills `dayCycleFor` on every admitted configuration by `admissible_fulfils` and `admitted_fulfils`; `WorldConfig.admit` refuses odd lengths, non-divisors of `2⁶⁴` where 64-bit clock wrap breaks the cycle, and sub-8-tick lengths — stricter than `dayCycleFor` itself at `dayLength ∈ {2, 4}`, since equal halves alone require only `0 < dayLength` and `2 ∣ dayLength`; `acornDay_odd_unfulfilled`, `acornDay_not_dvd_unfulfilled`, `admit_refuses_odd`, `admit_refuses_not_dvd`, `admit_refuses_short`), and at all four octave scales (the base scale doubled zero to three times) the binary32 quotients of both endpoints of the checked coordinate interval (`[-5, side + 4]` for `deerCap = 0`, `[-2⁶³, 2⁶³ − 1]` for `deerCap ≠ 0`, covering every coordinate passed to terrain sampling by initialization, observation, and stepping) avoid the terrain refusal set (neither positive infinity nor a non-negative finite value of at least `2⁶³ − 1`, matching "Where the terrain refuses"; `is_past_last`, `scale_admits_octave`, `scale_admits_range`, `raw_world_config_admissible`, `world_config_admit`, `WorldConfig.admit_isOk_iff`), refusing violations with `WorldConfigError.nonpositiveSide`, `WorldConfigError.sideExceedsPatch`, `WorldConfigError.zeroDayLength`, `WorldConfigError.invalidDayLength`, or `WorldConfigError.scaleOverflow`. `World.initial` accepts a `WorldConfig` iff its raw configuration satisfies that same admissibility predicate (`initial_isOk_iff`, two-way registered contract `world_initial_accepts`), refusing inadmissible configurations before generation with `WorldError.inadmissibleConfig`. `selectSpawn` evaluates spiral candidates in `Int` via `BoxPosition.checked` without boundary coordinate overflow; `wanderDeer` draws a cardinal direction whenever its movement-attempt roll (`draw % 100 < 8`) succeeds and retains the advanced RNG while leaving the deer in place if the candidate tile is unwalkable or translates outside signed 64-bit bounds. Every `WorldConfig.standard` configuration satisfies admissibility (`standard_admits`). On every admissible configuration, `World.initial` succeeds (`initial_isOk_iff`), and every constructible state — and therefore every state reachable from `World.initial` under `World.step` and `World.setGoal` — satisfies `World.observe`, `World.step`, and `World.advanceActions` without refusal (`admitted_world_nonrefusal`, `initial_reachable_nonrefusal`, `admitted_config_reachable_nonrefusal`, the reachability corollary `world_admitted_nonrefusal`, and the registered one-way complete contracts `world_observe_accepts`, `observe_tile_accepts`, `world_step_accepts`, `wander_population_accepts`, `food_trials_accepts`, `spawn_food_accepts`, `spawn_select_accepts`, and `initialize_deer_accepts`); exceeding `RawWorldConfig.maxSide` (`2⁶³ − 5`) causes `World.observe` to refuse whenever the body's horizontal coordinate is `side - 1` (`observe_refuses_exceeds_maxSide`). | `coordinateIngress_exact`, `coordinateFloat_eq`, `is_past_last`, `scale_admits_octave`, `scale_admits_range`, `raw_world_config_admissible`, `world_config_admit`, `WorldConfig.admit_isOk_iff`, `initial_isOk_iff`, `standard_admits`, `admitted_world_nonrefusal`, `initial_reachable_nonrefusal`, `admitted_config_reachable_nonrefusal`, `observe_refuses_exceeds_maxSide`, `world_observe_accepts`, `observe_tile_accepts`, `world_initial_accepts`, `world_step_accepts`, `wander_population_accepts`, `food_trials_accepts`, `spawn_food_accepts`, `spawn_select_accepts`, `initialize_deer_accepts`, `world_admitted_nonrefusal`, `acornDay_fulfils`, `admissible_fulfils`, `admitted_fulfils`, `acornDay_odd_unfulfilled`, `acornDay_not_dvd_unfulfilled`, `admit_refuses_odd`, `admit_refuses_not_dvd`, `admit_refuses_short` |

Not proved for every seed: that a goal box can be entered or reached; that the walkable terrain is
connected; and any bound on the distance from the spawn to a target. No theorem
states that a goal box can be reached for every seed: the generator places each
target by a hash of the seed without reading the terrain, so nothing in its
construction relates a target to the terrain around it. For a given seed, an
accepted blocked certificate of mountains alone proves the reach goal infeasible
at every cap (`blocked_infeasible`). The owners of the table's theorems are the
[step proofs](../lean/AcornVerif/CurrentStep.lean),
[terrain proofs](../lean/AcornVerif/CurrentTerrain.lean),
[goal proofs](../lean/AcornVerif/CurrentGoals.lean),
[curriculum proofs](../lean/AcornVerif/CurrentCurriculum.lean),
[spawn proofs](../lean/AcornVerif/CurrentSpawn.lean),
[action proofs](../lean/AcornVerif/CurrentActions.lean),
[world admission proofs](../lean/AcornVerif/CurrentWorld.lean) (where `retained_records_bound` bounds logical variable-size record counts only, without promising allocation success or bounding allocator/node byte overhead),
[world geometry](../packages/acorn-worlds/AcornWorlds/Geometry.lean),
[day-cycle world proofs](../lean/AcornVerif/Intent/DayCycleWorld.lean),
and the [decision contracts](decision-contracts.md) (sharded across
`lean/Acorn/**/Decisions.lean` and `lean/AcornVerif/**/Decisions.lean`). Separate
real/rational model modules carry explicit scope limits: `AcornVerif.Energy`
(`exhausted_bound`, `exhaustion_rate_at_build`, giving `X · 24 ≤ 2000 + 4 · N`)
proves its conservation bound conditionally on `Ledger.conserved` (which must
account for recovery saturation when linked to concrete runs) and
`Ledger.costsBounded`, whereas `AcornVerif.CurrentStep.trace_exhausted` proves
that inequality for every executed world step without ledger premises;
`AcornVerif.WorldGoals` characterizes zero remaining error against its four
exact-integer/natural completion predicates (`reachRadius` matched to
`FeatureConstants.reachRadius` by `CurrentConstants.dimensions`), distinct from
`AcornVerif.CurrentGoals` over executed `Goal.observe` and making no claim that
the shipped learner reduces error; and `AcornVerif.ModelConstants` supplies the
model-level rational and natural inputs linked over its stated finite subset by
`AcornVerif.CurrentConstants` (`runtimeLearnerCount = 57` counts the `51`
primary learners plus two model learners per skill and depends on the criterion,
`knowledgeArraysPerLearner = 2` for weights and log step sizes is a
storage-model input that does not inspect checkpoint serialization, and
`differentialValueBound` bounds represented values rather than the
environment's true differential value).

### What a certificate establishes about one seed

A selecting property is decided for one seed by a **certificate**: a small piece
of data that an executable **checker** accepts or rejects. Each checker is a
decision over the executed world definitions, and a theorem states what its
acceptance establishes. The theorems are sound and not complete: an accepted
certificate proves its row below, and a rejected or missing one proves nothing.
The checkers are in [the certificate module](../packages/acorn-worlds/AcornWorlds/Certificate.lean)
and the theorems in
[the certificate proofs](../lean/AcornVerif/CurrentCertificates.lean).
[AcornVerif.HostEndurance.Decisions](../lean/AcornVerif/HostEndurance/Decisions.lean)
(namespace `AcornVerif.Decisions`) states each checker's Regula contract, which
says what its acceptance establishes, and
[Acorn.Host.Certificate.Decisions](../lean/Acorn/Host/Certificate/Decisions.lean)
(namespace `Acorn.Decisions`) registers the checker.

| Certificate | The checker accepts when | What acceptance proves | Theorems |
|---|---|---|---|
| Replay: an action list, for a start world, a goal and a cap | The list is nonempty and no longer than the cap, and replaying it through the executed step from the start world with the goal installed succeeds and ends in a world that satisfies the goal (`replayCertified`). | The goal is feasible from that start world within that cap (`CurrentCertificates.Feasible`): some run of at least one and at most that many executed steps ends satisfying the goal, and its last step reports completion. For a reach goal the run ends with the body in the goal box; for a collect goal it ends holding the count. | `replay_feasible`, `feasible_done`, `reach_path`, `collect_path` |
| Blocked: a finite set of tiles, for a reach target and a start tile | The start tile is outside the set, every in-box tile of the goal box is in it, and each tile of the set is impassable or has all its in-box neighbors in the set (`regionBlocked`). Impassable means mountain, or mountain and water when the certificate is for a body without a boat. | From any world whose body is on the start tile, no run of steps and goal installations in any order puts the body in the goal box, so the reach goal is never satisfied. A set that counts water covers only the runs that end without a boat. A set of mountains alone makes the reach goal infeasible at every cap. Assumes each step succeeds. | `blocked_outside`, `blocked_unsatisfied`, `blocked_infeasible` |
| Stance: a tile and a facing direction, for an item | The tile the stance faces has static terrain that yields the item, the stance tile is walkable, and the tile behind the stance is in the box and walkable (`stanceCertified`). | In every world, a paid move in the facing direction from the tile behind the stance puts the body on the stance facing the resource, and a paid harvest from the stance adds the item: three wood with an axe, one item otherwise. A wood stance needs its tree standing; stone and ore have no such condition, since no step depletes them. Assumes each step succeeds. | `stance_enter`, `stance_harvest`, `stance_approach` |

What these do not establish:

- A replay certificate speaks of the start world it was checked from. The tool
  below checks from the spawn of the generated world, before any step. A campaign
  begins a later goal's attempt from the world its earlier attempts left, which
  the certificate does not describe.
- `CurrentCertificates.Feasible` is a statement about runs of the executed world
  step. No theorem here composes it with the attempt loop that an agent drives.
  For the grid world of the kernel, `feasible_iff_certificate` shows it
  equivalent to `Kernel.Feasible`, the feasibility of
  [the next section](#what-a-class-of-worlds-can-and-cannot-show).
- A blocked certificate that counts water says nothing about a body that builds
  a boat.
- A stance certificate does not show that the stance can be reached from the
  spawn. A replay certificate for collecting one item, checked from the spawn,
  shows that a run from the spawn within the cap ends holding the item
  (`collect_path`). It names no stance and does not show that a certified stance
  was reached.

**The certificate tool.** `world-certificates` generates the standard world of
each listed seed, proposes certificates and prints what the checkers accepted.
In work on a change, this command with arguments is not on the closed list that
[running a program](../CONTRIBUTING.md#running-a-program) points to, and it is
driven only on the owner's authorization:

```sh
./scripts/lean.sh exe world-certificates SIDE CAP SEED [SEED ...]
```

For each seed it prints the spawn, one line for each of the two reach goals, and
for wood, stone and gold a stance line and a line for collecting one item from
the spawn. A line carries its certificate: the action list as one digit per
action index, the tiles of a blocked region, or the stance tile and direction. A
verdict of feasible, blocked or certified is printed only from a certificate its
checker accepted. A blocked line names its scope: any body, or a body without a
boat. A verdict of uncertified means that no proposed certificate was accepted
and establishes nothing about the seed.

The search that proposes certificates is
[unverified](../packages/acorn-worlds/AcornWorlds/CertificateSearch.lean): it explores the tiles
enterable without a boat, breadth first from the spawn. It does not propose a
replay that builds a boat, although the replay checker would accept such a list.

When no replay is accepted for a reach goal, the tool proposes a blocked region:
the goal box, every tile connected to it through tiles that are not impassable,
and their impassable neighbors, first with mountains alone impassable and then
with mountains and water. A proposal holds at most 4096 tiles, the region budget
set in [the tool](../packages/acorn-worlds/AcornWorlds/CertificateDriver.lean), because the
checker's work is quadratic in the region size. The line reads blocked only when
the checker accepts a proposed region. Otherwise it reads uncertified, which
establishes nothing: a goal box that the search cannot walk to from the spawn is
reported blocked for a body without a boat only when the region around it fits
that budget.

The boundary audit refuses an import, direct or transitive, of the agent
composition, the campaign runner or the random-policy comparator by the tool's
modules, so the tool cannot construct or run any of them. The tool's import
closure does hold the attempt protocol and campaign admission, which it reaches
through the curriculum module. Its code starts no attempt, and no audit enforces
that. Its only world steps replay candidate action lists: each candidate once
while the search settles it, and at most once more by the replay checker. A
candidate the checker rejects, for instance one longer than the cap, has been
replayed and is not printed.

A study can fix its class of worlds before any run by naming a printed verdict,
for example the seeds for which the far reach line reads `verdict=feasible`,
together with the universal theorems it uses. The summary counts are over the
listed seeds only. A fraction of the 2⁶⁴ seeds that have a property is an
estimate from a sample of seeds, never a certified fact; a certificate certifies
its own seed. Running the tool at a seed is access to that seed's world: do not
run it at the seeds of a registered study before that study has recorded its
result, and record any such access in the study.

### What a class of worlds can and cannot show

The properties above concern one generated world. A claim that learning is
needed is a claim about a class of worlds, and three modules state what such a
claim can rest on. [The interaction kernel](../packages/acorn-contracts-verif/AcornContractsVerif/Kernel.lean)
defines a world and an agent over the executing interface: an action is an index
below the interface's count, a percept is the executed frame with the reward
word of the preceding transition, a world is a deterministic state machine that
delivers one percept at each state, and an agent turns its memory and one
percept into an action and its next memory, the shape of the executed decision.
[The world-class layer](../packages/acorn-contracts-verif/AcornContractsVerif/WorldClass.lean) defines an attempt
goal: a predicate on states with a step cap, met when some state at step 1 to
the cap satisfies it. A goal is feasible from a start state when some action
sequence meets it within the cap (`Kernel.Feasible`), and an agent achieves it
when the agent's own closed loop does. A class of worlds is a family of worlds
with a start state each, and an agent solves a member when it achieves that
member's goal from that member's start state. A class of agents is a predicate
on agents, and an agent is admitted when it satisfies the predicate. A need
bound of k for a class of agents says that every admitted agent solves at most k
members of the class of worlds (`Need`). In one world a need of zero says that
no admitted agent achieves the goal. [The grid
instance](../lean/AcornVerif/CurrentGridWorld.lean) builds the grid world of the
kernel from the executed step, observation and percept adapter. A step the host
refuses leads to an absorbing refused state, where no goal is satisfied.

Three kinds of agent are distinguished. An experience-free agent's memory
advances without reading percepts, though its action may read the current one.
An open-loop agent reads no percept at all. A reactive agent's action is a
function of the latest percept alone.

[Contract 2](mission-contract.md#contract-2-what-makes-a-class-of-worlds-big)
([#214](https://github.com/rbeauchamp/acorn/issues/214)) and the first rung
([#230](https://github.com/rbeauchamp/acorn/issues/230), superseding closed
[issue #69](https://github.com/rbeauchamp/acorn/issues/69)) ask for need against
within-envelope agents that keep nothing of their experience, the uniform-random
comparator included. That class is the experience-free agents within a memory width with room for the step
counter (12 bits at a cap of 3000): what such an agent retains does not depend
on what it has perceived. `experienceFree_iff_infeasible` covers it. The
comparator is open-loop, so it is experience-free
(`comparator_openLoop`). No width is proved for its stream, and the equivalence
needs none for it: an infeasible goal is achieved by no agent.

| Property | What is proved | Theorems |
|---|---|---|
| The grid instance is the executed world | The kernel world's state under a list of actions holds the world of the executed action fold, and is refused exactly when that fold is. A goal is feasible in the kernel world (`Kernel.Feasible`) exactly when the executed fold of some list of one to cap host actions ends in a world that reports the installed goal satisfied. From a host world with a goal installed, that is exactly when the goal is feasible in the sense of the certificate section (`CurrentCertificates.Feasible`), which an accepted replay certificate proves and a blocked certificate of mountains alone refutes. | `foldl_world`, `feasible_iff_replay`, `feasible_iff_certificate` |
| The step has two parts in the closed loop | A two-part agent is a kernel agent given as a first part that selects and a second part that learns from what the first returned. The executed agent of the default step order in that form is the executed kernel agent. The executed agent of `plan-after-act` or of `act-then-learn` in that form is the kernel agent of `Agent.actOrdered`. With no planning selected the executed agent of `plan-after-act` is the default one, so the two orders have one closed loop in every world that waits for the agent; with expectation planning no theorem states that it equals or differs from the default one. No theorem states that the executed agent of `act-then-learn` equals or differs from the default one. `plan-after-act` and the default take the same step wherever the decision records no meta decision. A moving world also changes while the agent computes; it is a model, and no theorem states that an executing loop is an instance of it. The Microduck's host loop executes a world that moves, with statements of its own definitions ([an embodied world](#an-embodied-world-the-microduck)). The model takes one two-part agent and a position of the world's transition: after both parts, or between them. From one state and memory, one interaction takes the same action and keeps the same memory at both positions, and with the transition after both parts the action lands on a state that has also moved during the second part; over a run the two positions can then diverge. Two statements are derived for the loop at either position and for every assignment of work to the parts. The memory before a time is the fold of the two parts over that loop's own percepts before it, in order, so each percept is learned exactly once. When the world waits, the loop is the loop of the kernel, so the position changes no state, percept, memory or action. One interaction is also the same at both positions when the world's own change commutes with its transitions. | formerly in retired *AcornVerif.StepParts* (*executedParts_agent*, *executedParts_unplanned*, *loop_unplanned*, *memory_parts*, *Moving.interact_landing*, *Moving.landing_learn*, *Moving.interact_memory*, *Moving.loop_memory*, *Moving.loop_waits*, *Moving.interact_commutes*) |
| The executed decision is a kernel agent | The executed agent's decision function is an agent of the kernel over its own interface, so every statement about all agents covers it. Where the host observes, the host's callback of the default step order returns that agent's action and next memory on the kernel world's percept. The callback of another order is the two parts of that order on the grid percept (`Agent.callbacks_ordered`). A construction's callback, at every order, takes the action and keeps the learners of the kernel agent of that order on the grid percept (`construction_simulates`), which is the kernel world's percept where the host observes (`percept_live`). | `executedAgent`, `executed_callback`, `construction_simulates` |
| In one world, need is infeasibility | A clocked script is an agent whose memory is a step counter and whose action at a count is the corresponding action of a fixed sequence. It reads no percept, and its counter fits ⌈log₂ (cap + 1)⌉ bits: 12 bits at a cap of 3000. A goal is feasible from a start state exactly when the clocked script of some sequence achieves it. So, for every class of agents that admits the clocked scripts, no admitted agent achieves a goal exactly when the goal is infeasible. The experience-free agents within a memory width with room for the counter are such a class. | `feasible_iff_script`, `script_openLoop`, `script_memory_clog`, `script_fits_attempt`, `need_iff_infeasible`, `experienceFree_iff_infeasible`, `need_single_iff_infeasible` |
| No agent achieves goals in every world | Over an interface with at least two actions, for every percept and every kernel agent, a world delivering that percept at every state holds a goal of step cap one that one action meets and the agent's closed loop does not. The executed agent is such an agent over the grid interface, from every state of it. | `no_agent_achieves_every_world`, `executed_defeated` |
| The comparator is open-loop | The uniform-random comparator's action and next stream are functions of its stream alone. Its action sequence is therefore the same in every world over the grid interface from every start state, and its action is the executed draw. | `comparator_openLoop`, `comparator_actions`, `comparator_action` |
| Against open-loop agents, need is coverage | An agent is blind on a class when its actions do not depend on the member until that member's goal is met; every open-loop agent is blind on every class. If each single action sequence meets the goal of at most k members, every blind agent solves at most k members, and for open-loop agents the two bounds are equivalent. | `openLoop_blind`, `need_of_covered`, `covered_iff_need` |
| The dynamics do not read the goal | A world step without the installed goal succeeds exactly when the step with it does, and reaches the same world apart from the goal. From one world, the body follows the same walk under one action sequence whichever reach target is installed, and each step moves it at most one tile along one axis. | `step_physical`, `path_physical`, `step_near` |
| Reach targets one action sequence can meet | A walk of n moves comes within three tiles of at most 49 + 7n lattice points. So from every host world, for every terrain, one action sequence meets the reach goal of at most 49 + 7n targets in n steps, and so does every agent that is blind on the class of targets, the comparator included. At a cap of 3000 steps that is 21049 targets. A far window of radius 120, which every side from 720 has, holds 57600 target tiles, so at least 36551 of them are outside every set of window targets one sequence meets: it meets under 36.6 percent. | `card_swept`, `reach_covered`, `reach_need`, `comparator_reach`, `far_window_unsolved`, `farRadius_large` |

What these theorems do not establish:

- **Need in one generated world.** In one world a goal is either infeasible or
  achieved by a clocked script that learns nothing. Need against the comparator's
  class can only be stated about a class of worlds, about what the agent is not
  told. A reactive clocked script takes one action throughout
  (`script_reactive_constant`), so a class of reactive agents admits only
  constant scripts and the equivalence says nothing about it.
- **A bound for agents that read the displacement.** The reach bound holds for
  agents whose actions do not depend on the target until it is reached, and does
  not apply to an agent whose actions read the displacement. Acorn's observation
  gives the exact displacement to the target, and the frame carries it to the
  agent, which makes that dependence possible. The executed agent is not shown
  blind on the class of targets, so the theorem supplies no bound for it; that
  its actions do depend on the target is not proved either. A fixed rule that
  steps toward the target needs no experience. No theorem here gives a goal
  that the observation conceals, in the sense [the next
  section](#goals-the-observation-conceals-and-visits) defines; that section does.
- **A bound over seeds.** The reach bound counts target positions for one host
  world. The generator ties the target to the seed, so reading it as a fraction
  of seeds assumes that the seed hash places targets independently of the walk
  (assumed).
- **A bound for the near window.** The near window has at most 6400 tiles, fewer
  than 21049, so the count excludes no near target.
- **That any reach goal is feasible.** The bound is an upper bound. It does not
  show that a target can be reached.
- **The campaign join.** The grid instance covers one
  attempt's steps from a state with its goal installed, and
  [each attempt of a campaign has that theorem](#attempts-of-a-campaign-in-the-kernel),
  with its own kernel loop from its own start. Goal installation between attempts is
  outside the instance, so a whole campaign's run is not one kernel closed loop.
  For composition beyond one attempt, see [obligation 2](mission-contract.md#open-obligations),
  the campaign join. A run of visits has its own theorem ([below](#runs-of-visits-in-the-host)). Where the host refuses to
  observe, the kernel world delivers a blank percept that no executed run
  delivers.
- **Work and time.** The kernel has a memory axis and no axis for an agent's work
  per step or for the time a decision takes.

The counting argument is [the coverage proof](../lean/AcornVerif/Coverage.lean).

### Goals the observation conceals, and visits

For a covering bound to be a need bound that covers agents which read their percepts, it
suffices that the class conceals its goals: along every action sequence, each member
delivers the percept of a reference world at every time before that member's goal is
first satisfied. [Concealment](../packages/acorn-contracts-verif/AcornContractsVerif/Concealment.lean)
states this for any class of worlds. A class **conceals** its goals behind a reference
world when, along every action sequence, each member delivers the reference's percepts
until that member's goal is first met. Before a member's goal is met an agent perceives
in it what it perceives in the reference, so every agent, one that learns included, keeps
the same memory and takes the same actions in every member until its goal is met. A member
whose goal those actions have met need no longer match the reference, so a miss can tell
the remaining members from it. A covering bound is then a
need bound for every agent: the **first-visit bound**. It concerns an agent whose memory
at the attempt's start is the same in every member, which is what a first visit is.

On later visits the bound needs one more property of the world. In a world that persists
between visits, the world's state can hold what an agent's memory does not: the parking
agent follows a step counter until its percept shows the goal met and from then on takes
an action that keeps it met, so it keeps every goal it has met although its memory reads
no percept. [Visits](../packages/acorn-contracts-verif/AcornContractsVerif/Visits.lean) defines the property that removes
this. A **world in visits** of a length takes that many steps from its start state,
delivers one more percept at the visit's last state, and returns to the start state
whatever the action. The agent is not restarted: its memory carries from visit to visit.
Each member's visits then begin in that member's own start state, which does not depend on
what happened on earlier visits (it may depend on the member), and at the same time in
every member. So an experience-free agent, whose memory at a time is its initial memory
advanced that many times, is one agent for the whole class on every visit. [The replaying
agent](../packages/acorn-contracts-verif/AcornContractsVerif/Replay.lean), one agent for the whole class, stores the actions
of the visit on which its percept first shows the goal met and replays them, so it solves
on every later visit each member it has solved once. Whether it solves more members than
the covering bound depends on its exploration: under the explicit hypothesis that its
explorations of the visits up to one visit meet the goals of more members than the bound,
on that visit it solves all of them, more than any experience-free agent solves on any
visit.

**Visits supersede "the world is not reset" for goals with proved need.** The protocol of
the earlier design pass of closed [issue #69](https://github.com/rbeauchamp/acorn/issues/69)
(superseded by [#214](https://github.com/rbeauchamp/acorn/issues/214) and
[#230](https://github.com/rbeauchamp/acorn/issues/230)) required one
life: the agent's state persists across every host boundary, and the world is not reset.
For goals whose need is to be proved on later visits, the second half gives way, and only
for that class. In a world that persists, an experience-free agent keeps every goal it has
met (`park_keeps`), so no bound on its later visits follows, and a learner that beats the
first-visit bound shows nothing an experience-free agent could not do. Visits keep the first half: the
agent is never restarted and its memory carries from visit to visit. Each member's world
returns to that member's own start between visits, and every visit has the same length, so
that neither the world's state nor the step count carries what an earlier visit found. The
standard curriculum keeps one persisting world; the concealed target is meant for
[runs of visits](#runs-of-visits-in-the-host), which the host runs one member at a time
and no campaign calls.

| Property | What is proved | Theorems |
|---|---|---|
| Concealment makes every agent blind | In a class that conceals its goals, every agent keeps in each member the memory it keeps in the reference and takes the reference's actions until that member's goal is first met. Every agent is therefore blind on the class, and a covering bound of k is a need bound of k for every agent. | `Conceals.agree`, `Conceals.blind`, `Conceals.need` |
| A persisting world is memory | The parking agent's memory is a step counter, so it is experience-free. Where the percept after a step shows a signal wherever that step meets the goal, and a staying action keeps the goal met, it meets the goal at every time after it first meets it. | `park_experienceFree`, `park_keeps` |
| Visits restart the world, not the agent | A world in visits begins every visit in its start state, and within a visit its closed loop is the world's own. The loop after a time is the loop of the agent resumed from its memory at that time. So an agent solves a member on a visit exactly when the agent resumed from its memory at the start of that visit solves it in the member's world within one visit. | `visits_period`, `visits_loop`, `loop_add`, `solvesOnVisit_iff` |
| Need on every visit | In a class that conceals its goals, with a covering bound of k for one visit's length, every experience-free agent solves at most k members on each visit. | `experienceFree_memoryAt`, `visits_need` |
| First success, for every agent | Before a member's goal is first met, every agent keeps in that member's visits the memory it keeps in the reference's visits. So every agent solves at most k members for the first time on any one visit, at most k on its first visit, and at most n·k on its first n visits. | `Conceals.visits_memory`, `visits_first_success`, `visits_first`, `visits_ever` |
| What an agent finds | In a class that conceals its goals behind a reference, an agent solves a member exactly when the actions of its closed loop in the reference meet that member's goal, and solves it on one of its first n visits exactly when the actions of one of the first n visits of its run in the reference's visits meet the goal. So finding is a property of the agent's one run in the reference, the same for every member. | `Conceals.solves_iff`, `Conceals.found_within`, `Conceals.found_iff`, `Conceals.finds_iff` |
| An agent that uses experience re-solves | Where the percept after every step shows a signal exactly when that step meets the goal, the replaying agent solves on every later visit each member it has solved on one visit, and solves a member on any visit whose exploration meets that member's goal from its start. With a signal that shows on one percept and not on another it is not experience-free. | `replay_invariant`, `replay_follows`, `replay_keeps`, `replay_solves`, `replay_explored`, `replay_solves_explored`, `replay_not_experienceFree` |
| The separation, under a hypothesis of exploration | In a class that conceals its goals with a covering bound of k, if the replaying agent's explorations of the visits up to one visit meet the goals of more than k members, then on that visit it solves all of them, while every experience-free agent solves fewer on every visit. The hypothesis is about the exploration and the worlds; nothing here proves it of any exploration. | `replay_separates` |
| A class one action sequence solves shows no learning | Where one action sequence meets every member's goal within a visit, a clocked script that reads no percept and restarts its count on every visit, with a counter of ⌈log₂ (length + 1)⌉ bits, solves every member on every visit. So every covering bound of the class for that visit length is at least the size of every finite set of its members. | `visitScript_openLoop`, `visitScript_memory`, `blindSolvable_frozen`, `blindSolvable_covered` |
| The campaign counting bound | A campaign visits N slots of a class in turn, cycle after cycle, in one stream with the agent never restarted. For a class that conceals its goals with a covering bound of k for one visit, the assignments of members to slots on which an agent solves every slot on a given cycle number at most the size of any set holding its memories at that cycle's start times k^N, and at most 2^b · k^N for an agent whose memory fits b bits. | `campaign_count`, `campaign_count_bits` |

**A concealed target in the grid world.** The host has a goal beside the standard
curriculum's whose observation conceals its target, `Host.Goal.find`. It is met in the
box of a reach goal for the same target and counts as a reach goal, but its task
relation is the one cue of its family and whether the body is in the box: no
displacement, and no cue derived from the target. The agent's task words for it are its
kind and that flag. No campaign installs it; a run of visits does. [The concealed-target
instance](../lean/AcornRung1Archive/CurrentConcealedTarget.lean) builds the class of concealed
targets over one host world from the executed step, observation and percept adapter: each
member installs a target whose box does not hold the body's position, in the same world
with the same carried result.

| Property | What is proved | Theorems |
|---|---|---|
| The executed observation conceals the target | A concealed target is met exactly in its box, and its task relation is its family's cue and whether it is met. A member's world and the world with a target no body can reach installed step alike, are refused alike and keep their goals; two worlds that differ only in their goals and show one task relation deliver one observation. So the class conceals its goals behind the world with that unreachable target installed. | `find_satisfied_iff`, `find_observe`, `find_task`, `twin_paths`, `observe_twins`, `find_conceals` |
| One walk meets few targets | One action sequence meets at most 49 + 7·cap concealed targets in cap steps, for every terrain. | `find_met_swept`, `find_covered` |
| The bounds in the grid world | Every agent, the executed agent included, solves at most 49 + 7·cap members on a first visit. In visits of cap steps every experience-free agent, the uniform-random comparator included, solves at most that many on each visit; every agent solves at most that many for the first time on each visit, and n·(49 + 7·cap) over n visits. At a cap of 3000 and a window of radius 120 an experience-free agent solves on each visit at most 21049 of the members in the window, which number at least 57551: the window's 57600 tiles less at most 49 within three tiles of the start, which are not members. | `find_need`, `executed_find_first`, `find_visits_need`, `comparator_find_visits`, `find_visits_first_success`, `find_visits_ever`, `far_window_visits` |
| Re-solving and separation | The percept's achievement flag after a step is set exactly when the step meets the installed goal, so the replaying agent with that flag as its signal, which is not experience-free, solves on every later visit each concealed target it has solved once. If its explorations of the visits up to one visit meet more than 49 + 7·cap targets from the host world, on that visit it solves all of them while every experience-free agent solves fewer on every visit. Which targets an exploration meets depends on the terrain, so the theorem takes it as a hypothesis, and one world discharges it: in the standard configuration at seed 1 and side 64 with no deer and no food, started at the box's center, three visits of seven steps east, west and south from the box's center meet 147 members (`witness_explored`), which with `find_replay_separates` gives that the replaying agent solves those 147 members on visit 2 while every experience-free agent solves fewer on every visit; `witness_separation` packages that separation existentially at the bound 49 + 7·7 = 98 (stating a set of more than 98 members solved on visit 2, without stating 147 in its conclusion). The three walks reduce structurally to elevation-only terrain checks through a memoized form proved equal to executed `Host.fbm`; the count of members is structural. | `achieved_decodes`, `find_replay`, `find_replay_learns`, `find_replay_separates`, `witness_standard`, `witness_walk`, `witness_explored`, `witness_separation` |
| A class meeting the Lean form of conditions (a) to (c) | The concealed targets a visit can meet are a subclass with the same concealment and covering bound, and each of its members is feasible by how the subclass is indexed. In the same world, with visits of seven steps, `witness_concealed` proves that this subclass is a `ConcealedClass` at the bound 49 + 7·7 = 98 (witnessing more than 98 feasible members without stating 147 in its conclusion; the 147 feasible targets come from `witness_explored` and are stated as `counted.length = 147` in `witness_mission`), the Lean form that states condition (c) as fewer than all; the sharper covering bound 49 is proved of the same class (`feasibleFind_covered_sharp`). Its share is not shown to be small, so it is not yet shown to be a concealed class ([mission contract, contract 2, sentence 5](mission-contract.md#first-class-and-c)); it is not a big class. It says nothing about goal information or exploration. | `feasibleFind_conceals`, `feasibleFind_covered`, `feasibleFind_concealed_of`, `witness_concealed` |

**How a learner is rewarded on a concealed target.** A learner needs a first success before
it has anything to retain, and on a first visit no agent solves more than 49 + 7·cap of the
members (`find_need`). Two ways to raise that chance were weighed; both statements below are
derived from the definitions. A guiding reward that depends on the target before it is met,
such as one that grows as the body nears the target, makes the members' percepts differ
before success, so the class no longer conceals its goals and none of the bounds here
follows. A guiding reward that does not depend on the target leaves the percepts equal, so
every bound stands, but it cannot point toward the target. So the reward of a concealed
target stays the world's completion reward, and the chance of a first success is set by the
class instead: a window of targets near the start and a visit length for which the window
is larger than 49 + 7·cap, with no target excluded on the outcome. A visit does not end at
success, so a learner that has found the target is rewarded on every step it stays in the
box. At a visit length of 300 steps the bound is 2149 targets; a window of radius 33 holds
4356 tiles, of which no agent meets more than 2149 on a first visit and no experience-free
agent more than 2149 on any visit, under half. Which window and length a study uses is that
study's registered choice.

What these theorems do not establish:

- **That a campaign uses the concealed target.** No goal of the standard curriculum
  conceals its target: a reach goal's cue is a hash of the target and its relation
  gives the displacement. Only a run of visits installs `Host.Goal.find`.
- **A bound over seeds.** The class is of target positions over one host world. Reading
  a bound as a fraction of seeds assumes that the seed hash places targets independently
  of the agent's walk (assumed).
- **That these bounds describe a run by themselves.** A world in visits is a definition
  of the kernel. [Runs of visits](#runs-of-visits-in-the-host) gives the theorems that
  relate the host's loop to it.
- **A bound for an agent whose memory at a visit's start differs between members,
  other than by counting those memories.** The need on every visit holds for
  experience-free agents, and the first-success bound for every agent only up to its
  first success in a member. After it, `campaign_count` bounds the assignments solved
  on a cycle by the size of a set holding those memories times k^N. Without such a set
  an agent that keeps what it perceived is not bounded, which the replaying agent shows.
- **That an agent solves a member, beyond the replaying agent's theorems above.** Every
  bound here is an upper bound. Feasibility, which `feasibleFind` has by how it is
  indexed, says that some action sequence meets a member's goal, not that an agent
  finds it. Which members an agent finds is characterized by its run in the reference
  (`Conceals.found_iff`), and the executed agent's first successes on the first rung are in
  [the mission theorem's statement](#the-mission-theorems-statement-on-a-class-in-visits)
  (`rung_finds`).

### The mission theorem's statement on a class in visits

The [mission contract](mission-contract.md#the-mission-theorem-and-its-ladder) asks for one
theorem for each class of worlds of a ladder. [The statement](../lean/AcornVerif/Intent/MissionTheorem.lean)
is one proposition over the four intent records, and
[a class in visits](../lean/AcornVerif/MissionVisits.lean) is read as the records' subject, so
that the statement is proved of it from named premises. The statement `Mission` (`ModeAMission`)
is the Mode A mission as the legacy records word it. Its comparison is that of 2026-11-03, more
reward on an attempt than every agent that keeps nothing of its experience earns on any, and its
horizon and lapses are as the owner decided on 2026-11-17. It is not the postcondition as the
owner confirmed it on 2026-11-20; the owner-confirmed Mode B stream-reward comparison
(`streamPostcondition`, `ModeBMission`, confirmed on 2026-12-05 in
`lean/AcornVerif/Intent/OwnersLog.lean` with same-provider blind comparison and confirmation file
`lean/AcornVerif/Intent/StreamPostcondition.md`) now exists in
[`StreamPostcondition`](../lean/AcornVerif/Intent/StreamPostcondition.lean) and
[`MissionTheorem`](../lean/AcornVerif/Intent/MissionTheorem.lean); executing
`Acorn.V2.Agent.v2WireFactory` now discharges `streamPostconditionDeliverable`
([#219](https://github.com/rbeauchamp/acorn/issues/219)) via
`AcornVerif.Intent.Implementations.streamPostconditionImplementation` and
`AcornVerif.Intent.Executions.wireAgentRunsStreamPostcondition` on `perceivingStreamTrial`
(8 counted members at fixed seed 0, `.threeRivals`, `stopStep = 3`), while full executing-agent
cross-slot capacity-rung `ModeBMission` proofs remain open under
[#276](https://github.com/rbeauchamp/acorn/issues/276)
([mission contract, obligations 22 and 28](mission-contract.md#open-obligations)). Where this
section says that an agent meets the statement, the Mode A Lean statement `Mission` is meant.
A **rung** is the subject: a class of
worlds with the agent that learns in it, and what that agent reports of its own steps (its
internal updates, its work and how it resumes), which is what contract 3's record reads. The
premises about the agent are stated over the kernel's `SolvesOnVisit` in
[Separation](../packages/acorn-contracts-verif/AcornContractsVerif/Separation.lean), and the lemmas that carry concealment and
action lists from a world to that world in visits are in
[VisitsClass](../lean/AcornVerif/VisitsClass.lean).

The statement meant is the Lean one, `Mission`: it keeps the comparison of 2026-11-03, read before
the horizon as decided on 2026-11-17, and is not the postcondition as the owner confirmed it on
2026-11-20. Five limits qualify `Mission` (`lean/AcornVerif/Intent/MissionTheorem.lean`): (1) it
speaks of one deterministic agent, leaving fork F4's fraction of failing runs to where `Mission` is
applied over a family of agents; (2) the agent's reported `updates`, `work`, and `resume` require a
separate truthfulness proof (discharged for executing `Acorn.V2.Agent.v2WireFactory` by
`AcornVerif.Intent.Implementations.oneStreamImplementation` under
[#215](https://github.com/rbeauchamp/acorn/issues/215), with remaining scope boundaries in
[mission contract](mission-contract.md#the-mission-contract)); (3) a rung's run is contract 1's faithful run by construction, proving
nothing about a host loop; (4) its contract-2 field (`Mission.big : bigClass.Meets r.toTrial`) checks only the five clauses of `AcornVerif.Intent.BigClass.bigClass` (`goalsReachable`, `goalsConcealed`, `frozenShareSmall` asking only `k < counted.length`, `successShows`, and `attemptsRecur`) with no capacity condition (d) and no small-share threshold beyond fewer than all—so `Mission` does not establish that the class is a big class as contract 2 defines one—and only the legacy `bigClass` and Mode-A `postcondition`/`boundedPostcondition` records lack blind second readings or confirmation files (the confirmed replacements `bigClass10` / `BigClass.md` and `streamPostcondition` / `StreamPostcondition.md` completed same-provider blind readings and `OwnersLog.lean` confirmations on 2026-12-05 under [#286](https://github.com/rbeauchamp/acorn/issues/286), `streamPostconditionDeliverable` is discharged on executing `Acorn.V2.Agent.v2WireFactory` under [#219](https://github.com/rbeauchamp/acorn/issues/219), and `bigClass10Deliverable` is discharged on executing `Acorn.Host.World.step` via `AcornVerif.Intent.Implementations.bigClass10Implementation` under [#214](https://github.com/rbeauchamp/acorn/issues/214) over the `WorldConfig.admit`-admitted flat-grass annulus `bigClassConfig`—with `#286` criterion 5's cross-provider reading and procedural `WorldConfig.standard` terrain with obstacles, deer, and food remaining outside that discharge); and (5) its postcondition clause is the
2026-11-03 single-attempt comparison (`AcornVerif.Intent.Postcondition.earnsMoreInTime`) with
2026-11-17 horizon and lapses rather than the 2026-11-20 total-stream three-comparator promise
([obligation 22](mission-contract.md#open-obligations)). The four Contract 3 premises in
`AcornVerif.Intent.MissionTheorem` map directly to their owners: `MemoryBounded` to
[obligation 6](mission-contract.md#open-obligations) (proved for grid visits in
`AcornVerif.CurrentKernelMemory.visits_memory_bounded` and `projected_memory_bounded`,
archived in `lean/AcornRung1Archive/CurrentKernelMemory.lean`),
`WorkBounded` to [obligation 7](mission-contract.md#open-obligations) and
[#90](https://github.com/rbeauchamp/acorn/issues/90), `LearnsOnArrival` to
[obligation 7](mission-contract.md#open-obligations) and
[#233](https://github.com/rbeauchamp/acorn/issues/233) (historically proved on frozen v0 visits rungs in
retired *AcornVerif.ExperienceConsumption* and *AcornVerif.CurrentDiscipline*), and `KeepsDiscipline` to
closed [#271](https://github.com/rbeauchamp/acorn/issues/271) on frozen v0 and discharged
[#215](https://github.com/rbeauchamp/acorn/issues/215) on executing
`Acorn.V2.Agent.v2WireFactory` (no separate obligation number;
closed [#250](https://github.com/rbeauchamp/acorn/issues/250)): retired *AcornVerif.CurrentDiscipline*
closed [#271](https://github.com/rbeauchamp/acorn/issues/271) by proving the frozen-v0 executed
step-discipline, quotient-agent (*kernelQuotientAgent_actsAsExecuted*), and three update-report
clauses (`learnsEveryStep`, `neverResetsItself`, and `plansEveryStep` for no-planning
constructions including the first rung, while proving world-polymorphic `plansEveryStep`
refutations for hierarchical expectation constructions under
[#268](https://github.com/rbeauchamp/acorn/issues/268)), leaving `resumesWhereStopped` for
unresumable profiles in [#270](https://github.com/rbeauchamp/acorn/issues/270).

| Property | What is proved | Theorems |
|---|---|---|
| The statement | Mode A `Mission` (`ModeAMission`) holds of a rung when the agent's run in every member meets contract 1's record, the class meets contract 2's legacy Lean record (`Mission.big : bigClass.Meets r.toTrial`, five properties with no capacity condition (d) and only fewer-than-all for (c), not contract 2's definition of a big class), the agent's run in every member meets contract 3's under its reports, and the class with the agent meets `postcondition` (with `ModeABoundedMission` replacing `postcondition` by `boundedPostcondition`). Mode B (`StreamRung`, `ModeBMission`) pairs contract 1 and contract 3 with the 2026-12-05 owner-confirmed Mode-B stream-reward record `streamPostcondition` (`ComparisonMode.twoRivals` vs `ComparisonMode.threeRivals`, `lean/AcornVerif/Intent/StreamPostcondition.md`, `OwnersLog.lean`) and separates both modes and both rival regimes on concrete witnesses ([mission contract, obligations 22 and 28](mission-contract.md#open-obligations)). | `Rung.interface_met`, `Mission.of_records`, `doors_mission`, `ModeAMission`, `ModeABoundedMission`, `doors_modeABounded_mission`, `StreamRung`, `ModeBMission`, `streamBase_modeB_mission`, `twoRivalsBase_modeB_mission`, `modeB_twoRivals_vs_threeRivals_separation`, `modeA_vs_modeB_separation` |
| Contract 3 as premises | The record of contract 3 in every member follows from four premises: one finite list of memories and one bound on reported work for the whole class, learning from each experience as it arrives, and the record's remaining clauses. The first is about the memories a run holds; the others are about what the agent reports of its own steps. | `MemoryBounded`, `WorkBounded`, `LearnsOnArrival`, `KeepsDiscipline`, `Rung.stream_met` |
| A class in visits as the records read it | A member is its world in visits, with the percept as observation and the class's reading of the reward word as reward; an attempt is a visit, and the class states the visit before which its promises are read and the number of lapses its promise of solving again allows. The run the records compute with is the kernel's closed loop, so an agent solves a member on an attempt exactly when it solves it on that visit, and an agent that keeps nothing of its experience is experience-free. | `run_eq_loop`, `solves_iff`, `keepsNothing_experienceFree` |
| Concealment across visits | Under every action sequence a world in visits is, at each step of each visit, in the state the world itself reaches under that visit's actions. So a class that conceals its goals conceals them in visits, behind its reference in visits, until a member's goal is first met on any visit. | `visits_path`, `Conceals.inVisits` |
| The reward lemma | Where the reward read after a step is one when the step satisfies the member's goal and zero when not, and zero at a visit's start, and an attempt's rewards are counted up to and including the first step that pays, every agent earns across the counted members, on every attempt, exactly the number of them it solves. The plain sum of an attempt's rewards is the number of its steps at which the goal is met. | `PaysAtGoals`, `untilPaid`, `earned_eq`, `classReward_eq`, `rewards_sum` |
| Contract 2 in visits | A class that conceals its goals, with a covering bound for one visit below the count of its distinct counted members (no duplicates), goals feasible within a visit and such a reward, meets contract 2's legacy Lean record (`AcornVerif.Intent.BigClass.bigClass`: five properties—`goalsReachable`, `goalsConcealed`, `frozenShareSmall`, `successShows`, and `attemptsRecur`—with no capacity condition (d) and no small-share threshold beyond fewer than all, so it does not establish that the class is a big class) in visits, with every agent; where the bound also satisfies `SmallShare`, `visits_frozenShareAtMost` and `visits_bigWithShare` lift it to the parameterized small-share record `bigClassWithShare` (confirmed on 2026-12-05 at denominator 10 as `bigClass10`, `lean/AcornVerif/Intent/BigClass.md`, `OwnersLog.lean`; [mission contract, obligation 32](mission-contract.md#open-obligations)). Success shows in the reward. | `visits_big`, `visits_goalsReachable`, `visits_goalsConcealed`, `visits_frozenShareSmall`, `visits_successShows`, `visits_attemptsRecur`, `visits_frozenShareAtMost`, `visits_bigWithShare` |
| Separation and retention | `Separates`: on one visit the agent solves more counted members than a bound; `SeparatesBy` names a visit before which it does. `RetainsBut`: what it has solved on one visit it solves on every later visit before a stated visit, the horizon, but for at most a stated number of each member's visits, its lapses; where more visits than the lapses remain before the horizon, a member solved once is solved again among them, and a horizon within one visit of the lapses asks nothing. `Retains` asks every later visit, and gives that form with no lapse at every horizon. `Finds`: it solves each of more than the bound's number of counted members on some visit; `FindsBy` names a visit before which it does. An agent that finds by a stated visit and retains on every later visit separates before that visit. For an agent that goes on exploring, the two statements come from parts. `RetainsOn`: before the horizon it solves again what it has solved on every later visit that a predicate admits. `AdmitsBut`: the predicate admits every visit before the horizon but for at most the lapses of each member. `AdmitsOnce`: it admits one visit, from a stated visit on and before another, for all but a stated number of the counted members. With finding, by the first of those visits, of that many members more than the bound asks, these give separation before the second and retention but for the lapses. An agent that separates from the covering bound on a visit that leaves more later visits than the lapses before the horizon, and retains but for the lapses, meets the postcondition's record. Two agents that take the same actions in every world find and retain alike. | `SeparatesBy.separates`, `Retains.but`, `RetainsBut.again`, `retainsBut_of_lapses`, `findsBy_of_each`, `separatesBy_of_findsBy`, `separatesBy_of_finds_on`, `RetainsOn.but`, `visits_achieves`, `Finds.of_actions`, `Retains.of_actions`, `FindsBy.of_actions`, `RetainsOn.of_actions` |
| The mission from premises | On such a class with distinct counted members, an agent that separates on a visit that leaves more later visits than the lapses before the horizon, and retains before the horizon but for the lapses, and whose run in every member meets contract 3's record under its reports, meets `Mission` (`visits_mission`) and `ModeABoundedMission` (`visits_achieves_bounded`, `visits_modeABounded_mission`), while `MissionVisits` also bridges kernel freezing and reward-drivenness to `StreamPostcondition` (`kernelAgent_freezesFrom`, `recordAgent_freezesAfterMemory`, `kernelAgent_feedbackDriven`, `feedbackDriven_runsAsRewardDriven`). | `visits_mission`, `visits_achieves_bounded`, `visits_modeABounded_mission`, `kernelAgent_freezesFrom`, `recordAgent_freezesAfterMemory`, `kernelAgent_feedbackDriven`, `feedbackDriven_runsAsRewardDriven` |
| All but a fraction of a family | `AllBut` says a guarantee holds of every run of a finite family but a set holding at most a fraction of it. Fractions add, and a fraction of zero is every run. Where all but one fraction of a finite family of agents separate before a stated visit and all but another retain before the horizon but for the lapses, the statement holds of all but their sum. This is a count, with no hypothesis about draws. | `AllBut.and`, `allBut_zero`, `visits_mission_allBut` |

**A reference agent of fixed memory.** [The retracing agent](../lean/AcornVerif/Retrace.lean)
has its exploration built in: a fixed walk for each of the visits up to a last one. It keeps the
steps taken in the current visit, the visits completed up to the last exploring one, and the
exploring walk, by its visit, on which it first perceived its goal met. Until it has found a
walk it takes the current visit's exploring walk, and from then on the walk it found. It holds
one of finitely many memories and stores no action and no percept. The replaying agent counts
its visits without bound, and keeps a record of a visit's actions that it clears when the visit
ends; a report of that update would be a reset as contract 3's record describes one, an update
that discards what part of the agent's memory holds and sets that part back to its value at the
start of the agent's life. The retracing agent's count of a visit's steps also returns to zero
with each visit, as a count modulo the visit's decisions, which the record does not count as a
reset (`returnsToInitialWithoutReset`).

| Property | What is proved | Theorems |
|---|---|---|
| Fixed memory | The agent's memories are finitely many. | `retraceMemory_finite` |
| One walk a visit | Within a visit the agent takes one walk, the walk it began the visit with or else the exploring walk of its count, and after the visit it holds that walk, or the count's walk exactly when that walk met the goal during the visit. | `retrace_within`, `retrace_visit_end` |
| Re-solving and finding | Where the percept after every step shows the signal exactly when the step meets the goal, the agent solves a member on a visit exactly when the walk it takes then meets the member's goal. So it solves on every later visit what it has solved once, and solves a member from the first visit whose exploring walk meets that member's goal. | `retrace_solves_iff`, `retrace_solves`, `retrace_solves_explored`, `retrace_retains`, `retrace_finds` |
| The statement is satisfiable | With the reward as its signal, on a class as above whose counted members its exploring walks meet, the agent meets the mission's statement with every premise discharged, with no lapse and at every horizon that leaves a visit after the last of its exploring visits, on which it solves every counted member. Its reports to contract 3 are its own declaration, argued where the rung is defined. | `paid_decodes`, `retrace_mission` |

**The first class.** [The concealed targets of the executed grid world](../lean/AcornRung1Archive/CurrentConcealedTargetMission.lean)
are the first class of the ladder, and [the first rung](../lean/AcornRung1Archive/CurrentConcealedTargetRung.lean)
fixes its world, its visit length and its agent.

| Property | What is proved | Theorems |
|---|---|---|
| The executed reward | The number the reward word reads as is one after every step that satisfies the installed goal and zero after every other step, the refused state included. Over a host world that carries a reward of zero, the feasible concealed targets have a reward that pays at their goals. | `reward_step`, `find_pays` |
| The class's premises | Over a host world that carries a reward of zero, every premise about the class holds of the feasible concealed targets, for every visit length, so with distinct counted members the statement there depends only on the agent. | `find_mission` |
| A reference agent meets the statement | In the witness's world, at seed 1 and side 64, with visits of seven steps, there are 147 distinct feasible concealed targets such that the retracing agent, with the reward as its signal and three walks of seven steps east, west and south as its exploration, meets the statement with those targets counted, with no lapse and at every horizon of at least four visits. | `witness_explored`, `witness_mission` |
| The executed agent, from premises | For the executed decision function at the default step order, from every state of it and for every profile and configuration, take a predicate on a member's visits. If the agent finds by a stated visit, a stated number of members more than the covering bound asks, and solves again what it has solved on every later visit before the horizon that the predicate admits, and the predicate admits every visit before the horizon but for at most the lapses of each member and admits one visit, from the stated one on and before a visit that leaves more later visits than the lapses before the horizon, for all but that number of the counted members, then every agent that takes its actions in every world, and whose own memory and reports meet the four premises of contract 3, meets the statement with that horizon and that number of lapses. Those premises, about solving and about the predicate, read the visits before the horizon and no other. The predicate the first rung reads is that the executed step reports no exploration at any decision of the visit whose action the world takes: none begins an exploratory run or serves a step of one. A greedy choice among tied values draws on the generator too and is not exploration in that sense; that reading was chosen on the owner's behalf. Three premises were proved for frozen-v0 grid visits rungs over no-planning constructions including the first rung (`MemoryBounded`, `ExecutedFindsBy` on the first rung, and `LearnsOnArrival`), together with `ActsAsExecuted` and the three update-report clauses of `KeepsDiscipline` (`learnsEveryStep`, `plansEveryStep`, and `neverResetsItself`) for both `executedAgent` and *kernelQuotientAgent* (formerly *executedVisitsRung_step_discipline*, *kernelQuotientAgent_actsAsExecuted*, *kernelQuotient_visits_memory_bounded*, *kernelQuotientVisitsRung_learnsOnArrival*, *kernelQuotientVisitsRung_learnsEveryStep*, *kernelQuotientVisitsRung_plansEveryStep_of_noPlan*, *kernelQuotientVisitsRung_neverResets* in retired *AcornVerif.CurrentDiscipline*); `ExecutedRetainsOn`, `AdmitsBut`, `AdmitsOnce`, `WorkBounded` ([#90](https://github.com/rbeauchamp/acorn/issues/90)), and `KeepsDiscipline`'s resumption clause `resumesWhereStopped` ([#270](https://github.com/rbeauchamp/acorn/issues/270)) remain open. The agent is a parameter because the executed agent's whole state holds its evaluator's session, which a resumption restarts, so the record's clause on resumption cannot hold of the whole state. | `ActsAsExecuted`, `executedAgent_actsAs`, `ExecutedFinds`, `ExecutedFindsBy`, `ExecutedFindsBy.finds`, `ExecutedRetainsOn`, `ExecutedCalm`, `serve_explored`, `executed_mission` |
| The first rung's constants | The rung's world is the world of the separation witness: the standard configuration at seed 1 and side 64 with no deer and no food, started at the box's center. A visit is seven steps. The agent is the cold agent the host constructs for the primitive research profile under the discounted criterion, at the world's seed and the default step order, under either planning selection. The statement at these constants, at every horizon and number of lapses that leave room after the visit on which the agent separates, follows from the same premises with the predicate read as the visits on which the agent explores at no decision the world takes; the ones on memory, finding, and `LearnsOnArrival` were proved, together with `ActsAsExecuted` and the three update-report clauses of `KeepsDiscipline` for general frozen-v0 visits rungs over no-planning constructions (formerly *executedVisitsRung_step_discipline*, *kernelQuotientAgent_actsAsExecuted*, *kernelQuotient_visits_memory_bounded*, *kernelQuotientVisitsRung_learnsOnArrival*, *kernelQuotientVisitsRung_learnsEveryStep*, *kernelQuotientVisitsRung_plansEveryStep_of_noPlan*, *kernelQuotientVisitsRung_neverResets* in retired *AcornVerif.CurrentDiscipline*), leaving `resumesWhereStopped` ([#270](https://github.com/rbeauchamp/acorn/issues/270)), `WorkBounded` ([#90](https://github.com/rbeauchamp/acorn/issues/90)), and the three retention/calm-visit premises open. `rung_mission` names no horizon and no lapses; the retired target `rung_learns`, registered under the rung's [discovery challenge](roadmap.md#glossary) that was withdrawn on 2026-11-18, names the horizon 864 and 144 lapses, with the advantage before visit 288. | `witness_standard`, `witness_start`, `rungConstruction`, `rung_mission` |
| The rung's retired target | [The archived target statement](../lean/AcornRung1Archive/CurrentConcealedTargetRungTarget.lean) `rung_learns` was held to be proved; no theorem proves it. The challenge it was registered under ([#283](https://github.com/rbeauchamp/acorn/issues/283)) was withdrawn on 2026-11-18 and retired from the active registry into `AcornRung1Archive` ([roadmap](roadmap.md#order-of-work)). [What is proved about it](../lean/AcornRung1Archive/CurrentConcealedTargetRungLearns.lean): it follows from its two promises of the executed agent from the rung's construction's cold state, separation before visit 288 and retention before visit 864 but for 144 lapses, for either planning selection and any list of distinct members, so each value it writes out is the value of the definition it asserts it of. From the target, the mission theorem's statement holds of the first rung at the horizon 864 and 144 lapses, for every agent that takes the rung's agent's actions and whose own memory and reports meet the four remaining premises of contract 3; the premises of `rung_mission` on finding, on calm visits and on their counts are not used, and the target does not prove them. From the target, a member the agent has solved on a visit is solved on a later visit within every 145 consecutive visits that begin after that visit and end before visit 864. No agent that keeps nothing of its experience meets the target's first promise, at any list of members and any visit. Retention before a horizon but for a number of lapses holds exactly when, for some predicate on a member's visits, the agent solves again on the visits the predicate admits and the predicate admits every visit before the horizon but for at most the lapses of each member. | `learns_frame`, `learns_mission`, `learns_again`, `learns_needs`, `retainsBut_iff_on` |
| The rung's class | Every member's target lies within the visit's length and three tiles of the start, for every terrain, so a class of feasible concealed targets is finite. The rung's class has at least 147 members and at most 392, against a covering bound of 98. | `feasible_window`, `feasible_count`, `rung_members`, `witness_mission`, `witness_concealed` |
| The rung's frames | [A frame's slots](../lean/AcornRung1Archive/CurrentFrameSize.lean) are bounded by the words its percept carries. A world whose configuration admits no deer and no food holds neither in any state, so every percept it delivers has at most 139 words, at every state. Every frame the rung's agent lays from such a percept holds at most 1712 slots, under every step order. So for percepts of such a world the credit horizon holds with no hypothesis on frames. [A frame holds](../lean/AcornRung1Archive/CurrentFrameSlots.lean), at each tiling, a slot for each word of its percept, so two frames whose percepts carry a common word share a slot; every percept of the grid world carries its energy word, so every frame of the rung's agent holds a slot. A percept also carries a word for the phase of the world's day, one of eight, and at a state that is refused or whose clock has not passed an eighth of the day that is the word of the first phase. In a member's visits a live state's clock is past the member's own by at most the steps the visit has taken. The rung's world starts at the day's first step and a visit's seven steps stay within the day's first eighth, so every percept of the rung's run carries that word, and every two frames of the run share a slot. | `Unpopulated`, `percept_words`, `frame_slots`, `unpopulated_frame`, `rung_frame`, `unpopulated_weight_rests`, `rung_weight_rests`, `word_slot`, `shared_slot`, `grid_frame_slot`, `rung_frame_slot`, `sensorWords_day`, `dayPhase_early`, `sensed_day`, `percept_day_word`, `visits_clock`, `visits_day_word`, `rung_day_word`, `rung_frames_share` |
| The rung's memory | The rung of the first class with the executed agent itself, whose memory is its whole state, meets the premise on memory, whatever the agent reports. | `rung_memory_bounded` |
| Executed step discipline and quotient agent | Historical frozen-v0 OneStream discipline semantics (formerly *lean/AcornVerif/CurrentDiscipline.lean* and *AcornVerif.ExperienceConsumption*, retired off the hot verification gate) unconditionally coupled every `Agent.actOrdered` step across all states and step orders (*DisciplineStepCoupled*, *actOrdered_discipline_coupled*), unconditionally pairing with *ExperienceConsumption.StepCoupled* across all `Agent` states and `AgentConstruction.Reached` (*actOrdered_discipline_and_onceOnly*, *reached_discipline_and_onceOnly*, *coldReached_discipline_and_onceOnly*, *ExperienceConsumption.obligation7_reached*, *ExperienceConsumption.obligation7_all_agents*, *ExperienceConsumption.reached_consumption_sound*), because `TemporalControl.Episodes` enforces `TemporalControl.ExecutingUnlinked` structurally on every `Agent`, `AgentImage`, and admitted checkpoint (`CurrentCheckpoint.admitPayload_refuses_unlinked`, `CurrentCheckpoint.loadCandidate_refuses_unlinked`, formerly *ExperienceConsumption.checkpoint_corrupted_control_refused*) while `Skill.terminateOption` clears `following := none` on learning termination (`Skill.terminateOption_unlinked`, formerly *ExperienceConsumption.closeOption_clears_following_defense*). Trajectory-boundary transient clears preserve all learned weights (*controller_clear_preserves_learned_state*, *transition_begin_preserves_learned_state*, *transition_restart_preserves_learned_state*, *model_begin_preserves_learned_state*, *model_restart_preserves_learned_state*) and preserve learned step sizes on `Controller.clear`, on every inactive feature, and on every feature during `learnSecondLoop` whenever the active step-size sum does not overshoot `Config.eta`; feature and slot turnover is localized (*ensemble_release_localized*, *ensemble_releaseAll_localized*, *freeDispatch_install_localized*, *transition_rerank_localized*, *model_rerank_localized*, *agent_retire_preserves_other_features*), and `Agent.clear` is unreachable from `Agent.actOrdered` (*actOrdered_clock_advances*, *actOrdered_ne_clear*, *LocalizedTurnoverStep*, *actOrdered_localized_turnover*). Every non-frozen step lays traces from cold state (*swiftTd_step_cold_lays_traces*) and executes Demon 0 even on non-own steps (*actOrdered_demon0_executes*, *actOrdered_nonOwn_demon0_executes*), while frozen profiles perform no learning or planning (*actOrdered_frozen_no_learn_or_plan*), establishing `OneStream.learnsEveryStep` (*executedVisitsRung_learnsEveryStep*, *kernelQuotientVisitsRung_learnsEveryStep*). Expectation planning is coupled exactly (*MetaPlanStepExact*, *planFree_expectation_exact*, *PlanStepCoupled*, *actOrdered_plan_exact*), giving positive `OneStream.plansEveryStep` for no-planning constructions (including primitive profiles), exact free-boundary planning characterization (*kernelQuotientVisitsRung_plansAtFreeBoundaries*), and world-polymorphic negative refutations of `OneStream.plansEveryStep` for hierarchical expectation constructions (*refutationConstruction*, *hierarchical_expectation_refutes_plansEveryStep*, *hierarchical_expectation_quotient_refutes_plansEveryStep*), documenting [#268](https://github.com/rbeauchamp/acorn/issues/268). Quotienting by `CurrentAccounting.learners` yielded canonical update reports (*executedStepEvents_of_sameLearners*, *hostQuotientUpdates*, *kernelQuotientUpdates*), the quotient kernel agent (*sameAgentLearners*, *KernelQuotientMemory*, *kernelQuotientAgent*) satisfying `ActsAsExecuted` (*kernelQuotientAgent_actsAsExecuted*) and `MemoryBounded` on grid visits (*kernelQuotient_visits_memory_bounded*), quotient-memory preservation across `Checkpoint.resume` whenever `Checkpoint.saveBytes` succeeds (*checkpoint_resume_preserves_quotient_memory*), and general visits-rung and host discipline theorems (*executedVisitsRung_step_discipline*, *kernelQuotientVisitsRung_learnsOnArrival*, *kernelQuotientVisitsRung_learnsEveryStep*, *kernelQuotientVisitsRung_plansEveryStep_of_noPlan*, *kernelQuotientVisitsRung_neverResets*, *hostPerceptLearner_step_discipline*, *hostLearner_step_discipline*). Scope limits: `WorkBounded` ([#90](https://github.com/rbeauchamp/acorn/issues/90)), `resumesWhereStopped` for unresumable profiles including Rung 1 ([#270](https://github.com/rbeauchamp/acorn/issues/270)), hierarchical every-step planning ([#268](https://github.com/rbeauchamp/acorn/issues/268)), and unheld hierarchical skill-slot preservation across `Ensemble.releaseAll` and `Agent.retire` remain outside these theorems. | formerly in retired *AcornVerif.CurrentDiscipline* (*DisciplineStepCoupled*, *actOrdered_discipline_coupled*, *actOrdered_discipline_and_onceOnly*, *reached_discipline_and_onceOnly*, *coldReached_discipline_and_onceOnly*, *LocalizedTurnoverStep*, *transition_rerank_localized*, *actOrdered_ne_clear*, *actOrdered_demon0_executes*, *PlanStepCoupled*, *actOrdered_plan_exact*, *kernelQuotientAgent*, *kernelQuotientAgent_actsAsExecuted*, *kernelQuotient_visits_memory_bounded*, *checkpoint_resume_preserves_quotient_memory*, *executedVisitsRung_step_discipline*, *kernelQuotientVisitsRung_learnsOnArrival*, *kernelQuotientVisitsRung_learnsEveryStep*, *kernelQuotientVisitsRung_plansEveryStep_of_noPlan*, *kernelQuotientVisitsRung_neverResets*, *hierarchical_expectation_refutes_plansEveryStep*, *hierarchical_expectation_quotient_refutes_plansEveryStep*) |
| Pre-reward weights at rest | [Before a first nonzero reward](../lean/AcornRung1Archive/CurrentPreReward.lean), from cold initialization across every interface, profile, configuration, criterion, dimension, planning selection and step order, the primitive controller and meta-controller hold only zero weight words, and so does every option policy under learned subtasks (`pre_reward_weights_zero`). The proof needs no bound on trace registers: `Inert32` (signed zero or NaN) is closed under `+`, `-`, `*`, and left division (since zero times infinity is NaN), and `Binary32.project` maps every inert word to a zero word; `Quiet` carries this through the composed step. Duration learners, transition rows, prediction demons other than Demon 0, and spatial-subtask option policies can move on a reward-free stream and are excluded. | `pre_reward_weights_zero`, `Inert32`, `Calm`, `Quiet` |
| The declared step and representation blindness | [For the executed agent's type](../lean/AcornRung1Archive/CurrentDeclaredStep.lean), `StepsByRule` specifies that for every state and percept there is a list of units such that the step's decision, learners (after `forgetUnits` on those units), temporal references (with those units erased from stored recent frames), primitive credit, gain, and rate follow `declaredStep`, and every unit not in that list keeps its prior bank projection; only the remaining representation fields (replaced units' projections, unit origins and utilities, and the tester's clock and accrued replacement credit) and lifetime observations are left unconstrained (`act_steps` proves the executing step meets it for every non-hierarchical profile). By Acorn-maintainer decision, `Acorn.Features.Progress.credit` (tester replacement credit) stays free with the representation while `Acorn.Handcrafted.TemporalControl.credit` (primitive credit), `average` (gain), and `rate` (exploration rate) are fixed by `declaredStep`, because primitive credit and gain are inputs to the learning update (so letting the step set them would allow writing weights) and `rate` is read by the draw; `StepsByRule.forgets` guarantees that any unit whose bank projection changed holds zeroed weights on its slot across primitive controller rows only (not meta-controller, options, or demons). [For non-hierarchical profiles](../lean/AcornRung1Archive/CurrentDeclaredStepBlind.lean), `declaredStep_blind` proves via `regraft`, `select_regraft`, and `learn_regraft` that two controls agreeing on `SameLearned` (learners, temporal references, primitive credit, gain, and rate) and `perceivedActive` yield the same decision and `SameLearned` outputs—so what `declaredStep` decides and leaves in those `SameLearned` fields reads the representation and lifetime observations only through `perceivedActive` (passing the representation's clock to lifetime observations only), while `declaredStep_blind` does not compare the returned representation or lifetime observations (so two states with the same active slots but different representation state, such as tester credit, or different lifetime observations can still return different representations or lifetime observations); under `StepsByRule`, forgotten units are chosen outside `declaredStep` (which may read the representation), and no claim covers hierarchical profiles. | `StepsByRule`, `declaredStep`, `declaredStep_parts`, `forgetUnits`, `StepsByRule.forgets`, `act_steps`, `SameLearned`, `declaredStep_blind`, `regraft`, `select_regraft`, `learn_regraft` |
| The agent's actions up to a first reward | [For a profile with no hierarchy under the declared rate](../lean/AcornRung1Archive/CurrentExplorer.lean), at the default step order, from a state whose learners are at rest: at each time before which every reward word is a zero word, the executed agent takes the action of an explorer, whose whole state is the exploratory run it has committed to and the action generator. A decision serves a committed run, or reads one word; below the declared rate's share it reads a duration word and an action word and begins a run, and otherwise it takes the pick of the ordered reservoir over every action, one word each. From cold initialization the explorer holds no run and the generator of the feature configuration's seed. From every state, whatever its weights, the executed step of such a profile takes the action of one decision of primitive control over the policy its controller freezes at the frame: a committed run's next action, or one persistent draw, which reads the policy through its rate and its near-maximum candidates alone. The explorer's decision is the case of a controller at rest. | `Explorer`, `Explorer.stepOver`, `Explorer.step_eq`, `draw_congr`, `select_draws`, `act_draws`, `select_explores`, `act_explores`, `act_quiet`, `quiet_actions`, `cold_actions` |
| The action generator's period and calm greedy windows | Historical frozen-v0 generator-period analysis (formerly *lean/AcornVerif/CurrentXoshiroPeriod.lean*, retired off the hot verification gate) proved that every state of `Rng.Xoshiro256` returns to itself after 2²⁵⁶ − 1 steps of `Rng.advance`, and all 2²⁵⁶ − 1 nonzero states form one cycle: from every nonzero state the finite prefix up to 2²⁵⁶ − 1 is injective and reaches every nonzero state, checked via the degree-256 characteristic polynomial over GF(2), bit-dilated carryless multiplication with Barrett reduction, a Fermat-chain prime-factor tree with Lucas primality certificates, and polynomial-evaluation bijectivity over `Fin (2 ^ 256)`. Cold initialization leaves a nonzero explorer generator for every action count and seed (from `Rng.seed_nonzero`). Two decidable checkers soundly certified a run of consecutive calm outputs whose 53-bit numerators are at least 10737418 · 2²³ (so no exploratory run begins at the declared rate), with or without checking the ending state, and proved calm greedy windows for action count ≤ 9 without exhibiting a concrete calm-run witness, bounding when the window occurs beyond finiteness of the orbit, counting calm visits before a horizon, establishing uniform or independent outputs, or covering profiles with a hierarchy or other rates or step orders. | formerly *xoshiro_period*, *xoshiro_orbit_inj*, *xoshiro_orbit_surj*, *checkCalmRun*, *checkCalmRun_add*, *checkCalmAndEnd*, *checkCalmAndEnd_spec*, *checkCalmRun_spec*, *explorer_cold_rng_nonzero*, *consecutive_greedy_of_calm*, *greedyFresh_action_mem* |
| Finding on the concealed targets | [In the reference of the concealed targets](../lean/AcornRung1Archive/CurrentConcealedTargetFinding.lean), over a host world that carries the zero reward word, no reward is paid at any time. So the cold agent of such a profile finds exactly when the explorer's actions meet, each on some visit, the targets of more counted members than the covering bound (`tileTrace`, `tileTrace_path`). | `reference_unpaid`, `reference_actions`, `cold_found_within`, `cold_finds_iff`, `rung_finds_iff`, `tileTrace`, `tileTrace_path` |
| The rung's agent finds | [The rung's agent](../lean/AcornRung1Archive/CurrentConcealedTargetRungFinds.lean) solves 102 listed members, more than the covering bound of 98, each on one of its first 72 visits. The kernel evaluates the explorer's first 576 actions (`rungRows`, rows of eight from `rungExplorer.actions 576`), and the four walks of `rungWalks` (visits 45, 47, 53, and 71, 18 moves across 28 steps—selected by out-of-tree search with no optimality theorem) reduce structurally to elevation-only terrain checks through a memoized form proved equal to executed `Host.fbm`; each listed target lies within three tiles of one of those walks (`tileTrace`), and those tables break if the generator, persistent draw, world step, or terrain changes. Beside this premise, `MemoryBounded`, `LearnsOnArrival`, and the three update-report clauses of `KeepsDiscipline` were historically proved for frozen-v0 visits rungs over no-planning constructions (formerly *executedVisitsRung_step_discipline*, *kernelQuotient_visits_memory_bounded*, *kernelQuotientVisitsRung_learnsOnArrival*, *kernelQuotientVisitsRung_learnsEveryStep*, *kernelQuotientVisitsRung_plansEveryStep_of_noPlan*, *kernelQuotientVisitsRung_neverResets*); `ExecutedRetainsOn`, `AdmitsBut`, `AdmitsOnce`, `WorkBounded`, and `resumesWhereStopped` stay open. | `rung_actions`, `rungRows`, `rungWalks`, `walks_listed`, `walks_traced`, `found_listed`, `rung_finds` |
| The rung's visit length | On a primitive controller's cold run over frames of the rung's size, a slot a step laid, followed by at most six more steps, has a weight that a reward of one at the next step moves. In a member's visits the reward word is the word one after a step that meets the target and the zero word after every other step and at each visit's start, so a member's first reward arrives with the percept after the first step that meets its target, at most seven decisions after its visit's first. | `rung_reach`, `reward_word_step`, `start_reward`, `step_reward` |
| A first reward's credit | [While the agent's clock is at most the tester's maturity threshold](../lean/AcornRung1Archive/CurrentFirstCredit.lean), 1000 steps for the declared tester, no unit of the feature bank is eligible for replacement and the tester writes no learner. For a profile with no hierarchy under per-step credit, at the default step order, one agent step is then one controller step. For such a profile under the discounted criterion, from cold initialization, with every step up to and including the one that learns the reward inside that threshold, over frames of at most 1999 slots: when every reward word is the zero word until one that is the word one, then right after the step that learns it every slot of a frame of at most 1900 slots laid at most 81 steps before holds, in the row of the action taken on that frame, a weight of at least a word that bounds from below the trace a step lays (`lowChain`), decayed once for each step between. [On the rung](../lean/AcornRung1Archive/CurrentConcealedTargetRungCredit.lean), at a member's first success within the rung's agent's first 1000 decisions, that word is above the tie window, the margin within which the greedy choice treats two values as tied, on every slot the visit's start frame holds; the 102 members the agent is proved to find each have such a first success. | `young_ineligible`, `idle_test`, `young_step`, `reward_weight_reads`, `recent_credited`, `lowChain_above_tie`, `loop_quiet`, `loop_recent`, `loop_paid`, `loop_first_credit`, `FirstSuccess`, `rung_first_rewards`, `rung_credit`, `rung_first_credit`, `rung_found_credit` |
| The first decision after a first reward | [From a controller whose rewards have all been zero](../lean/AcornRung1Archive/CurrentFirstChoice.lean), a step at reward one writes into every row's weight on every slot the trace the row held there (the reward step's own frame and action do not enter the weight write because its second loop writes no weight), so each action's value at a frame of at most 1999 slots is its row's trace total on the frame, and the frozen policy has the near-maximum candidates of those totals. Take a profile with no hierarchy under per-step credit, the declared rate and the discounted criterion, at the default step order, from an agent state whose learners are at rest and whose primitive controller has seen only zero rewards, before a unit of the feature bank matures and over frames of at most 1999 slots. When every reward word is the zero word until one that is the word one, the action at the next time is one decision of primitive control, from the explorer's state after the decisions up to and including the one on the rewarded percept, over the policy of those totals at the frame the decision reads. At a frame that shares a slot with a frame of at most 1900 slots laid at most nine steps before the reward, the value of that step's action is above the tie window right after the reward step. From a controller that held no trace when the run began, at such a frame: an action that the 119 steps before the reward took on no frame holding a slot of this one is no candidate, and where every one of those steps whose frame holds such a slot took one action, it is the one candidate. [On the rung](../lean/AcornRung1Archive/CurrentConcealedTargetRungChoice.lean), at a member's first success within the agent's first 1000 decisions, the next action is that decision, and the value of the visit's first action is above the tie window at the frame laid there and at the frame the next decision reads; after a first success on a visit's last step the next decision is the next visit's first. Counting decisions from time zero, at each time from 39 to 576 the explorer has taken every action at one of the 119 times before. | `reward_writes_traces`, `traceTotal`, `reward_values`, `tracePolicy`, `reward_candidates`, `first_reward_weights`, `first_choice`, `first_choice_greedy`, `shared_total`, `shared_value`, `unlaid_excluded`, `sole_candidate`, `zero_excluded`, `lone_candidate`, `best_bounds`, `greedy_candidate`, `rung_weights`, `rung_start_value`, `rung_choice`, `rung_first_choice`, `rung_found_choice`, `rung_next_value`, `rung_taken` |
| Trace totals of rows taken once | [From a controller whose rewards have all been zero](../lean/AcornRung1Archive/CurrentTraceCounts.lean), a reward-free step at a row that holds no trace, on a frame of at most 1999 slots, leaves on each slot of the frame in that row the stored step size, the word a step lays where the row's traces on the frame sum to zero, and no trace elsewhere. Each later reward-free step with another action multiplies those traces by the trace decay, the factor every step applies to every trace, and removes none of them, for at least eighty steps. So the trace total of a row taken once, on a frame of at most 1999 slots, reads the sum, added one copy at a time, of as many copies of one word as the frame holds slots of the laid frame (`shared`, `shared_le`, `shared_self`: because `SwiftTd.ActiveSet.nodup` lists each slot once, `shared` counts the two frames' common slots). Take a profile with no hierarchy under per-step credit and the discounted criterion, from an agent state whose learners are at rest and whose primitive controller holds no trace, before a unit of the feature bank matures and over frames of at most 1999 slots. In a kernel run whose reward words are zero words, it holds at every time of an action the run took once at most 81 steps earlier, and at no other time from 119 steps before that one on. Where the actions are pairwise different up to a time at most 80, it holds of every action taken, and an action not taken has a zero total (`loop_totals`). In Lean's model of binary32 arithmetic, multiplying two finite operands with a finite result differs from their exact product by at most `2^(-24)` of its magnitude plus `2^(-150)` (`binary32_mul_relative`, from `binary32_mul_roundNearestEven`); Lean's kernel, its binary32 arithmetic model, and the agreement of native binary32 operations with that model on finite operands remain trusted (as for every proof of executed words in this library), while the theorem in `AcornContractsVerif.CurrentRounding` that the model's product is the exact product rounded once is kernel-checked directly over Lean core's floating-point model and adds nothing to the trusted base. Under the discounted criterion the trace decay is `0x3f641893` and reads `14948499 · 2^(-24)` (`decay_word`, `decay_value`), the pruning threshold reads `9007202 · 2^(-54)` (`prune_value`), and the step size decayed a number of times, as the agent multiplies it, lies between the step size times 0.89099 raised to that number and the step size times 0.89101 raised to that number, for up to 81 steps (`fresh_step`, `fresh_ratio`, `fresh_bounds`, `fresh_word`); these are bounds, and only the step size and its first decay are given as exact words. For two finite nonnegative words of at most `2^(-14)` and two counts of at most 1999: where the first count times its word exceeds the second count times its word by more than the tie window and `2^(-28)` for each copy of either sum and once more (`Leads`), the sum of the first, less the tie window, is above the sum of the second (`counted_lead`, `repeatSum_one`). The proof bounds each executed sum within `2^(-28)` of the exact multiple for each copy and evaluates neither. So in such a run, at a frame of at most 1999 slots, an action whose fresh traces, counted once for each slot the frame holds of the frame the action was taken on, lead in that sense those of every other action taken, each with its own count and its own age, and lead a count of zero, is the one near-maximum candidate (`margin_candidate`, `leading_candidate`); where the next reward word is the word one, the controller's own policy right after the step that learns it has that candidate at such a frame (`paid_candidates`). Two cases are proved from the stored numbers. The last action taken is the one candidate at a frame holding a slot of the last frame laid and more slots of it than 0.892 (`223/250`) of what it holds of each earlier frame (`share_counts`, `recent_leads`, `recent_candidate`); so at a frame holding at least as many slots of it as of each earlier frame (`last_candidate`), and at a frame holding more than 0.892 of its own slots of it (`overlap_candidate`). And an action taken at most 14 steps before the last one is the one candidate at the frame it was taken on, where that frame holds a slot and each frame laid a number of steps later holds at most 0.89 raised to that number of its slots but one (`fresh_fourteen`, `own_alone`, `earlier_leads`, `later_leads`, `own_candidate`); nothing is assumed of the frames laid earlier. With zero slack at the 0.89 share the margin can fail: comparing exact multiples (without evaluating the two ordered sums), nine step sizes decayed once exceed eight step sizes by less than the tie window even though eight is less than 0.89 of nine (`slack_needed`); this shows zero slack can fail at the 0.89 share, not that a full slot is minimal. And past 14 steps `own_candidate` does not extend without a condition on the earlier frames: as a statement of policy values alone (without claiming an executed run lays such frames), for each age *a* from 15 to 80, in any policy of finite values none of which is above one step size decayed *a* times, an action whose value reads one step size decayed *a* + 1 times is a near-maximum candidate as well (`stale_candidate`; note that `loop_totals` covers last ≤ 80, so placing both an age-80 and an age-81 trace in an executed history would require last ≥ 81, outside `loop_totals`). Under the declared rate at the default step order, when the next reward word is the word one, the action after the step that learns it is the action whose counted traces lead at the frame that decision reads, where the explorer holds no committed run with a step left and begins none (`first_choice_leading`, `first_choice_recent`, `first_choice_last`). Nothing here proves anything of a row whose action was taken more than once before the reward, counts the slots two frames share (each condition on the counts is a hypothesis), names a candidate where no action's counted traces lead every other's by the margin, gives exact words for fresh traces above age one or ordered sums, or covers later decisions, exploratory runs beginning after the reward, first rewards after a unit of the feature bank matures (1000 decisions under the declared tester), or the differential criterion. [On the rung](../lean/AcornRung1Archive/CurrentConcealedTargetRungChoice.lean) a step on an action that names no direction leaves the body where it is, and of the explorer's first seven actions only the second and the third name one, so a first success on the first visit is at its second or third step; the explorer's first three actions are pairwise different, and at the times three and four it holds no committed run with a step left and begins none. So after such a success the agent's first action after the step that learns the reward is the action that met the target, where the frame that decision reads holds at least as many slots of that action's frame as of each earlier one. | `freshChain`, `Fresh`, `quiet_step_row`, `fresh_laid`, `fresh_after`, `fresh_total`, `fresh_word`, `loop_silent`, `loop_fresh`, `loop_totals`, `binary32_sub_finite_strict_error`, `repeatSum_near`, `repeatSum_one`, `binary32_mul_relative`, `decay_word`, `decay_value`, `prune_value`, `fresh_step`, `fresh_ratio`, `fresh_bounds`, `Leads`, `counted_lead`, `margin_candidate`, `shared`, `shared_le`, `shared_self`, `paid_candidates`, `leading_candidate`, `first_choice_leading`, `share_counts`, `recent_leads`, `fresh_lead`, `counted_candidate`, `recent_candidate`, `overlap_candidate`, `last_candidate`, `first_choice_recent`, `first_choice_last`, `fresh_fourteen`, `own_alone`, `later_leads`, `earlier_leads`, `own_candidate`, `slack_needed`, `stale_candidate`, `step_stays`, `visits_goal`, `rung_first_visit`, `rung_early_distinct`, `rung_calm`, `rung_early_repeat` |
| The visit after a first rewarded one, at a door and at a lock | [Two worlds of the agent's interface](../lean/AcornRung1Archive/CurrentOnePlace.lean), neither the host's world. A door is a place of one step that shows `paid` after the step when the action was its key; a lock is a place of two steps that shows `paid` after them when the two actions were its first and its second, in order. Take an agent state `agent` that meets `Quiet agent.control` (both controllers at rest, every option at rest, Demon 0 at rest under learned subtasks, and every reward word the state owes inert) and `CtrlQuiet .discounted (controlOf agent) []` (its primitive controller against the empty history: zero shared lags, no pending restart, and every row quiet), under a profile with no hierarchy, per-step credit and the declared rate, at the discounted criterion, with its clock plus one below the tester's maturity at the door and plus two below it at the lock, laying frames of at most 1999 slots at the deciding times (times 0 and 2 at the door; times 0, 1, and 3 at the lock, dropping any bound on the rewarded step's frame), with the explorer of that state, advanced by two decisions at the door and by three at the lock, holding no committed run with a step left and beginning none. That is a condition on one action, the action at the time two at the door and at the time three at the lock. The door's first percept and the lock's first two carry zero reward words, and `paid` a reward word of one. At a door its first action opens, where the frames laid at the times zero and two share a slot, its action at the time two is the key and the percept at the time three is `paid`. At a lock its first two actions open, those actions being different, where the frames laid at the times one and three share a slot and every slot that the frame laid at the time three holds of the frame laid at the time zero is a slot of the frame laid at the time one, its action at the time three is the lock's second action and the percept at the time five is the lock's second percept, whose reward word is zero. Of two steps on percepts with the same symbols, at states with the same bank and the same stored predictions, where the second percept carries every word of the first, the second lays every slot the first lays (`choose_nested`). That full containment is the sufficient condition `rung_lock` uses for the lock's second premise on slots; `lock_departs` does not require it. The first rung's cold agent, the state `(rungConstruction planning).initial.agent`, meets both sets of hypotheses at the door and the lock of its explorer's first two actions, for unrewarded percepts of at most 174 words (no word-count bound is required on `paid` by `rung_door` or `rung_lock`) of which the first carries a word and the lock's second carries every word of the first and the same symbols, and such percepts exist over the grid interface (`places_exist`). Conversely, [on separated lock frames](../lean/AcornRung1Archive/CurrentNextVisit.lean), when all five frames 0–4 fit within 1999 slots, `agent.clock.toNat + 4 ≤ config.tester.maturity`, the first three actions at times 0, 1, and 2 are pairwise distinct, the decisions at times 3 and 4 are calm (`afterLoneGreedy`, `lock_calm4`), and five slot-overlap bounds keep the frames separated (`1 ≤ shared(frame 3, frame 0)`, `100 * shared(frame 3, frame 1) ≤ 89 * (shared(frame 3, frame 0) - 1)`, `1 ≤ shared(frame 4, frame 1)`, `shared(frame 4, frame 0) ≤ shared(frame 4, frame 1)`, and the frame-4/frame-2 bound `shared(frame 4, frame 2) ≤ 10 * shared(frame 4, frame 1)`), `lock_keeps` proves that the agent takes the first action at time 3, takes the second action at time 4, and receives `paid` again at time 5 (`rung_lock_keeps` for every planning selection of the first rung's cold agent when all three percepts `shown`, `later`, and `paid` have at most 174 words, `shown.frame.symbols = later.frame.symbols`, and their tiled word-slot lists meet the corresponding separation and size inequalities, with concrete distinct grid-interface percepts exhibited by `distinct_places_exist`). Nothing here covers a deciding action taken while an exploratory run is served or begun, the host's world with deer and food, lock visits after the second, or post-reward later decisions on the rung's world. | `choose_nested`, `door`, `door_again`, `lock`, `lock_departs`, `door_calm`, `rung_door`, `rung_lock`, `places_exist`, `afterLoneGreedy`, `lock_calm4`, `lock_keeps`, `rung_lock_keeps`, `distinct_places_exist` |
| Post-reward multi-step acquisition | [Composable post-reward envelopes](../lean/AcornRung1Archive/CurrentMultiStep.lean) built over [pointwise learner-step and swap-remove order-invariance bounds](../lean/AcornRung1Archive/CurrentLearnerStep.lean) preserve weight and trace invariants across arbitrary admissible post-reward step sequences with nonzero TD errors (`ctrlInEnv_fold`, `agent_postReward_env`) and select the lone leading action under calm post-reward decisions (`agent_action_of_margin`), instantiated by two cold-start witnesses outside the first rung's seed-1 agent: a second post-reward decision on the unpopulated grid world at seed 64 (`unpopulated_grid_postReward_witness`) and multi-visit, multi-reward acquisition with strict weight compounding across visits 2 and 3 at a door over a 2-action, 1-unit door interface (`doorWitnessInterface`, `doorWitnessConfig`) rather than `Grid.interface` (`door_multiVisit_witness`). Nothing here covers a deciding action taken while an exploratory run is served or begun, the host's world with deer and food, or post-reward later decisions on the first rung (seed 1). | `ctrlInEnv_fold`, `agent_postReward_env`, `agent_action_of_margin`, `unpopulated_grid_postReward_witness`, `doorWitnessInterface`, `doorWitnessConfig`, `door_multiVisit_witness` |
| Single added state feature | [For the executed standard agent](../lean/AcornRung1Archive/CurrentStateFeatureUse.lean), two complementary theorems settle whether the learners can make quick use of one added state feature ([#296](https://github.com/rbeauchamp/acorn/issues/296)). On the obstruction side, when a two-step lock's base frames are nested with zero cumulants and enough shared slots, adding one state slot (or one state word across 8 tilings) cannot change the executed agent's first decision after the first reward (`single_slot_obstruction`, `rung_lock_single_slot_obstruction`, `rung_lock_single_word_obstruction`). On the refutation side, for every planning selection and symbol patch there exist grid-interface lock percepts where a 1-bit experience-driven state slot or state word outside the base frames acquires a weight above the tie window from the first reward and causally flips the executed agent's action at time 3 away from both the base agent and the explorer (`single_slot_refutation`, `single_word_refutation`). This settles one added state feature without establishing that a specific learned-state mechanism meets [#295](https://github.com/rbeauchamp/acorn/issues/295)'s seven statements. | `single_slot_obstruction`, `rung_lock_single_slot_obstruction`, `rung_lock_single_word_obstruction`, `single_slot_refutation`, `single_word_refutation` |
| The first action after a first success at the first visit's second step | [A step's frame](../lean/AcornRung1Archive/CurrentFrameSlots.lean), the feature slots its percept turns on, is decided by the words and the symbols of its percept's frame, by the feature bank and by the predictions the agent stored on the step before. [Before a unit of the bank matures](../lean/AcornRung1Archive/CurrentFirstCredit.lean), a step of a profile with no hierarchy at the default step order keeps the bank, and the first step of a cold agent of a learning profile stores the predictions it started with, because a fresh prediction demon predicts zero. So a cold agent of a profile with no hierarchy, under a tester whose maturity threshold is positive, lays at the time one the frame it laid at the time zero, in every world of its interface where the two percepts' frames carry the same words and symbols. [On the rung](../lean/AcornRung1Archive/CurrentConcealedTargetRungFirstVisit.lean) the agent's first action is to craft an axe. It leaves the body where it stood with what it held, harvests no tile, and leaves the body's energy as the observation shows it, in hundreds up to ten, so the host shows after it the observation it showed at the start; no tile's terrain is evaluated for this. In every member's visits the frames laid at the times zero and one are therefore one frame (`loop_frame_kept`, `rung_frame_kept`, and `rung_frame_counts` keep time indices as variables with equality hypotheses so Lean's elaborator does not unfold a closed run at literal times). That proves, for a first success at the first visit's second step, the comparison of shared slots that `rung_early_repeat`, in the row on trace totals of rows taken once, leaves as a hypothesis. The kernel evaluates the first two world steps of the first visit (`first_walk`, plus one for `craft_keeps`, whose rebuild cost is recorded in [roadmap](roadmap.md)): the craft leaves the body on the tile (32, 32) and the step south takes it to (32, 33). A member has its first success at that second step exactly when its target is within three tiles of (32, 33), and exactly seven members do, with the targets of row 36 from column 29 to column 35. After each of them the agent's action at the time three, the first after the step that learns the reward, is the step south again, and it is not its explorer's action at that time, which is to eat. | `choose_features_congr`, `observe_congr`, `young_bank`, `initial_bank_predictions`, `cold_step_predictions`, `loop_frame_kept`, `craft_keeps`, `first_step_sensed`, `rung_frame_kept`, `rung_frame_counts`, `second_step_repeat`, `first_walk`, `second_step_iff`, `rungSecondStep`, `second_step_tiles`, `second_step_listed`, `second_step_codes`, `second_step_south`, `second_step_repeats` |

What these theorems do not establish:

- **That the executed agent learns to solve a member again.** `executed_mission` has premises
  that no theorem proves: that the agent solves again what it has solved on the visits a
  predicate admits, the two counts of those visits, and three of the four premises of contract 3.
  The fourth, on memory, is proved for the executed agent itself, and so is finding on the first
  rung, which is reduced to the agent's exploration before any reward and evaluates no
  learner. `rung_credit` bounds the weights a first reward writes on one frame, right after the
  step that learns it, and says nothing of an action the agent takes afterwards.
  Retention is not asked of every later visit: the agent as built explores at a constant rate,
  so where an exploring run can make a visit miss, it does not solve a member on every later
  visit (argued in the
  [mission contract](mission-contract.md#the-mission-theorem-and-its-ladder)). The owner
  decided on 2026-11-17 that retention is asked visit by visit
  ([#248](https://github.com/rbeauchamp/acorn/issues/248)): on the first rung, of the visits on
  which the executed step reports no exploration (`ExecutedCalm`), with the two counts of
  those visits as premises of their own.
- **A statement for an agent that explores with random draws.** `visits_mission_allBut` counts
  the agents of a finite family. For a profile with no hierarchy under the declared rate, the
  agent's draws are modelled up to a first reward (`Explorer`), at the first decision after it
  (`first_choice`), at the second decision after it following a calm lone-candidate greedy step
  (`afterLoneGreedy`, `lock_calm4`), and across calm post-reward lone-candidate greedy decisions
  (`agent_action_of_margin`); no theorem yet models general post-reward exploratory runs or
  multi-candidate tie draws across visits. The first rung's statement is of one seed and needs
  no family: its finding is proved, and its two counts of the visits on which the agent explores
  at no decision (`AdmitsBut`, `AdmitsOnce`) remain open.
- **Which members the first rung must count.** `rung_finds` lists 102 that the executed agent
  finds; the rung's theorem takes the counted members as a parameter, and retention is asked of
  every member the agent has solved.
- **That a run of the host is a run of the first rung's world.** The rung's world holds no deer
  and no food and starts at the box's center. The native entry `acorn-core visits` builds the
  standard configuration, with its deer and food, and starts where its spawn search ends. At
  seed 1 and side 64 that start was the box's center when Lean's interpreter evaluated it
  (observed; the [roadmap](roadmap.md#the-rungs-constants) records the run), so the two worlds
  share their start and their terrain and differ by the host's deer. No theorem says so.
- **That the agent's greedy choice follows a first reward.** `rung_credit` says that the
  reward's credit is written on each slot of the visit's start frame, above the tie window,
  right after the step that learns it, for a first success within the agent's first 1000
  decisions. Except for a first success on the visit's last step, it does not say that the
  weight is still there when the next visit starts; and it does not say that the greedy choice
  there is the action it was written for. `rung_next_value` says that at the agent's next
  decision the value of that action is above the tie window at the frame the decision reads,
  and not that it is the largest value there; that decision is the next visit's first only
  after a success on the visit's last step. `rung_choice` says what the first decision after
  the reward reads, the totals of the traces the agent's rows held when the step that learns
  the reward began, and not which action it takes. `rung_early_repeat` names the action for a
  first success on the first visit, under a hypothesis on the slots the frames share.
  `second_step_repeats` proves that hypothesis for the seven members first met at the first
  visit's second step: the agent's next action is the step south that met the target. For a
  member first met at the third step, and for every later first success, no theorem names the
  action. On the rung's world (the first rung at seed 1), nothing is proved of a later decision,
  so nothing of whether one action is repeated there (outside the rung's world,
  `CurrentNextVisit` proves a second post-reward decision and retention through time 5 at
  separated two-step lock frames, and outside the first rung's seed-1 agent, `CurrentMultiStep`
  proves later post-reward decisions on the seed-64 unpopulated grid and across visits at a
  2-action door).
- **That a class of a longer visit, or of a world with deer and food, is big, or that its
  frames are within the sizes the credit horizon assumes.** Of a world with deer and food only
  the bound by the 381 words the grid adapter emits at most is proved (`frame_slots`,
  `Grid.sensorWords_length`): 3648 slots under the standard feature configuration (a smaller
  7-step host-world estimate at side 64 with at most 8 deer and no food due at times 1–7
  would give 147 words and 1,776 slots, *argued* and not proved).
- **Anything about saving or resuming the first rung's agent.** Its profile is the primitive
  one, which the host neither saves nor loads (`save_refuses`, `unresumable_unloaded`), so
  exact resumption says nothing of it.
- **Whole-rung report truthfulness inside `executed_mission`.** The reports are parameters for
  the executed v0 agent and a declaration for the retracing agent; on frozen v0,
  retired *AcornVerif.CurrentDiscipline* (closed [#271](https://github.com/rbeauchamp/acorn/issues/271))
  historically constructed the decision-read quotient agent (*kernelQuotientAgent*,
  *kernelQuotientAgent_actsAsExecuted*; [#249](https://github.com/rbeauchamp/acorn/issues/249)),
  and Step 5 of [#215](https://github.com/rbeauchamp/acorn/issues/215) is now discharged on
  executing `Acorn.V2.Agent.v2WireFactory` by
  `AcornVerif.Intent.Implementations.oneStreamImplementation`
  ([mission contract](mission-contract.md#the-mission-contract)).
- **That a host runs a rung's run.** A rung's run is contract 1's faithful run by how it is
  built. [Runs of visits](#runs-of-visits-in-the-host) relates the host's loop of visits to
  the kernel's world in visits, with the same learners; no theorem ties the native entry
  `acorn-core visits` to that loop.
- **That the plain sum of a visit's rewards orders two agents otherwise than the members they
  solve do.** `rewards_sum` shows that the sum counts the steps at which the goal is met; no
  pair of agents is exhibited.

### Runs of visits in the host

[The loop of visits](../lean/Acorn/Host/Visits.lean) (proved against the kernel in [visit proofs](../lean/AcornRung1Archive/CurrentVisits.lean), reading the native loop on the world token through `Host.returned_bind`, `Host.returned_lazyPure`, and `Host.returned_pure`) sits beside the attempt loop, which it
does not change, and no campaign calls it. A run holds one start (`Host.VisitStart`), a host
world with its goal installed and a raw step result, and repeats one decision
(`Host.VisitRun.decide`): observe the world and have the agent take its whole step on that
observation and the carried result. While the step count is below the cap, the world takes
the action, the new world and raw result are kept, the reward is recorded in the agent's
accounting and the count goes up; a step that meets the goal changes nothing except that the
run notes the visit met it. When the count equals the cap, the world does not receive the
action, the agent's step still happens on the percept carrying the last step's result, the
run records the visit in the agent's accounting, appends to its report whether any step of
the visit met the goal, and returns to the held start's world, carried result and a count of
zero, keeping the agent. A refused observation or step ends the run in that refusal. One
visit is cap steps of the world and cap + 1 decisions.

The first percept of every visit carries the start's result. A result kept across the restart
would carry what an earlier visit found: an experience-free agent reading it could solve more members
on a later visit than the covering bound (argued). The last step's result reaches the agent
at the visit's last decision, so nothing is dropped. At every step order the loop evaluates
the agent's whole step before the world's transition. The grid world waits, so one pass gives
the same values at both positions (`DecisionInput.chooseOwned_release`); at `plan-after-act`
and `act-then-learn` the values are those of the order, and the timing is not the external
order it names. The loop produces no reported durations.

| Property | What is proved | Theorems |
|---|---|---|
| The kernel's agent of a step order | The executed agent's whole step at a step order is a kernel agent, and at the default order it is the executed agent the kernel's bounds are stated for. | `orderedAgent`, `orderedAgent_default` |
| Every decision is the kernel's | For every value of the construction type, whether or not `AgentConstruction.admit` built it, at every step order, from every state of it, for every host world configuration, goal, cap and start: after any number of decisions a run reached, the kernel's world in visits of that cap, from the start's world and carried result, holds exactly the run's world, carried result and step count; the kernel's memory and the run's agent have the same learners, which are all of the temporal state except the lifetime observations; and if the next decision observes successfully, its action is the host action decoding the kernel's action at that time, whether the world takes it, refuses it or does not receive it. A refused observation produces no action, and nothing is said of one. | `executed_visits_closed_loop`, `visits_simulation`, `construction_simulates` |
| The comparator, through the same loop | The uniform-random comparator's callbacks are simulated by its kernel agent, whose memory is the one stream. | `comparator_simulates` |
| What a run reports | On a member of the class of concealed targets, where the start installs the member's target in its host world with its carried result, the run has completed one visit for every cap + 1 decisions, rounded down, and reports a completed visit solved exactly when `Kernel.SolvesOnVisit` holds of the kernel's agent on that member and visit. | `executed_visits_solved`, `visits_solved` |
| The native loop computes the fold | If `Host.runVisitDecisions` returns a value, from every world token: a refusal is the refusal of the next decision after some number of decisions below its budget; any other value holds the run after some number of decisions within its budget; a value that ended by running out of budget took the whole budget; a value that ended by a stop stands at the start of a visit, with the held world and carried result, a count of zero and no goal met. | `runVisitDecisions_complete`, `VisitsAgree` |
| The bounds on values the native loop returned | For one state of a construction and one visit index fixed for all members, the members whose native runs report that visit solved and every earlier visit unsolved number at most 49 + 7·cap. For one stream of the comparator and one visit index fixed for all members, the members whose native runs report that visit solved number at most 49 + 7·cap. Nothing bounds the members solved first at a visit each chooses for itself, because a learner that solves more with experience is what the mission wants. | `executed_runs_first_success`, `comparator_runs_need` |
| A crash | Take a run at a visit's boundary, bytes a save of its agent wrote, and the state a later process resumes from those bytes. From a visit's first state, the resumed agent's kernel run has the states, the actions and the learners of the original kernel run from that boundary, at every later time. So the visit a crash interrupted runs again exactly and no learning is lost. | `visits_resumed` |

What these theorems do not establish:

- **That the loop returns.** A crash is a loop that did not return, and `runVisitDecisions_complete` says nothing of one. The loop writes a checkpoint only at a visit's boundary, so a crash leaves the last completed save or none. That a completed save survives the crash and a partial one leaves the old file is assumed of the store: [checkpoints](#checkpoints) and [checkpoint admission](verification.md#checkpoint-admission) state what `Store.save` establishes on each platform, and where a sync stops at the drive a power loss can lose this save and the image it replaced.
- **That the bytes a process loads are this run's.** `visits_resumed` takes bytes a save of
  this run's agent wrote; a checkpoint file is not authenticated. It fixes one start and one
  cap, which the checkpoint does not hold, so that a later process was given the same ones is
  assumed.
- **The rest of the agent, or the host's state, after a resume.** Resuming starts a new
  session, so the evaluator's session statistics and pending records restart. The host's
  report, action fingerprint and checkpoint schedule are not saved, so a resumed loop's report
  starts again. The theorem does not say which visit a process resumed at.
- **That the native entry runs the loop as stated.** No theorem ties `acorn-core visits` to
  the loop; that it starts the loop from the admitted world and target rests on reading it.
- **That a world without admission never refuses, or that an agent learns or solves anything.**
  The visit-loop theorems quantify over arbitrary `WorldConfig` values and track runs accepted so
  far (every bound is an upper bound); for admitted configurations,
  `admitted_config_reachable_nonrefusal` guarantees every reachable state accepts `World.observe`
  and `World.step`.
- **A choice of constants, or a run.** Which window, cap and number of visits a study uses is
  that study's choice, and logs beyond each visit's outcome are not part of this loop. A save
  made inside a visit is not covered, since the loop makes none.

`acorn-core visits` runs one member per run, since the contract compares separate runs of one
agent from one initial memory. It admits its arguments before it builds a world or an agent.
It requires `--research-profile`, `--visits`, a positive number of visits, and `--target-x`
and `--target-y`, the target's coordinates. It takes `--seed` and `--side` for the world,
`--steps` as the cap, and `--step-order`, `--planning`, `--checkpoint` and
`--checkpoint-every`, whose schedule counts visits, with the demo's meanings, except that
`--step-order` selects the agent's step and not the loop. The criterion is always discounted.
`--comparator` runs `Host.comparatorCallbacks` from `baselineStream` instead of the agent, and
refuses `--step-order`, `--planning` and both checkpoint options.
Its start is `Host.VisitStart.install` of the world `World.initial` admits, with the same
empty result a campaign starts from. It refuses a target whose goal box holds the body
(`Host.targetHoldsBody`, which `targetHoldsBody_iff` shows is that condition) before constructing an
agent, since such a target is no member of the class. Its budget is `Host.visitDecisions`. It reads no stop
request. It prints each visit's row in the fields of the demo's outcome rows, with the visit's
index as the attempt, and, when the loop returns, the run's report as one flag per visit.

### Attempts of a campaign in the kernel

[The attempt loop's link to the kernel](../lean/AcornRung1Archive/CurrentHostLoop.lean) is proved for
one attempt at a time, each in its own kernel loop: the grid world from that attempt's world and
carried result, with the agent of the construction's step order from that attempt's agent. An
accepted pass (`Host.Attempt.Reaches`) is one where the attempt has not finished, the host
observes, the agent takes its whole step and the world accepts the action.

| Property | What is proved | Theorems |
|---|---|---|
| The accepted passes of an attempt | For every value of the construction type, whether or not `AgentConstruction.admit` built it, at every step order, for every host world configuration, goal, cap and attempt in whatever state it stands: after any number of accepted passes, the kernel's closed loop holds the later world and carried result, the kernel's memory and the later agent have the same learners, and the last action is the host action decoding the kernel's action at the preceding time. | `attempt_closed_loop`, `attempt_simulation` |
| Each action, not only the last | At every pass of such a run, the attempt that pass recorded lies on the run, the kernel's closed loop holds its world and carried result, its agent has the kernel memory's learners, and its action decodes the kernel's at that time. The passes from an attempt are a function of it. | `attempt_each_action`, `reaches_split`, `reaches_unique` |
| What a completed attempt ran | A value the fold returns without a refusal is the close of an attempt it reaches in accepted passes within the fuel. That close keeps the world, the carried result and the action fingerprint, and writes the attempt's accounting to the agent, which keeps its learners. | `complete_reaches`, `close_run` |
| What a campaign boundary ran | For every construction, curriculum, plan, observer, stop reader, progress record and world token: when `Host.campaignStep` returns a next progress, the progress it took held a cursor, the attempt it started reaches, in accepted passes within the plan's step cap, an attempt whose close returns the next run state, and the facts above hold of that executed attempt, ending at the next run state's world, carried result and learners. | `campaignStep_closed_loop`, `campaignStep_reaches` |

What these theorems do not establish:

- **That a campaign is one kernel loop.** It is not: `Host.Attempt.start` installs a goal
  between attempts, keeping the agent and the carried result. That changes the world outside the
  kernel world's transition, so each attempt has its own kernel loop, from its own agent.
- **The campaign join.** [Obligation 2](mission-contract.md#open-obligations), the campaign
  join, is not established here. The loop that repeats the boundary, `Host.runAdmittedCampaign`, iterates over
  an injected `Acorn.Host.Forever` capability (`Entry.Forever.unbounded` in `acorn-core`), and nothing here says that a campaign ends.
- **A boundary that returned no next progress.** A world's refusal has only
  `Attempt.complete_learned`, for a refused action, and a refused observation produces no action.
  An attempt whose steps overflow the outcome total ends the campaign with an error and is
  outside the statement too.
- **The whole memory.** Learners are related, not memories: the host's accounting writes the
  lifetime observations, and the kernel's memory does not receive them. The action fingerprint,
  the attempt's reward sum, the outcome row and the terminal frame are not related to the kernel,
  and the close's final observation reaches no decision.
- **That an agent learns or solves anything.** That compiled code computes these definitions is
  assumed, as for every executing definition.

### An embodied world: the Microduck

The first world after the grid world is a small biped, [Pollen Robotics](https://pollen-robotics.com/microduck/)' [Microduck](https://github.com/pollen-robotics/microduck).
Its simulator runs the control daemon and the client interface of the robot. That
interface was observed in one run of the simulator; the record of its commands,
skills and timing is in
[a comment of issue 95](https://github.com/rbeauchamp/acorn/issues/95#issuecomment-6046235895).
A client sends **intents**, never a joint command: a velocity, or a skill by name.
The daemon replaces a velocity by zero when it is 500 ms old, a skill runs for
0.5 to 2.8 s and is not interrupted, a command can be refused, and nothing waits
for the client. Seven parts of this world are built, as pure definitions:
[the action table](../packages/acorn-worlds/AcornWorlds/Microduck/Action.lean),
[the bridge's state](../packages/acorn-worlds/AcornWorlds/Microduck/Bridge.lean),
[what the body senses](../packages/acorn-worlds/AcornWorlds/Microduck/Sensing.lean), kept as bounded
integers through [a conversion from decimal text](../packages/acorn-worlds/AcornWorlds/Microduck/Decimal.lean)
with its reader of one JSON number,
[the readers of a line of the daemon and the line of each command](../packages/acorn-worlds/AcornWorlds/Microduck/Wire.lean),
as JSON,
[what a host holds between two events](../lean/Acorn/Host/Microduck/Session.lean) with
its transitions,
[the pure core of the host's loop](../lean/Acorn/Host/Microduck/Loop.lean),
and [the interface value with the frame of a reading](../lean/Acorn/Handcrafted/Microduck.lean).
[The transport](../lean/Acorn/Host/Microduck/Transport.lean) and
[the driver of the loop](../lean/Acorn/Host/Microduck/Driver.lean) make the executable
`microduck-host`, which runs the agent against the simulator's daemons
(built under closed [issue #95](https://github.com/rbeauchamp/acorn/issues/95);
open Microduck class formalization is tracked in
[#173](https://github.com/rbeauchamp/acorn/issues/173) and
[#236](https://github.com/rbeauchamp/acorn/issues/236)).

**The daemon's networks are the world's actuation interface.** Every intent is
executed by a network inside the daemon, which holds the only write handle to the
motors. This is not a departure from the
[learned-only binding](learned-only-binding.md). The action path of that binding ends
at an action of the declared interface, and what executes an action belongs to the
world, as the grid world's step function does. Acorn authors none of these networks.
What it authors is on its own side of the boundary: the finite table of intents,
which is the interface's action set, with the commands of each action, its declared
duration and the rule that keeps a velocity alive. The table has no count of cycles
for an action: `Action.next` computes the cycle of the next percept from the instant
of the release. The classification has three consequences, which limit every result
obtained in this world:

- a primitive action is a pretrained behaviour of up to three seconds;
- nothing below an intent is learned: gait, balance and each skill are the world's;
- a result is a result about control over intents, and says nothing about learning
  to walk.

The daemon and the interface are the same in the simulator and on a robot. The
networks need not be: the vendor's simulator script loads one walking network and
one standing network, and the record says a stock robot defaults to another.

**Ten actions.** Each has an intent: a velocity, a skill, or a posture. The magnitudes
are the ones that moved the body in the observed run, with the networks of the
simulator script; forward at 0.15 m/s and every backward command up to 0.3 m/s did
not. The durations are the observed lengths of the skills with a margin.

| Action | Intent | Declared duration |
|---|---|---|
| `still` | zero velocity | none |
| `forward` | 0.3 m/s forward | none |
| `turnLeft`, `turnRight` | 1.5 rad/s to the left, to the right | none |
| `kickLeft`, `kickRight` | the kick skills | 0.6 s |
| `sit`, `stand` | the posture: sitting, standing | 1.2 s |
| `roll` | the forward roll | 1.4 s |
| `pick` | the pick from the ground | 3.0 s |

**No percept falls inside a running skill.** The declared pace is an action cycle of
200 ms and a latency of one cycle. The cycle of the percept after an action is
computed from the instant the action is released at, whether that release was timely
or late: `Action.next` (`Bridge.next` for a bridge's state) is the first cycle that starts no earlier than the release
plus the action's declared duration and a transit allowance, and it is after the
action's own cycle. `Action.next_covers` states the first property with no
hypothesis on the release, and `Action.next_least` that no earlier cycle after the
action's own has it. With the pick of cycle 0 released late, at 1 s, the next percept
is of cycle 21, which starts at 4.2 s, after the 4.01 s at which the declared
duration and the allowance have passed. A fixed number of cycles from the action's
own percept would not do: counted from cycle 0 it can end inside the skill. A host
owes that it senses the next percept at that cycle and no earlier. Nothing in the
bridge's state refuses an earlier release.

**The commands.** `Command` is everything a bridge can send: enable the policy, one
of the table's four velocities, one of five skills. It is a closed finite type. It
has no constructor for cutting power, shutting down or rebooting, the enable command
takes no argument, so no value asks to disable the policy, and no value carries a
velocity outside the table (the daemon does not clamp a velocity). `Command.line` is
the line of JSON of one send of a command: a request with the method and the
parameters of the record, and an identifier that the caller gives for each send, so
that an answer names one send and not a kind of command. Each magnitude of a velocity
is a numeral of a table, proved to write the thousandths of the action table over a
thousand exactly (`spelling_twist`). A line is the text of a request value, and the
parser of this repository reads the text of every such value back as the value
(`parse_request`, a theorem about that parser on a family of texts), so for
every identifier and command it reads the line as the request, with exactly its
members and its parameters and no other (`Command.line_asked`); that a daemon reads
them so is not stated. The release of an action sends velocities and skills
only (`Action.commands_powered`), so the enable command is the bridge's own. Every
release sends a velocity first (`Action.commands_head`): a skill and a posture are
released with the zero velocity. The daemon exposes sitting and standing as one
toggle. `sit` and `stand` are two actions, and a release takes the posture of the
body as its caller states it: the toggle is sent exactly when the action asks for
the other posture (`Action.commands_toggle`).

**Keeping a velocity alive, for a bounded time.** A `Bridge` holds the record of the
last release (the action, the stated posture, the cycle of the action's percept and
the instant of the release) and the instant the action's velocity was last sent at.
A release gives a state that depends on no earlier state (`Bridge.release_state`).
The cycle of the next percept and the end of the hold are not stored: `Bridge.next`
and `Bridge.ends` are functions of the release record, so no state holds a next
cycle or an end that its release does not give, and `Bridge.next_covers` holds of
every state. The hold ends a declared number of cycles, the grace, after the
deadline of the next percept's action (`Bridge.ends_held`), so a next release that
meets its deadline is inside the hold (`Bridge.ends_covers`). `Bridge.tick` is one
reading of the clock between two releases: it sends the action's velocity again when
that velocity is not zero, the last send has reached the declared resend age and the
hold has not ended, and it changes nothing but the instant of the last send
(`Bridge.tick_keeps`). A zero velocity is not sent again, because the daemon's
expiry gives zero.

**A longer fault ends the held action on purpose.** The daemon's expiry is the
vendor's protection against a client that has stopped. A bridge that sent a velocity
again without end, for an agent that does not answer, would remove it, and a robot
that walks on while its agent hangs is the worse failure. So the hold is bounded,
and the deadline rule says what this world then does. The world declares a default,
the action that stands still (`Declared.rest`, `rest_declared`), and the force of a
bridge's state is its action with the end of the hold as its lapse (`Bridge.force`).
During a fault the action in force is the preceding action up to the end of its
hold, and the default from it (`Bridge.fault_named`). With forward released at 0 for
cycle 0 and the next release at 2 s, the next percept is of cycle 1, its deadline is
400 ms and the hold ends at 800 ms: the fault names forward from 400 ms and
standing still from 800 ms.

The bound is a time under one hypothesis, that the release is not before the start
of its percept's cycle:
`(pace.boundary origin bridge.index).nanoseconds ≤ bridge.released.nanoseconds`.
The hold then ends no later than the release plus the action's declared duration,
the transit allowance and `1 + latency + grace` cycles (`Bridge.ends_bounded`):
810 ms after the release of a velocity with the declared numbers. The hypothesis is
what a host owes: the state takes the cycle of the percept as an argument and does
not check it against the instant of the release.

What the bridge sends and what the deadline rule names agree after a release:

- at every instant after the instant of a release and before the end of its hold,
  the outcome of the step names the released action (`Bridge.release_named`), whose
  velocity is the first command of the release;
- over any list of readings, in any order, every command sent is the velocity of the
  action that the standing after the release names at that reading, and that
  velocity is not zero (`Bridge.ticks_named`, `Bridge.ticks_sent`);
- from the end of the hold that standing names the default and a tick sends nothing
  (`Bridge.tick_lapsed`);
- inside the hold, after a tick, the last send of a velocity that is not zero is
  younger than the resend age, and until the next reading it stays younger than the
  resend age plus the gap to that reading (`Bridge.tick_fresh`,
  `Bridge.release_fresh`, `Bridge.Fresh.age`).

At the instant of a release itself the two differ: the deadline rule counts an
action as in force after the instant it is released at, so the outcome still names
the preceding action there, and the bridge has sent the new velocity.

The force names what the bridge keeps in force and not what the body does. The last
send of a velocity can be just before the end of the hold. Under the assumptions
below the daemon receives it at most the transit allowance later and holds it for
its expiry, so it replaces the last velocity it received by zero less than the expiry
plus the transit allowance after the end of the hold: 510 ms with the declared
numbers.

The observed run saw more than the assumed expiry. The daemon checks the age of an
intent once per 20 ms control tick, so the replacement came 503 to 520 ms after the
last send, and the gait was back at standing 83 and 85 ms after the replacement. How
long the body moves after a lapse is UNKNOWN beyond those observations: it is a
property of the daemon's smoothing of a command and of the body, and no assumption
below states it.

The declared numbers are a resend age of 100 ms, a grace of two cycles and a transit
allowance of 10 ms, with an allowed gap of 50 ms between two readings of the clock.
The resend age, the gap and the transit sum to 160 ms, which is less than the
daemon's 500 ms (`keep_declared`). That these numbers keep a velocity in force rests
on assumptions that are proved nowhere:

- the daemon's expiry of 500 ms, and that it ages a velocity from its receipt;
- the receipt follows the reading of the clock a send is stamped with by at most the
  transit allowance;
- a reading of the clock at least every 50 ms, which needs a reader that runs while the agent's step computes. That depends on `microduck-host` (`Acorn.Host.Microduck.Driver`, described under "The driver and the transport" below, which schedules ticks on a 20 ms target `tickPeriod`, requests a 1 ms sleep via `IO.sleep 1` only when idle without guaranteeing the actual wake delay, and counts observed gaps above `Declared.gap` rather than guaranteeing the period) and on the operating system's scheduling;
- that the posture a caller states is the body's. A wrong one sends the toggle the
  wrong way;
- that the declared duration of an action covers what the body takes for it.

**What became of an action.** `Action.outcome` gives one of five outcomes from the
stated posture, the daemon's answer and whether the body showed the action:
`refused`, `unanswered` (the answer was not complete), `unexecuted` (accepted, and the
body did not show it), `unchanged` (accepted and shown, for a posture the body had, so
no skill was sent) and `executed`. The answer has three states: pending, accepted and
refused. A refusal, a pending answer and a missing execution are read first, so an
action that asks for the stated posture still reports them. `Action.Judged` is the specification, in
propositions about the two facts and about the commands the release sent, and
`Action.outcome_judged` states that the function gives an outcome exactly when the
specification holds of it. An outcome says that the daemon accepted the action exactly
for an accepted answer (`Action.outcome_accepted`); that is its registered decision
kind, and the five-case statement is registered beside it. `Bridge.outcome` reads the
posture that the state holds from the release, so the commands and the outcome of
one release read one posture (`Bridge.release_outcome`). A late release is not an
outcome: it is the fault of [the deadline rule](#the-time-a-world-declares). How
sensing shows an action is a declared table of policy labels, under "What a host
holds" below.

**What the body senses.** The daemons publish the state of the body at 50 Hz and an
8 by 8 grid of depths at about 14 Hz, on one monotonic clock of their own, and a
measured quantity is the decimal text of a JSON number. The record of both streams
from the observed run is in
[a second comment of issue 95](https://github.com/rbeauchamp/acorn/issues/95#issuecomment-6051119525).
A host keeps none of them as a float. A `Decimal` is a number as its text spells it:
a sign, the digits as one natural number and a power of ten, with an exponent of
any size. A `Scale` declares how a field is kept: a number of decimal places, a least
and a greatest value. `Decimal.fixed` converts by integer arithmetic.

**What the conversion computes** is stated over the rational value of the decimal,
in [the proof library](../lean/AcornVerif/Decimal.lean), with none of the
conversion's arithmetic. `value` is the digits times ten to the exponent, negated
for a minus sign. `Nearest x n` says that the integer `n` is within one half of `x`,
and that where it is exactly one half away `x` is the nearer to zero; at most one
integer is nearest (`Nearest.unique`). For every scale and every decimal, the result
is the integer nearest to the value times ten to the places of the scale, saturated
to the bounds of the scale (`fixed_nearest`). A height of 0.116 m is 116 in
thousandths, the residues `1e-323` and `7.38787616182396e-14`, which
[the record of the run's timing](https://github.com/rbeauchamp/acorn/issues/95#issuecomment-6046235895)
quotes, are zero, and an angle beyond 32.767 rad is 32,767. The result is a
`Scale.Word`, whose type holds the proof of its bounds.

**How it computes** with powers of ten that the scale and the length of the digits
bound. Write the shift for the exponent plus the places of the scale. The conversion is the direct rounding
followed by the saturation for every decimal (`Decimal.fixed_clamp`), and it decides
two cases by comparing integers:

- with no digits, or with the width of the digits plus the shift negative, the
  rounded magnitude is zero (`Decimal.magnitude_vanishes`);
- with digits and a shift of at least the width of the scale, which is the width of
  its larger bound, the rounded magnitude is at least ten to that width
  (`Decimal.magnitude_beyond`) and so beyond both bounds (`Scale.width_bound`): the
  result is the least value for a minus sign and the greatest without one;
- between the two it divides, and forms two powers of ten: one that multiplies the
  digits and one that divides. With `w` the width of the scale and `d` the width of
  the digits, the exponent of the first is below `w` and the exponent of the second
  is at most `d` (`Decimal.shift_between`), so the largest powers are ten to the
  `w - 1` in the numerator and ten to the `d` in the denominator.

The width of a natural number is the count of its octal digits, and one for zero: one
more than a third of its binary logarithm, rounded down. A number is less than ten to
its width, and the width is read from the binary length of the number, so neither
comparison divides the digits by ten. Ten decimal digits are about eleven octal digits.

What the conversion forms is therefore bounded by the scale and by the length of the
digits, and not by the size of the exponent: `1e401` saturates and `1e-401` is zero
with no power of ten formed. For thousandths in sixteen bits `w` is 5, so `1e1`
forms ten to the 4 and `1000000000e-13` forms ten to the 10.

Two scales are declared. `Declared.milli` keeps thousandths and saturates at plus and
minus 32,767. `Declared.range` keeps whole millimetres from 0 to 32,767. Each fits
sixteen bits (`Declared.milli_sixteen`, `Declared.range_sixteen`).

A `State` is one frame of the state stream: the angle of each of the fifteen joints
and, when the daemon reports them, their rates; the direction of gravity and the
turning rate in the frame of the trunk; the height of the trunk by the daemon's
odometry; the label of what drove the tick; the daemon's reports of a fall; the
servo gain, which can be null; and the names of what limited the daemon's commands.
A `Depth` is one frame of the depth stream: 64 zones, each a distance in millimetres
and the sensor's status byte. A field whose absence means that nothing was measured
is an `Option`, and absence is not a zero. A `Reading` pairs a state frame with a
depth frame, if there is one, and states the age of that depth frame: the time from
it to the state frame (`Reading.age_exact`), and zero when the depth frame is not the
older (`Reading.age_ahead`). The two frames are stamped on the daemons' clock, a
`Stamp`. It is a type apart from the `Instant` of a host's clock, because a host that
reaches the daemons from another machine reads another clock.

A reading has no depth frame before the first one arrives, or on a body with no depth sensor (vendor documentation notes that most Microduck bodies lack a depth sensor: [issue 70 comment](https://github.com/rbeauchamp/acorn/issues/70#issuecomment-5976760764); in the simulator, observed gains are `160` and `200`, while *Limits.not_finite*, absent joint rates, and `null` servo gain come from reading vendor source, and `Cell.status` is `5` for a valid return or `255` for nothing in range). In `AcornWorlds.Microduck.Sensing`, `joints` and `"velocities"` keep the 15-joint ordering (left leg yaw, roll, pitch, knee, ankle; neck pitch; head pitch, yaw, roll; mouth; right leg yaw, roll, pitch, knee, ankle), upright `"safety.gravity"` corresponds to `(0, 0, -1000)` in thousandths, and 14 daemon JSON fields are deliberately omitted from the retained frames (seconds timestamp beside `"t_ns"`, link/sensor poses, commanded joint positions, head command, quaternion orientation, motor currents, odometry horizontal `x`/`y` and heading, velocity echo, control-loop rate and overruns, two optional-feature objects, battery, and depth sequence number, second stamp, `rows`, and `"cols"`—though `"odom.position"`'s first two horizontal entries and a depth frame's `rows` and `"cols"` are still read and validated on wire admission below). The scales and the choice of fields are authored, and what a reading leaves out the frame of the interface cannot carry.

**Reading a number of the daemon's text.** The repository's JSON reader keeps the
spelling of a number, and scans it into a `Numeral`, the parts of the spelling: a
minus sign, the digits before the point, the digits after it and an exponent part.
There is one scanner. The parser uses it, and `Value.numeral` scans a kept spelling
again with it, so reading a number adds no second reader. A numeral is formed
(`Numeral.Formed`) when it has the form of a number in the JSON standard (RFC 8259,
section 6): the digits before the point are a single zero or digits with no leading
zero, a point has at least one digit after it, and an exponent mark and its optional
sign have at least one digit after them. Every scanned numeral is formed
(`Numeral.scan_formed`), the spelling of a formed numeral scans to that numeral
(`Numeral.scan_chars`), and a value has a numeral exactly when it is a number with
the spelling of that numeral (`Value.numeral_iff`). `Decimal.read` gives the decimal
of a JSON value: the sign, the digits before and after the point as one natural
number, and the exponent lowered by the count of the digits after the point. It reads
exactly the numbers whose spelling is that of a formed numeral (`Decimal.read_iff`),
so `1.` and `1e` have no decimal and negative zero has one. The proof library states
the number that a numeral writes without the reader's arithmetic: a digit by a table
of the ten digits, a run of digits by the place of each, the whole part plus the
fraction, times ten to the exponent. The decimal of a formed numeral has that value
(`ofNumeral_value`), and so the integer kept for a JSON value that is read is the
nearest to the number as the daemon wrote it, in the units of the scale, at a tie the
one farther from zero, saturated to the bounds of the scale (`read_nearest`). No
theorem states that every number of a parsed text has a numeral: it follows from
`parse_sound`, whose grammar spells each number of an accepted text as a
`Grammar.Number`, with `Grammar.number_iff` and `Value.numeral_iff`, by an induction
over the derivation that no theorem states.

**Reading a frame of the daemon.** `State.read` and `Depth.read` read the parameters
object of a state notification and of a depth notification, as a parsed JSON value,
into a state frame and a depth frame. Each gives a frame or nothing, and a frame is
refused whole: one member that is not read gives no frame. What each reader accepts and
gives is a proposition for each field, which names the member the field is read from
(`State.Written`, `Depth.Written`), and a frame is read exactly when it is written so
(`State.read_iff`, `Depth.read_iff`). A number kept in a scale is the nearest integer
to the number as the text writes it, saturated (`kept_nearest`): that is the declared
rule for the real quantities, which are the joint angles and rates, the gravity
direction, the turning rates and the position of the odometry. Every quantity that the
daemon writes as an integer is read exactly and never repaired: a stamp, a status, the
gain, the stated numbers of rows and columns and the distance of a depth zone with a
valid return are natural numbers that digits alone spell, so `1.0` is refused there.
A distance is read by the status of its zone (`Depth.read_distances`). With the status
5, a valid return, it is at most 32,767, the width the daemon states for it without the
sign, and a frame with such a zone at a negative distance is refused whole. The
distance of a zone without a valid return is not kept, because no consumer reads it:
it must be an integer of the daemon's signed sixteen-bit type, from -32,768 to 32,767,
and the zone keeps 0. A frame with a fraction or a number outside that type as a
distance is refused whole, whatever the status. An array has exactly its declared length. A string
outside the ten policy labels is the policy `other`, by a table of labels that the
function of names is proved equal to (`Policy.named_iff`). The joint rates, the gain
and the list of limit names can be missing, and a missing member and a null member are
both read as nothing measured. The object that holds the list of limit names must be
an object. A member that neither reader names is not read, so its value does not matter; two wire values are read for admission without being retained in the frame: a depth frame must state eight rows and eight columns, and `State.read` requires `"odom.position"` to be a three-element array of numbers even though it retains only the third entry as height (`State.Written`), so a wrong length or nonnumeric horizontal entry refuses the whole state frame. A whole parsed line is read by `Line.read` as exactly one case of declared criteria, with one constructor of its result for each case and one theorem for each constructor (`Counted` reads `Acorn.Json.Value.numeral` rather than `Acorn.Json.Value.natural` because no theorem states the accepted spellings of `Value.natural` and it refuses numbers `≥ 2^64`). The criteria are taken from the JSON-RPC 2.0 specification and are not the whole of it: a line that meets them need not be valid by that specification (JSON-RPC Working Group, *JSON-RPC 2.0 Specification*, 2010, updated 2013, sections 4, 4.1, 5, and 5.1), since the parameters of a notification can be any value and no further member is refused. A notification has the version `2.0`, a string method and no identifier: it is a state frame or a depth frame when its parameters write the frame, an unread frame of that stream when they write none, and a notice for another method (`Stream.request` sends an empty `"params"` object `{}` with no rate for `.state` and omits `"params"` for `.depth`, while `Command.Asked` refuses extra members such as `"robot.enable"`'s `"toggle"`). A response has version `2.0`, no `"method"` member, and exactly one of `"result"` and `"error"`: a result (`Resulted` / `Line.read_result`) requires a digits-only natural `"id"` (`Counted`, refusing `null`) and reads `"result"` through `Accepting`, decoding as `.result id (some value)` when `"result"` carries a boolean `"accepted"` member and as `.result id none` when `"result"` has no boolean `"accepted"` member (for example, a `2.0` response with `"id": 1` and `"result": {}` decodes as `.result 1 none` — an admitted response without an acceptance verdict rather than `.invalid`, so `Counts.invalid` is not incremented and session state is unchanged), whereas an error (`Faulted` / `Line.read_fault`, matching the daemon intake error record at [issue 95 comment](https://github.com/rbeauchamp/acorn/issues/95#issuecomment-6058876518)) requires `"error"` to be an object with an integer `"code"` and a string `"message"` (`Erring`) and accepts `"id"` via `Identified` as either a digits-only natural number (`.fault (some id)`) or `null` (`.fault none`). Every other value is `.invalid` (rejected by the host and counted in `Counts.invalid`), including a result with `"id": null`, a missing or malformed `"id"`, or an `"error"` member that is `null` beside a `"result"` (`Line.read_state`, `Line.read_depth`, `Line.read_unread`, `Line.read_notice`, `Line.read_result`, `Line.read_fault`, `Line.read_invalid`). `AcornWorlds.Microduck.Wire` itself does not decide what a host does at an unread frame: the session layer leaves the host state unchanged (`Idle.hear_refused`, `Awaiting.hear_refused`), while the loop's reaction counts the line and sends nothing (`Stage.react_refused`) and the full loop step still runs ordinary sensing (`Stage.step`, `Stage.attend`). Member lookup scans object member lists linearly (`State.read` looks up `"safety"` four times); parse cost is not otherwise bounded.

**What a host holds, and its transitions.** A host has two phases, and each is a type:
`Idle`, with no percept awaiting its action, and `Awaiting`, with one. Sensing takes an
idle host to an awaiting one and a release takes it back, so a second percept over an
awaited one and a release with nothing awaited cannot be written. Each type carries a
proof that its state is reached from the start by the transitions (`Reached`, one
constructor for each transition), so every value has a derivation and what holds of
every derivation holds of every value. A host starts only with the proof that the
interface declares its pace, so every value holds that pace (`Idle.declared`,
`Awaiting.declared`).

- Hearing a line keeps the latest state frame and the two latest depth frames; an unread stream frame or an invalid line leaves both `Idle` and `Awaiting` unchanged without replacing any held frame (`Idle.hear_refused`, `Awaiting.hear_refused`). A
  release holds the identifiers of its requests that are not answered, and a result or
  a fault counts only for the release that holds its identifier (`Sent.answer_iff`).
  The answer of a release has three states: refused when one of its requests was
  refused, pending while one of its commands is not answered, accepted when all were
  accepted (`Sent.reply_iff`). So an outcome that says the daemon accepted an action is
  given only then, and a release that is still pending at the next percept reads
  `unanswered`. The action is held as shown exactly when a state frame named a policy
  that a declared table gives for it (`Idle.hear_shown`): the walking network for the
  velocities that move, the standing network or the sitting label for standing still,
  the label of each skill and of each posture. That evidence is weak: the forward
  velocity and the turns share one label, a frame from before a command took effect can
  show the action, and the next percept can be sensed before the label changes. How often it is wrong, in either direction, is UNKNOWN until the simulator runs.
- `lean/Acorn/Host/Microduck/Session.lean`: *Idle.hear_shown* and *Action.shows_iff* are declared from [the record of commands and labels](https://github.com/rbeauchamp/acorn/issues/95#issuecomment-6046235895) (walking label observed 3 to 62 ms after send; standing network 44 to 271 ms after stop; walking label for turns and sitting label for *still* while seated read from text and untimed; error rate UNKNOWN). On open, *opening* sends 3 startup requests (two stream subscriptions and one policy enable, ignoring their answers), and a state frame heard after a release can still have been stamped before that release on the daemon's own clock (host-clock age unmeasured).
- A state frame is paired with a depth frame only when the depth frame is stamped at or
  before it: the later of the two latest depth frames that is, chosen when the host
  senses. With none, the reading has no depth, which the frame of the interface marks as
  absent. So the age of a depth frame is the exact difference of two stamps
  (`Idle.sense_age`). The frames held are functions of each stream alone, so the reading
  does not depend on how the two streams interleave (`Idle.heard_frames`); the bound of
  this is the cache of two depth frames.
- Sensing gives a percept only in a cycle that is not before the one the last release
  allows, and from a state frame heard since that release, which it uses up
  (`Idle.sense_iff`). The frame was heard after the release; it can have been made
  before it. The percept is built by the adapter, with the latch of the goal that the
  host holds: the latch of every reachable host is the fold of the adapter's `arm` over
  the readings it sensed (`Reached.latch`), so after a near reading no percept is the
  event of the goal until a clear one (`Idle.sense_held`).
- A release names the cycle it answers and is admitted exactly when that is the awaited
  one and has started (`Awaiting.release_iff`). The identifiers given are consecutive
  from those of the opening requests, the counter is the next one, and each transition
  raises it by the count it gives (`Reached.counter`, `counter_rises`). So each command
  gets an identifier at or above the counter before the release, given on no earlier
  step and held by no earlier release (`Awaiting.release_fresh`).
- No standing is stored. The standing of an idle host at an instant is the one of its
  last step, so the verdict of the host that a release returns is the deadline rule's
  at every instant: a fault from the deadline to the release, the instant of the
  release included, and during it the action of the release before, up to the end of
  its hold (`Awaiting.release_standing`, `Awaiting.release_fault`, `Calm.fault_named`).
- A reading of the clock, in either phase, sends the velocity again when the bridge says
  so, with a new identifier, and changes nothing that the deadline rule reads
  (`Idle.tick_keeps`, `Awaiting.tick_keeps`). While a percept awaits, what it sends is
  the velocity of the action that the deadline rule names in force, up to the end of its
  hold, and nothing from then (`Awaiting.tick_named`).

**The loop's core.** `Acorn.Host.Microduck.Loop` composes these transitions with the
agent's two step parts, with no effect: a driver hands it events (a line heard, a tick of
the clock, a finished choice, the lines of a release sent, a finished learning), each with
a reading of the clock, and each step returns the next state and the lines to send. A stage
is `ready`, `choosing`, `released` or `learning`, and `choosing` is the only stage that
holds an awaiting host, so a percept awaits exactly while the agent chooses and no percept
is sensed while the agent chooses, is released or learns. A finished choice releases the
action and returns its lines with no task; the agent's learning starts only at the event
that says those lines were sent (`Stage.step_sent`, `Stage.step_learning`), so the second
part of a step follows the action's send, the order `actThenLearn`. A `Loop` holds a stage with a derivation from its start (`Ran`) for its stepper and
its starting agent, as the host's two phases hold theirs, so a task of a loop computes the
stepper's part on what the loop sensed and no other value exists (`Loop.agent`). A loop
starts only with the proof that the interface declares its pace (`Loop.start`), and the host
of every stage holds that pace (`Stage.declared`). The
instant of a step is the later of the reading and the instant of the last step
(`Loop.at_later`), so a loop's instants do not go back and are never before its host's
origin, and `Idle.sense` is the only test of sensing. The agent's parts are tasks that the
runtime spawns from a `Stepper`'s functions, once each, so the action released for a
percept is the stepper's choice on it (`Stage.step_sense`, `Loop.step_release`);
`Stepper.ofAgent` binds the agent under `actThenLearn`, whose two parts compose to
`Agent.actOrdered` (`Stepper.ofAgent_step`). The driver's trusted contract is to hand a
finished choice or a finished learning only once IO.hasFinished holds of its task, with
the reading of the clock taken after that: a step told early reads the task's value all the
same but records the earlier reading as the instant of the release, so its lateness and the
hold and cycle times that follow are not meaningful. This is observed against the
simulator, not proved: both runs drove a synthetic choice task of about 0.6 s rather than
the agent (the agent's own choice time is not measured; [#90](https://github.com/rbeauchamp/acorn/issues/90)).
Told early, 59 releases waited 550 to 758 ms for that synthetic choice, all
reached the daemon after their deadline and none was counted late (run `live-early`);
told after IO.hasFinished, all 36 releases that reached the daemon after their deadline
were counted late, and the late flag equalled "instant at or after the deadline" on every
release (run `live-slow`; its other 5 releases were told early by injected events). A tick
reaches the host's own tick in every stage, so the velocity of the last release is sent again while the agent computes
(`Stage.step_tick`). After its opening requests the loop sends exactly the lines of the
commands that the host's tick and release return, on the control connection
(`Stage.step_sends`), each with an identifier of at least `opening`, so no answer to an
opening request is attributed to a command (`Stage.step_fresh`). Each `Stage.step` runs two phases in order: `Stage.react` processes the event (for `.heard`, parsing the text once via `Line.ofText` into `Stage.hear` and `Counts.hear`, emitting no sends), and `Stage.attend` then checks `Idle.sense` at the step's instant whenever the post-reaction stage is `.ready` (`Stage.step_sense`). Accordingly, for a refused stream frame (such as a depth notification with seven rows instead of eight, which `Line.ofText` reads as `.unread .depth`) or an invalid line (`.invalid`, including unparseable text), the reaction `Stage.react` increments only the matching counter (`Counts.unreadState`, `Counts.unreadDepth`, or `Counts.invalid`), leaves the stage and held state/depth frames unchanged (`Idle.hear_refused`, `Awaiting.hear_refused`), sends no command, and performs no repair (`Stage.react_refused`, so a stream sending only unreadable frames shows in `Counts` and nothing repairs it); the full step `Stage.step` still runs `Stage.attend` afterward, so that same `.heard` event can still trigger ordinary sensing and transition to `.choosing` at the step's instant when the unchanged `.ready` host already holds an eligible state frame whose cycle is due (`Stage.step_sense`). The step of a
finished choice releases its action at every instant, since the release of the awaited
cycle is admitted from the last step on (`Loop.step_release`), and the counts hold one
percept for each percept sensed and a release for each but the one awaited (`Ran.counts`).
None of these reads a clock or a socket.

**The driver and the transport.** `Acorn.Host.Microduck.Transport` is the trusted boundary: after admitting each socket path through `Acorn.Host.Microduck.admitSocketPath` (non-empty, not starting with `-`, and free of ASCII control characters) and symlinkMetadata (`Acorn.Host.Microduck.socketFileTypeAllowed`, refusing symlinks, regular files, and directories), it spawns one child process `/usr/bin/nc -U -- <socket>` (`Acorn.Host.Microduck.ncArgs`) for each of the three connections (commands and answers, the state stream, the depth stream), whose output bytes reader tasks decode byte-by-byte through `Acorn.Host.Viewer.LineDecoder` (`lineCapacity` = 1 MiB, discarding oversized suffixes) and append into one bounded `Acorn.Host.Microduck.HeardQueue` (capacity `Acorn.Host.Microduck.heardCapacity` = `1024` lines; excess, oversized, and non-UTF-8 lines are dropped and counted in `dropped` and `oversized`, reported in `closing` as `dropped-lines` and `oversized-lines`, while `heard` records admitted lines in reader-task scheduling order across sockets, `Transport.send` preserves per-connection send order, and `unbroken` relies on daemon JSON escaping `\n`); nothing in `Transport` parses JSON, and because macOS `/usr/bin/nc` lacks a close-on-EOF flag, `Transport.within` attempts to stop every started connection in order (*Connection.stopAll*) when its body ends or throws or when a later connection fails to start, and each reader task records *IO.monoNanosNow* in `ended` (keeping the earliest timestamp via `min`) immediately on EOF or exit during the run while `Transport.within` reads that recorded `ended` timestamp after stopping every connection and joining all readers (`ended`). For each connection, *Connection.stop* cancels the reader, calls child kill while suppressing any kill error, waits once for the child to exit without a deadline, then joins the reader even if the child wait fails (also without a deadline, discarding any reader error rather than raising it), and propagates only a child-wait failure; *Connection.stopAll* continues past a thrown wait failure to the remaining connections and rethrows the first failure after all of them. Because *Connection.stop* suppresses kill errors and performs both the child wait and the reader join without a deadline, if the kill fails and the child stays alive (or if the child exit or reader join blocks), *Connection.stop* waits indefinitely instead of failing fast: *Connection.stopAll* cannot reach the remaining connections and `Transport.within` never returns to `drive`, so `microduck-host` cannot emit its `closing` report even after the run duration expires (and a thrown child-wait failure likewise aborts `Transport.within` before `closing` is emitted). The executable `microduck-host` (`Acorn.Host.Microduck.Driver`) holds a `Loop` and changes it only with `Loop.step`, at readings of the monotonic clock: in each pass every line heard (guarded by `Acorn.Host.Microduck.boundedHeardText` using `Acorn.Json.parseBounded` at `Acorn.Json.defaultMaxContainerItems`, turning oversized JSON containers into empty text counted as `.invalid`), then a finished task only after *IO.hasFinished* answered true for the task the loop holds (`Loop.finished`), with the reading taken after that answer, then a tick whenever `nextTick ≤ now` (advancing *nextTick* to `now + tickPeriod` for a 20 ms target `tickPeriod`), requesting a 1 ms sleep (`IO.sleep 1`) between passes when no line was taken (leaving actual wake timing to OS thread scheduling and macOS timer coalescing, without guaranteeing a 1 ms wake delay or a 20 ms cadence); the lines a step returns go to their connections in order before the next step (*sendAll* catches only `Transport.send` errors and skips trailing sends and `Event.sent`). At exit, `microduck-host` reports status `2` on option decode refusal, `1` on transport error or `Ending.closed` (when a send failed or an external reader ended before the deadline and at or before `finished`, so `Transport.within` shutdown kills never count as `closed`), and `0` on `Ending.duration`; `Command` has no relax, shutdown, or disable command, leaving velocity expiry to the daemon. It cannot make its thread read the clock at least every `Declared.gap`, which the declared keeping assumes, so it counts the gaps between two ticks above it and reports the largest, with one telemetry line for each change of stage; `Transport`, the monotonic clock, *IO.hasFinished*/runtime tasks, and OS thread scheduling remain trusted boundaries.

**The interface value and the frame.** `Acorn.Handcrafted.Microduck.interface` is
this world's instance of the interface: the 64 zones of a depth frame as its symbol
array, four signals after the agent's own reward question, ten actions, at most 48
words, prediction feedback channels from `0x50`, and the timing of a wall clock with
the declared pace (`interface_timing`). Its ten actions (`interface_actions`) are the
positions of the action table; `Action.index` and `Action.named` are inverse to each
other (`Action.named_index`, `Action.index_named`). The adapter that builds a frame
is authored, and it is a locus of three departures of the
[learned-only binding](learned-only-binding.md): the channels and symbols (D1), the
signals (D5) and the event of the goal (D8). It authors no subtask potential, so
every potential of a frame is false, and a profile whose subtasks are declared has
none that can hold in this world.

A frame has one word for each kept quantity of a reading: the angle of each joint
in steps of 0.1 rad, its rate in steps of 0.5 rad/s, the gravity direction in steps
of 0.1, the turning rate of the trunk in steps of 0.25 rad/s, the height of the
trunk in centimetres, the label of what drove the tick, the daemon's two reports of
a fall, the servo gain in steps of 8, the four limit names as bits, and the age of
the depth frame in steps of 20 ms up to half a second. Two more words are host
events: what became of the preceding action, and whether its release was late, which
is the fault of [the deadline rule](#the-time-a-world-declares). The coder hashes a
channel and a value into one feature and does not generalise between two values, so a
step is the resolution the agent has of a quantity. The steps are authored and no
experiment has qualified them. Each position of the layout carries at most one word
(`entries_distinct`), two positions have two channels (`channel_injective`), and no
word is on a prediction feedback channel (`channel_clear`). A refused action, an
accepted action that was not executed and an action whose answer was not complete are
three values of their word (`became_injective`).

Absence is a word and not a zero. The rates, the gain and the depth frame can be
missing; each has a presence word, which is one when the reading has the quantity
and zero when it does not (`entries_presence`), and a reading without the quantity
has no word on its positions (`entries_rates`, `entries_gain`, `entries_depth`). The
symbol of a depth zone with a valid return is one more than its distance in whole
decimetres, and the symbol of a zone with another status is `0x1000` plus the
status, so a symbol is below `0x1000` exactly for a valid return (`symbol_valid`).
With no depth frame every symbol is one value that no zone has (`symbols_missing`,
`symbol_present`).

**The goal is computed from the body's own sensing.** The body is near an obstacle
when its trunk is upright, its depth frame is under half a second old, and a zone
of the two top rows has a valid return under 300 mm. It is clear of obstacles when
the trunk is upright, the depth frame is as fresh, and every zone of the two top
rows has the status 255, which the simulator sends for nothing in range, or a valid
return of at least 400 mm. The trunk is upright when the gravity word of the frame
for the upward component, on position 33, is below the level of -0.95, which is 318
(`entries_gravity`). In thousandths that is an upward component below -967
(`upright_iff`; a step of 200 with declared level `-950` thousandths gives the same `-967` cutoff at level `159`): a level is a step of 0.1 counted from the least value of the scale,
so the levels do not separate -0.95 from -0.967, and a reading whose upward component
is from -967 to -951 thousandths is not upright. The depth frame is fresh exactly
when the age word of the frame is below its cap (`fresh_level`). So both tests are
functions of what the frame gives the agent: the gravity word, the age word and the
symbols of the two top rows (`near_symbols`, `clear_symbols`). No reading is both
(`near_clear`).

The goal has a latch, which a host holds between two percepts and which starts
disarmed. A near reading disarms it, a clear reading arms it, and any other reading
leaves it as it was (`arm_near`, `arm_clear`, `arm_keeps`). The event of the goal is
a near reading while the goal is armed (`achieved_iff`); the reward is one at that
event and zero otherwise. After a near reading no reading is the event until a clear
one, whatever lies between (`arm_held`): two events need a clear reading between
them. That is the whole guarantee. A reading is not clear while a zone of the two top
rows has a valid return under 400 mm or a status other than 5 and 255, while the
trunk is not upright, or while the depth frame is not fresh. So a return that wavers
between 300 mm and 400 mm gives no second event, and neither does a trunk that
wavers across the upright threshold in front of an obstacle. The record gives the
noise of a depth as 3 mm plus 20 mm for each 4 m of range, read in the vendor's
source and not observed. A reading whose top zones all have the status 255 is clear,
so the guarantee says nothing against a sensor whose status drops out: every top
zone at 255, then one valid return at 100 mm, then that zone at 255, then the return
again, is two events with no retreat. The four signals are nearness and the daemon's
report of a fall, each at the horizons 0.9 and 0.99.

A minimum over the whole grid would read the floor: the observed run saw the lower
rows return a bare floor at 0.41 to 3.35 m and the two top rows return nothing.
That a flat floor is not read as near is argued from the record's geometry and is
not machine-checked. The sensor is 0.082 m forward, 0.021 m to the left and 0.113 m
up from the origin of the trunk, pitched 14.2 degrees down and rolled 2.8 degrees at
rest; its field of view is 45 degrees over eight rows; and the origin of the trunk
is 0.116 m above the floor for a standing body and 0.061 m for a sitting one. On the
axis the lower edge of row 1 points 2.95 degrees below the horizontal, and the roll
adds at most 1.1 degrees at the side of the row, so no beam of the two top rows
points more than 4.1 degrees below the horizontal at rest. An upright trunk is
tilted by less than 14.8 degrees and a tilt lowers a beam by at most its own angle,
so no such beam points more than 18.9 degrees below the horizontal, and a flat floor
is returned at more than 3.08 times the height of the sensor. At that tilt, in the
least favourable direction, the sensor is at least 203 mm above the floor for a
standing body and 148 mm for a sitting one, so a flat floor is returned at more than
450 mm. The assumptions are a flat floor, a gravity word that is a unit direction,
the head at its rest pose, and a trunk whose origin stays at its standing or sitting
height while it tilts. Nearness has no converse: for a standing body with an upright
trunk and the head at rest, the lowest beam of the two top rows passes about 0.2 m
above the floor at 300 mm, so a lower obstacle is not near for such a body. A sitting
body's sensor is lower, at 0.174 m, and so are its beams.

The study [microduck-depth-and-tilt](studies/microduck-depth-and-tilt/results.md)
measured two of these in the simulator. In a scripted walk forward at 0.3 m/s and turns at
1.5 rad/s on a bare floor, every state frame was upright; in the frames its analysis kept,
from a second after each phase's first frame, the trunk tilted by at most 4.9 degrees, and
5.1 degrees in the forward phase's first second. The bound does not move to the next level:
a sitting body pitched forward by 29.8 degrees, upright at that level, meets a flat floor at
237 mm along the centre rays of row 1, under the assumptions above (the study's results give
the pose). At rest in front of a wall of
the apartment scene no clear frame came between two near ones in a minute. In the
simulator a zone's status is 255 only when its ray meets nothing within 4 m, read in the
vendor's source, so its status cannot drop out at close range; a zone can still change as
a ray crosses an obstacle's edge.

UNKNOWN, because no run has measured them: how far a learning agent's actions, skills and
falls tilt the trunk; where the standing and walking networks and each skill hold the
head, which they drive; the height of the trunk during a skill; which status a robot's
sensor sends for a usable return and for nothing in range, and whether it drops out at
close range; what the two top rows return on a slope, a step or a soft floor; and how
often the event occurs for a body that does not approach anything. A
body with no depth sensor is never near and never clear, so this goal gives it no
reward; a goal that needs no depth sensor is not built.

UNKNOWN, because the observed run did not exercise them: how long sitting down
takes (the run recorded the label of the sitting network and not the time the body
took to rest, so `sit` is declared with the duration of `stand`); what a velocity,
a kick, the roll or the pick does while the body sits; what a second toggle does
while a toggle runs; whether a velocity sent as a request behaves as one sent as a
notification at five to ten sends a second; and whether the table's magnitudes move
a robot, whose networks can differ. The record cites a vendor design note that says
an accepted command is queued and arbitrated by a fixed priority; that was read and
not exercised.

### The OaK picture and the executed agent

[Oak Lab's mission page](https://web.archive.org/web/20260909143403/https://oaklab.ai/mission), which Oak Lab has since withdrawn and which
is cited here as archived, draws the OaK
architecture as five boxes and seven edges. Experience is joined to state
features. State features define subproblems to attain features. Subproblems
define options and values that solve them and the main problem. Options and
values define models of options. Planning runs from the models to the options and
values. Options and values use features, and so do models.

[The signature](../packages/acorn-contracts-verif/AcornContractsVerif/Oak.lean) states that picture as a type over
the interface (`Oak`). A box is a type, and an edge is a function, called an
**arrow**, whose arguments are what the picture lets it read. The planning arrow
takes models, options and values and a feature vector; no frame, reward or host
event is among its arguments. The picture draws options and values as one box,
so the signature has one type for both. Three things an agent needs are not
drawn, and the signature states how it reads each: the reward of a transition
is an argument of the two arrows that learn from it, an arrow chooses the
action, and the state that feature construction keeps is a type that only
perception reads and writes.

An **extra arrow** is a value that the options and values read from a percept
beside its features and its reward (`Oak.Extra`). Its field
`departure : Departure` is mandatory, so no extra arrow exists without a
registered departure. The departure is a declaration and is not checked against
what the arrow reads; review checks it against the code that produces the
value. `Oak.toAgent` composes the
arrows into an agent of the kernel, each once per percept: perceive, pose,
solve, model, plan, act. Such an agent reads a percept through what perception
returns for it, its reward and its extra arrows only (`Oak.step_congr`).

The signature does not bound what a feature vector carries. Perception reads the
whole percept and the type of a feature vector is free, so an instance can pass
any part of a percept on as a feature. That the features are features is a claim
of the instance, not of the signature.

A conformance statement has two forms. For an agent, `Oak.Conforms` says that
under a map of memories the composed arrows take the agent's action on every
percept and keep the image of its next memory; a conforming agent and the
composed arrows then take the same actions in every world
(`Oak.Conforms.actions`). Every agent conforms to the instance whose perception
holds its whole memory (`Oak.conforms_coarse`), so such a statement is as strong
as the types and arrows of its instance and no stronger. For one operation of an agent, `Oak.Realizes` says
that the operation reads the memory through one function, applies an arrow, and
writes the arrow's value into one view of the memory. Such an operation changes
nothing outside the view (`Oak.Realizes.restores`), leaves the arrow's value in
the view (`Oak.Realizes.writes`), and from two memories with the same input
leaves the same part in the view (`Oak.Realizes.reads`).

Historical frozen-v0 arrow proofs (formerly *lean/AcornVerif/CurrentOak.lean*, retired off the hot verification gate) and
[the accounting proofs](../lean/AcornRung1Archive/CurrentAccounting.lean) state what the
executed definitions satisfy. Each theorem concerns the function the agent
executes.

The table uses these terms. The **coder** turns a frame's words and symbols into
features. The **local transition** is the rest of one decision: selection, the
learning of every learner and the choice of the action; the **local state** is
what it stores. The **higher-level controller** of [the learning
loop](#the-learning-loop) is called the meta-controller in the source, and its
action values over primitive control and the options are the **option values**.
A **free boundary** is a decision at which no option is executing and no
exploratory run is being served; the higher-level controller chooses there. The
**planning boundary** is the planning work done at a free boundary, and
**search control** is its choice of the stored feature vector to back up next.
The **lifetime observations** are the bounded record the agent keeps of its own
stream: reward totals, prediction records, option episode counts and attempt
totals. A profile without a hierarchy is the
`primitive` [research profile](#agent-configurations), which has no options. The
discounted criterion is one of the two [learning
objectives](#learning-objective).

| Property | What is proved | Theorems |
|---|---|---|
| Planning reads no percept | The executed planning boundary takes no frame, no reward word and no host event. Of the option table it is handed, it reads the models only: two tables with the same models give the same result, for every selection, planning state, feature vector, reward rate and exploration rate. The option values and the search-control state it returns read the planning state through the higher-level controller and the stored feature vectors only; the model caches, the last errors and the work count reach neither. | formerly in retired *AcornVerif.CurrentOak* (*planningBoundary_models*, *planningBoundary_values*) |
| The boundary call is the planning arrow | Formerly *planArrow* in retired *AcornVerif.CurrentOak* was the executed boundary at the picture's type: from the option models, the option values and a feature vector to the option values. The executed call reads the local state through the option models, the planning view and two scalars, and after it the planning view is the arrow's value; two local states with the same input have the same planning view after it. The planning view is the option values, the stored feature vectors with the search-control position, the model caches, the last planning errors and a count of planning work. Of the two scalars, the reward rate is learned from earlier rewards and enters the backed-up target. The exploration rate of the higher-level controller's nominal policy completes the value function, and the profile's rate policy supplies it ([D6](learned-only-binding.md#d6--exploration-rate--step-9)): the declared constant in four research profiles and the authored schedule in `annealed`. | formerly *planFree_realizes*, *planFree_planned*, *planFree_reads* |
| Planning writes the planning view only | Every planning boundary, whatever function it calls, leaves the rest of the local state as it was. The option policies, the option models, the primitive action values, the prediction learners and the representation are unchanged. | formerly *planFree_writes*, and `planFree_keeps` |
| The coder reads words and symbols | The features of a frame and the outputs of the generated units are functions of the bank, the frame's words, the stored prediction feedback and the frame's symbols. Two frames with the same words and symbols give the same features, whatever their signals, declared potentials and achievement events are. | formerly *features_eq*, *units_eq*, *frame_congr* |
| The extra arrows are listed | The full decision reads a percept through the features and unit outputs of its frame, its reward word and three extra arrows only: on two percepts that agree in those it returns the same decision and next state. The arrows are the declared potentials (D2), the signal values of the prediction questions (D5) and the achievement event (D8). The local transition reads the frame through the first two only; the event is a separate argument. The potentials and the agent's reward question carry their departure in the executed values. | formerly *act_extras*, *step_frame*, *extras*, *extras_departures*, *potentials_origin*, *signals_origin* |
| Where the stopping outcomes agree, the results agree | Inside the stopping decision the achievement event does one thing: it forces the ending with the reason `goal`. The historical frozen-v0 theorems covered seven operations that take the event and consult a stopping decision: the settling and the off-policy learning of one option, the off-policy learning of all options, the value an interrupted option's span closes toward, and the dispatch of the higher-level controller's choice. For each of the seven, on every input: where the outcomes of the stopping decisions it consults agree under two events, its results agree. Selection (`TemporalControl.selectWithOperations`) also takes the event: it consults the executing option's stopping decision and hands the event to the free boundary (`TemporalControl.atBoundary`). No such theorem covers those two. The draw-first dispatch of `act-then-learn` (`TemporalControl.drawFirst`) takes the event in the same way, to consult the executing option's stopping decision, and no such theorem covers it either. The owed writes of that order (`TemporalControl.settle`) hand the event to the start of the selected option and read it nowhere else (formerly *settle_unstarted*, and `TemporalControl.settle_started`), and that start had the same statement as the seven: for one option and for the option table, where the outcome of the stored trajectory's stopping decision agrees under two events, the results agree (formerly *startTemporal_event*, *startOption_event*). An outcome is a decision without its ending reason. The condition does not force the events equal, because at the duration cap every decision stops whatever the event is; so a theorem fails if its operation's result differs between a set and a clear event where the decisions stop under both. Where selection and two of those operations agree under two events, the local transition agrees. The completion of a decision reads the frame through its signal values only. A profile without a hierarchy does not read the event. | `Skill.goal_ends`, and formerly in retired *AcornVerif.CurrentOak* (*decideOption_event*, *continuation_cap*, *settleFollowing_event*, *settleTemporal_event*, *followTemporal_event*, *followSlot_event*, *followOptions_event*, *takeoverValue_event*, *dispatchMeta_event*, *startTemporal_event*, *startOption_event*, *settle_unstarted*, *step_event*, *finish_signals*, *step_event_primitive*) |
| Host accounting does not reach a learner: it writes observations only | Environment accounting, attempt accounting and censoring at process exit keep the composed storage of representation, learners and references, the primitive credit, the reward rate and the rate schedule, in every world interface. | `recordEnvironment_learners`, `recordAttempt_learners`, `censor_learners` |
| Host accounting does not reach a learner: no decision reads the observations | From two agent states that differ in their lifetime observations only, the full decision returns the same decision and states that again differ in those observations only, on every percept. So a host operation that writes those observations only changes neither the next decision nor the learners after it, and from two such states the executed agent takes the same action at every time in every world of the kernel. | `step_learners`, `act_learners`, `act_accounting`, `executed_actions` |
| No decision reads the observations, at any step order | Under each of the three step orders, from two agent states with the same learners, the whole step returns the same decision and states with the same learners, on every percept. The draw-first selection, the owed writes and the deferred planning each commute with a change of the observations, and the completion boundary reads them only to write them. | `actOrdered_learners`, `drawFirst_relabel`, `settle_relabel`, `deferred_relabel`, `finish_learners` |
| An option model's predictions are finite | For every model state, value function, frame and age, under both criteria, a model's continuation and duration predictions are finite. An infinite word would turn a product with a zero word into a NaN, and a finite one cannot. On every state a cold-started agent reaches, at each step order, this holds of each option's model. | `model_predictions_finite`, `reached_predictions_finite` |

What these theorems do not establish:

- **That the executed agent conforms to the picture.** No instance of the
  signature is built for the executed agent. Four arrows are not separated from
  the composed step: the refresh of the ranked assignments (pose), the credit of
  the options, the higher-level controller and the primitive controller (solve),
  the option models (model) and selection (act). Of perception, the coder is
  separated; the prediction learners, whose outputs return as feedback words,
  and the tester are not.
- **That the executed step has the order of the signature.** `Oak.toAgent` runs
  each arrow once per percept: learn from the transition, plan, then act. At a
  free boundary the executed step of the default step order plans first, then
  draws an action, and credits the transition into the frame after the draw;
  under the discounted criterion it also credits an ending option before it
  plans. Under `plan-after-act` it draws first and plans after the action, and
  under `act-then-learn` it also credits after the action
  ([step order](#step-order)); neither is the signature's order. Either
  the step is changed to
  the signature's order as a declared mode, or the composition of the arrows
  takes the step's schedule as a parameter. That choice is open.
- **That feature construction reads the old perception and the percept only.**
  In `Oak.step` the next `Perception` is a function of those two. The executed
  tester reads more. At the end of every learning decision it computes each
  unit's utility from the outgoing weights of the unit's readers
  (`Lifecycle.score`): the primitive controller, the higher-level controller,
  the option policies, the option models and the prediction learners. That
  utility selects the unit to replace, so the next bank depends on the options,
  values and models. In an instance whose `Perception` type holds the bank, the
  next bank must be a function of that type and the percept, so that type must
  also hold what the tester reads of the options, values and models. An instance
  that keeps the bank in another type is not excluded. Either the signature gets
  an arrow by which feature construction reads the use of features by the other
  boxes, or the tester's read is declared as an arrow outside the picture
  (departure [D7](learned-only-binding.md#d7--feature-tester-schedule--step-2)).
  That second structural choice is open too.
- **That the option models read options only.** The picture's edge to the models
  leaves the box of options and values, and the signature lets the model arrow
  read both. The executed model's terminal target does read the current value
  function ([PAR-13](prior-art-review.md#par-13--option-expectation-models)).
- **That no operation reads the achievement event outside a stopping decision.**
  The event theorems are about results: where the stopping outcomes agree under
  two events, the results agree. They do not exclude every read of the event.
  Where a decision continues the event is clear, because a set event forces the
  ending; a read of the event there sees one value and changes no result, so it
  leaves every such theorem true. That the operations contain no such read is
  read from their definitions.
- **The achievement event through selection.** In a profile with a hierarchy,
  selection takes the executing option's stopping decision and hands the event
  to the free boundary, which hands it to the dispatch in a later state. No
  theorem states that chain, so no theorem here says where the composed step
  sends the event. The reason of an ending reaches no credit
  (formerly *endTemporal_reason*, *closeOption_reason* in retired *AcornVerif.CurrentOak*): it goes into the end event of the
  returned decision, and from there into the lifetime observations and the
  stored last decision, as read from the completion of a decision.
- **The statement that closes both.** The exact open statement is the composed
  step written once with the stopping rule as a parameter and no event, equal to
  the executed step when the rule is the executed stopping decision at the
  frame's event. With no event to read, it excludes every read outside the
  stopping decisions, and it covers the chain through selection.
- **That planning runs on the feature vectors perception produced.** The planning
  arrow's inputs have the picture's types. That the boundary call receives the
  current frame's features and a stored earlier vector is the definition of the
  step, not a theorem about the signature.
- **A campaign's run of the host.** The accounting theorems concern one decision.
  [Each attempt a campaign boundary ran](#attempts-of-a-campaign-in-the-kernel) and a
  [run of visits](#runs-of-visits-in-the-host) have that composition. The campaign-wide
  requirement is [obligation 2](mission-contract.md#open-obligations), the campaign join.
- **Whether the composition learns.** What its executed update does on a stated
  model is a mathematical question that stays open. How the agent does in a
  world it is meant for is known only from measured runs of the verified agent
  there.

## Implementation scope

The [Alberta Plan](https://arxiv.org/abs/2208.11173v3), by Sutton, Bowling and
Pilarski (2023), supplies the roadmap.
The focus column paraphrases its twelve steps; the status column describes Acorn.

| Step | Focus | Acorn's implementation scope |
|---|---|---|
| 1 | Fixed-feature learning | Learning machinery with per-weight step-size adaptation. |
| 2 | Representation search | Generated projection features over the kind patch and task words, replaced by a published generate-and-test tester at a declared rate; authored input channels remain. |
| 3 | Predictive questions | Fixed questions, on-policy about the agent's behaviour. |
| 4 | Choosing actions | On-policy action-value control with Swift-Sarsa ([PAR-2](prior-art-review.md#par-2--swift-sarsa)) in place of the plan's actor-critic direction—a chosen prior-art control algorithm rather than an `Acorn.Departure` (its action-path exploration consequences are declared as [D3](learned-only-binding.md#d3--exploration-duration--step-9) and [D6](learned-only-binding.md#d6--exploration-rate--step-9)). |
| 5 | Long-run prediction | General average-reward GVFs are absent. |
| 6 | Continuing decisions | Differential-control research integration. |
| 7 | Planning with differential values | Approximate option planning. |
| 8 | Integrated model-based prototype | Option expectation models over a ranked feature subset, planned with the current values. |
| 9 | Exploration and search choices | Declared εz-greedy rate and duration; planning sweeps a bounded store of recent feature vectors. |
| 10 | Abstraction through STOMP | Ranked subtasks, options that learn off-policy on every step, option expectation models and planning. |
| 11 | Complete OaK | Absent; the full utility-feedback loop is not implemented. |
| 12 | Assisting other intelligences | Out of scope. |

An **imprint** here is one of Acorn's generated projection features. The tester
replaces the least useful eligible imprints at a declared rate; a replacement
draws a new projection, zeroes its outgoing weight in every reader and clears its
dependent learned state. It does not replace the authored input channels or tile
features. See [PAR-4](prior-art-review.md#par-4--generate-and-test) and
[PAR-11](prior-art-review.md#par-11--generate-and-test-tester) for the exact
construction and its relation to prior art.

Here, **implemented** means the mechanism has an executable owner.
**Admitted** means it meets the stated technical integration contract.
**Qualified for default use** would mean the complete configuration has a
supported benefit under declared conditions and an explicit promotion decision.
Current decisions are recorded in the
[qualification register](prior-art-review.md#current-default-qualification).

The register labels are navigation aids: **PAR** identifies a prior-art or local
mechanism entry, **INC** a prior-art assessment with an inconclusive verdict,
which is not admitted, **D** an authored departure from the learned-only
discipline, and **F** an unresolved research question.

## Agent configurations

The [launcher](../scripts/start.sh) supplies the walkthrough settings. You do
not need to select these flags to use it; this section is for investigating the
configuration or running the core directly. In work on a change, a command
below that starts the core is driven only on the owner's authorization for that
run, unless it is on the closed list that
[running a program](../CONTRIBUTING.md#running-a-program) points to.

A **research profile** is a named combination of agent mechanisms, selected with
`--research-profile`.
An **option** is a policy that can choose actions over several steps; a
**subtask** gives such a policy a goal. **Credit assignment** determines which
predictions or action values receive an update from experience.

The `acorn-core demo` command accepts these five profiles:

| Profile | Configuration | Checkpoints |
|---|---|---|
| `ranked` | Hierarchical control with subtasks chosen from ranked learned features, primitive-action value credit each learning step, and the declared εz-greedy exploration rate for every learner. | Supported |
| `primitive` | Chooses primitive actions without the option hierarchy. | Unsupported |
| `boundary-credit` | Uses the ranked hierarchy but accumulates primitive-action credit across option spans and applies it at the primitive controller's next own decision. | Unsupported |
| `annealed` | Uses the ranked hierarchy with a prescribed exploration-rate schedule. | Unsupported |
| `spatial` | Uses the hierarchy with hand-authored spatial subtasks instead of learned subtask selection. | Unsupported |

The four alternatives vary particular mechanisms for comparison. The examples
use `ranked` to expose the hierarchy. The core requires an explicit profile.
The credit-policy comparison concerns primitive-action values; it does not
defer all prediction updates or make higher-level control update every step.

### Learning objective

The core's `--criterion` flag is independent of the profile:

- `discounted` weights future rewards by a discount factor. This is the default
  criterion when the flag is omitted.
- `average-reward` uses differential control: updates account for reward relative
  to a learned average reward per step. See [continuing control](frontier.md#rq4--continuing-control-and-exploration)
  for the research questions around this criterion.

In work on a change, the run below needs the owner's authorization. For example,
to select both explicitly in a bounded terminal run:

```sh
lean/.lake/build/bin/acorn-core demo --research-profile ranked --criterion discounted --side 64 --steps 250 --attempts 1 --goals 1 --cycles 1
```

Checkpoint files carry their learner criterion and must pass compatibility checks
before restore. Changing the criterion does not convert an existing checkpoint.

### Checkpoints

A checkpoint file of format 21 (magic bytes `OAKCKPT\x01`, `FeatureConstants.checkpointMagic`, with shared constants such as `FeatureConstants.taskContextWords := 10`, `FeatureConstants.settleRemainingBits := 0x3c23d70a`, and `Constants.gainTrackingHorizon := 20000`) holds the exact image of the agent: every field of its
temporal state (`AgentImage` stores `TemporalControl` together with its `AgentImage.aligned`
and `AgentImage.episodes` invariants, omitting the planning selection because
`PlanningSelection` is a type index rather than a stored value, while byte parsing and
transactional filesystem delivery belong to the persistence owner). That is the representation with its generator (`Xoshiro256.shuffle` / `shuffleLoop`, consuming `remaining - 1` `nextBelow` draws—zero for length 0 or 1—and proved permutation-preserving in `shuffleLoop_permutation` without asserting exact-uniform shuffling, with `Word.Count.ofWord` mapping `0` to `1`) and tester state, every
learner with its weights, log step sizes and transient registers (`TransientState.eligible` holds valid indices without type-level uniqueness or length bounds—both are proved from transitions in `AcornVerif.CurrentLearner`—and `FeatIdx.fromHash` proves bounds from dimension.positive alone while `powerOfTwo` governs coverage; `NumericState.stateChecksum` folds `(weight.bits, beta.bits)`, omitting derived `alpha`, using `Rng.fnvOffset`, multiplier `0x00000100000001b3`, and 13-bit left rotation), the option models (`OptionModelOps` passes raw host reward and reads current `ValueFunction` at terminal; under `.differential`, `ModelAge` / `modelInput` hashes every age starting at age `0`—with `optionMaxDuration = 128` capping the `0..128` age domain—with tag `0x6f7074696d65` and inserts the slot if absent, while under `.discounted` it returns the base active set unchanged, without implying injectivity—aliases keep the first-occurrence slot—Markov sufficiency, or convergence),
each option's trajectory, the process-local references (the
dispatch occupancy including `CommittedRun`'s `origin.isSome → 0 < run.remaining.val` invariant and `Closing.oldOwner` keeping the first detached owner across repeated slot replacements per `FreeDispatch.install_retains_owner`, the cached predictions and model values, the planning words, the
deferred span, the action generator, the last decision including `PolicyDecision.stored` read solely by checkpoint decoding and `PolicySnapshot.best` / `PolicySnapshot.expected` / `PolicySnapshot.mass` handling IEEE comparisons and `NaN` via raw fallback, `Binary64` widening with `[lower, upper]` rounding saturation, and `0`-mass admission, and the recent feature sets),
primitive credit, the gain, the rate schedule and every lifetime observation (`Lifetime.historyBin` uses 64 logarithmic buckets, `Lifetime.cycleBin` keeps 8 exact cycles followed by logarithmic buckets, `Lifetime.settlementHorizon` finds the 1% residual horizon capped at `maxSettlement = 600`, `DemonStats.start` marks slot exhaustion across the 26 `pending` slots as `.invalid`, `Stats.recordDemons` censors and fails on clock exhaustion `Agreement.countLimit = 2^64 - 1` or clock discontinuity `clock ≠ last + 1`, and `Stats.initial` starts with clock `some 0` whereas `Durable.restore` starts with `none`). A field
that is a function of stored fields is computed again when the image is read: the
step-size rails of each learner, the step size of each log step size, the projection
bank, the position table of a ranked slot set and the settlement horizon of a prediction
record. A learner's transient registers
are stored at its eligible slots only, since every other slot of an admitted learner
holds positive zero; `Interval32` and `Symmetric32` (`packages/acorn-contracts-exec/AcornContracts/Admission.lean`) store their ordered finite bounds as fields (`Interval32` stores lower and upper bounds; `Symmetric32` stores an `Interval32` field together with symmetry and `Symmetric32.zeroLegal`), whereas `Bounded32` is indexed by an `Interval32`, with `Interval32.saturate` checking low-before-high (`NaN` maps to `Interval32.lower`), `Symmetric32` / `Binary32.project` checking high-before-low (`NaN` maps to `.zero`), `±0` bits preserved identically only when the interval admits zero (always for `Symmetric32`; saturating `-0` into `[1, 2]` returns `1`), and `Bounded32.admit` acting as identity-or-refusal without clamping (stated over machine order rather than ideal-real error bounds). `Agreement` (`packages/acorn-primitives/AcornPrimitives/Agreement.lean`) decodes finite `Binary32` operands exactly in minimum positive subnormals (`unitExponent = 149`, `2^-149`), with `Agreement.admitSquared` refusing infinities and `NaN` before computing the squared discrepancy or checking the envelope bound, enforces sticky faults (`Channel.fault_no_score`), renders exact endpoints `"100.00"`/`"0.00"` vs `">99.99"`/`"<0.01"` under `displayScale = 1000000`, propagates any missing (`none`) channel across the equal-question MSE aggregate (`aggregateAll_missing`), and tracks non-statistical deterministic allowances (`Ratio.upperUnits`, `returnRoundingUnits`, `powerRoundingUnits`). Across the proof modules for predictive agreement and lifetime totals: `AcornVerif.CurrentAgreement` links exact integer coordinates (`units_numerical`, `squaredUnits_numerical`), downward display-RMSE rounding below `1 / 1000000` (`errorUnits_precision`), monotonicity (`agreementUnits_antitone`), strict threshold semantics (`nearPerfect_meaning`, `nearZero_meaning`), sample admission (`admitSquared_available`), and list-fold counting (`aggregateAll_count`, noting distinct question identities belong to the question inventory rather than the general reducer); `AcornVerif.CurrentLifetime` proves closed machine-reading integer enclosures (`quantity_enclosure`: `[1, 1]` for reward, `[399, 400]` for `.g90`, `[1599, 1600]` for `.g95`, and `[40000, 40001]` for `.g99`) and `quantity_separation` (a factor of at least `3` between distinct caps supporting `cap_monotone`); `AcornVerif.AgreementLifecycle` uses a ghost captured-prefix invariant (`Captured`) so correspondence needs no runtime history list in `PendingPrediction`; `AcornVerif.AgreementReturn` and `AcornVerif.AgreementTelemetryPrecision` prove deterministic binary32 allowances (`return_add`: `2^-14` at `|left + right| ≤ 1024`; `return_mul`: `2^-23` at `|left * right| ≤ 2`; `returnRadius_small` `< 1` up to `maxSettlement = 600`; `geometric_domain`: `1/(1 - γ) ≤ 101`, `9 < horizon`, and `1/(1 - γ) ≤ horizon + 2^-17`; `admitted_error_bound` of `2 * horizon` with no discrepancy projection in the statistic; `fold_tracks` quantifying over proof lists rather than a trajectory buffer; and exact subnormal `Ratio` bounds `upperUnits_bound`, `tail_margin` `3/2 < (1 - γ) * errorEnvelope`, and `precision_available` without clipping); `AcornVerif.AgreementPrecision` propagates deterministic geometric-domination and normalized-Euclidean/RMS reverse-triangle-inequality bounds (not confidence intervals; requiring identical outcome populations on both sides); and historical retired module *AcornVerif.AgreementInterpretation* (*squared_loss_decomposition*, *conditional_mean_minimizes*, *conditional_mean_admissible*, *conditional_mean_attains*) previously stated conditional real-probability identities via Mathlib conditional expectation and variance for information-measurable square-integrable variables, making no identification claim about one evolving stream, assuming no independence of overlapping returns, and with the evaluator instrument not estimating the mathematical conditional mean. In parallel, `AcornVerif.Checkpoint` states abstract structural contracts (`campaignAccepted`, `identityAccepted`, `appended_name_longer`, `appended_name_ne`, `authorize`, `writes_iff`) over unbounded `Nat` counts/tags and abstract filename lists, whereas byte decoding, checksums, bounded machine representations, separator-free suffixes, exclusive creation, sync/rename, and exact restore (`CurrentCheckpoint.load_saved`, `AgentConstruction.State.restore_exact`, `Checkpoint.load_nonmutation`, `Checkpoint.admitHeader`) belong to `AcornVerif.CurrentCheckpoint` and `Acorn.Host.Checkpoint`. `Cumulants` (`packages/acorn-contracts-exec/AcornContracts/SignalValues.lean`) indexes frame signals by `List Discount` so each signal matches its consuming demon horizon.

Loading admits a file in two stages. The header must match the receiving construction:
format generation, criterion, capacity and learner count, seed, tilings and bank size, the
resumable profile and the step order (`Checkpoint.admitHeader_iff`; generation 19 is refused because it shared generation 20's layout while placing feature weights at XOR-hash slots instead of non-XOR `hash2` / `hash3`). The body is then read as an image of the construction: every stored word in its own domain (`binary32Codec` and `binary64Codec` preserve raw stored `Binary32.bits` and `Binary64.bits` including `-0.0` without numeric conversion, `decodeListInto` uses a single tail-recursive accumulator with no per-element stack frame, `vectorCodec` reads a fixed schema count rather than an untrusted wire length, `Format` separates `Lawful` and `Canonical` into `Format.Exact` so learner-state round-trips can rely on `AcornVerif` invariants, `Format.list` checks `count.toNat ≤ bound` before reading elements, and `encodeNaturalInto`/`decodeNaturalInto` encode canonical least-significant-byte-first 7-bit base-128 naturals in constant native stack—refusing terminating `0` after continuation bytes—with `decodeNaturalInto` taking quadratic work in byte length as *lower.foldl* rebuilds `Nat` per byte), every learner through the check of its invariant (`NumericState.resumable`, which decides the schedule invariant of its capacity theorem: `CurrentLearnerCheck.resumable_iff`), and the agent's two invariants (`TemporalControl.Aligned` and `TemporalControl.Episodes`, the latter enforcing `TemporalControl.ExecutingUnlinked` as in [the two parts of a step](#the-two-parts-of-a-step); `Checkpoint.Format.decodeNaturalInto` refuses a highest base-128 digit of zero after any lower digits, and `Checkpoint.Format.decodeInto` completeness holds for `Lawful` formats while `Checkpoint.Format.decodeInto_written` characterizes canonical formats). Nothing is projected or repaired. Loading the bytes that a save of a state writes returns that state, for every state of every construction of the resumable profile and every receiver (`CurrentCheckpoint.load_saved`, from `CurrentImage.imageFormat_exact` and `Checkpoint.roundtrip`); the byte layer is part of the proof, and native file IO (`Store.save`, `readBounded`, `loadFile`, `Store.hooks`, whose exclusive temp-file creation, platform sync boundaries—macOS *F_FULLFSYNC* flush-request and inferred directory-entry semantics, macOS *ENOTTY*/*ENOTSUP*/*EINVAL* *fsync* fallback, and non-Apple *fsync* including Linux cache-flush caveats and POSIX implementation-defined transfer semantics—and accepted durability risks are detailed in [checkpoint admission](verification.md#checkpoint-admission)), the runtime and the OS are trusted. Every file of an earlier format is refused with its generation word (`CurrentCheckpoint.previous_generation_unloaded`). A file of format 20 stores, after each option slot's trajectory, that option's off-policy questions, which the agent no longer holds ([PAR-18](prior-art-review.md#par-18--off-policy-questions), retired).
A file of format 19 has the layout of format 20, but its weights were placed by the hashes
that read their first two words only through their XOR, so a saved weight can sit at the
slot of another feature. A file of format 18 or earlier holds no option model, primitive
credit, rate schedule or process-local reference, so no load of it could return the agent
that was saved.

A host begins a new session of the predictive-agreement evaluator after it loads a file:
`Checkpoint.loadFile`, the one host path from a file to a running agent, returns the verdict of
`Checkpoint.resume`, which is `load` followed by `AgentConstruction.State.beginSession`
(`Agent.beginSession` starts a new session of the predictive-agreement evaluator at the
agent's clock: durable observations stay while the evaluator's pending futures and session
statistics start empty as at a cold start, and no learner, reference or decision reads the
evaluator, leaving the learned state unchanged, `CurrentAccounting.act_accounting`
(archived in `lean/AcornRung1Archive/CurrentAccounting.lean`) and
`actOrdered_learners`). The evaluator measures the forecasts of one process, as the [viewer](viewer-ux.md) labels it, and a
session that ended at a process's exit records no forecast; a resumed state records forecasts
again, including one saved after that exit (`CurrentCheckpoint.resume_records`). Every learned
field is the saved agent's (`CurrentCheckpoint.resume_saved`). The writer refuses an image
longer than the read limit of the construction (`maximumBytes`), so every file it writes
can be read; the limit bounds each part of the image by its type and allows a fixed number
of bytes (`naturalAllowance`) for each exact natural of the evaluator. No type bounds the
four naturals of each channel's precision (the numerator and denominator of its tail and
rounding ratios) or the two of each agreement point's ratio; the sum of each channel's total
is bounded by its type, at most its count times the square of the channel's envelope
(`Agreement.Total.bounded`), and the limit allows `naturalAllowance` bytes for it as for the
other four. The save of every state whose evaluator naturals each fit that allowance fits the
limit (`CurrentCheckpointSize.snapshot_size_bound`, archived in
`lean/AcornRung1Archive/CurrentCheckpointSize.lean`), and the naturals of every state a host
runs do. `Running` defines those states: the cold state, a state that `Checkpoint.resume`
returns, and every state one host operation later. The evaluator's naturals stay below bounds
that do not depend on the number of steps: a sum is bounded by its type, each ratio of the
precision a settlement writes is the derived one or the one the channel held, and an agreement
point's ratio is bounded over the eleven channels. So each natural fits the allowance
(`running_naturals_allowed`, archived in `lean/AcornRung1Archive/CurrentRunningMemory.lean`), and the image of every running state fits the limit
(`running_snapshot_size`). A state is a function of the bytes of its image under every
profile: the frame returns the payload it wrote, the image format reads its own encoding and
an agent is the agent of its image (`agentCode_injective`). So the running states embed in the
bit strings of 8 · (`maximumBytes` + 1) bits (`running_memory_bits`). Under a profile that
restores every agent is reached (`CurrentCheckpoint.loader_reaches`) and the type of a ratio
bounds neither of its naturals, so the bound does not hold of every reached agent (*argued*);
a host runs a loaded agent only after a new session.

Quotienting `AgentConstruction.State` by `CurrentAccounting.learners` drops the evaluator's
session—the memory that the agent's decisions read (formerly *CurrentMemoryFinite.sameLearners*,
*CurrentMemoryFinite.Memory*). The historical frozen-v0 construction-memory finiteness
proof (formerly *lean/AcornVerif/CurrentMemoryFinite.lean*, retired off the hot verification gate) normalized each `TemporalControl` via
`CurrentAccounting.relabel` to `Stats.initial` (*canonicalControl*), encoded with `controlFormat`
(*controlBytes*, *controlCode*), established injectivity across every profile, criterion,
dimension, planning selection, and step order via `CurrentImage.controlFormat_exact` and
`CurrentRunningMemory.code_injective` (*controlCode_injective*, *memoryCode_injective*), and
bounded encoded length unconditionally via `CurrentCheckpointSize.controlFormat_fits`
(*initial_stats_allowed*, *controlBytes_length*). The quotient therefore embedded in bit strings of
8 · (`imageBytes` + 1) bits (*memory_bits*) and was proved finite (*memory_finite*, *quotient_finite*)
for every `AgentConstruction` with no `Running` or checkpoint-support hypothesis. Historical frozen-v0
step discipline (formerly *lean/AcornVerif/CurrentDiscipline.lean*, retired off the hot gate) constructed the quotient kernel
agent (*kernelQuotientAgent* over *KernelQuotientMemory* / *sameAgentLearners*) and proved
`ActsAsExecuted` (*kernelQuotientAgent_actsAsExecuted*), `MemoryBounded` on grid visits
(*kernelQuotient_visits_memory_bounded*), canonical
quotient update reports (*hostQuotientUpdates*, *kernelQuotientUpdates*), and quotient-memory
preservation across `Checkpoint.resume` whenever `Checkpoint.saveBytes` succeeds
(*checkpoint_resume_preserves_quotient_memory*); unresumable v0 profiles ([#270](https://github.com/rbeauchamp/acorn/issues/270)) were retired
when frozen v0 stopped expanding, while Step 5 of
[#215](https://github.com/rbeauchamp/acorn/issues/215) is now discharged on executing
`Acorn.V2.Agent.v2WireFactory` (`AcornVerif.Intent.Implementations.oneStreamImplementation`,
using exact `encodeState`/`decodeState` resumption; see
[verification](verification.md#build-and-source-inventory)).

[The memories of a kernel run](../lean/AcornRung1Archive/CurrentKernelMemory.lean) are agents of
running states. For a construction of the default step order, from the agent of a running
state and on a grid percept, the executed step returns the agent of a running state
(`step_running`), so in every world whose percepts are grid percepts (`ShowsGrid`: the grid
world, its visits and its campaigns) every memory of the kernel's closed loop is one
(`loop_running`). One finite list holds them (`running_agents`). So the executed agent, with
its whole state as its memory, meets the premise on memory of a class's theorem on every class
of the grid in visits (`visits_memory_bounded`, specialized to concealed targets as
`find_memory_bounded` in
[the archived concealed-target mission module](../lean/AcornRung1Archive/CurrentConcealedTargetMission.lean)).
So does every agent
whose memory is one function of that state which its step keeps
(`projected_memory_bounded`), and where its step also answers as the executed step does, it
takes the executed agent's actions (`projected_actsAs`). The campaign counting bound holds of
the executed agent with 2 to the power 8 · (`maximumBytes` + 1), which bounds the number of
running states, in place of a set of memories (`executed_campaign_count`, specialized to
concealed targets as `find_campaign_count` in
[the archived concealed-target mission module](../lean/AcornRung1Archive/CurrentConcealedTargetMission.lean));
for the standard construction that width is 455,844,664 bits
(`standard_width`). `Running` is a definition: that a native loop holds only running states
is *argued*, not proved.
[Obligation 6](mission-contract.md#open-obligations) records this. The bounds of the work and
of the memory of each part of a step, which requirement R8 of
[#90](https://github.com/rbeauchamp/acorn/issues/90) owes, are not among these.

### Planning selection

The core accepts `--planning expectation` (the default) or `--planning none`
independently of the research profile and criterion. `expectation` backs up every
option's value from its expectation model, at the current feature vector and at
one stored recent feature vector per decision boundary. Both streaming and ANSI
runs carry this selection into the full agent. `none` suppresses model-based
meta-controller planning updates while retaining model learning, ordinary
control learning, the hierarchy and the selected exploration rules. Profiles
without the hierarchy do not perform these planning updates under either choice.

Startup diagnostics, the streaming campaign summary and the persistent ANSI
header line report the effective `planning=none` or `planning=expectation` selection.
CSV output includes the same constructor-derived value in a comment after the
column header. The selection belongs to the current run; it does not change
checkpoint admission or convert stored learner state. Comparisons should
specify fresh initialization or their actual checkpoint history explicitly.

This enables a planning comparison; it does not establish a benefit. Future
states and random-draw consumption can diverge after changed planning values.
Equal attempt caps do not imply equal executed steps or compute cost. Scientific
execution still requires the separately authorized prospective protocol in
[Contributing](../CONTRIBUTING.md#scientific-evidence).

### Step order

The core accepts `--step-order learn-then-act` (the default),
`--step-order plan-after-act` or `--step-order act-then-learn`, independently of
the research profile, criterion and planning selection. The order is part of the agent's construction: it selects
the [step](#the-two-parts-of-a-step) the agent runs and the loop the streaming
runner uses, together. The callbacks a host loop takes have the order as a type
index, and the state of an agent and the image of a checkpoint are types of
one construction (`AgentConstruction.callbacks`, `AgentConstruction.State`,
`AgentConstruction.Image`). A campaign takes the construction and derives the
callbacks itself (`AgentConstruction.runCampaign`). A save takes a state of a
construction and writes the order word of that construction, and a load admits
bytes only when the order word in their own header is the receiver's
(`CurrentCheckpoint.saved_header`, `Checkpoint.loadCandidate_header`,
`CurrentCheckpoint.saved_admitted_order`).

A state of a construction holds a proof that the construction reaches its agent
(`AgentConstruction.Reached`): the cold state, or the agent of an image that the
construction's checkpoint loader admits from bytes, followed by the construction's own
whole steps, the host's two observation writes, the censoring at process exit and the
start of an evaluator session. A state of one construction is therefore not a state of
another by a change of index: a relabel needs a proof that the other construction reaches
the same agent. For an agent of another step history, such a proof goes through the other
construction's loader. That loader admits the encoding of every agent's image under its
own header (`CurrentCheckpoint.loader_reaches`), so the reachability does not close a
relabel through the checkpoint: it closes the relabel in memory, and leaves the one through
bytes that the other order's loader admits, which a save of the first order does not write
(`CurrentCheckpoint.saved_admitted_order`). Under a profile that has no resumable image the
loader admits no bytes (`CurrentCheckpoint.unresumable_unloaded`), so every state of such a
construction is reached from the cold state by the construction's own operations. The image
of a checkpoint carries no order: the order of an image is a fact about the code that made
it. A private constructor stops the constructor notation and the constructor name in
another module and does not stop a tactic; the constructors of the image and of the
callback record are public. The checkpoint file has a checksum word and is
not authenticated. An edit of its order word alone, to the word of another
order, is refused by the loader of every construction:
the stored words of two orders differ in one byte, and the checksum separates
two byte strings that differ in one byte (`CurrentCheckpoint.relabeled_unloaded`,
`Rng.fnv_byte`). The same edit together with the checksum of the edited bytes is
admitted by the loader of the other order (`CurrentCheckpoint.relabeled_loaded`).
`CurrentCheckpoint.saved_admitted_order` is about bytes that a save of this
project wrote. The loader of a resumable construction accepts exactly the
encodings of the payloads of that construction's images (`Decisions.candidate_load`):
the header codec and the frame read back only the bytes that they write
(`Checkpoint.decode_written`), and every image format reads exactly the encodings of its
values (`CurrentImage.imageFormat_exact`).

Theorems say what a value under another index gives. A state gives the agent's
step of that index's order on the same learner state
(`AgentConstruction.callbacks_act`), and a save that writes that index's word
(`CurrentCheckpoint.saved_header`). Two callback records with the same whole step
and the same host functions, at any two indices, give the same pure fold
(`CurrentRunner.complete_parts`), and a value that either loop returns agrees
with that fold in its run state, its outcome and its refusal. So a record that
is copied under another index returns those three values unchanged. The
resource counters that a loop also returns, which hold measured durations, and
the observer's effects are outside these statements. That the copy changes the
time of the world's transition is read from the two loops; it is argued and not
machine-checked. For a profile that has a resumable image, the agent image of
an image, put under a construction of another order, is the image that this
construction's loader returns for the first construction's payload with the
order word replaced (`CurrentCheckpoint.relabeled_payload`,
`CurrentCheckpoint.relabeled_admitted`, `CurrentCheckpoint.relabeled_loaded`).

Under `learn-then-act` the runner takes the world's
transition after both parts. Under `plan-after-act` and `act-then-learn` it takes
the transition between them (`StepOrder.Releases`), and the planning of a free
boundary follows the action. Under `act-then-learn` every write that reads the
reward follows the action as well, and an option that starts draws its first
action before the credit that the same percept causes
([the two parts of a step](#the-two-parts-of-a-step)).

With `--planning none` the deferred planning writes the diagnostic planning errors
only (`TemporalControl.planFree_cleared`), and `learn-then-act` and
`plan-after-act` give the same next agent and decision on every step
(`Agent.actOrdered_unplanned`); they differ in the order word of the checkpoint, in
the two observations below and in the reported effective step order. With
expectation planning the meta draw of a free dispatch reads a meta-controller that
this frame's planning has not yet changed, so `learn-then-act` and `plan-after-act`
can give different actions, learned state, outcome rows and checksums from the
first free dispatch. `act-then-learn` can differ from `plan-after-act` from the
first option that starts, with either planning selection. No recorded result or audit pin covers `plan-after-act` or
`act-then-learn`.

Two observations also differ under an order that releases: the reported agent duration
is the sum of the two parts, measured around the world's transition, and a step's
telemetry frame is delivered after that transition. When the world refuses an
action, the second part still runs and the frame is delivered before the loop
returns the refusal. A refusal ends the campaign and returns no agent in any
order, so no checkpoint follows it.

Startup diagnostics and the streaming campaign summary report the effective
`step-order=learn-then-act`, `step-order=plan-after-act` or
`step-order=act-then-learn` after the planning selection, and CSV output has it in a comment line of its own after the planning
comment. A checkpoint records the order in its header, and header admission
succeeds only for an image whose order is the order of the receiving run
(`admitHeader_order`). The decisions that admit an order each have an exact
two-way statement against a specification that calls no function the decision
executes, and each is a registered decision with a two-way kind
(`Decisions.step_order_parse`, `Decisions.step_order_value`,
`Decisions.step_order`, `Decisions.header_admit`). The parser and the value admission are stated against the spelling of
an order (`StepOrder.parse_spelled`, `StepOrder.parse_refused`,
`stepOrderValue_iff`). The command-line admission is stated on the argument list
alone (`stepOrder_iff`, `stepOrder_refused`), and the option reader it calls has
its own contract on that list (`Cli.value_absent`, `Cli.value_follows`,
`Cli.value_missing`). Header admission is stated on the stored words and the
returned typed values (`admitHeader_iff` against `HeaderAdmitted`, with
`StepOrder.tag_stored` for the order word). The ANSI view runs
both parts before each transition, reports `step-order=learn-then-act` and
refuses `--step-order`.

### Viewer support

The viewer's built-in launch accepts only `--research-profile ranked` and uses
the discounted criterion with expectation planning and the `learn-then-act` step
order. It does not accept the core's `--criterion`, `--planning` or `--step-order`
flags or the other four profiles. Use the terminal
command above to explore core configuration choices. The viewer's advanced
`--cmd` option runs an operator-supplied command; it has different checkpoint
ownership and disables the ordinary Clear operation.

The authoritative definitions are [profile selection](../lean/Acorn/Host/Runner.lean),
[core arguments](../lean/Acorn/Host/Cli.lean), and
[viewer launch](../lean/Acorn/Host/Viewer/Options.lean).

### Run controls

An **attempt** gives the current task a step budget. A **cycle** visits the
requested goals of the curriculum. Learner state carries across attempts;
these boundaries do not restart its learned weights.

| Core flag | Meaning |
|---|---|
| `--seed` | Seed for the generated world; default 42. |
| `--planning` | `expectation` (default) or `none`; selects model-based planning updates. |
| `--step-order` | `learn-then-act` (default), `plan-after-act` or `act-then-learn`; selects the [step order](#step-order) of the agent and its host loop. |
| `--side` | Side length of the square world. |
| `--steps` | Maximum environment steps per attempt. |
| `--attempts` | Maximum attempts per goal. |
| `--goals` | Number of curriculum entries to visit per cycle; the standard curriculum has 13 entries. |
| `--cycles` | Number of curriculum cycles; `0` continues until stopped. |
| `--checkpoint PATH` | Load/save the exact agent state of a [checkpoint](#checkpoints); supported for `ranked`. Omission keeps the terminal run in memory. |
| `--csv PATH` | Stream attempt outcomes to a new [outcome CSV](#outcome-csv) file; cannot be combined with `--checkpoint`. |
| `--baseline` | After the campaign, run the random-policy comparator over the same campaign and print both achieved counts; cannot be combined with `--control-stdin` or with `--cycles 0`: command admission refuses either before the agent runs. |

These are core flags, not viewer flags. See [the CLI definition](../lean/Acorn/Host/Cli.lean) for the full accepted domain (`Cli.scan` skips non-`--` tokens because `NativeApp` passes full `arguments` including subcommand tokens such as `"demo"` or `"visits"`, so arbitrary positional or single-dash flags are also skipped). Numbers in text use `Acorn.Digits` (`packages/acorn-contracts-exec/AcornContracts/Digits.lean`): `Digits.natural` parses unsigned CLI flags and native-driver arguments (an optional leading `+` followed by digits `0` to `9`; native drivers such as `control-native`, `feature-native`, `swifttd-native`, and `temporal-native` additionally refuse values `≥ 2^64` instead of wrapping, and `AgentArguments.admit` / `AgentArguments.Admitted` / `AgentArguments.Constructs` in `lean/Acorn/Host/AgentArguments.lean` enforce `word < 2^64`, `tilings > 0`, `1 ≤ units ≤ 65535`, `exponent < 32`, fixed `.learnThenAct` step order and declared tester, with `AgentArguments.input` repeating *word.toUInt8* and `done := word &&& 1 == 1`); `Digits.read` parses digits alone for viewer request content lengths, ps RSS values, `Json.Value.natural`, and corpus-audit line numbers; and `Digits.integer` parses arbitrary signed decimal integers (an optional leading `+` or `-` followed by digits `0` to `9`, mapping `-0` to `0` with no bit-width bound—for example, `9223372036854775808` succeeds), while `WorldDriver.coordinate` (`lean/Acorn/WorldDriver.lean`, for `world-native terrain X Y SEED SCALE_BITS`) and `Host.Cli.requiredCoordinate` (`lean/Acorn/Host/Cli.lean`, for `visits` `--target-x` and `--target-y`) enforce signed 64-bit coordinate admission through `Host.Coordinate.checked`. Each allows leading zeros while refusing whitespace, digit separators such as `_`, and multiple signs ([the digit reader](../packages/acorn-contracts-exec/AcornContracts/Digits.lean); Microduck JSON numbers instead use `Acorn.Json`'s RFC 8259 §6 scanner, where leading zeros are refused). `PlanningSelection.parse` (`packages/acorn-primitives/AcornPrimitives/Planning.lean`) likewise accepts only `"none"` and `"expectation"` and refuses every other string with `none` without substitution. `AgentConstruction.runCampaign` checks `Grid.interface.timing = .synchronized` because `Host.runCampaign` does not import `Grid`. In `lean/Acorn/Host/Ansi.lean`, ANSI mode deliberately persists the sensor image across goal installation and a terminal step, exposing that pre-installation image beside post-step world fields ([issue 274](https://github.com/rbeauchamp/acorn/issues/274)).

After building with the launcher, a short terminal example, which in work on a
change needs the owner's authorization
([running a program](../CONTRIBUTING.md#running-a-program)), is:

```sh
lean/.lake/build/bin/acorn-core demo --research-profile ranked --side 64 --steps 250 --attempts 1 --goals 1 --cycles 1
```

This runs one attempt at the first goal, which asks the agent to survive for
200 steps. The 250-step cap permits that goal to finish. The terminal reports
achievement or timeout, followed by a campaign summary and diagnostic checksum.
Timeout means the attempt used its step budget before achieving the goal.

### Outcome CSV

`--csv PATH` writes one row for each attempt the agent completes, as the attempt
ends. `NativeApp.openCsv` (`lean/NativeApp/Report.lean`) resolves canonical parent
and filename identity (`destinationIdentity`) to prevent checkpoint aliasing even
before a checkpoint exists, and opens the output exclusively (`.writeNew`),
rejecting existing files, symlinks and hard-link aliases without truncating them;
parent-directory stability and concurrent external renames remain OS assumptions. A line that starts with `#` is a comment; a reader of the rows skips it.

```text
index,attempt,tier,steps,achieved,reward,demon_error,epsilon,mean_alpha,x,y
# planning=<expectation or none>
# step-order=<learn-then-act, plan-after-act or act-then-learn>
<one row per agent attempt>
# baseline cycle=<cycle> index=<goal> attempt=<attempt> steps=<steps> achieved=<0 or 1> x=<x> y=<y>
# seed=<seed> side=<side> weights=<count> total_steps=<steps> behavior=<hex> checksum=<hex> wall_ms=<ms> steps_per_sec=<rate> retire_count=<count> retire_last=<event> imprint_distinct_abs=<counts>
```

| Column | Meaning |
|---|---|
| index | Position of the goal in the curriculum, from 0. |
| attempt | Attempt number at this goal, from 0. |
| tier | Difficulty tier of the goal. |
| steps | Actions executed in the attempt: the steps to achievement when the goal was achieved, otherwise the cap. |
| achieved | 1 when the attempt achieved its goal, otherwise 0. |
| reward | Sum of the attempt's rewards, in step order. |
| demon_error, epsilon, mean_alpha | The learner's mean absolute prediction error, exploration rate and mean step size when the attempt ended. |
| x, y | The body's position after the attempt's last step; x grows to the east and y to the south. |

The two comments after the header name the planning selection and the step
order. The last line is a
footer of `key=value` fields for the whole run, including the action
fingerprint (`behavior`), the agent checksum and the observed wall time.

The **comparator** is the random-policy diagnostic that `--baseline` selects. It
draws each action from its own seeded stream and from nothing else, and follows
the campaign the agent follows in a second copy of the initial world, which it
carries from attempt to attempt: the same requested goals, attempts per goal,
cycles and step cap. With `--csv`, each of its attempts is recorded in a comment
line before the footer, in campaign order, in the form shown above. `cycle` is
the cycle of the attempt, from 0; the other fields mean what the columns of the
same names mean. The line has no tier, reward or learner field: the comparator
has no learner and keeps no reward total, and a goal's tier is the one in the
agent's rows at the same index. An agent row holds no cycle: rows are written
in campaign order, so with one attempt per goal the row numbered r from 0
belongs to cycle ⌊r / goals⌋. These lines are written only when the
comparator's campaign completed. A campaign
with `--cycles 0` never completes, so it has no comparator record: command
admission (`Cli.demo` in [the CLI definition](../lean/Acorn/Host/Cli.lean))
refuses `--baseline` with `--cycles 0` before the agent runs.

The two arms follow one campaign. The comparator admits its plan from the same
arguments with the agent's own admission and asks the agent's own boundary
function what follows each attempt. `boundary_single_attempt` proves, of one
boundary, that with one attempt per goal the next attempt does not depend on the
outcome. That both arms therefore make the same attempts in the same order over a
whole campaign is argued from it and each arm's loop, which repeats the
boundary, not machine-checked: no theorem states that schedule over either
loop. `start_corresponds`,
`tick_corresponds`, `idle_corresponds` and `outcome_corresponds` prove that the
arms' attempts correspond at goal installation, at each step and at the outcome
row. That whole attempts therefore agree is argued, not machine-checked: no
theorem composes these steps over the comparator's attempt loop or the agent's
native loop. On that argument an attempt is the same function of the world and
the action sequence in both arms: it stops at the first step that satisfies the
goal or at the cap, and reports the same steps, completion flag and position.
`baseline_finishes` proves that the record of a bounded campaign is never cut
short. `baseline_action_code`,
`action_word_interval` and `action_word_count` give the comparator's action
law: each action is selected by 2 049 638 230 412 172 401 or one more of the
2⁶⁴ stream outputs
([comparator](../lean/Acorn/Host/Baseline.lean),
[runner proofs](../lean/AcornVerif/CurrentRunner.lean)).

Recording does not change either arm. An outcome row is a value handed to the
reporter, which returns nothing. `Attempt.finish_position` proves that the
stream continuing past an attempt is the attempt's own state with the attempt
recorded, and that the recorded position is that state's body position.
`foldOutcome_position` and `addOutcomeSteps_position` prove that the audit
digest and the step total do not read the position. The comparator is a pure function of the world configuration, the seed and the campaign arguments, and it runs on a separate copy of the initial world after the agent's campaign has returned so its comment rows precede the CSV footer ([attempt protocol](../packages/acorn-worlds/AcornWorlds/Attempt.lean), [metrics](../packages/acorn-worlds/AcornWorlds/Metrics.lean), [comparator](../lean/Acorn/Host/Baseline.lean)).

### Host campaign progression, checksums, and endurance reduction

- **Campaign admission and loop invariants (`packages/acorn-worlds/AcornWorlds/Campaign.lean`, `lean/Acorn/Host/Runner.lean`):** `CampaignPlan.admit` normalizes `attempts == 0` to `1` and clamps `goals` to *curriculumSize* while refusing `stepCapZero` and `emptyUnbounded`; `CampaignPlan.initial` returns `.complete` immediately when `goals == 0` (`CampaignPlan.empty_finite`); `saturatingIncrement64` saturates `CampaignCursor.cycle` at `2^64 - 1` without halting unbounded campaigns, while `saturatingIncrement32` separately saturates the completed-attempt total (`CampaignProgress.attempts`) at `2^32 - 1`, and `WritableCheckpoint.advanceBy_phase` maintains modular periodic saves; `atAttemptBoundary` checks `stopping` before budget exhaustion; `.refused` admission or `interval == 0` permanently disables writes (`WritableCheckpoint.refused`), and `.closing` accelerates due saves (`WritableCheckpoint.closing_due`, `WritableCheckpoint.stop_due`); `campaignStep` unpacks `CampaignProgress` on entry so compiled code may reuse `Agent` storage across the attempt (not a pure-value property), and `runAdmittedCampaign` keeps an unreachable fallback *throw* after `for _ in loop`.
- **Audit checksums, diagnostics, and streaming metrics (`lean/Acorn/Host/AgentAudit.lean`, `lean/Acorn/Host/AgentDiagnostics.lean`, `packages/acorn-worlds/AcornWorlds/Metrics.lean`):** `agentChecksum` covers learners, differential gain, planning count, seed, clock, bank, generator, replacement count (*replaced*), representation progress credit (*progress.credit*), and each unit's tester `origin`, `birth`, and `utility` bytes while omitting primitive control credit, predictions, exploration state, and observational lifetime records; `transitionChecksum` folds vacant slot words as `0xffffffffffffffff`; `imprintCensus` deduplicates across hash aliases and equal weight magnitudes; `modelDiagnostics` avoids the reset-reader traversal due to distinct aliasing semantics; `initialBehavior` hashes `"decision-stream-v1"`; and `auditDigest` and `streamingAudit` hash `"deterministic-audit-v2"` (`OutcomeFold` tracks exact affine `(multiplier, offset)` recurrence over wrapping `UInt64` via `OutcomeFold.push_apply` and `streamingAudit_eq_report`).
- **Endurance observation reduction (`lean/Acorn/Host/Endurance.lean`, `lean/AcornVerif/Endurance.lean`):** `Endurance.horizon` maps `.g90` to `200`, `.g95` to `400`, and `.g99` to `2000` (`Endurance.historyCapacity = 2000`); `Rates.note` skips `NaN`/infinities and applies `Config := ⟨role, .discounted .g99⟩` rail cutoffs `eta * 0.999` and `etaMin * 1.001` (`lower` checks `a < upper && a <= lower`); `realizedReturn` accumulates ordered `Float` (`Binary64`, trusted boundary) skipping non-finite cumulants while advancing `power`; `Reduction.ingest` counts individual non-finite scalars plus `1` if any prediction or cumulant is non-finite; `rankIndex` and `energyQuantile` compute exact integer cumulative rank crossings without float rounding; `mean` returns `none` when count is `0`; and `AcornVerif.Endurance.horizon_tail` proves analytically (via `block_power` and `gamma_values`, without replay or reflection) that every closed horizon meets the geometric truncation bound `< 2 / 10000000` for unit-bounded cumulants while leaving accumulated native binary64 rounding error and telemetry callback scheduling as separate implementation assumptions.

## Reading the viewer

The viewer is an observation tool for the active run:

- **World and goals:** what the agent has observed and which assigned goals it
  has achieved within the attempt budgets. The viewer retains the map from
  telemetry; the learner receives its local observation.
- **Predictions:** estimates for the fixed prediction questions. Predictive
  agreement compares predictions with settled finite returns.
- **Behavior and options:** action values, option selections, boundaries and
  learned model estimates.
- **Learning and resources:** step sizes, feature activity, planning updates and
  execution diagnostics.

An empty or pending measure is waiting for sufficient data. Goal outcomes
describe the selected run and its attempt budgets.
The [viewer specification](viewer-ux.md) is the detailed contributor reference
for fields, rendering, process lifecycle and persistence.

## Mechanism owners

- [PAR-1](prior-art-review.md#par-1--swifttd): SwiftTD, [AcornPrimitives.SwiftTd](../packages/acorn-primitives/AcornPrimitives/SwiftTd.lean) (repaired lag-1 meta-eligibility register update; real/rational analysis in [AcornVerif.MetaGradient](../lean/AcornVerif/MetaGradient.lean), with historical frozen-v0 executed Binary32 proofs formerly in retired *AcornVerif.CurrentMetaGradient*).
- [PAR-2](prior-art-review.md#par-2--swift-sarsa): Swift-Sarsa, [AcornPrimitives.Sarsa](../packages/acorn-primitives/AcornPrimitives/Sarsa.lean).
- [PAR-3](prior-art-review.md#par-3--horde): Horde, [AcornPrimitives.Demon](../packages/acorn-primitives/AcornPrimitives/Demon.lean).
- [PAR-4](prior-art-review.md#par-4--generate-and-test): Generate and test, [AcornPrimitives.Features](../packages/acorn-primitives/AcornPrimitives/Features.lean).
- [PAR-5](prior-art-review.md#par-5--reward-respecting-subtasks): Reward-respecting subtasks, [AcornPrimitives.Options](../packages/acorn-primitives/AcornPrimitives/Options.lean).
- [PAR-6](prior-art-review.md#par-6--potential-based-shaping): Potential-based shaping, [AcornPrimitives.Options](../packages/acorn-primitives/AcornPrimitives/Options.lean).
- [PAR-7](prior-art-review.md#par-7--options-and-interruption): Options and interruption, [AcornPrimitives.Temporal](../packages/acorn-primitives/AcornPrimitives/Temporal.lean).
- [PAR-8](prior-art-review.md#par-8--temporally-extended-exploration): Temporally extended exploration, [AcornPrimitives.Exploration](../packages/acorn-primitives/AcornPrimitives/Exploration.lean).
- [PAR-9](prior-art-review.md#par-9--intra-option-value-learning): Intra-option value learning, [Acorn.Handcrafted.TemporalControl](../lean/Acorn/Handcrafted/TemporalControl.lean).
- [PAR-10](prior-art-review.md#par-10--derived-exploration-rate): Derived exploration rate, [AcornPrimitives.Policy](../packages/acorn-primitives/AcornPrimitives/Policy.lean).
- [PAR-11](prior-art-review.md#par-11--generate-and-test-tester): Generate-and-test tester, [AcornPrimitives.FeatureLifecycle](../packages/acorn-primitives/AcornPrimitives/FeatureLifecycle.lean).
- [PAR-12](prior-art-review.md#par-12--ranked-learned-subtasks): Ranked learned subtasks, [AcornPrimitives.FeatureRanking](../packages/acorn-primitives/AcornPrimitives/FeatureRanking.lean).
- [PAR-13](prior-art-review.md#par-13--option-expectation-models): Option expectation models, [AcornPrimitives.Models](../packages/acorn-primitives/AcornPrimitives/Models.lean) over [AcornPrimitives.RankedFeatures](../packages/acorn-primitives/AcornPrimitives/RankedFeatures.lean).
- [PAR-14](prior-art-review.md#par-14--background-planning): Background planning, [AcornPrimitives.Planning](../packages/acorn-primitives/AcornPrimitives/Planning.lean).
- [PAR-15](prior-art-review.md#par-15--differential-control): Differential control, [AcornPrimitives.Average](../packages/acorn-primitives/AcornPrimitives/Average.lean).
- [PAR-16](prior-art-review.md#par-16--floatlib-rounding-theory): FloatLib rounding theory, retired; replaced by native Lean core rounding proofs in [AcornContractsVerif.CurrentRounding](../packages/acorn-contracts-verif/AcornContractsVerif/CurrentRounding.lean) and [AcornVerif.CurrentCoordinateRounding](../lean/AcornVerif/CurrentCoordinateRounding.lean), and ideal-function error proofs for `Portable.exp`, `Portable.ln`, `Portable.sqrt`, `Portable.sigmoid`, `Portable.tanh`, `PortableTrig.cos`, `PortableTrig.sin`, `PortableTrig.sincosWide`, `PortableTrig.expWide64`, `PortableTrig.expm1NegWide`, `PortableTrig.sqrtWide`, `PortableTrig.sigmoidWide64`, and `PortableTrig.tanhWide64` in [AcornVerif.PortableErrorBase](../lean/AcornVerif/PortableErrorBase.lean), [AcornVerif.PortableExpError](../lean/AcornVerif/PortableExpError.lean), [AcornVerif.PortableLnError](../lean/AcornVerif/PortableLnError.lean), [AcornVerif.PortableActivationError](../lean/AcornVerif/PortableActivationError.lean), and [AcornVerif.V2.DiagonalRtu](../lean/AcornVerif/V2/DiagonalRtu.lean).
- [PAR-17](prior-art-review.md#par-17--off-policy-option-learning): Off-policy option learning, [AcornPrimitives.Temporal](../packages/acorn-primitives/AcornPrimitives/Temporal.lean).
- [PAR-18](prior-art-review.md#par-18--off-policy-questions): Off-policy questions, retired; no owner.
- [PAR-19](prior-art-review.md#par-19--planning-after-the-action): Planning after the action, [AcornContracts.Timing](../packages/acorn-contracts-exec/AcornContracts/Timing.lean) and [Acorn.Handcrafted.StepParts](../lean/Acorn/Handcrafted/StepParts.lean).
- [PAR-20](prior-art-review.md#par-20--acting-before-learning): Acting before learning, [Acorn.Handcrafted.DrawFirst](../lean/Acorn/Handcrafted/DrawFirst.lean) over [AcornPrimitives.Options](../packages/acorn-primitives/AcornPrimitives/Options.lean) and [AcornPrimitives.Temporal](../packages/acorn-primitives/AcornPrimitives/Temporal.lean).
- [PAR-21](prior-art-review.md#par-21--real-valued-swifttd-and-streaming-retrace): Real-valued SwiftTD and Swift-Sarsa with streaming *Retrace(λ)* and *TreeBackup(λ)* (Layer-1 V2 primitive, research-only prior art), [AcornPrimitives.RealSwiftTd](../packages/acorn-primitives/AcornPrimitives/RealSwiftTd.lean); proof owner [AcornVerif.V2.RealSwiftTd](../lean/AcornVerif/V2/RealSwiftTd.lean).
- [PAR-22](prior-art-review.md#par-22--compact-continual-trunk): Compact continual trunk (*RMSNorm*, *ObGD*, and Continual Backpropagation; Layer-1 V2 primitive, research-only prior art), [AcornPrimitives.CompactTrunk](../packages/acorn-primitives/AcornPrimitives/CompactTrunk.lean); proof owner [AcornVerif.V2.CompactTrunk](../lean/AcornVerif/V2/CompactTrunk.lean).
- [PAR-23](prior-art-review.md#par-23--diagonal-real-time-recurrent-units): Diagonal Real-Time Recurrent Units (RTU) with exact online RTRL (Layer-1 V2 primitive, research-only prior art with proved source correction to Elelimy et al. Appendix E Eq. 33), [AcornPrimitives.DiagonalRtu](../packages/acorn-primitives/AcornPrimitives/DiagonalRtu.lean) over [AcornContracts.PortableTrig](../packages/acorn-contracts-exec/AcornContracts/PortableTrig.lean); proof owner [AcornVerif.V2.DiagonalRtu](../lean/AcornVerif/V2/DiagonalRtu.lean).
- [PAR-24](prior-art-review.md#par-24--latent-models-gvf-dags-and-amortized-planning): Latent action/option models, compositional GVF DAGs, and unconditional amortized Dyna planning (Layer-1 V2 primitives, research-only prior art), [AcornPrimitives.LatentActionModel](../packages/acorn-primitives/AcornPrimitives/LatentActionModel.lean) and [AcornPrimitives.AmortizedPlanner](../packages/acorn-primitives/AcornPrimitives/AmortizedPlanner.lean) alongside non-blind [AcornWorlds.MicroduckAdapter](../packages/acorn-worlds/AcornWorlds/MicroduckAdapter.lean); proof owner [AcornVerif.V2.ModelPlanWorlds](../lean/AcornVerif/V2/ModelPlanWorlds.lean).
- [PAR-25](prior-art-review.md#par-25--smdp-option-model-planner-and-acorn-agent-v20-assembly): SMDP option-model planner (`E[γ^τ]`) and isolated Layer-2 *acorn-agent v2.0* whole-agent assembly (research-only prior art), [AcornPrimitives.SmdpOptionPlanner](../packages/acorn-primitives/AcornPrimitives/SmdpOptionPlanner.lean) and `packages/acorn-agent-v2/` ([AcornAgentV2.Step](../packages/acorn-agent-v2/AcornAgentV2/Step.lean)) exposed via [Entry.WireAgent](../lean/Entry/WireAgent.lean) (`--agent v2`); proof owners [AcornVerif.V2.SmdpOptionPlanner](../lean/AcornVerif/V2/SmdpOptionPlanner.lean), [AcornVerif.V2.AgentV2Sensitivity](../lean/AcornVerif/V2/AgentV2Sensitivity.lean), [AcornVerif.V2.AgentV2SensitivityColdStart](../lean/AcornVerif/V2/AgentV2SensitivityColdStart.lean), [AcornVerif.V2.AgentV2Core](../lean/AcornVerif/V2/AgentV2Core.lean), [AcornVerif.V2.AgentV2Frame2Bridge](../lean/AcornVerif/V2/AgentV2Frame2Bridge.lean), [AcornVerif.V2.AgentV2PerceivingFrame2](../lean/AcornVerif/V2/AgentV2PerceivingFrame2.lean), [AcornVerif.V2.AgentV2RegimeShiftFrame2](../lean/AcornVerif/V2/AgentV2RegimeShiftFrame2.lean), and [AcornVerif.Targets.AgentV2Certificates](../lean/AcornVerif/Targets/AgentV2Certificates.lean).

## Boundaries

Types constrain stored words and receiver-bound state. Restored and functionally
updated values must satisfy the same admission as initial construction. Learned
code cannot import host/handcrafted owners except at explicit composition roots.
A provenance witness declares an origin; review must assess whether it is honest.
The viewer receives telemetry and requests lifecycle stop only.
The sharded executing decision registries (`lean/Acorn/**/Decisions.lean`,
namespace `Acorn.Decisions`, indexed in [decision contracts](decision-contracts.md))
register the admissions, parsers
and validity tests of the executing library for which a property of the accepted
or refused result is proved, with what each proof establishes; the
ownership audit requires a contract about the whole function whose condition
applies a kind to that function, of every registered function whose result type
is not `Decidable`
([verification](verification.md#regula-audit)). [Decision contracts](decision-contracts.md#what-carries-no-separate-contract)
lists the groups of definitions with a `Bool`, `Option`, `Except` or
`Decidable` result that carry no separate executable contract or no
registration; no check keeps that list complete.

Core calls select an explicit research profile. The [prior-art register](prior-art-review.md#current-default-qualification)
records qualification decisions. Each proof states its hypotheses, including
conditions on policies, value projection and models. In particular,
`AcornVerif.Projection` (`constant_cumulant_fixed_point`,
`constant_cumulant_fixed_point_unique`, `horizon_covers_true_bound`) shows
that `c / (1 - γ)` is the unique TD fixed point of a constant cumulant `c`
(`100` for `c = 1` and `γ = 0.99`) and that for the stated discounts in
`ModelConstants.discounts`, exact discounted returns for cumulants in `[0, 1]`
lie within `[0, 1 / (1 - γ)]` and inside `Discount.horizon`; this establishes
exact-return containment only and is not a guarantee about raw learned
estimates (active-weight sums sent to `Prediction.project`) or individual
weight coefficients staying inside the rail without clamping (while
`project_nonexpansive` assumes the target lies inside the rail and establishes
non-increasing distance rather than strict contraction, convergence, or
per-coefficient rail admissibility, and correspondence with machine-word
totality, NaNs, and infinities stays in `AcornVerif.CurrentConstants` and
executable admission contracts); `AcornVerif.Traces` separates pure decay
(`trace_decay_monotone` and `trace_geometric_bound` apply to `z_{n+1} = c · z_n`
alone, not to overall SwiftTD trace growth where active-loop `traceIncrement`
lives in `AcornVerif.StepSize`) and `pruning_implies_negligible` discards `ε`
(requiring only `ε ≤ 1` with no `0 < ε` premise) to establish `z ≤ lastAlpha`,
weaker than its name; retired frozen-v0 module *AcornVerif.CurrentMetaGradient* previously bridged the repaired
`AcornPrimitives.SwiftTd` meta-register recurrence directly to executed Binary32 steps
under explicit unclipped, non-pruned, non-overshoot, and *ulpHalf* headroom
hypotheses (*step_period2_alternating_sign_preservation_binary32*,
*step_sparse_two_step_derivative_binary32*), and proved Binary32 weight
absorption (*firstLoopElement_weight_absorbed*, *etaMin_below_absorption_threshold*)
and the control cold-start overshoot cliff (*cold_start_overshoot_cliff_binary32*,
covering all non-overshooting counts `≤ 1999` and overshooting counts `2001..16384`
with exact rational cliff between `1999` and `2000`; full contract details in
[PAR-1](prior-art-review.md#par-1--swifttd), with real/rational contrast and
fixed-step-size spectral analysis in `AcornVerif.MetaGradient`); and `AcornVerif.Rng` characterizes the exact finite bias
of multiply-high range reduction without rejection (`⌊x · n / 2^64⌋`, used by
`Acorn.Rng.Xoshiro256.nextBelow` in uniform and reservoir-tie-break selection):
`next_below_bin_card` gives exact preimage count
`⌈(k + 1) · W / n⌉ − ⌈k · W / n⌉`, `next_below_bins_within_one` proves every
bin holds `⌊W / n⌋` or `⌊W / n⌋ + 1` preimages generalized over word size `W`
so arithmetic over `2^64` is never evaluated, and
`next_below_word_bins_within_one` instantiates `W = 2^64` (for example, at
`n = 3`, bin `0` has `(2^64 + 2) / 3` preimages against `(2^64 − 1) / 3` for
bins `1` and `2`). Notable non-obvious decision contract boundaries registered in `Acorn.Decisions` (`lean/Acorn/**/Decisions.lean`) include: control-body decoding separates soundness (`Decisions.control_command`, establishing via `Json.parse_sound` that `controlCommand` accepts only bodies satisfying `Host.Viewer.ControlSpelled`, paired with `Decisions.control_command_value` binding the returned command value to `Host.Viewer.ControlSpelled`, without claiming completeness over arbitrary RFC 8259 whitespace or escapes) from completeness (`Decisions.control_command_written`, proving acceptance for any `Host.Viewer.ControlBody` whose bytes equal the exact compact UTF-8 spelling `{"cmd":"<word>"}` of a recognized command—excluding bodies with leading, interior, or trailing whitespace or escapes), while the zero-JS HTML viewer submits lifecycle controls through standard HTML forms to `POST /control/form` (`Host.Viewer.authorizeFormCommand`, backed by `AuthorizedFormCommand.post`, `AuthorizedFormCommand.token_eq`, and `authorizeFormCommand_spec`, preserving the exact same HTTP POST, `Content-Length`, body-size, and per-start token checks); `Decisions.token_matches` establishes functional equality only and makes no compiler or hardware timing claim; `Decisions.schema_covers` is sound-only because `Host.Viewer.schemaCovers` walks tables in schema order and refuses fitting tables listed in another order; `Decisions.column_fits` is complete-only over `browserColumns` × `browserSchema` (accepting unshipped columns); `Decisions.conversion_indexed` checks `.absentIndices` against the first matching `BrowserRule.each (.nullable (.range upper))` (`upper ≤ 2^31`); `Decisions.unit_feature` passes tag `0x1D` twice to `Rng.hash3` (`config.seed ^^^ 0x1D` and `0x1D`) without cancelling because `Rng.mix64` mixes the first word (including adding `0x9e3779b97f4a7c15`) before XORing the second, and masking `capacity - 1` equals `% dimension.capacity` since capacity is a power of two `≤ 2^32`; `Decisions.day_phase` partitions each day with eighth `max 1 (dayLength / 8)`, keeping overflow slots past each half's third eighth in phases `3` and `7` (for example, a 20-step day maps slots `0..9` to `0,0,1,1,2,2,3,3,3,3` and `10..19` to `4,4,5,5,6,6,7,7,7,7`); and `Decisions.snapshot_masses` specifies tie-window `0x358637bd` (`1e-6`) with `PolicySnapshot.best` folding `Binary32.Less` from action `0`. See
[learned-only binding](learned-only-binding.md) and [verification](verification.md).
