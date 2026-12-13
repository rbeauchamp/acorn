# Design and scope

## Plain-English overview

Imagine a small autonomous explorer dropped into an unfamiliar, changing wilderness with no map, no instruction manual, and no reset button. Every moment it takes in a tiny window of sights and signals, makes a choice, observes what happened next, and updates its own internal expectations on the fly—never pausing to replay recorded movies from the past and never relying on a programmer to hand-code the solution for each new landscape.

That lifelong learning loop is the core of [Acorn's mission](../MISSION.md), grounded in Rich Sutton's Options and Knowledge architecture and the Alberta Plan. Rather than treating learning, planning, and control as disconnected phases trained offline in batches, Acorn studies how an agent can continually discover useful features, turn reliable patterns into reusable multi-step skills, learn models of what those skills accomplish, and plan with those models across a single unbroken stream of experience—all inside a software design checked mathematically in Lean so structural boundaries stay honest.

This guide serves as the living technical map of how Acorn's pieces fit together today: how the continual learning loop operates, how any agent talks to both simulated grid worlds and a real-time bipedal robot interface without hard-wiring world rules into its learner, how frozen reference baselines and newer modular agents share common contracts and checkpoint guarantees, how command-line and viewer tools observe a run without interfering with decisions, and exactly which source module owns every admitted mechanism.

## Architecture overview and authority map

Acorn studies continual prediction, representation, and temporally extended control from one unbroken experience stream under [Acorn's mission](../MISSION.md). This page owns current implementation coverage and mechanism ownership across Acorn's executing agents:

- **Federated 4-layer architecture and frozen comparator:** Acorn separates frozen Layer-0 contracts and worlds (`packages/acorn-contracts-exec/`, `packages/acorn-contracts-verif/`, `packages/acorn-worlds/`), reusable Layer-1 primitives (`packages/acorn-primitives/`), isolated Layer-2 competing agents (`packages/acorn-agent-v2/`, OR-4 continual-plasticity candidate `Acorn.R2A2Cap.r2a2CapWireFactory`, and OR-1 selective-latching memory candidate `Acorn.Cslu.csluWireFactory` over `wire-agent`), and Layer-3 frozen reference comparator *acorn-baseline* *v0* (`lean/Acorn/Handcrafted/`, `acorn-core`, `microduck-host`). See [architectural foundation](architecture-foundation.md) and [ADR-0006](adr/0006-four-layer-federated-architecture-and-frozen-v0-comparator.md).
- **Related single-owner documents:** [prior-art review](prior-art-review.md) owns technical admission, derivations, adaptations, and qualification decisions; [learned-only binding](learned-only-binding.md) owns authored departures (D1–D8); [mission contract](mission-contract.md) and [ADR-0001](adr/0001-four-mission-contracts-and-postcondition.md)–[ADR-0005](adr/0005-rung-1-withdrawal-and-frame-1-retirement.md) own the four mission contracts and retired Rung-1/Frame-1 lessons; [baseline assessment](baseline-assessment.md) and [ADR-0008](adr/0008-band-2-v2-plasticity-falsification-and-or4-pivot.md) own baseline scorecards and Band-2 diagnostic outcomes; [verification](verification.md) owns gate, native, and Regula proof audits; and [frontier](frontier.md) owns open research questions (RQ1–RQ4).

## The learning loop

OaK's architecture (Sutton, [RLC 2025 talk](https://oaklab.ai/posts/the-oak-architecture); [Amii overview](https://www.amii.ca/videos/oak-architecture-rich-sutton-rlc2025)) follows the FC-STOMP progression: feature construction, subtasks, options, models, and planning. On every step, a world supplies a percept (observation plus reward), the agent updates its features, predictions, and values, and returns an action without replaying past transitions.

In frozen *v0*'s `ranked` configuration ([agent driver](../lean/Acorn/Handcrafted/Agent.lean)), five mechanisms interact:

1. **Features** combine authored input channels with a bank of generated random projections (*imprints*) replaced at a declared rate by contribution utility.
2. **Predictions** estimate future signals using fixed on-policy general value functions (GVFs) whose bucketed predictions feed back as features.
3. **Subtasks** bind three option slots to the highest-ranked positive Demon-0 imprint weights with held running-maximum bonuses.
4. **Options** are multi-step policies selected and interrupted by a meta-controller (or interrupted when an option's own persistent exploration draw starts a run); every non-executing option also learns off-policy from each executed action.
5. **Models and planning** learn each option's cumulative reward, a transition model over up to 63 ranked feature slots, and a residual with per-action deviations, backing up option values under current meta-controller weights at free boundaries (at the current feature vector and one recently seen vector from `RecentFeatures`, with no experience replay).

In Layer 2, competing zero-departure agents (`Acorn.V2.Agent.v2WireFactory`, `Acorn.R2A2Cap.r2a2CapWireFactory`, and `Acorn.Cslu.csluWireFactory`) interact with worlds over the pure Layer-0 `Acorn.Wire` binary protocol (`wire-agent`). Complete OaK utility feedback, general learned recurrent state, and learned prediction questions remain open research targets ([frontier](frontier.md), [roadmap](roadmap.md)).

### The interface between the agent and a world

Frozen *v0* codes against an abstract [`Interface`](../packages/acorn-contracts-exec/AcornContracts/Interface.lean) fixing symbol-array shape, declared prediction signals and horizons, primitive action count, maximum observation words, reserved feedback channels (`Interface.reserved` checks wrapping `UInt64` distance `(channel - feedback).toNat < layout.length` over `layout = .g99 :: signals`), and world [timing](#the-time-a-world-declares) (which indexes the agent's types). Layer-0 polymorphic Track-B agents code against `PolyInterface` (`StructuredObs`, step-varying `ActionMask`, `PolyPercept`, `PolyAction`) over `Acorn.Wire` ([architectural foundation](architecture-foundation.md#41-package-and-seam-topology)).

Each step delivers one **percept** (a **frame** plus the preceding transition's reward). A frame contains:

- **words:** opaque `(channel, UInt64)` pairs hashed into features;
- **symbols:** fixed-shape `UInt64` codes sampled by generated projection features (task words laid over symbol positions in Grid; 64 depth zones in Microduck, constant when no depth sensor is present; symbol-free worlds tracked in `#175`);
- **signals:** one cumulant per declared prediction question;
- **declared potentials** (read only by the `spatial` profile) and the **achievement event** ([D8](learned-only-binding.md#d8--achievement-event--step-10), which forces option stopping without entering the coder).

The agent returns one action index below the interface's action count ([`Agent.act`](../lean/Acorn/Handcrafted/Agent.lean)). World-independent agent modules import no host or world module (enforced fail-closed by `AcornTools.Boundary.Audit`), and each frame activates at most a fixed bounded feature count (`Agent.frame_length`).

### The two parts of a step

Every frozen-*v0* step splits into two pure parts ([`StepParts`](../lean/Acorn/Handcrafted/StepParts.lean)):

- **`Agent.choose`** advances the clock, encodes the frame, and selects an action.
- **`Chosen.learn`** finishes the step: off-policy option updates, primitive credit, prediction demons, and the feature tester.

`PredictionControl` (`lean/Acorn/Handcrafted/PredictionControl.lean`) reads prediction feedback before updating demons and observes host gain after consumers use its prior value; attempt boundaries never reset learner state. `Agent.retire` (`lean/Acorn/Handcrafted/Agent.lean`) skips the tester in frozen profiles and otherwise runs it only after all frame consumers. Saturating counters (`EpisodeTrace`, `TemporalControl.Episodes` in `lean/Acorn/Handcrafted/AgentEpisodes.lean`) track option episodes without storing runtime history and enforce `TemporalControl.ExecutingUnlinked` structurally on every `Agent`, `AgentImage`, and admitted checkpoint (`TemporalControl.option_episodes`).

A [`StepOrder`](../packages/acorn-contracts-exec/AcornContracts/Timing.lean) fixed at construction selects one of three step schedules:

1. **`learn-then-act` (default):** Both parts run before the action is released (`Agent.act_parts` proves they compose to `Agent.act`).
2. **`plan-after-act` ([PAR-19](prior-art-review.md#par-19--planning-after-the-action)):** The host releases the action after `Agent.choose`, deferring free-boundary planning (`TemporalControl.planAfter`) to the start of `Chosen.learn`. It matches `learn-then-act` whenever no meta decision is drawn (`Agent.actOrdered_undrawn`, `TemporalControl.atBoundary_meta`) and on every step when `--planning none` (`Agent.actOrdered_unplanned`, `TemporalControl.planFree_cleared`, `TemporalControl.select_cleared`). With expectation planning, deferring planning changes the frozen meta-controller snapshot read by `TemporalControl.dispatchMeta`, `TemporalControl.closeOption`, `TemporalControl.learnMeta`, `TemporalControl.followOptions`, and `Agent.observe`, and causes the meta-controller's stored lag (`Controller.valuesStep_lag`) to predate that frame's planning update (*planning_lags*).
3. **`act-then-learn` ([PAR-20](prior-art-review.md#par-20--acting-before-learning), [`DrawFirst`](../lean/Acorn/Handcrafted/DrawFirst.lean)):** The host releases the action after `TemporalControl.drawFirst`, which takes no reward parameter (`Agent.choose_reward`), moving all reward-reading writes (`TemporalControl.settle`, `TemporalControl.startOption`, `TemporalControl.settle_started`, `Skill.optionCredit`, `Skill.creditTemporal`) into `Chosen.learn`. `TemporalControl.drawFirst` still reads the frame's achievement event ([D8](learned-only-binding.md#d8--achievement-event--step-10)), which determines Grid reward (`StepResult.reward_completion`). It differs from `plan-after-act` only when an option starts (drawing its first action from its frozen policy before terminal/meta/settlement writes) or closes at a discounted free dispatch (where terminal credit follows the assignment refresh).

| Draw | What it reads | Active theorems |
|---|---|---|
| Served exploration step | Repeats active run's action with no draw; reports controller values | `TemporalControl.serve_frame`, `TemporalControl.serve_undrawn` |
| Primitive draw | Persistent draw from prior primitive weights and current rate | `TemporalControl.choosePrimitive_snapshot`, `TemporalControl.select_keeps` |
| Continuing option | Frozen option policy before any learner or objective write | `Skill.decide_policy`, `Skill.step_drawn`, `TemporalControl.prepare_lifecycle` |
| Meta draw (`learn-then-act`) | Meta-controller after assignment refresh and this frame's planning | `TemporalControl.atBoundary_meta` |
| Meta draw (`plan-after-act`, `act-then-learn`) | Meta-controller after refresh and before this frame's planning (no reward writes under `act-then-learn`) | `TemporalControl.atBoundary_unplanned`, `TemporalControl.select_unplanned` |
| Starting option first action | Policy after terminal credit & settlement (`learn-then-act` / `plan-after-act`) or frozen pre-credit policy (`act-then-learn`) | `Skill.beginTemporal_policy`, `TemporalControl.settle_started` |

In every order, `Agent.choose` leaves primitive weights and prediction demons untouched (`Agent.choose_keeps`), `Chosen.learn` never touches the action RNG (`Chosen.learn_rng`), and the host attempt protocol (`packages/acorn-worlds/AcornWorlds/Attempt.lean`) proves that releasing between parts agrees with one pure fold `Attempt.complete` on run state, outcome, and refused-action stage (`DecisionInput.chooseOwned_release`, `runAttemptSteps_complete`, `runReleasedSteps_complete`, `runAttempt_complete`, `Attempt.complete_learned`; timing, observer effects, and resource counters sit outside partial correctness).

### The generator's words at a greedy decision

One action RNG serves both exploration and greedy tie-breaking ([`Policy`](../packages/acorn-primitives/AcornPrimitives/Policy.lean)). `PolicySnapshot.candidates` collects actions within the tie window of the maximum; a greedy draw runs an ordered size-one reservoir over candidates (`reservoir`, `reservoir_nonempty`) and then draws and discards one word for every non-candidate action. Consequently, every greedy decision steps the RNG once per action—nine times on Grid—regardless of values (`PolicySnapshot.greedy_rng`, `PolicySnapshot.greedy_action`, `PolicySnapshot.greedy_full`).

Fixing the draw count decouples RNG position from value-dependent tie counts: for any two policies sharing an exploration rate and generator, both persistent and plain draws leave identical RNG state, committed run, and exploration flag (`PolicySnapshot.drawPersistent_rate`, `PolicySnapshot.draw_rate`, `PolicySnapshot.drawPersistent_decision`, `PolicySnapshot.draw_decision`, `PolicySnapshot.drawPersistent_full`, `PolicySnapshot.draw_full`). Discarded words are charged as `reservoirDraw` steps and never affect the chosen action.

### Step-work accounting and runtime resource bounds

Executing step work is bounded at two layers:

- **Algebraic costed definitions (`packages/acorn-contracts-exec/AcornContracts/Cost.lean`):** `Acorn.CostedWith` (parameterized over local site types, with `Acorn.Costed := Acorn.CostedWith Acorn.Site`) wraps executing numerical kernels so every value agrees identically with its uncosted execution while counting site visits (`Acorn.Library.passes` tracks exact loop passes across Lean library traversals). Frozen *v0* loops are bounded by interface width, feature capacity, and ranked width (`Agent.frame_length`, `rankWidth_budget`).
- **Compiled IR and C resource enforcement (`lean/AcornTools/Native/RuntimeResources.lean`):** Every admitted executing module passes closed-subset IR/C audits covering 64-bit object sizing, per-function IR-to-C correspondence, package CPU/heap ceilings, Kosaraju SCC allowlisting, codec bounds, and `CostedWith` escape/linear-primitive rules ([architectural foundation §4.2](architecture-foundation.md#42-five-anti-gaming-mechanisms-in-layer-0-and-their-exact-scope), [verification](verification.md#build-and-source-inventory)). Executing-agent work-bound correspondence for Layer-2 agents is tracked in `#90`.

### The time a world declares

Each world declares [`Timing`](../packages/acorn-contracts-exec/AcornContracts/Timing.lean) in its interface: either `synchronized` (the world waits for each action, as in `Grid.interface_timing` and enforced on `AgentConstruction.runCampaign`) or `wallClock` with a declared action cycle and positive latency (enforced by type in Microduck's `Idle.start`, `Loop.start`, `Reached.declared`, `Idle.declared`, `Awaiting.declared`, `Stage.declared`).

For wall-clock worlds, instants are exact monotonic nanosecond naturals (`Pace.boundary`, `Pace.deadline`, `Pace.meets`, `Pace.meets_index`, `Pace.meets_begun`, `Pace.first`, `Pace.first_starts`, `Pace.first_least`, `Pace.first_within`, `Pace.met_gap`). **A missed deadline is a fault during which the preceding action holds until its declared lapse, after which the world's default applies:** `Force`, `Standing`, `Standing.during`, and `Pace.outcome` prove exact fault intervals (`Pace.outcome_action`, `Force.named_lapse`, `Pace.outcome_fault`, `Pace.step_fault`, `Pace.step_holds`, `Pace.step_lapsed`, `Pace.step_action`, `Pace.step_faultless`). `microduck-host` (`Acorn.Host.Microduck.Driver`, `Acorn.Host.Microduck.Loop`) evaluates these pure verdicts against the OS monotonic clock and counts every late release; world enforcement of a standing remains an external world assumption.

Feedback-channel isolation is also typed on the interface: `Frame.clear` proves no world observation uses a reserved feedback channel (`feedbackWords_reserved`, `Agent.words_disjoint`). `predictionBucket` bounds bucket indices (`predictionBuckets`) while keeping native float floor/cast as a runtime boundary, and `Rng.hash3` mixes tiling salt before channel XOR (`Rng.hash3_eq_iff`, [hash proofs](../lean/AcornVerif/CurrentHashes.lean), with `unit_tag_tiling` noting channel `0x1D` overlap only when `0x1D < config.tilings.toNat`; standard uses 8 tilings).

### The demonstration world

The grid world ([`Grid.interface`](../lean/Acorn/Handcrafted/GridWorld.lean)) fixes 131 symbol positions, 10 extra prediction signals, 9 actions (four moves, wait, harvest, craft axe, craft boat, eat), at most 413 words (381 adapter sensor words via `Grid.sensorWords_length` plus 32 reserved `Grid.seatWords` via `Grid.frame_room`), feedback channels starting at `0x50`, and `synchronized` timing. `Agent.grid_inputs` (`lean/Acorn/Host/AgentInterface.lean`) and `Grid.sensorWords_clear` prove exact input binding; `Agent.callbacks_act` binds the default host step; and `Agent.restore_exact` proves exact restoration.

The grid supplies an 11 × 11 local patch, energy, inventory, and a 13-goal authored curriculum (reward `1` on achievement, `0` otherwise, with no action-effect model given to the learner) across `packages/acorn-worlds/AcornWorlds/{Observation,Action,Task,Terrain,WorldState,WorldObservation,Curriculum}.lean`:

- `Goal.find` shares `.reach`'s `GoalFamily` with fixed concealed cue `Rng.hash3 5 0 0`; `Action.fromIndex` (`≥ 9` → `.eat`) and `TileKind.fromCode` (`≥ 7` → `.ore`) provide total fallbacks.
- `floor32` preserves `±0`, `±∞`, and `NaN` payloads (`floor32_exceptional`), `@[noinline] def castWord` normalizes `NaN` to quiet `NaN` `0x7ff8000000000000` (mapped to `0` by `Conversion.toI64`), `lattice` scales an upper 32-bit hash by `2^-32` (may round to `1.0`), and `terrain` XORs seed with `0xe1e0e1e000000001` (elevation), `0xe1e0e1e000000002` (moisture), `7` (tree/forest), and `9` (stone/ore).
- `World.occupancy` indexes food then deer into a coordinate `Std.TreeMap` without RNG draws; `World.taskObservation` and `World.Attained` compute survive elapsed time via saturating `world.time.toNat - world.goalStart.toNat` while *world.time* wraps modulo `2^64`.

### World guarantees, certificates, visits, and mission-contract linkage

Universal generator theorems, per-seed replay certificates (`world-certificates`), concealed-target visit worlds (`Host.Goal.find`, `acorn-core visits`, `lean/Acorn/Host/Visits.lean`, `Host.targetHoldsBody`, `Host.visitDecisions`), and the four mission contracts (`WorldInterface`, `BigClass`, `OneStream`, `StreamPostcondition`) plus the agent-polymorphic Frame-2 ladder (`TrackBRung`) are specified and maintained in [the mission contract](mission-contract.md) and [ADR-0001](adr/0001-four-mission-contracts-and-postcondition.md)–[ADR-0005](adr/0005-rung-1-withdrawal-and-frame-1-retirement.md). In particular:

- **Universal vs. certificate-selected properties:** Universal generator theorems hold for every seed without proving goal reachability or map connectivity; per-seed replay certificates establish reachability for a single seed only.
- **Why visits restart the world while preserving agent memory ([ADR-0002](adr/0002-world-restart-vs-continuous-agent.md)):** Persistent worlds allow a memoryless agent to park on a solved goal; restarting the world between visits with a fresh initial result (`Host.runVisitDecisions`) forces any repeated-visit gain to come from retained agent memory. Historical frozen-*v0* Rung-1 concealed-target proofs were withdrawn as toy-world targets and archived in Git history (former *AcornRung1Archive*, [ADR-0005](adr/0005-rung-1-withdrawal-and-frame-1-retirement.md)), superseded by Frame 2 ([architectural foundation §4.2](architecture-foundation.md#42-five-anti-gaming-mechanisms-in-layer-0-and-their-exact-scope)).
- **Visit host boundary:** `acorn-core visits` refuses targets containing the spawn box (`Host.targetHoldsBody`), checkpoints only at visit boundaries, and leaves crash termination outside partial-correctness theorems.

### Attempts of a campaign in the kernel

Single-attempt correspondence links each grid campaign attempt to its own `Kernel` closed loop (`Host.Attempt.Reaches`, [runner proofs](../lean/AcornVerif/CurrentRunner.lean)):

| Property | What is proved | Theorems |
|---|---|---|
| Accepted passes of an attempt | At every step order and valid construction, after any number of accepted passes, the kernel loop holds the world and carried result, kernel memory and agent share identical learners, and each host action decodes the kernel action. | *attempt_closed_loop*, *attempt_simulation* |
| Every pass along the run | Every intermediate pass lies on the run with matching world, carried result, learners, and decoded action; passes from an attempt are unique. | *attempt_each_action*, *reaches_split*, *reaches_unique* |
| Completed attempt close | A non-refused `Attempt.complete` result closes a reached attempt within fuel, preserving world, carried result, fingerprint, and learners while recording attempt accounting. | *complete_reaches*, *close_run* |
| Campaign boundary step | Whenever `Host.campaignStep` returns a next progress, the started attempt reaches its close in accepted passes within the step cap with matching kernel correspondence. | *campaignStep_closed_loop*, *campaignStep_reaches* |

**Explicit boundaries:** A campaign is not one single kernel loop because `Host.Attempt.start` installs a new goal between attempts; chaining attempts across `Acorn.Host.Forever` (`Entry.Forever.unbounded`) remains [Obligation 2](mission-contract.md#open-obligations); refused actions have only `Attempt.complete_learned` and step-total overflows exit with error; correspondence relates learners rather than host lifetime observations; and native compilation fidelity is assumed.

### An embodied world: the Microduck

Acorn's embodied world targets [Pollen Robotics](https://pollen-robotics.com/microduck/)' [Microduck](https://github.com/pollen-robotics/microduck) biped daemon over JSON-RPC Unix sockets (`microduck-host`, built under `#95`; world-class formalization tracked in `#173` and `#236`). Pure definitions live in `packages/acorn-worlds/AcornWorlds/Microduck/{Action,Bridge,Sensing,Decimal,Wire}.lean`, `lean/Acorn/Host/Microduck/{Session,Loop,Transport,Driver}.lean`, and `lean/Acorn/Handcrafted/Microduck.lean` (with injective Layer-0 adapter `AcornWorlds.MicroduckAdapter` for Layer-2 agents).

**Actuation boundary (not a departure):** Clients send high-level **intents** (velocities or named skills), never joint torques; the vendor daemon's pretrained networks own gait, balance, and motor writes, sitting strictly on the world side of the [learned-only binding](learned-only-binding.md). Consequently, every Microduck result concerns control over intents, never learning to walk, and simulator networks can differ from stock robot networks.

**Ten closed actions (`Action`) and pacing:** `still` (0), `forward` (0.3 m/s), `turnLeft` / `turnRight` (1.5 rad/s) carry no fixed duration; skills/postures carry declared durations: `kickLeft` / `kickRight` (0.6 s), `sit` / `stand` (1.2 s), `roll` (1.4 s), `pick` (3.0 s). Pace is 200 ms per cycle with 1-cycle latency. `Action.next` / `Bridge.next` computes the first cycle after `release + duration + transit` (`Action.next_covers`, `Action.next_least`, `Bridge.next_covers`) so no percept falls inside a running skill. `Command` is a closed finite type with no power-cut, reboot, or policy-disable constructor (`Action.commands_powered`, `Action.commands_head`, `Action.commands_toggle`, `Command.line_asked`, `spelling_twist`, `parse_request`).

**Bounded velocity hold and lapse safety (`Bridge`):** The daemon zeroes velocities after 500 ms. `Bridge.tick` resends nonzero velocities every 100 ms (`Declared.gap` = 50 ms, transit = 10 ms; `160 ms < 500 ms` via `keep_declared`) ONLY until a 2-cycle grace past the next deadline (`Bridge.ends_held`, `Bridge.ends_covers`, `Bridge.ends_bounded`, `Bridge.tick_keeps`, `Bridge.tick_fresh`, `Bridge.release_fresh`), then stops resending so the daemon safely lapses to `Declared.rest` (`Bridge.force`, `Bridge.fault_named`, `Bridge.release_named`, `Bridge.ticks_named`, `Bridge.ticks_sent`, `Bridge.tick_lapsed`). Action outcomes (`Action.outcome`, `Action.outcome_judged`, `Action.outcome_accepted`, `Bridge.release_outcome`) classify `refused`, `unanswered`, `unexecuted`, `unchanged`, and `executed` from daemon replies and weak policy-label checks (`Sent.answer_iff`, `Sent.reply_iff`, `Idle.hear_shown`, *Action.shows_iff*).

**Exact integer sensing and JSON-RPC wire admission (`Decimal`, `Sensing`, `Wire`):** Host sensing stores zero floats: JSON decimals (`Numeral.Formed`, `Numeral.scan_formed`, `Numeral.scan_chars`, `Value.numeral_iff`, `Decimal.read_iff`) convert by exact integer arithmetic to nearest bounded 16-bit integers (`Decimal.fixed`, `fixed_nearest`, `read_nearest`, `kept_nearest`, `Declared.milli`, `Declared.range`) without forming oversized powers of ten (`Decimal.magnitude_vanishes`, `Decimal.magnitude_beyond`, `Decimal.shift_between`). `State.read` and `Depth.read` refuse malformed frames whole (`State.read_iff`, `Depth.read_iff`, `Depth.read_distances`, `Policy.named_iff`), keeping 15 joints, optional rates/gain/limits, gravity, trunk turning rate and height, and 64 depth zones (`Reading.age_exact`, `Reading.age_ahead`, `Stamp` distinct from host `Instant`, deliberately omitting 14 non-retained daemon fields while still validating 8×8 depth dimensions and 3-element `"odom.position"`). `Line.read` partitions JSON-RPC 2.0 lines into state, depth, unread, notice, result, fault, or `.invalid` (`Line.read_state`..`Line.read_invalid`).

**Typed host phases, loop, and trusted transport (`Session`, `Loop`, `Transport`, `Driver`):** `Idle` and `Awaiting` phases carry reachability derivations (`Reached`, `Idle.declared`, `Awaiting.declared`, `Idle.sense_iff`, `Idle.sense_age`, `Idle.heard_frames`, `Awaiting.release_iff`, `Awaiting.release_fresh`, `Awaiting.release_standing`, `Awaiting.release_fault`, `Awaiting.tick_named`). `Loop` enforces four stages (`ready`, `choosing`, `released`, `learning`) with `Stepper.ofAgent` under `actThenLearn` (`Stage.step_sent`, `Stage.step_learning`, `Stage.step_sense`, `Stage.step_tick`, `Stage.step_sends`, `Stage.step_fresh`, `Stage.react_refused`, `Loop.step_release`, `Loop.at_later`, `Ran.counts`). `Acorn.Host.Microduck.Transport` validates socket paths (`Acorn.Host.Microduck.admitSocketPath`, `Acorn.Host.Microduck.socketFileTypeAllowed`), spawns `/usr/bin/nc -U -- <socket>` (`Acorn.Host.Microduck.ncArgs`), bounds lines at 1 MiB (`Acorn.Host.Viewer.LineDecoder`) and queue at 1024 (`Acorn.Host.Microduck.HeardQueue`), and runs `Acorn.Host.Microduck.Driver` on a 20 ms target tick with *IO.hasFinished*-gated task completion, reporting exit status `2` (CLI refusal), `1` (transport/early close), or `0` (duration complete); un-timed child wait/reader join in shutdown, `Transport`, OS scheduling, and daemon expiry behavior remain trusted boundaries.

**Interface, departures, and depth-and-tilt goal latch (`Acorn.Handcrafted.Microduck`):** Exposes 64 depth-zone symbols, 4 signals (nearness and fall at horizons 0.9 and 0.99), 10 actions, ≤ 48 words (`entries_distinct`, `channel_injective`, `channel_clear`, `became_injective`, explicit presence words via `entries_presence`, `symbol_valid`, `symbols_missing`), feedback from `0x50`, and wall-clock timing (`interface_timing`, `interface_actions`)—declaring departures [D1](learned-only-binding.md#d1--hand-authored-channels--step-2), [D5](learned-only-binding.md#d5--prediction-targets--step-2), and [D8](learned-only-binding.md#d8--achievement-event--step-10) with no authored subtask potentials. Nearness requires an upright trunk (`upright_iff`, upward gravity below `-967` thousandths), depth age `< 0.5 s` (`fresh_level`), and a top-two-row valid return `< 300 mm`; clear requires upright, fresh, and all top-two-row cells status `255` or valid `≥ 400 mm` (`near_symbols`, `clear_symbols`, `near_clear`). A host latch starts disarmed, arms on clear, disarms on near (`arm_near`, `arm_clear`, `arm_keeps`, `arm_held`, `achieved_iff`, `Reached.latch`, `Idle.sense_held`), yielding reward `1` only on near-while-armed (vulnerable only if a hardware sensor drops out to status `255` at close range). Simulator checks ([microduck-depth-and-tilt](studies/microduck-depth-and-tilt/results.md)) confirmed walking tilt `≤ 5.1°` and zero false clear frames at a wall (geometry argues a flat floor returns `> 450 mm` when upright); behavior during active learning/falls, unexercised posture transitions, `sit` duration, and hardware sensor dropout rates remain **UNKNOWN**.

### The OaK picture and the executed agent

[Oak Lab's archived mission diagram](https://web.archive.org/web/20260909143403/https://oaklab.ai/mission) depicts OaK as five boxes and seven edges (experience → state features → subproblems → options & values ↔ option models, plus planning back into options & values). The formal OaK signature (*Oak*, historically *packages/acorn-contracts-verif/AcornContractsVerif/Oak.lean*) states that diagram as a type whose edges (**arrows**) restrict what each box reads: the planning arrow reads models, options/values, and a feature vector—never a frame, reward, or host event. Any extra read from a percept (*Oak.Extra*) requires a mandatory `departure : Departure` field checked by review against producing code. *Oak.toAgent* composes the arrows once per percept (`perceive → pose → solve → model → plan → act`; *Oak.step_congr*). *Oak.Conforms* states whole-agent equivalence (non-vacuous only via its concrete arrow types, since *Oak.conforms_coarse* is trivially inhabited); *Oak.Realizes* states lens-like isolation for a single operation (*restores*, *writes*, *reads*).

In frozen *v0*, key architectural boundaries hold (verified by active executing theorems and archived off-gate *CurrentOak* / *CurrentAccounting* proofs):

- **Planning isolation:** The planning boundary reads option models, meta values, stored `RecentFeatures`, reward rate, and exploration rate ([D6](learned-only-binding.md#d6--exploration-rate--step-9))—never frames, rewards, or host events—and writes only the planning view (`planFree_keeps`).
- **Coder and extra arrows:** Feature encoding reads only bank, frame words, feedback words, and symbols; the three extra arrows from a percept are declared potentials ([D2](learned-only-binding.md#d2--spatial-potentials--step-10)), prediction signals ([D5](learned-only-binding.md#d5--prediction-targets--step-2)), and the achievement event ([D8](learned-only-binding.md#d8--achievement-event--step-10)).
- **Achievement event and stopping:** Inside stopping decisions, the achievement event forces ending with reason `goal` (`Skill.goal_ends`), and under `act-then-learn`, `TemporalControl.settle` passes the event only to `TemporalControl.startOption` (`TemporalControl.settle_started`).
- **Accounting isolation:** Host lifetime accounting (`Agent.recordEnvironment`, `Agent.recordAttempt`, censoring) writes observations only and is unread by any decision at any step order.

**Open structural gaps between frozen *v0* and the ideal *Oak* diagram:**

1. Frozen *v0* does not construct a full *Oak.Conforms* instance separating *pose*, *solve*, *model*, and *act* from the composed step.
2. The executed step order (`learn-then-act`, `plan-after-act`, or `act-then-learn`) differs from *Oak.toAgent*'s `learn → plan → act` schedule.
3. The feature tester (`Lifecycle.score`, [D7](learned-only-binding.md#d7--feature-tester-schedule--step-2)) reads outgoing weights across controllers, options, models, and demons—an extra cross-box utility-feedback edge not captured in a perception-only box.
4. Option models read current value functions at termination ([PAR-13](prior-art-review.md#par-13--option-expectation-models)).
5. No single theorem traces the achievement event end-to-end through `TemporalControl.selectWithOperations`, `TemporalControl.atBoundary`, and `TemporalControl.drawFirst` (the clean closing statement parameterizes the composed step by an abstract stopping rule without passing the event).
6. Campaign-wide chaining remains [Obligation 2](mission-contract.md#open-obligations), and whether any composition learns effectively remains governed by formal contracts and pre-registered studies.

## Implementation scope

The [Alberta Plan](https://arxiv.org/abs/2208.11173v3) (Sutton, Bowling & Pilarski) supplies the twelve-step roadmap. Status below reflects frozen *v0* plus active Layer-1/2 research directions:

| Step | Focus | Acorn's implementation scope |
|---|---|---|
| 1 | Fixed-feature learning | Per-weight step-size adaptation (`SwiftTd`, `RealSwiftTd`, and OR-4 `AcornPrimitives.R2A2Cap`). |
| 2 | Representation search | Generated projection imprints over kind patch + task words replaced by relative generate-and-test (PAR-4, PAR-11); authored channels remain in *v0*. |
| 3 | Predictive questions | Fixed on-policy GVF questions about behavior (D5). |
| 4 | Choosing actions | On-policy action-value control with Swift-Sarsa ([PAR-2](prior-art-review.md#par-2--swift-sarsa)) in place of actor-critic (chosen algorithm, not an `Acorn.Departure`; exploration consequences declared in [D3](learned-only-binding.md#d3--exploration-duration--step-9), [D6](learned-only-binding.md#d6--exploration-rate--step-9)). |
| 5 | Long-run prediction | Average-reward GVFs absent. |
| 6 | Continuing decisions | Differential-control research integration (PAR-15, demoted). |
| 7 | Planning with differential values | Approximate option planning under both discounted and differential criteria. |
| 8 | Integrated model-based prototype | Option expectation models over a ranked feature subset planned with current values (*v0*); latent/SMDP option models in Layer-1 V2 (PAR-24, PAR-25). |
| 9 | Exploration and search choices | Declared εz-greedy rate/duration; bounded `RecentFeatures` sweep (prioritized search control open, `#15` OR-3). |
| 10 | Abstraction through STOMP | Ranked subtasks, off-policy option learning, option expectation models, and planning. |
| 11 | Complete OaK | Absent; full closed-loop utility feedback remains open (`#18` OR-2). |
| 12 | Assisting other intelligences | Out of scope. |

An **imprint** is a generated projection feature ([PAR-4](prior-art-review.md#par-4--generate-and-test), [PAR-11](prior-art-review.md#par-11--generate-and-test-tester)); replacement zeroes outgoing weights and clears dependent state without altering authored input channels or tile features. **Implemented** means an executable owner exists; **admitted** means technical integration contracts pass; **qualified for default use** requires prospective evidence and an explicit promotion decision ([qualification register](prior-art-review.md#current-default-qualification)). Register prefixes: **PAR** (prior-art/local mechanism), **INC** (inconclusive, unadmitted), **D** (authored departure), **F** / **RQ** (open research question).

## Agent configurations

The [launcher](../scripts/start.sh) supplies default walkthrough settings; during development, running any agent binary outside the closed list in [running a program](../CONTRIBUTING.md#running-a-program) requires explicit owner authorization.

Layer-2 wire agents run via `wire-agent` (`--agent v2` for `Acorn.V2.Agent.v2WireFactory`, `--agent r2a2cap` for `Acorn.R2A2Cap.r2a2CapWireFactory`, `--agent cslu` for `Acorn.Cslu.csluWireFactory`, default frozen *v0*). Frozen *v0*'s `acorn-core demo` requires an explicit `--research-profile` (a named mechanism bundle):

| Profile | Configuration | Checkpoints |
|---|---|---|
| `ranked` | Hierarchical control with ranked learned-feature subtasks, every-step primitive credit, and declared εz-greedy exploration. | Supported |
| `primitive` | Primitive control only (no option hierarchy). | Unsupported |
| `boundary-credit` | Ranked hierarchy deferring primitive credit across option spans to the next primitive decision. | Unsupported |
| `annealed` | Ranked hierarchy with prescribed exploration-rate decay schedule. | Unsupported |
| `spatial` | Hierarchy with hand-authored spatial subtask potentials (D2). | Unsupported |

### Learning objective

`--criterion` selects `discounted` (default) or `average-reward` (differential control, [RQ4](frontier.md#rq4--continuing-control-and-exploration)) independently of profile. Checkpoints record their criterion and refuse mismatches without conversion.

### Checkpoints

A frozen-*v0* format-21 checkpoint (magic `OAKCKPT\x01`, `FeatureConstants.checkpointMagic`) serializes the exact agent image (`AgentImage`, storing `TemporalControl` with its `AgentImage.aligned` and `AgentImage.episodes` invariants while omitting the type-indexed `PlanningSelection`): representation bank, RNG (`Xoshiro256.shuffle` / `shuffleLoop_permutation`), tester state, every learner's weights, log step sizes, and eligible-slot transient registers (`NumericState.stateChecksum` folds `(weight.bits, beta.bits)` with `Rng.fnvOffset` and 13-bit left rotation), option models (`ModelAge` hashes `0..128` ages with tag `0x6f7074696d65` under `.differential`), option trajectories, process-local dispatch references (`CommittedRun`, `Closing.oldOwner` via `FreeDispatch.install_retains_owner`), cached predictions, planning words, deferred span, action RNG, last decision (`PolicyDecision.stored`, `PolicySnapshot.best`, `PolicySnapshot.expected`, `PolicySnapshot.mass`), recent feature sets, primitive credit, gain, rate schedule, and lifetime observations (`Lifetime.historyBin`, `Lifetime.cycleBin`, `maxSettlement = 600`, `DemonStats.start`, `Stats.recordDemons`, `Agreement.countLimit = 2^64 - 1`). Derived fields (step-size rails, `alpha`, projection bank, ranked position table, settlement horizon) recompute on load.

Admission uses exact bounded codecs (`packages/acorn-contracts-exec/AcornContracts/{Admission,Codec,Format,SignalValues,Envelope}.lean`, `packages/acorn-primitives/AcornPrimitives/Agreement.lean`): `Interval32`/`Symmetric32`/`Bounded32.admit` enforce ordered finite bounds; `Agreement.admitSquared` refuses non-finite values with sticky channel faults (`Channel.fault_no_score`, `aggregateAll_missing`, `displayScale = 1000000`); `Cumulants` indexes frame signals by `List Discount`; `binary32Codec`/`binary64Codec` preserve raw IEEE bits including `-0.0`; `decodeListInto` runs in constant stack; `vectorCodec` reads fixed schema lengths; and `Format.Exact` / `Format.BoundedExact` / `Format.naturalBounded` ensure canonical round-trips with zero silent repair.

Loading runs in two stages:

1. **Header admission (`Checkpoint.admitHeader_iff`, `admitHeader_order`):** Verifies format generation (`21`), criterion, capacity, learner count, seed, tilings, bank size, resumable profile (`ranked`), and step order. Every earlier format (`≤ 20`) is refused (*CurrentCheckpoint.previous_generation_unloaded*): format 20 held retired [PAR-18](prior-art-review.md#par-18--off-policy-questions) off-policy questions; format 19 held pre-`#155` XOR-aliased feature hashes; format `≤ 18` omitted models, primitive credit, and process-local references.
2. **Body admission and session reset:** Checks every learner's `NumericState.resumable` invariant plus `TemporalControl.Aligned` and `TemporalControl.Episodes` (`TemporalControl.ExecutingUnlinked`). `Checkpoint.loadFile` runs `Checkpoint.resume` (`load` followed by `AgentConstruction.State.beginSession`), preserving every learned field and durable observation while restarting per-process predictive-agreement evaluator state (*CurrentCheckpoint.load_saved*, *CurrentCheckpoint.resume_saved*, *CurrentCheckpoint.resume_records*, `AgentConstruction.State.restore_exact`, `Checkpoint.load_nonmutation`, `Checkpoint.roundtrip`).

**Bounds and durability boundary:** Writers enforce `maximumBytes` (with `naturalAllowance` per evaluator natural, bounded unconditionally for *Running* states by `Agreement.Total.bounded`, embedding *Running* states in `8 · (maximumBytes + 1)` bits—`455,844,664` bits for standard frozen *v0*; [Obligation 6](mission-contract.md#open-obligations)). Layer-2 agents (`Acorn.V2.Agent.v2WireFactory`) use tagged `AcornContracts.Envelope` `Format.BoundedExact` codecs (`encodeState`/`decodeState`, discharging Step 5 of `#215` via `AcornVerif.Intent.Implementations.oneStreamImplementation`). Native file persistence (`Store.save` in `lean/Acorn/Host/Checkpoint/IO.lean` over `lean/os/checkpoint-sync.c`) orders exclusive temp-file creation, sync, atomic rename, and directory sync; where OS sync stops at the drive (including macOS *F_FULLFSYNC* → *fsync* fallback on *ENOTTY*/*ENOTSUP*/*EINVAL* or non-flushing drives), power failure can still lose both images after save returns success ([checkpoint admission](verification.md#checkpoint-admission)).

### Planning selection

`--planning expectation` (default) backs up every option from its expectation model at the current vector and one stored recent vector per free boundary; `--planning none` suppresses meta-controller planning updates while keeping model learning, control learning, and exploration unchanged. Startup diagnostics, summaries, and CSV comments report the active value; planning selection does not alter checkpoint admission.

### Step order

`--step-order` selects `learn-then-act` (default), `plan-after-act`, or `act-then-learn` as a type index on `AgentConstruction.callbacks`, `AgentConstruction.State`, `AgentConstruction.Image`, and `AgentConstruction.runCampaign` (`AgentConstruction.Reached`, `AgentConstruction.callbacks_act`, `StepOrder.Releases`). Headers encode the step order and refuse mismatches (`admitHeader_order`, `Checkpoint.loadCandidate_header`, `Checkpoint.decode_written`, `Rng.fnv_byte`, registered in `Decisions.step_order_parse`, `Decisions.step_order_value`, `Decisions.step_order`, `Decisions.header_admit` with `StepOrder.parse_spelled`, `StepOrder.parse_refused`, `stepOrderValue_iff`, `stepOrder_iff`, `stepOrder_refused`, `Cli.value_absent`, `Cli.value_follows`, `Cli.value_missing`, `HeaderAdmitted`, `StepOrder.tag_stored`). Under releasing orders, reported agent duration sums both parts around the world transition and telemetry emits after the transition; ANSI mode always uses `learn-then-act` and refuses `--step-order`.

### Viewer support

The viewer's built-in launch supports only `--research-profile ranked`, `discounted`, `expectation`, and `learn-then-act` (refusing `--criterion`, `--planning`, `--step-order`, and other profiles); `--cmd` delegates to an operator command and disables Clear. Authoritative owners: [Runner](../lean/Acorn/Host/Runner.lean), [Cli](../lean/Acorn/Host/Cli.lean), and [Viewer Options](../lean/Acorn/Host/Viewer/Options.lean).

### Run controls

An **attempt** budgets steps for one task; a **cycle** visits the requested curriculum goals while preserving learner state across boundaries.

| Core flag | Meaning |
|---|---|
| `--seed` | Generated world seed (default 42). |
| `--planning` | `expectation` (default) or `none`. |
| `--step-order` | `learn-then-act` (default), `plan-after-act`, or `act-then-learn`. |
| `--side` | Square world side length. |
| `--steps` | Maximum environment steps per attempt. |
| `--attempts` | Maximum attempts per goal. |
| `--goals` | Curriculum entries per cycle (standard curriculum has 13). |
| `--cycles` | Curriculum cycles (`0` continues until stopped). |
| `--checkpoint PATH` | Load/save exact `ranked` checkpoint (omission stays in memory). |
| `--csv PATH` | Stream attempt outcomes to a new [outcome CSV](#outcome-csv) (mutually exclusive with `--checkpoint`). |
| `--baseline` | Append matched random-policy comparator over the same campaign (refused with `--control-stdin` or `--cycles 0`). |

CLI admission ([`Cli`](../lean/Acorn/Host/Cli.lean), [`Digits`](../packages/acorn-contracts-exec/AcornContracts/Digits.lean), [`AgentArguments`](../lean/Acorn/Host/AgentArguments.lean), [`Planning`](../packages/acorn-primitives/AcornPrimitives/Planning.lean)) enforces: `Cli.scan` skips non-`--` subcommand tokens; `Digits.natural` parses unsigned integers (native drivers refuse `≥ 2^64`), `Digits.read` parses digits-only lengths/line numbers, `Digits.integer` parses unbounded signed integers, and `WorldDriver.coordinate` / `Host.Cli.requiredCoordinate` enforce signed 64-bit coordinates via `Host.Coordinate.checked` (Microduck JSON uses RFC 8259 §6, refusing leading zeros); `PlanningSelection.parse` accepts only `"none"` or `"expectation"`; and `lean/Acorn/Host/Ansi.lean` intentionally retains the pre-installation sensor image across goal transitions (`#274`).

### Outcome CSV

`--csv PATH` writes one row per completed attempt via `NativeApp.openCsv` (`lean/NativeApp/Report.lean`), resolving canonical `destinationIdentity` and opening exclusively (`.writeNew`) to reject existing files, symlinks, and checkpoint aliasing. Comment lines begin with `#`:

```text
index,attempt,tier,steps,achieved,reward,demon_error,epsilon,mean_alpha,x,y
# planning=<expectation or none>
# step-order=<learn-then-act, plan-after-act or act-then-learn>
<one row per agent attempt>
# baseline cycle=<cycle> index=<goal> attempt=<attempt> steps=<steps> achieved=<0 or 1> x=<x> y=<y>
# seed=<seed> side=<side> weights=<count> total_steps=<steps> behavior=<hex> checksum=<hex> wall_ms=<ms> steps_per_sec=<rate> retire_count=<count> retire_last=<event> imprint_distinct_abs=<counts>
```

Columns record curriculum index, attempt, tier, executed steps, achieved (0/1), cumulative reward, end-of-attempt demon error, epsilon, mean alpha, and body coordinates x, y (east/south). With `--baseline`, the pure random comparator (`lean/Acorn/Host/Baseline.lean`) runs the identical admitted campaign plan on a fresh world copy after the agent finishes (`boundary_single_attempt`, `start_corresponds`, `tick_corresponds`, `idle_corresponds`, `outcome_corresponds`, `baseline_finishes`, `baseline_action_code`, `action_word_interval`, `action_word_count`, `Attempt.finish_position`, `foldOutcome_position`, `addOutcomeSteps_position`, [runner proofs](../lean/AcornVerif/CurrentRunner.lean)).

### Host campaign progression, checksums, and endurance reduction

- **Campaign admission (`packages/acorn-worlds/AcornWorlds/Campaign.lean`, `lean/Acorn/Host/Runner.lean`):** `CampaignPlan.admit` normalizes `attempts == 0` to `1`, clamps `goals` to curriculum size, refuses `stepCapZero` and `emptyUnbounded`, and completes immediately on `goals == 0` (`CampaignPlan.empty_finite`). `saturatingIncrement64` / `saturatingIncrement32` saturate cycle and attempt totals independently; `WritableCheckpoint` manages modular saves (`WritableCheckpoint.advanceBy_phase`, `WritableCheckpoint.refused`, `WritableCheckpoint.closing_due`, `WritableCheckpoint.stop_due`); `atAttemptBoundary` checks `stopping` before budget exhaustion.
- **Checksums and streaming metrics (`lean/Acorn/Host/AgentAudit.lean`, `lean/Acorn/Host/AgentDiagnostics.lean`, `packages/acorn-worlds/AcornWorlds/Metrics.lean`):** `agentChecksum` hashes learners, gain, planning count, seed, clock, bank, RNG, replacement count, progress credit, and tester `origin`/`birth`/`utility` bytes (omitting primitive credit, predictions, exploration state, and lifetime observations); `transitionChecksum` folds vacant slots as `0xffffffffffffffff`; `imprintCensus` deduplicates aliases/equal magnitudes; `initialBehavior` hashes `"decision-stream-v1"`; `auditDigest` and `streamingAudit` hash `"deterministic-audit-v2"` (`OutcomeFold.push_apply`, `streamingAudit_eq_report`).
- **Endurance reduction (`lean/Acorn/Host/Endurance.lean`, `lean/AcornVerif/Endurance.lean`):** `Endurance.horizon` maps `.g90` → `200`, `.g95` → `400`, `.g99` → `2000`; `AcornVerif.Endurance.horizon_tail` proves analytically (`block_power`, `gamma_values`) truncation error `< 2 / 10000000` for unit-bounded cumulants; `rankIndex` and `energyQuantile` compute exact integer rank crossings while `realizedReturn` keeps native `Binary64` rounding as a trusted boundary.

## Reading the viewer

The pure zero-JS Lean web viewer observes an active run across four panels without altering learning decisions: **World and goals** (observed map and attempt outcomes), **Predictions** (GVF forecasts vs. settled finite returns), **Behavior and options** (action values, option selections, boundaries, model estimates), and **Learning and resources** (step sizes, feature activity, planning updates, execution diagnostics). See [viewer specification](viewer-ux.md) for rendering, lifecycle, and persistence rules.

## Mechanism owners

- [PAR-1](prior-art-review.md#par-1--swifttd): SwiftTD, [AcornPrimitives.SwiftTd](../packages/acorn-primitives/AcornPrimitives/SwiftTd.lean) (repaired lag-1 meta-eligibility register update; real/rational analysis in *AcornVerif.MetaGradient*).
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
- [PAR-23](prior-art-review.md#par-23--diagonal-real-time-recurrent-units): Diagonal Real-Time Recurrent Units (RTU) with exact online RTRL (Layer-1 V2 primitive, research-only prior art with proved correction to Elelimy et al. Appendix E Eq. 33), [AcornPrimitives.DiagonalRtu](../packages/acorn-primitives/AcornPrimitives/DiagonalRtu.lean) over [AcornContracts.PortableTrig](../packages/acorn-contracts-exec/AcornContracts/PortableTrig.lean); proof owner [AcornVerif.V2.DiagonalRtu](../lean/AcornVerif/V2/DiagonalRtu.lean).
- [PAR-24](prior-art-review.md#par-24--latent-models-gvf-dags-and-amortized-planning): Latent action/option models, compositional GVF DAGs, and unconditional amortized Dyna planning (Layer-1 V2 primitives, research-only prior art), [AcornPrimitives.LatentActionModel](../packages/acorn-primitives/AcornPrimitives/LatentActionModel.lean) and [AcornPrimitives.AmortizedPlanner](../packages/acorn-primitives/AcornPrimitives/AmortizedPlanner.lean) alongside non-blind [AcornWorlds.MicroduckAdapter](../packages/acorn-worlds/AcornWorlds/MicroduckAdapter.lean); proof owner [AcornVerif.V2.ModelPlanWorlds](../lean/AcornVerif/V2/ModelPlanWorlds.lean).
- [PAR-25](prior-art-review.md#par-25--smdp-option-model-planner-and-acorn-agent-v20-assembly): SMDP option-model planner (`E[γ^τ]`) and isolated Layer-2 *acorn-agent v2* whole-agent assembly (research-only prior art; `buildId` `v2.2-or4-r2a2cap` integrating unmodified Layer-1 `AcornPrimitives.R2A2Cap` via `Config.forWire` alongside preserved `DiagonalRtu` and `SmdpOptionPlanner` seams while retiring `CompactTrunk` and *RealSwiftSarsa* call paths from `acorn-agent-v2`; checkpoint envelope version `3` / schema tag `0x1567f8c2e38a565b`), [AcornPrimitives.SmdpOptionPlanner](../packages/acorn-primitives/AcornPrimitives/SmdpOptionPlanner.lean) and `packages/acorn-agent-v2/` ([AcornAgentV2.Step](../packages/acorn-agent-v2/AcornAgentV2/Step.lean)) exposed via [Entry.WireAgent](../lean/Entry/WireAgent.lean) (`--agent v2`); proof owners [AcornVerif.V2.SmdpOptionPlanner](../lean/AcornVerif/V2/SmdpOptionPlanner.lean), [AcornVerif.V2.AgentV2Sensitivity](../lean/AcornVerif/V2/AgentV2Sensitivity.lean), [AcornVerif.V2.AgentV2Core](../lean/AcornVerif/V2/AgentV2Core.lean), [AcornVerif.V2.AgentV2Frame2Bridge](../lean/AcornVerif/V2/AgentV2Frame2Bridge.lean), [AcornVerif.V2.AgentV2PerceivingFrame2](../lean/AcornVerif/V2/AgentV2PerceivingFrame2.lean), [AcornVerif.V2.AgentV2RegimeShiftFrame2](../lean/AcornVerif/V2/AgentV2RegimeShiftFrame2.lean), and [AcornVerif.Targets.AgentV2Certificates](../lean/AcornVerif/Targets/AgentV2Certificates.lean).
- **OR-4 continual-plasticity candidate subsystem (`#19`, non-PAR candidate; not Stage-1 discovery-certified):** `Acorn.R2A2Cap.r2a2CapWireFactory` in [AcornPrimitives.R2A2CapCore](../packages/acorn-primitives/AcornPrimitives/R2A2CapCore.lean), [AcornPrimitives.R2A2Cap](../packages/acorn-primitives/AcornPrimitives/R2A2Cap.lean), and [AcornPrimitives.R2A2CapCodec](../packages/acorn-primitives/AcornPrimitives/R2A2CapCodec.lean) exposed via [Entry.WireAgent](../lean/Entry/WireAgent.lean) (`--agent r2a2cap`), with intent record `lean/AcornVerif/Intent/R2A2Cap.md` and work/contract proofs in [AcornVerif.R2A2CapWork](../lean/AcornVerif/R2A2CapWork.lean), [AcornVerif.R2A2CapEquiv](../lean/AcornVerif/R2A2CapEquiv.lean), [AcornVerif.R2A2CapContracts](../lean/AcornVerif/R2A2CapContracts.lean), [AcornVerif.R2A2CapOnceOnly](../lean/AcornVerif/R2A2CapOnceOnly.lean), and [AcornVerif.R2A2CapPolyWork](../lean/AcornVerif/R2A2CapPolyWork.lean).

## Boundaries

Types constrain stored words and receiver-bound state; restored and updated values satisfy the same admission predicates as initial construction. Learned code cannot import host/handcrafted owners outside explicit composition roots; provenance witnesses declare origin and require review; and the viewer only observes telemetry and requests stop (`POST /control/form` via `Host.Viewer.authorizeFormCommand`, enforcing HTTP POST, `Content-Length`, body-size, and per-start token checks with zero JavaScript).

Sharded executing decision registries (`lean/Acorn/**/Decisions.lean`, namespace `Acorn.Decisions`, documented in [decision contracts](verification.md#decision-contracts)) register admissions, parsers, and validity tests with whole-function contracts ([Regula audit](verification.md#regula-audit), including the [unchecked unregistered-groups inventory](verification.md#decision-contracts)). Notable exact proof and decision boundaries include:

- **Exact-return vs. raw-weight containment:** *AcornVerif.Projection* bounds exact discounted returns for cumulants in `[0, 1]` inside `Discount.horizon` without claiming unclipped raw learned weights stay inside rails; *AcornVerif.Traces* bounds pure decay `z_{n+1} = c · z_n` separately from SwiftTD active-loop increments; and *AcornVerif.MetaGradient* records real/rational meta-gradient analysis ([PAR-1](prior-art-review.md#par-1--swifttd)).
- **Range-reduction bias (`AcornVerif.Rng`):** Multiply-high reduction (`Acorn.Rng.Xoshiro256.nextBelow`) has exact bin preimage counts within one across all bins (`next_below_bin_card`, `next_below_bins_within_one`, `next_below_word_bins_within_one`).
- **Registered decision contracts (`Acorn.Decisions`):** `Decisions.control_command` / `Decisions.control_command_value` (soundness via `Json.parse_sound` against `Host.Viewer.ControlSpelled`) sit separately from `Decisions.control_command_written` (completeness strictly on compact `{"cmd":"<word>"}` without whitespace/escapes); `Decisions.token_matches` establishes functional equality without hardware timing claims; `Decisions.schema_covers` is sound-only in schema table order; `Decisions.column_fits` is complete-only over `browserColumns` × `browserSchema`; `Decisions.conversion_indexed` checks `.absentIndices` against the first matching `BrowserRule.each (.nullable (.range upper))`; `Decisions.unit_feature` hashes tag `0x1D` twice without cancelling via `Rng.mix64`; `Decisions.day_phase` uses eighth `max 1 (dayLength / 8)` placing overflow slots into phases `3` and `7`; and `Decisions.snapshot_masses` specifies tie-window `0x358637bd` (`1e-6`) with `PolicySnapshot.best`.

See [learned-only binding](learned-only-binding.md) and [verification](verification.md) for full departure and verification inventories.
