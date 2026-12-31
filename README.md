# Acorn

Acorn's mission is to build a formally verified, runnable continual-learning agent
in Lean 4 by discovering, implementing, and coherently composing the algorithms it
needs to achieve goals in big worlds ([MISSION.md](MISSION.md)). **The open
problem:** exhibit a runnable Lean 4 agent that learns one observation at a time
from one unbroken stream—within fixed memory and per-step work, never reset, with
no replay buffer or curated dataset—and prove it achieves goals over formally
stated classes of big worlds ([mission contract](docs/mission-contract.md)),
guided by the [Alberta Plan](https://arxiv.org/abs/2208.11173v3) and Rich Sutton's
Options and Knowledge (OaK) architecture.

<figure>
<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/oak-loop-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/oak-loop-light.svg">
    <img alt="Acorn Options and Knowledge (OaK) architecture loop showing the Big World environment outside an explicit Agent boundary: observations and rewards enter the Agent into State Features (Feature Construction), which feed Subproblems (Feature Control), Options and Values (Policies and Predictions), and Models (Option Outcomes), with Planning from Models back to Options and Values, actions returning from the Agent to the Big World, and a dashed internal utility feedback arc marking the open feature-curation frontier." src="docs/assets/oak-loop-light.svg" width="680" height="520">
  </picture>
</p>
<figcaption>

*The Options and Knowledge (OaK) interaction loop between the Big World and the resource-bounded Agent formalized in Lean 4 (Oak; [the OaK picture](docs/design.md#the-oak-picture-and-the-executed-agent)). Solid arrows depict the formalized interface steps (perceive -> pose -> solve -> `model` -> `plan` -> `act`); the dashed utility-feedback arc marks the open continual feature-curation frontier ([frontier](docs/frontier.md)).*

</figcaption>
</figure>

- **Explore live today:** Run `./scripts/start.sh` to watch an agent explore a
  1024 × 1024 tile world across a 13-goal curriculum using the `ranked`
  *research profile* (a named bundle of agent mechanisms—pairing hierarchical
  *options*, or temporally extended actions, with ranked learned features,
  discounted rewards, and checkpointing).
- **Target worlds:** [ARC-AGI-3](https://docs.arcprize.org/) interactive games
  ([#71](https://github.com/rbeauchamp/acorn/issues/71)) and
  [Microduck](https://github.com/pollen-robotics/microduck) simulated biped scenes
  ([#173](https://github.com/rbeauchamp/acorn/issues/173),
  [#236](https://github.com/rbeauchamp/acorn/issues/236)); pure Lean
  `microduck-host` bindings are built while external simulators live outside this
  repo ([design](docs/design.md#an-embodied-world-the-microduck)), and world-class
  formalization stays open ([open obligations](docs/mission-contract.md#open-obligations)).
- **Where proofs stand:** Lean 4 proves host–kernel correspondence
  (*executed_visits_closed_loop*), exact checkpoint round-trips (*load_saved*), and
  initial grid-world lemmas (*rung_memory_bounded*, *rung_finds*, *rung_credit*),
  while the mission theorem remains open on every rung
  ([roadmap](docs/roadmap.md#where-the-mission-stands)). Active work prioritizes
  [Milestone 4](docs/roadmap.md#architectural-foundation-active-priority-ahead-of-scaling-external-challenges)
  ([#321](https://github.com/rbeauchamp/acorn/issues/321))—a 4-layer package
  architecture and always-on live-upgrade foundation.

## Progress: next-gen v2 vs. current default (v0)

Acorn's live viewer currently runs a frozen baseline agent (*v0*) while we build
and formally verify a next-generation continual learner (*v2*) to replace it.
The snapshot below tracks what is proved, what passes internal synthetic practice
courses, and what stays open before unseen target worlds and a default switch.

<figure>
<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/v2-progress-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/v2-progress-light.svg">
    <img alt="Progress snapshot comparing Acorn's current default agent (v0) with next-generation continual learner (v2). Four milestones lead from 1. Core Skills (Now, 75 percent complete: 3 passing, 1 checking) through 2. App Wiring (Next: opt-in viewer and save) and 3. Blind Worlds (Sealed: unseen games and robots) to 4. New Default (Goal: replaces v0 in viewer). A six-row scorecard compares v0 against v2: formal safety and no shortcuts (8 handcrafted shortcuts vs. Proved: 0 shortcuts and all 4 contracts), adapting over 1M steps (slows down on shifts vs. Passing: fast adaptation, flat memory), remembering vanished clues (near random ~50% vs. Passing: ~90% accuracy across gaps), multi-step maze planning (near random vs. Passing: solves shifting 4-room mazes), ignoring noisy distractors (not built vs. Measuring: built and proved, check running), and long-range sparse exploration (not solved vs. Open: main blocker before blind tests). Footer notes that Passing reflects internal synthetic practice courses, not real-world proof, and unseen blind worlds stay sealed until open skills are ready." src="docs/assets/v2-progress-light.svg" width="680" height="548">
  </picture>
</p>
<figcaption>

*Current status of next-generation continual learner v2 versus the frozen live-viewer default v0 (see the [roadmap](docs/roadmap.md#where-the-mission-stands) for full evidence details and the [multi-axis Pareto frontier](docs/pareto-frontier.md) for zero-run verified metrics). This visual is maintained and updated across diagnostic cycles, agent versions, and true GitHub Releases as v2 progresses.*

</figcaption>
</figure>

## Start with the live viewer

Clone Acorn and launch the browser viewer (or run `./scripts/start.sh` from an
existing Git checkout; build tools admit tracked Git sources, not unpacked
archives):

```sh
git clone https://github.com/rbeauchamp/acorn.git
cd acorn
./scripts/start.sh
```

The launcher prepares pinned dependencies, builds Acorn, starts or resumes the
agent in the default `ranked` profile, and opens your browser with no
configuration. First launch needs internet access and may prompt for system
packages; later launches reuse installed dependencies and builds. Auto-setup
supports macOS and Ubuntu/Debian Linux; the local merge gate (`./scripts/gate.sh`)
requires Apple silicon macOS (`Darwin-arm64`) or x86-64 Ubuntu/Debian Linux
(`Linux-x86_64`), while Intel macOS and arm64 Linux support `./scripts/verify.sh`
after manual setup ([platform setup](docs/verification.md#platform-setup)).

### Watch and explore

- **Follow the agent.** It sees a local tile patch plus inventory, energy, and
  task, choosing to move, harvest, craft, eat, or wait.
- **Watch its goals.** Tasks span survival, harvesting, navigation, and crafting,
  with learning continuing across attempts.
- **Look inside.** Open **Inside the agent** to inspect predictions, action values,
  options, and learning and planning activity as experience accumulates.

### Stop, resume, or start fresh

- **Stop / Start** in the browser pauses after the current attempt and resumes with
  compatible saved learner state. (A direct `acorn-viewer` launch starts stopped
  unless given `--start`—as `./scripts/start.sh` does—a Start request, or a saved
  running state for the same agent program.)
- **Ctrl-C** in the launcher terminal finishes the current attempt and exits
  cleanly; run `./scripts/start.sh` again to reopen and resume.
- **Clear** archives the run and prepares a fresh agent.

Closing the tab alone does not stop the agent. Runs stay in `acorn-run/` (ignored
by Git); checkpoints hold full agent state for the supported profile, while the
world restarts when the core restarts.

## Purpose and worlds

The [mission](MISSION.md) places no limit on which world: Acorn's agent must learn
and generalize in any big world. Acorn restricts its worlds at first to make
progress practical: each restriction is a step toward that end, not a narrowing
of it.

Below the mission, Acorn climbs a ladder of world classes: an initial
concealed-target grid-world class, worlds beyond the agent's capacity,
[ARC-AGI-3](https://docs.arcprize.org/) interactive games,
[Microduck](https://github.com/pollen-robotics/microduck) simulated biped scenes
([Pollen Robotics](https://pollen-robotics.com/microduck/)), and continuing worlds
with no restarts. The tile world in the viewer is the initial development
environment rather than a target world. The order after capacity and initial
restricted-capacity configuration are working choices Acorn's owner can overrule
([the rungs after the first](docs/roadmap.md#the-rungs-after-the-first)); the
[mission contract](docs/mission-contract.md) states the four formal contracts
(world interface, big-world conditions, single-stream invariants, and
goal-achievement postcondition) and open obligations. On the initial grid-world
class, Lean proves Contract 2 conditions (a), (b), and a weaker count form of
(c)—not yet showing the class is concealed or big, or that the executed agent
learns there ([contract 2](docs/mission-contract.md#contract-2-what-makes-a-class-of-worlds-big)).

Acorn's architecture and mission are driven by the research of Rich Sutton, Khurram
Javed, and Oak Lab, the [Alberta Plan](https://arxiv.org/abs/2208.11173v3), and the
OaK (*options and knowledge*) architecture. In his 2025 RLC keynote,
[The OaK Architecture: A Vision of SuperIntelligence from Experience](https://www.youtube.com/watch?v=gEbbGyNkR2U),
Rich Sutton presents OaK as domain-general model-based reinforcement learning grown
solely from runtime experience within bounded resources. An *option* pairs a policy
with a termination condition, and *knowledge* is what the agent learns about what
happens when following an option—a world model above single actions for multi-step
planning. OaK adds three pillars: continual learning in every component, online
meta-learned per-weight step sizes, and five-step continual state/time abstraction
(construct features, pose reward-respecting subtasks for high-ranked features,
learn options, learn option models, and plan, closed by feature-consumer feedback).
Reliable deep continual learning and runtime feature generation remain unsolved
problems Acorn works toward rather than assumes solved.

Implementing, adapting, repairing, or routinely wiring published algorithms is
*prior-art work* (much of Acorn so far), and pure impossibility proofs are *interim
theory*. A [*discovery*](docs/roadmap.md#glossary) is an unpublished executable
continual-learning algorithm or closed-loop composition, certified in two stages:
zero-run Stage-1 Candidate Discovery (Lean proofs and blind referees) and
post-merge Stage-2 Validated Discovery (blind measured runs). See
[prior art and discovery](docs/prior-art-review.md#prior-art-and-discovery) and
[A claim of discovery](docs/review-protocol.md#a-claim-of-discovery).

Two distinct questions are asked of Acorn's agent, each with its own evidence:

- **Is the agent built right?** Settled during development by machine-checked Lean
  4 proofs about the executing code and independent review—never by test runs, unit
  tests, or benchmark scores.
- **Is it the right agent?** Settled only by measured runs of a verified agent in
  its target worlds (ARC-AGI-3 and Microduck), because a theorem covers only the
  class it models. Measured runs follow
  [scientific evidence](CONTRIBUTING.md#scientific-evidence) and
  [running a program](CONTRIBUTING.md#running-a-program).

## Documentation map

You can read every design, contract, verification, and research guide without installing Lean. Each topic below has one single-source owner under `docs/` so guides stay current and non-duplicative; durable architectural or contract forks, rejected alternatives, and retired negative-knowledge lessons belong in [docs/adr/](docs/adr/README.md) rather than inside living guides.

| Document | Single-source topic ownership |
|---|---|
| [MISSION.md](MISSION.md) | Top-level mission statement, algorithmic and composition coupling, and OaK / Alberta Plan grounding |
| [docs/mission-contract.md](docs/mission-contract.md) | Four formal mission contracts (world interface, big-world class, single stream, stream-reward postcondition) and open obligations |
| [docs/roadmap.md](docs/roadmap.md) | World-class ladder, current proved mission status, active work order, and project glossary |
| [docs/architectural-intent.md](docs/architectural-intent.md) | Modular 4-layer federation vision, uniform verified plugin protocol, and always-on live-upgrade operational lifecycle |
| [docs/architecture-foundation.md](docs/architecture-foundation.md) | Technical blueprint for the 4-layer package split, Track A/B seams, epochal promotion clock, and live-upgrade runtime |
| [docs/design.md](docs/design.md) | Executing agent design, OaK learning loop, Alberta Plan implementation scope, profiles, CLI controls, and Lean module owners ([Oak Lab archived mission](https://web.archive.org/web/20260909143403/https://oaklab.ai/mission)) |
| [docs/prior-art-review.md](docs/prior-art-review.md) | Prior-art technical admission, equations, adaptations and repairs, default qualification register, and discovery vs. prior-art boundary |
| [docs/learned-only-binding.md](docs/learned-only-binding.md) | Registered hand-authored action-path departures (D1–D8) and learned-only boundary policy |
| [docs/frontier.md](docs/frontier.md) | Open research questions, capability and evidence limits, and mutation-audit readiness (`C-AC5`) |
| [docs/baseline-assessment.md](docs/baseline-assessment.md) | Baseline capability audit, bottleneck analysis, and gap assessment against the mission |
| [docs/pareto-frontier.md](docs/pareto-frontier.md) | Multi-axis zero-run comparison of non-dominated verified agents and Stage-2 empirical placeholders ([data](docs/pareto-frontier.json)) |
| [docs/verification.md](docs/verification.md) | [Platform setup](docs/verification.md#platform-setup), merge gate, CI workflows, build/native/collision/unused-import audits, [Regula audit](docs/verification.md#regula-audit), [decision contracts](docs/verification.md#decision-contracts), Trusted Verifier Inversion, binary wire protocol, [documentation checks](docs/verification.md#documentation-checks), mutation diagnostics, and [checkpoint admission](docs/verification.md#checkpoint-admission) |
| [docs/viewer-ux.md](docs/viewer-ux.md) | Normative zero-JS live viewer requirements, telemetry schema, algorithm citations, [viewer ownership boundaries](docs/viewer-ux.md#viewer-ownership-boundaries), and Lean-checked Appendix A constants |
| [docs/performance-engineering.md](docs/performance-engineering.md) | Proof-CPU, compile-time, and per-step runtime performance budgeting and engineering rules |
| [docs/challenges.md](docs/challenges.md) | Step-by-step contributor and AI-agent guide for choosing, proving, and submitting challenges |
| [docs/challenge-board.md](docs/challenge-board.md) | Generated snapshot of open challenges, registered targets, recorded findings, landed challenges, and Stage-1 credit ([data](docs/challenge-board.json)) |
| [docs/mission-admission.md](docs/mission-admission.md) | Value-stream work tiers and the six hard mission-solvency red lines |
| [docs/review-protocol.md](docs/review-protocol.md) | Independent review routing, two-blind-referee discovery rubric, and 3-round convergence rules |
| [docs/referee-prompt.md](docs/referee-prompt.md) | Version-controlled canonical adversarial referee prompt, unedited GitHub verdicts, and `ADR-0013` audit lenses |
| [docs/spec-first-pilot.md](docs/spec-first-pilot.md) | Historical pointer to the intent-first specification pilot (`lean/AcornVerif/Intent/`) |
| [docs/adr/README.md](docs/adr/README.md) | Architecture decision records: durable architectural/contract forks, rejected alternatives, and retired negative-knowledge lessons (including [ADR-0005](docs/adr/0005-rung-1-withdrawal-and-frame-1-retirement.md) and [ADR-0013](docs/adr/0013-radical-governance-simplification.md)) |
| [docs/studies/README.md](docs/studies/README.md) | Immutable pre-registered empirical diagnostic and evaluation studies, protocols, seeds, raw observations, manifests, and Class-B dossiers |
| [AGENTS.md](AGENTS.md), [CONTRIBUTING.md](CONTRIBUTING.md), [GOVERNANCE.md](GOVERNANCE.md) | Proof-first engineering rules, pull request workflow, zero-run discipline, and repository governance |

## Lean package layout

- `lean/Acorn/` — executing agent and proof-bearing definitions;
  `lean/Acorn/Host/Viewer/` holds the zero-JS web viewer (`acorn-viewer`,
  `Content-Security-Policy` `script-src 'none'`), and `lean/Acorn/Host/Microduck/`
  holds Microduck host bindings.
- `lean/AcornVerif/` — active implementation contracts, registered targets, and
  supporting mathematics; *lean/AcornRung1Archive/* holds frozen Rung-1 and
  retired Frame-1 proofs.
- `lean/AcornTools/` — build, boundary, corpus, intent, frame, and gate tools.
- `lean/NativeApp/`, `lean/Entry/`, and `lean/Bootstrap.lean` — native runtime
  (`Viewer.lean` starts the viewer), entry points, and build bootstrap
  (`lean/lakefile.lean`).
- `packages/acorn-contracts-exec/` (`packages/acorn-contracts-exec/AcornContracts/`)
  — local Init-only Layer-0A package for executable contracts, codecs, and wire
  definitions.
- `packages/acorn-contracts-verif/`
  (`packages/acorn-contracts-verif/AcornContractsVerif/`) — local Layer-0B
  package for Mathlib-backed kernel, Frame-2, comparator, composition,
  wire-codec, and IEEE-754 rounding proof contracts.
- `packages/acorn-worlds/` (`packages/acorn-worlds/AcornWorlds/`) — local Layer-0C
  package for grid-world, curriculum, certificate, and Microduck protocol
  definitions.
- `packages/acorn-primitives/` (`packages/acorn-primitives/AcornPrimitives/`) —
  local Layer-1 package for reusable continual-learning primitives (`Init` and
  `acorn-contracts-exec` only).
- `packages/acorn-agent-v2/` (`packages/acorn-agent-v2/AcornAgentV2/`) — local
  Layer-2 candidate package assembling *acorn-agent v2* (`Init`,
  `acorn-contracts-exec`, and `acorn-primitives` only; served by `wire-agent`
  under `--agent v2`).

## Explore, discuss, and contribute

Questions, equation checks, and research criticism are welcome—no Lean setup or
proposed fix is needed to start a thread in
[GitHub Discussions](https://github.com/rbeauchamp/acorn/discussions). Explore the
live viewer, read [MISSION.md](MISSION.md) and the [roadmap](docs/roadmap.md), and
when you are ready to contribute code, proofs, or documentation (including with an
AI agent), see [CONTRIBUTING.md](CONTRIBUTING.md) for the pull request workflow,
`./scripts/gate.sh`, and proof-first evidence rules (development PRs rely on Lean 4
proofs and review rather than test runs or benchmark scores).

See [SUPPORT.md](SUPPORT.md) for questions, [GOVERNANCE.md](GOVERNANCE.md) for
decision authority and release status, and [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md)
for community standards. Report vulnerabilities privately through
[SECURITY.md](SECURITY.md), not public issues. MIT licensed; see
[LICENSE](LICENSE) (dependencies retain their own licenses).
