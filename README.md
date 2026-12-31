<p align="center">
  <img src="docs/assets/acorn-bot.svg" alt="Acorn bot mascot with a copper shell, a green leaf, and two mint eyes" width="80" height="80">
</p>

<h1 align="center">Acorn</h1>

<p align="center">
  <strong>A formally verified continual-learning agent in Lean 4</strong><br>
  Learning from one unbroken experience stream in big worlds, with machine-checked proofs and zero hand-coded shortcuts.
</p>

Acorn is building a runnable continual-learning agent in Lean 4 that learns one
observation at a time from a single unbroken stream—never reset, with no replay
buffer or offline dataset, inside fixed memory and per-step compute—guided by
Rich Sutton's Options and Knowledge (OaK) architecture and the
[Alberta Plan](https://arxiv.org/abs/2208.11173v3)
([MISSION.md](MISSION.md), [mission contract](docs/mission-contract.md)).

- **Watch it live today:** Run `./scripts/start.sh` to launch a zero-JS browser
  viewer running the current frozen default agent (*v0*) in a 1024 × 1024 tile
  world.
- **Next-generation learner (*v2*):** Built in Lean 4 with zero hand-coded
  domain shortcuts; its executable binary formally discharges all three
  agent-side mission contracts plus Frame 2 (while Acorn's fourth mission
  contract—the big-world class contract—is discharged separately on the
  grid-world binary). Currently clearing core continual-learning skills on
  internal synthetic practice courses before viewer wiring and unseen worlds.
- **Sealed target worlds:** [ARC-AGI-3](https://docs.arcprize.org/) interactive
  games ([#71](https://github.com/rbeauchamp/acorn/issues/71)) and
  [Microduck](https://github.com/pollen-robotics/microduck) simulated biped
  robots ([#173](https://github.com/rbeauchamp/acorn/issues/173),
  [#236](https://github.com/rbeauchamp/acorn/issues/236)) stay strictly sealed
  until core skills are ready.

<figure>
<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/v2-progress-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/v2-progress-light.svg">
    <img alt="Progress snapshot comparing Acorn's current default agent (v0) with next-generation continual learner (v2). Four milestones lead from 1. Core Skills (Now, 4 of 5 continual-learning skills passing at 80 percent green, 1 open at 20 percent empty, 1 open skill left) through 2. App Wiring (Next: opt-in viewer and save) and 3. Blind Worlds (Sealed: unseen games and robots) to 4. New Default (Goal: replaces v0 in viewer). A six-row scorecard compares v0 against v2: formal safety and no shortcuts (8 handcrafted shortcuts vs. Proved: 0 shortcuts, 3 agent contracts), adapting over 1M steps (slows down on shifts vs. Passing: fast adaptation, flat memory), remembering vanished clues (near random ~50% vs. Passing: ~90% accuracy across gaps), multi-step maze planning (near random vs. Passing: solves shifting 4-room mazes), ignoring noisy distractors (not built vs. Passing: filters 445 noisy channels), and long-range sparse exploration (not solved vs. Open: sole blocker before blind tests). Footer notes that Passing reflects internal synthetic practice courses, not real-world proof, and unseen blind worlds stay sealed until the open skill is ready." src="docs/assets/v2-progress-light.svg" width="680" height="548">
  </picture>
</p>
<figcaption>

*Current progress of next-generation continual learner v2 versus the frozen live-viewer default v0—4 of 5 internal continual-learning practice skills now passing, leaving long-range sparse exploration as the sole open skill before app wiring and unseen blind worlds (see the [roadmap](docs/roadmap.md#where-the-mission-stands) for full evidence details and the [multi-axis Pareto frontier](docs/pareto-frontier.md) for zero-run verified metrics). This visual is maintained and updated across diagnostic cycles, agent versions, and true GitHub Releases as v2 progresses.*

</figcaption>
</figure>

## Start with the live viewer

Clone Acorn and launch the browser viewer from a Git checkout (build tools admit
tracked Git sources, not unpacked archives):

```sh
git clone https://github.com/rbeauchamp/acorn.git
cd acorn
./scripts/start.sh
```

The launcher prepares pinned dependencies, builds Acorn, starts or resumes the
current default agent (*v0*), and opens your browser automatically. First launch
needs internet access; later launches reuse cached dependencies and builds.

- **Watch and inspect:** Follow the agent across survival, harvesting,
  navigation, and crafting tasks, and open **Inside the agent** to inspect live
  predictions, values, options, and planning activity.
- **Pause, resume, or reset:** **Stop / Start** in the browser pauses after the
  current attempt and resumes from saved state in `acorn-run/` (ignored by Git);
  **Ctrl-C** stops cleanly in the terminal, and **Clear** archives the run to
  start fresh. Closing the tab alone keeps the agent running.
- **Supported platforms:** Auto-setup works on macOS and Ubuntu/Debian Linux;
  the local merge gate (`./scripts/gate.sh`) supports Apple silicon macOS
  (`Darwin-arm64`) and x86-64 Ubuntu/Debian Linux (`Linux-x86_64`), with manual
  instructions for other platforms in
  [platform setup](docs/verification.md#platform-setup).

## Purpose and worlds

Real worlds are vastly larger than any learner's fixed memory. Acorn's
[mission](MISSION.md) puts no domain limit on which world the agent faces:
instead of training offline on a frozen dataset, the agent climbs a ladder from
small development worlds toward unseen interactive games
([ARC-AGI-3](https://docs.arcprize.org/)), embodied robots
([Microduck](https://github.com/pollen-robotics/microduck)), and continuing
worlds with no resets ([roadmap](docs/roadmap.md#the-rungs-after-the-first),
[mission contract](docs/mission-contract.md)).

Acorn's design follows Rich Sutton's Options and Knowledge (OaK) architecture
and the [Alberta Plan](https://arxiv.org/abs/2208.11173v3): build useful state
features from experience, turn them into reusable multi-step skills (*options*),
learn world models of what those options do, and plan continuously inside fixed
resources ([the OaK picture](docs/design.md#the-oak-picture-and-the-executed-agent)).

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

Acorn keeps three kinds of evidence strictly separate so formal claims and
empirical results never blur together ([prior art and discovery](docs/prior-art-review.md#prior-art-and-discovery)):

- **Formal proofs (every change):** Machine-checked Lean 4 proofs over the
  executing code settle whether the agent is built right—never unit tests or
  benchmark scores.
- **Internal synthetic practice diagnostics:** Pre-registered off-repo courses
  expose concrete learning bottlenecks early, with zero acceptance standing
  ([studies](docs/studies/README.md)).
- **Sealed blind target worlds:** Unseen interactive games and robot scenes
  remain untouched until a verified agent is ready for honest post-merge
  measurement ([scientific evidence](CONTRIBUTING.md#scientific-evidence)).

## Documentation map

You can read every guide without installing Lean. Each topic under `docs/` has
one single-source owner—start with the six core guides below:

| Start here | What you will find |
|---|---|
| [MISSION.md](MISSION.md) | Top-level mission statement and OaK / Alberta Plan grounding |
| [docs/roadmap.md](docs/roadmap.md) | Where the mission stands, world-class ladder, active work order, and glossary |
| [docs/design.md](docs/design.md) | Executing agent design, OaK learning loop, profiles, and CLI controls |
| [docs/pareto-frontier.md](docs/pareto-frontier.md) | Multi-axis zero-run comparison of verified agents (*v0* vs. *v2*) and Stage-2 placeholders ([data](docs/pareto-frontier.json)) |
| [docs/verification.md](docs/verification.md) | [Platform setup](docs/verification.md#platform-setup), merge gate (`./scripts/gate.sh`), repository package layout, Regula, and formal audits |
| [CONTRIBUTING.md](CONTRIBUTING.md) | Asking questions, reporting defects, proof-first PR workflow, and AI-agent contribution rules |

<details>
<summary>Specialist architecture, research, and governance guides</summary>

| Document | Single-source topic ownership |
|---|---|
| [docs/mission-contract.md](docs/mission-contract.md) | Four formal mission contracts (world interface, big-world class, single stream, stream-reward postcondition) and open obligations |
| [docs/architectural-intent.md](docs/architectural-intent.md) | Modular 4-layer federation vision, uniform verified plugin protocol, and always-on live-upgrade lifecycle |
| [docs/architecture-foundation.md](docs/architecture-foundation.md) | Technical blueprint for the 4-layer Lean package layout (`lean/` and `packages/`), Track A/B seams, and epochal promotion clock |
| [docs/prior-art-review.md](docs/prior-art-review.md) | Prior-art technical admission, equations, adaptations and repairs, default qualification register, and discovery vs. prior-art boundary |
| [docs/learned-only-binding.md](docs/learned-only-binding.md) | Registered hand-authored action-path departures (D1–D8) and learned-only boundary policy |
| [docs/frontier.md](docs/frontier.md) | Open research questions, capability and evidence limits, and mutation-audit readiness |
| [docs/baseline-assessment.md](docs/baseline-assessment.md) | Baseline capability audit, bottleneck analysis, and gap assessment against the mission |
| [docs/studies/README.md](docs/studies/README.md) | Immutable pre-registered empirical diagnostic studies, protocols, seeds, raw observations, manifests, and provenance dossiers |
| [docs/viewer-ux.md](docs/viewer-ux.md) | Normative zero-JS live viewer requirements, telemetry schema, ownership boundaries, and Lean-checked constants |
| [docs/performance-engineering.md](docs/performance-engineering.md) | Proof-CPU, compile-time, and per-step runtime performance budgeting and engineering rules |
| [docs/challenges.md](docs/challenges.md) | Step-by-step contributor and AI-agent guide for choosing, proving, and submitting challenges |
| [docs/challenge-board.md](docs/challenge-board.md) | Generated snapshot of open challenges, registered targets, recorded findings, landed challenges, and Stage-1 credit ([data](docs/challenge-board.json)) |
| [docs/mission-admission.md](docs/mission-admission.md) | Value-stream work tiers and the six hard mission-solvency red lines |
| [docs/review-protocol.md](docs/review-protocol.md) | Independent review routing, two-blind-referee discovery rubric, and 3-round convergence rules |
| [docs/referee-prompt.md](docs/referee-prompt.md) | Canonical adversarial referee prompt, unedited GitHub verdicts, and audit lenses |
| [docs/adr/README.md](docs/adr/README.md) | Architecture decision records, including [ADR-0005](docs/adr/0005-rung-1-withdrawal-and-frame-1-retirement.md) and [ADR-0013](docs/adr/0013-radical-governance-simplification.md) |
| [docs/spec-first-pilot.md](docs/spec-first-pilot.md) | Historical pointer to the intent-first specification pilot (`lean/AcornVerif/Intent/`) |
| [AGENTS.md](AGENTS.md), [GOVERNANCE.md](GOVERNANCE.md), [SUPPORT.md](SUPPORT.md), [SECURITY.md](SECURITY.md), [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md) | Proof-first engineering rules, governance, support, private security reporting, and community standards |

</details>

## Explore and contribute

Questions, equation checks, and research criticism are welcome—no Lean setup or
proposed fix is needed. Open a
[research, prior art, or documentation issue](https://github.com/rbeauchamp/acorn/issues/new?template=research_or_docs.yml)
(or browse all [issue templates](https://github.com/rbeauchamp/acorn/issues/new/choose)),
and see [SUPPORT.md](SUPPORT.md) for what to include on setup questions. When you
are ready to contribute code, proofs, or documentation (including with an AI
agent), see [CONTRIBUTING.md](CONTRIBUTING.md) for the proof-first workflow and
`./scripts/gate.sh`.

See [GOVERNANCE.md](GOVERNANCE.md) for decision authority and
[CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md) for community standards. Report
security vulnerabilities privately through [SECURITY.md](SECURITY.md), not
public issues. MIT licensed; see [LICENSE](LICENSE) (dependencies retain their
own licenses).
