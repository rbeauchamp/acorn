# Acorn's mission

Acorn's mission is to build a formally verified, runnable continual-learning agent by discovering, implementing, and coherently composing the algorithms it needs to achieve goals in big worlds.

Acorn pursues this mission in Lean 4: the agent interacts with a world through one unbroken stream of observations, actions, and scalar reward signals, learning continually from experience at every step within bounded memory and per-step computation, with every claim proved of the code that executes.

## Algorithms and coherent agent composition

Pursuing the mission couples two inseparable parts:

- **Algorithms:** implementing and repairing published continual-learning and planning prior art in executable Lean 4, and discovering genuinely unpublished algorithms or closed-loop algorithmic compositions where existing methods fall short. Within Acorn, *discovery* means an executable algorithm or closed-loop algorithmic composition nobody has published; implementing, adapting, repairing, or routinely wiring published research is prior-art work and pure impossibility proofs are interim theory, never called or counted as a discovery ([prior art and discovery](docs/prior-art-review.md#prior-art-and-discovery)).
- **Coherent composition:** integrating those algorithms cleanly into one verified, runnable continual-learning agent rather than assembling a collection of disconnected algorithms, proving abstract theorems unlinked to running code, or piling legacy switches onto an unmaintained tangle ([architectural intent](docs/architectural-intent.md)).

This follows the *parts and the whole* principle of the [Alberta Plan](https://arxiv.org/abs/2208.11173v3): an integrated continual-learning agent cannot succeed without effective component algorithms, and which component algorithms and interfaces actually work cannot be settled except by building and verifying the whole agent. Acorn admits both surgical subsystem upgrades inside its single coherent baseline agent and competing whole-agent architectures verified against shared contracts, consolidating winning methods by replacing and removing superseded mechanisms rather than accumulating incompatible branches.

## Big worlds, one stream, and Options and Knowledge

Acorn's research direction is guided by the research vision of the [Alberta Plan for AI Research](https://arxiv.org/abs/2208.11173v3) (Sutton, Bowling, and Pilarski, 2023), the [Big World Hypothesis](https://oaklab.ai/posts/the-big-world-hypothesis.html) (Javed and Sutton, RLC 2024), and Rich Sutton's Options and Knowledge (OaK) architecture ([RLC 2025 keynote](https://www.youtube.com/watch?v=gEbbGyNkR2U); [reward-respecting subtasks](https://arxiv.org/abs/2202.03466v4)):

- **Big worlds:** the environment—including other agents—is orders of magnitude larger and more complex than the resource-bounded agent. Even as compute grows, the agent can neither observe full world state nor store an optimal solution for every situation; it must track a world that appears non-stationary, allocate bounded memory and per-step work where they matter most, learn continually, and forget gracefully.
- **One continuous experience stream:** all times are uniform to the agent's algorithms, with no separate offline training and frozen deployment phases, no stored replay buffer of past raw experience, no memory resets, and no human-curated training datasets.
- **Options and Knowledge (OaK):** a domain-general, experiential, open-ended agent vision uniting continual perception (constructing and curating state features), reactive policies and temporally extended options solving both the main reward problem and self-posed reward-respecting subproblems, value functions, per-weight meta-learned step sizes across learned weights, and a learned transition model driving asynchronous background planning—closed by utility feedback from downstream consumers back to feature construction and curation.

Reliable deep continual learning without loss of plasticity, open-ended runtime feature discovery, and closed-loop utility feedback remain unsolved scientific problems that Acorn works toward rather than assumes solved; [the roadmap](docs/roadmap.md) states what is proved now and what remains open.

## Formal verification and experiential self-verification

Acorn keeps two meanings of *verification* strictly separate:

- **Formal verification:** machine-checked mathematical proofs in Lean 4 establishing that Acorn's executing code satisfies its stated contracts, resource bounds, single-stream invariants, and world-class theorems.
- **Experiential self-verification:** Sutton's principle that an agent's own learned predictions, features, options, and transition models are grounded in and continuously tested against its ongoing observation–action–reward stream.

Formal proofs never claim that the agent has empirically verified an unmodeled physical world, and empirical self-verification by a running agent never substitutes for a machine-checked proof of the code.

## Proof and measured runs

Acorn answers two distinct questions with separate evidence:

- **Is the agent built right?** Settled during development by machine-checked Lean 4 proofs about the executing code and independent review ([review protocol](docs/review-protocol.md)). No agent run, unit test, or benchmark score accepts, delays, or reverses a change, selects a bound, goal, or parameter in development, or serves as proof that anything was learned.
- **Is it the right agent?** Settled only by measured runs of a verified agent in the target worlds it is meant for—interactive games such as [ARC-AGI-3](https://docs.arcprize.org/) and embodied robotics such as [Microduck](https://github.com/pollen-robotics/microduck)—because a theorem proves only what holds over the class of worlds it models and says nothing about unmodeled worlds. Measured runs follow Acorn's rules for [scientific evidence](CONTRIBUTING.md#scientific-evidence) and [running a program](CONTRIBUTING.md#running-a-program).

The mission places no limit on which big world Acorn's agent must handle. Acorn climbs a ladder of progressively richer world classes—where each restriction is a stepping stone toward any big world, never a narrowing of the mission—while separating scientific contracts over single immutable verified releases ([mission contract](docs/mission-contract.md)) from its operational lifecycle for fault-tolerant, always-on execution and verified live upgrades ([foundational commitments](docs/architectural-intent.md#foundational-commitments)).

## Radical Simplicity

Something is complete only when nothing left can be removed without losing required capability, clarity, or guarantees.

- **Delete before fixing, tuning, or wrapping:** Whenever a flag, knob, mode, fallback, or process causes bugs, friction, or waste (even when capacity is plentiful), check actual callers from primary sources first—if nothing needs it, delete it outright instead of patching defaults, running tuning experiments, or preserving it for hypothetical callers. Delete superseded paths in the same change; give any unavoidable SemVer compatibility bridge an explicit retirement date and measurable exit trigger.
- **Single authoritative mechanism:** Keep one authoritative owner and code path per decision, policy boundary, contract, or persisted state—no parallel control planes, overlapping mode flags, duplicate concepts, or redundant layers.
- **Deterministic boundaries over prose guesswork:** When the system already observes the state needed to pause, refuse, or advance, enforce that boundary in types, proofs, or code rather than knobs plus prose warnings.
- **Minimal justified surface area:** Every public interface, command, flag, configuration key, abstraction, and document must earn its ongoing cognitive, verification, and failure-mode cost against the simplest sound alternative (defer wrappers and extra docs until friction proves need).
- **Non-weakening boundaries:** Never code-golf or weaken guarantees: trust-boundary checks (independent review, clean-room CI, blind reading), fail-closed security/custody guards, formal proofs, and structures required by measured operational constraints are essential, not duplication. Prefer unentangled clarity over clever compression, and avoid gratuitous churn on clean working code.

## Governing documents

- [Mission contract](docs/mission-contract.md) — the four formal contracts (world interface, big-world class conditions, single-stream invariants, and goal-achievement postcondition), open obligations, and historical provenance of this statement.
- [Prior-art review](docs/prior-art-review.md) — technical admission criteria, prior-art derivations and repairs, and the standing rule separating prior-art work from discovery.
- [Architectural intent](docs/architectural-intent.md) — swarm-scale modularity without Frankenstein accumulation, the uniform verified plugin protocol, and the always-on operational lifecycle.
- [Roadmap](docs/roadmap.md) — current proved status, ladder of world classes, and active order of work.
- [Contributing](CONTRIBUTING.md), [Review protocol](docs/review-protocol.md), and [README](README.md) — contributor and AI-agent workflow, review protocol, zero-run discipline, scientific evidence rules, and live viewer overview.
