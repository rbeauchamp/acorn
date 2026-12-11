# ADR-0002: World restarts versus a never-reset continuous agent (Fork F3)

## Plain-English overview

Imagine a player practicing on an arcade machine. When the player loses a life or hits the reset button, the game board returns to the starting screen—but the player does not have their memory wiped. Everything the player learned about the level stays in their mind across every restart and every break between sessions.

To serve [Acorn's mission](../../MISSION.md) and Rich Sutton's Options and Knowledge architecture and Alberta Plan, Acorn has to handle both interactive games that reset levels and long-lived continual worlds that never reset. This record explains why Acorn separates the world's rules from the agent's lifetime: a world is allowed to restart as part of its own dynamics, while the agent itself must never be reset.

## Status

Accepted (Fork F3, reaffirmed and refined under Fork F-C). Encoded in Contract 1 sentence 7 (`keepsOwnMemory`), Contract 3 sentence 4 (`neverResetsItself`, `keepsItsMemory`, `resumesWhereStopped`), and [the mission contract](../mission-contract.md#fork-f3-the-world-may-restart-the-agent-never-does). Historical owner confirmation entries from the retired *lean/AcornVerif/Intent/OwnersLog.lean* are preserved in Git history ([ADR-0010](0010-retire-owners-log-and-keep-formal-intent-checks.md)).

## Context

The Alberta Plan's preferred setting is strictly continuing ("no episodes, no discounting"), yet real target worlds such as interactive games (for example ARC-AGI-3, where reset is an explicit action and the sole legal move after game over) reset levels or episodes as part of their environment dynamics. Simultaneously, proving formal separation against experience-free agents requires preventing a persistent world from storing the solution on the agent's behalf: Acorn's theorem `park_keeps` proves that in a persistent world that never restarts, an experience-free agent following a fixed step counter until it perceives success and then parking keeps every solved goal without ever learning from experience.

## Decision

1. **Worlds may restart under declared dynamics.** A world may restart between visits (attempts), by its own internal rules, or via an explicit action taken by the agent (such as a game-level reset). Every restart is part of the world class's declared dynamics.
2. **The agent never restarts and is never reset.**
   - *External boundary (Contract 1, sentence 7):* Nothing outside the agent—no host, viewer, tool, or world restart—resets the agent's memory or restarts the agent (`keepsOwnMemory`).
   - *Internal boundary (Contract 3, sentence 4):* No step of the agent's own resets its memory (`neverResetsItself`); its memory carries uninterrupted across every attempt, stop, and resumption (*load_saved*, *visits_resumed*), distinguishing forbidden agent-level resets from permitted localized per-unit feature turnover.
3. **Continuing no-restart worlds stay on the ladder (Fork F-C).** Restarting visits are a stepping stone toward the research's strictly continuing setting; a class of worlds with no restarts at all joins the mission ladder after capacity, interactive games, and embodied robotics classes.

## Rejected alternatives

- **Forbidding all world restarts from day one:** Rejected because it would exclude target interactive game suites (where reset is a built-in environment mechanic) and would block the visit-based concealment lower bound (`visits_need`) before single-stream capacity campaigns were formalized.
- **Allowing episodic resets of the agent's transient memory on world restarts:** Rejected even though some published continual-planning systems (such as Silver, Sutton, and Müller's Dyna-2) clear transient memory at episode boundaries. Acorn explicitly records this strictness as Departure 13 in [the mission contract](../mission-contract.md#departures-from-the-research) to keep the agent's experience strictly one unbroken stream.
- **Letting stops or crashes discard in-flight learned state silently:** Rejected; checkpoints occur at clean boundaries (*visits_resumed*, `Host.runVisitDecisions`, *executed_visits_closed_loop*), and preserving full world-state continuity across stops for campaigns remains tracked as an active Contract-3 milestone item (`#269`).

## Consequences and negative-knowledge lessons

- Separating world restarts from agent memory yields clean host-to-kernel correspondence (*executed_visits_closed_loop*, *executed_visits_solved*) and exact boundary checkpoint resumption (*visits_resumed*, *load_saved*).
- Mid-visit world restarts while the agent retains its memory are not yet covered by the `Kernel.visits` model and remain open under [Obligation 14](../mission-contract.md#open-obligations).
- Stopping and resuming a campaign in the legacy host currently restarts the world rather than resuming the halted world state; resolving campaign world-state resumption cleanly without patching frozen *v0* is scheduled alongside the always-on supervisor in Milestone 4 (`#269`, `#330`, `#331`).

## References

- [Mission contract — Fork F3](../mission-contract.md#fork-f3-the-world-may-restart-the-agent-never-does)
- [ADR-0010: Retire the owners' log while keeping formal lean-intent checks](0010-retire-owners-log-and-keep-formal-intent-checks.md) (historical *lean/AcornVerif/Intent/OwnersLog.lean* preserved in Git history)
- [ADR-0001](0001-four-mission-contracts-and-postcondition.md)
