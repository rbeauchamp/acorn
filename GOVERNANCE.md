# Governance

Acorn is a single-owner repository maintained by Richard Beauchamp ([@rbeauchamp](https://github.com/rbeauchamp)) together with the organization's autonomous agents. This document is an index to the standing governance documents; each linked document is the sole source for its rules.

Per [ADR-0013](docs/adr/0013-radical-governance-simplification.md), human-owner approval is reserved for two permanent boundaries only: (1) un-revertible real-world and sealed Band-3 blind-evaluation doors, and (2) weakening or disabling verification, proof, or security guarantees. Everything else runs through automated formal gates and fresh-session independent adversarial referees with zero human clicks.

## Governance index

| Area | Standing document |
|---|---|
| Mission | [MISSION.md](MISSION.md) |
| Governance simplification and two-rule floor | [ADR-0013 — Radical governance simplification](docs/adr/0013-radical-governance-simplification.md) |
| Engineering and delivery policy | [AGENTS.md](AGENTS.md) |
| Triage, challenge claims, and merge authority | [CONTRIBUTING.md — Triage and response](CONTRIBUTING.md#triage-and-response) |
| Review protocol and completion criteria | [docs/review-protocol.md](docs/review-protocol.md) |
| Canonical adversarial referee prompt | [docs/referee-prompt.md](docs/referee-prompt.md) |
| Boundary between owner intent and derived design | [docs/architectural-intent.md — Boundary between owner intent and derived design](docs/architectural-intent.md#boundary-between-owner-intent-and-derived-design) |
| Priority order, milestones, and roadmap | [docs/roadmap.md](docs/roadmap.md) |
| Repository code ownership | [.github/CODEOWNERS](.github/CODEOWNERS) |
| Community standards | [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md) |
| Security and trusted-base reporting | [SECURITY.md](SECURITY.md) |

## Release and versioning status

Acorn is currently pre-release at version `0.1.0` (`lean/lakefile.lean`), following [Conventional Commits](https://www.conventionalcommits.org/en/v1.0.0/) and [Semantic Versioning](https://semver.org/) ([CONTRIBUTING.md](CONTRIBUTING.md#working-on-code-and-proofs)). The project is building toward its frozen Epochal Baseline release model under [Milestone 4](docs/roadmap.md#architectural-foundation-active-priority-ahead-of-scaling-external-challenges) before scaling external contributor challenges.
