# Support and questions

## Where to start

Before opening a question, check the repository documentation:

- [README](README.md) and [MISSION](MISSION.md) for Acorn's mission, current v2 progress, and launching the live viewer (`./scripts/start.sh`), plus [architectural foundation](docs/architecture-foundation.md#41-package-and-seam-topology) and [verification](docs/verification.md#compiler-and-execution-boundary) for the repository and Lean package layout;
- [Verification and platform setup](docs/verification.md#platform-setup) for provisioning pinned Lean, Mathlib, Regula and lean-intent and resolving build or setup problems (note that the local merge gate `./scripts/gate.sh` supports Apple silicon macOS `Darwin-arm64` and x86-64 Ubuntu/Debian Linux `Linux-x86_64`, while Intel macOS and arm64 Linux are outside the local merge-gate platform contract);
- [Design](docs/design.md), [Prior-art review](docs/prior-art-review.md), [Learned-only binding](docs/learned-only-binding.md) and [Research frontier](docs/frontier.md) for implemented mechanisms, equations, adaptations, departures and open research questions;
- [Contributing](CONTRIBUTING.md), [Challenges](docs/challenges.md) and [Challenges for outside contributors and agents](CONTRIBUTING.md#challenges-for-outside-contributors-and-agents) for finding and claiming an open [challenge](docs/roadmap.md#glossary) and running the merge gate (`./scripts/gate.sh`).

## Where to ask questions

Open a [GitHub issue](https://github.com/rbeauchamp/acorn/issues) using the [research, prior art, or documentation template](https://github.com/rbeauchamp/acorn/issues/new?template=research_or_docs.yml) for open-ended questions, equation checks, conjectures, statement ideas, or research criticism, or use the other structured [issue templates](.github/ISSUE_TEMPLATE) (governed by [mission admission](docs/mission-admission.md)) for concrete defects, feature or engineering proposals, or reproducible build problems. You do not need a proposed fix or a Lean proof to ask about an equation, a theorem statement, a prior-art adaptation, or an unclear explanation: open an issue with the [research, prior art, or documentation template](https://github.com/rbeauchamp/acorn/issues/new?template=research_or_docs.yml) and link the relevant document, equation, or module.

For a setup, build or verification problem, include:

- the commit hash (`git rev-parse HEAD`);
- your operating system and architecture;
- the output of `./scripts/lean.sh provision-status` (if dependencies are provisioned);
- the exact command run and its terminal output.

Do not post security vulnerabilities, credentials or private run data in public issues. Report them privately through [SECURITY](SECURITY.md) (`https://github.com/rbeauchamp/acorn/security/advisories/new`).

## What to expect

Acorn is maintained by one owner ([@rbeauchamp](https://github.com/rbeauchamp)) and the organization's autonomous agents, with a target initial triage within seven days and no 24/7 coverage or guaranteed response schedule (see [Triage and response](CONTRIBUTING.md#triage-and-response)).

Support covers questions about Acorn's specifications, proofs, equations, the [mission contract](docs/mission-contract.md), challenge contracts, and reproducible build or gate problems on supported platforms (`Darwin-arm64` and `Linux-x86_64` for `./scripts/gate.sh`; see [platform setup](docs/verification.md#platform-setup)). General Lean 4 or Mathlib tutoring and debugging of unsubmitted proof drafts are outside what a one-owner organization can provide; for challenges, running `./scripts/gate.sh` locally on a supported platform gives immediate verification feedback before opening a pull request.
