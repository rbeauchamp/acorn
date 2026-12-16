# Security policy

## Reporting a vulnerability

GitHub private vulnerability reporting for [rbeauchamp/acorn](https://github.com/rbeauchamp/acorn/security/advisories/new) (`Security -> Advisories -> Report a vulnerability`) is the sole private channel for reporting security vulnerabilities and trusted-base soundness or gate-bypass flaws. No dedicated security email address or PGP key is published.

Richard Beauchamp ([@rbeauchamp](https://github.com/rbeauchamp)) is the responsible maintainer. Keep vulnerability details, credentials, and private run data strictly inside the private report rather than in public issues, discussions, or pull requests (see the private security-finding rule in [the review protocol](docs/review-protocol.md#the-referees-review)).

## Supported versions

Acorn is pre-release (`0.1.0`) and does not maintain backport branches.

| Version | Supported |
|---|---|
| `main` tip | Yes |
| Earlier commits, snapshots, or forks | No (update to `main` tip) |

## Disclosure policy and response targets

New private reports are reviewed by the owner ([@rbeauchamp](https://github.com/rbeauchamp)) and the organization's agents, targeting initial triage within seven days without promising 24/7 coverage or a fixed release schedule.

Confirmed defects are fixed and verified through `./scripts/gate.sh` before public disclosure under a 90-day coordinated disclosure window (extendable by mutual agreement when a soundness or formal-verification fix requires additional time). Where a confirmed security vulnerability warrants a CVE identifier, Acorn coordinates issuance and publication through GitHub's CVE Numbering Authority (CNA) via GitHub Security Advisories.

## Safe harbor

Good-faith security and soundness research conducted strictly against your own local clone, machine, and test data—without accessing other people's systems or data, disrupting services, or publicly disclosing unpatched vulnerabilities before coordinated remediation—is welcomed and authorized.

## Scope and trusted computing base

Run the viewer on loopback and keep its run directory accessible only to the local operator. Keep it behind that local boundary when handling sensitive run data. Operator-supplied commands execute with the operator's permissions.

| Category | Examples |
|---|---|
| **In scope: trusted-base soundness and gate bypasses** | Any flaw in Acorn's verification gates, checkers, trust boundaries, build/lint configurations, or Layer-0 contracts (see [the review protocol](docs/review-protocol.md#which-review-a-pull-request-gets) and [verification](docs/verification.md)) that could allow unproved, unreviewed, or forbidden code (such as `sorry`, custom axioms, `unsafe` or `partial` definitions in governed modules, or JavaScript) to pass `./scripts/gate.sh`. |
| **In scope: local security boundaries** | Viewer, launcher (`scripts/start.sh`), host, or native `lean/os/checkpoint-sync.c` defects that cross the local loopback or operator filesystem boundary. |
| **In scope: CI and supply-chain integrity** | Workflow, provisioning, or manifest-admission defects in `.github/workflows/` or `scripts/`. |
| **Out of scope: operator-authorized local actions** | Behavior that occurs strictly within an operator's own privilege boundary (for example, operator-supplied commands running with the operator's permissions). |
| **Out of scope: upstream external TCB components** | Defects solely in upstream third-party dependencies or toolchains outside Acorn's source control (report those upstream). Acorn's external trusted computing base includes pinned elan and Lean release tarballs and upstream Mathlib `.olean` caches locked in `lean/lake-manifest.json`; these external ecosystems are outside Dependabot's GitHub Actions updates. |
| **Out of scope: community conduct reports** | Harassment or Code of Conduct issues belong under [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md), never in GitHub private vulnerability reporting. |

## What to include and automated-report standards

Include the affected commit hash (`git rev-parse HEAD`), security or soundness impact, exact repository code paths and assumptions, and the smallest safe local reproduction or structural argument needed to assess the report. Avoid accessing other people's systems or data, and do not include third-party credentials or private run data.

AI-assisted reports are welcome when verified by a human submitter, but unverified automated scanner dumps or speculative AI-generated reports are closed without investigation. Every report must cite real files and declarations present on `main`, demonstrate a concrete reachable exploit or gate-bypass mechanism rather than a generic checklist, and avoid fabricated citations or unverified claims.
