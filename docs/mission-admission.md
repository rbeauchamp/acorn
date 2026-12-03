# Mission value-stream admission

This document defines Acorn's **Mission Value-Stream Admission Gate**. Every issue, branch, and pull request in this repository must justify how it advances [Acorn's mission](../MISSION.md)—building a running, formally verified continual-learning agent in big worlds—before engineering, review, or CI capacity is spent on it.

## 1. Value-stream work tiers

Before opening an issue or starting a branch, classify the work into exactly one tier and apply the matching repository label (`tier:1-mission`, `tier:2-multiplier`, or `tier:3-auxiliary`):

| Tier | Label | Scope | Steady-state budget target |
|---|---|---|---|
| **Tier 1 — Direct mission closure** | `tier:1-mission` | **Tier 1A:** Next-generation continual-learning agent architecture (`acorn-agent v2`—learned recurrent state, continuous/nonlinear representations, per-step planning) and Phase-0-cleared algorithmic or compositional discoveries closing continual-learning obstructions. **Tier 1B:** Executable mission contracts, proof-to-binary linkage (`lean-intent` strict execution, checkpoint admission closure, Track B formalization), and agent-polymorphic Frame 2 verification ([architectural foundation](architecture-foundation.md)). | `>= 60%` of engineering and CI spend |
| **Tier 2 — Time-boxed ROI multipliers & integrity** | `tier:2-multiplier` | Quantified-ROI CI and tooling speedups, security advisories ([SECURITY.md](../SECURITY.md)), and soundness or merge-gate integrity closures. Every Tier 2 item must state an objective, measurable **exit criterion** before work begins so tooling work terminates once its target is met. | `<= 25%` steady-state (higher only during an explicit owner-approved sprint) |
| **Tier 3 — Auxiliary & frozen surfaces** | `tier:3-auxiliary` | Local viewer (`lean/Acorn/Host/Viewer/`), Microduck host (`lean/Acorn/Host/Microduck/`), frozen baseline v0 internals and archived Rung-1 toy-world witnesses, non-blocking documentation rewrites, and cosmetic refactors. | `0%` autonomous spend (explicit owner direction only, unless fixing a hard build break on an active binary) |

## 2. Five hard red lines

Work that violates any of the five red lines below is refused at issue triage, planning, or review, and any breach trips a **DRIFT** verdict in daily solvency monitoring:

1. **Zero net unwired leaf growth (Bucket E):** Never increase the net count of unwired leaf modules inside hot default build targets (`lean/lakefile.lean`). Every new hot module must wire into a live mission root in the same pull request or in an explicitly linked closing pull request landed within 7 days.
2. **Zero frozen v0 or withdrawn Rung-1 expansion:** Do not add new proofs or features expanding frozen `acorn-baseline` v0 internals or withdrawn/closed Rung-1 toy-world targets without explicit owner authorization.
3. **Zero hot-gate bloat or CI regression:** Never re-couple the viewer, Microduck, or retired documentation-site dependencies into hot default build targets; never introduce an unexplained jump of more than `+25` transitive Mathlib modules; and never regress hosted `Verify / gate` CI performance on standard warm 4-vCPU runs by more than `+10%` or beyond the accepted `<= 330 s` warm median warning target / `<= 360 s` fail-closed hard warm cap on Acorn critical-path compute (per closed [#459](https://github.com/rbeauchamp/acorn/issues/459) as refined by [#506](https://github.com/rbeauchamp/acorn/issues/506): pure GitHub runner-setup/unzip provisioning time is excluded from the outer fail-closed cap while remaining visible in `$GITHUB_STEP_SUMMARY` with non-failing runner-setup warnings when same-attempt warm wall exceeds `360 s`, and `scripts/verify.sh`'s hard `360 s` stage deadline stays unloosened).
4. **Phase-0 clearance and blind read-back before formalization:** Do not enter multi-round discovery refereeing or write more than 500 lines of Lean for a new discovery candidate without owner-recorded clearance of the disposable [Phase-0 exploratory falsification sandbox](../CONTRIBUTING.md#phase-0-exploratory-falsification-sandbox), and do not stack downstream proofs atop stale or unconfirmed contracts before independent blind specification read-back and owner confirmation ([triage and response](../CONTRIBUTING.md#triage-and-response)).
5. **Closure-first priority and active WIP cap:** Close and wire existing awaiting-implementation deliverables (`lean/AcornVerif/Intent/`) and open obligations before opening new unlinked workstreams, and keep active non-security feature branches capped at `<= 6`.

## 3. Daily mission solvency criteria

Daily repository solvency monitoring classifies each trailing 24-hour window as **QUIET** (zero commits and zero CI activity in 24 hours), **CLEAN**, or **DRIFT**. A **CLEAN** verdict requires all four mechanical criteria to hold simultaneously; any failure yields **DRIFT**:

1. **Value-stream spend discipline:** At least `75%` of trailing 24-hour Acorn activity (commits, engineering time, and CI runs) lands in `tier:1-mission` or an active owner-authorized `tier:2-multiplier` sprint, with `0%` unauthorized `tier:3-auxiliary` spend.
2. **Structural hygiene and zero bloat:** Non-positive (`<= 0`) net growth in unwired leaf modules (Bucket E) inside hot default build targets, `0` closed or withdrawn challenge targets remaining in `AcornVerif.Targets.registry`, `0` viewer, Microduck, or retired site-package leaks into hot default targets, and at most `+25` unexplained transitive Mathlib modules.
3. **Gate integrity and CI budget:** Hot `Verify / gate` CI remains within its target budget with `0` runner `360 s` timeouts and `0` merge-gate or deadline weakenings ([verification](verification.md)).
4. **Rolling mission closure movement:** Measurable 7-day progress on direct mission closure (wired deliverables, executable Frame 2 contracts, or Phase-0-cleared agent advances), unless explicitly paused under a declared owner-authorized `tier:2-multiplier` sprint.

## 4. Enforcement at issue intake and review

- **Structured templates only:** Blank GitHub issues are disabled (`.github/ISSUE_TEMPLATE/config.yml`). Contributors file defects, features/architecture proposals, research/documentation work, or challenges through the structured templates under `.github/ISSUE_TEMPLATE/`, each of which records the work's Value-Stream Tier and Mission Admission Gate confirmations. Security flaws go to [SECURITY.md](../SECURITY.md), and open-ended questions go to [GitHub Discussions](https://github.com/rbeauchamp/acorn/discussions) or [SUPPORT.md](../SUPPORT.md).
- **Review and completion authority:** Admission establishes that work is worth doing, never that a change is correct or complete. Correctness and completion remain governed by Lean's kernel, `./scripts/gate.sh`, [AGENTS.md](../AGENTS.md), and the [review protocol](review-protocol.md).
