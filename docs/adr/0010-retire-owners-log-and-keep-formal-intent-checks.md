# ADR-0010: Retire the owners' log while keeping formal lean-intent checks

## Plain-English overview

Imagine a shipbuilding yard that inspects every new keel and rudder with precision laser gauges and structural stress proofs—and also requires a clerk to transcribe every single engineering confirmation into a five-megabyte ledger bound inside the blueprint software, forcing the shipyard director to sign off on rivet-level wording changes before a bolt can move. The structural proofs keep the ship seaworthy; the five-megabyte clerical ledger slows down every build and pulls the director out of strategy into low-level transcription.

To serve [Acorn's mission](../../MISSION.md) in the spirit of Rich Sutton's Options and Knowledge architecture and the Alberta Plan, Acorn needs both uncompromising formal verification of its continual-learning contracts and focused owner stewardship at the right altitude. This record retires the five-megabyte append-only owners' log file and its confirmation-log parser while keeping every single formal specification-adequacy, blind-comparison, implementation-refinement, and strict compiled-execution check completely intact—and records the boundary where owner confirmation and escalation truly belong.

## Status

Accepted (owner-confirmed 2026-12-11, Option A; Decision 3's escalation boundary is refined and operationalized by [ADR-0011](0011-mechanism-backed-autonomy-and-provenance-budget.md) via the 8-criterion decision-governance standard, 3-axis / 4-tier authority model, and removal of the autonomous "strictly tightening" TCB/governance carve-out, and further refined by [ADR-0012](0012-competence-matched-governance-and-technical-stewardship.md) via the Bucket-1 human-owner vs. Bucket-2 cross-family technical stewardship split and plain-English escalation contract). Refines [ADR-0004](0004-intent-first-formal-specification-method.md) by retiring *lean/AcornVerif/Intent/OwnersLog.lean*, *LeanIntent.Confirmation.Read.check*, and *check-owners-log* while keeping all three formal `lean-intent` checks active in `lean/AcornTools/Intent.lean` (`intent-check`), recording the owner's mission-level escalation boundary in [AGENTS.md](../../AGENTS.md), and updating [CONTRIBUTING.md](../../CONTRIBUTING.md), [review protocol](../review-protocol.md), and [verification](../verification.md).

## Context

Under [ADR-0004](0004-intent-first-formal-specification-method.md), Acorn ran `lean-intent`'s full five-step workflow, including an append-only Lean confirmation log (*lean/AcornVerif/Intent/OwnersLog.lean*) verified by *LeanIntent.Confirmation.Read.check* inside `intent-check` and by a ~390-line Lean AST parser (*check-owners-log*) in `scripts/tracked-files.sh`, invoked by `scripts/gate.sh` and `.github/workflows/verify.yml`.

Over time, operational experience exposed a clear structural split between the formal value of `lean-intent` and the clerical overhead of the owners' log:

1. **High formal value from adequacy, blind comparison, refinement, and strict execution:** Proving obligations O1–O5 (including O2-before-running), constructing independent fresh-session blind formalizations with machine-checked bidirectional comparisons (`AcornVerif.Intent.Required`), proving executing implementations meet their deliverables (`AcornVerif.Intent.Implementations` with closed awaiting tracking in `AcornVerif.Intent.expectedAwaiting`), and enforcing compiled-IR reachability from every executable's `main` (`AcornVerif.Intent.Executions`, `strict := true`) caught genuine specification loopholes and kept proofs tied to executing binaries.
2. **Disproportionate build cost and wrong-altitude escalation from *OwnersLog.lean*:** *lean/AcornVerif/Intent/OwnersLog.lean* grew to 5.0 MB (86,871 lines of repeated printed specification strings), inflating compilation, Regula kernel replay, `no-comments` elaboration, and `intent-check` wall time while adding no mathematical proof soundness—because the check could never verify that the owner spoke the recorded words (`docs/verification.md`), only that a string matched a rendered revision. Worse, requiring fresh log transcriptions on every predicate tweak pulled owner attention into low-level Lean predicate mechanics and court-reporter confirmation logs instead of mission direction, even though Git history, [MISSION.md](../../MISSION.md), [the mission contract](../mission-contract.md), and [docs/adr/](README.md) already preserve human intent durably.

## Decisions

Adopt **Option A**—retire the owners' log and confirmation-log check while preserving 100% of `lean-intent`'s formal guarantees and anchoring owner escalation at the mission level:

1. **Retire *OwnersLog.lean*, *Confirmation.Read.check*, and *check-owners-log*.**
   - Delete *lean/AcornVerif/Intent/OwnersLog.lean* (its full historical record remains preserved verbatim in Git history) and remove its retired rule from `.github/CODEOWNERS` and its retired root from `AcornOwnershipAudit.activeIntentRoots` (`lean/AcornTools/OwnershipSource.lean`).
   - Remove *LeanIntent.Confirmation.Read.check* (and its finding printers) from `lean/AcornTools/Intent.lean`, keeping stateless *LeanIntent.Confirmation.Read.declaredIn* solely to enumerate declared deliverables across the built default libraries and local verification packages (`acorn-contracts-verif`).
   - Remove the *check-owners-log* subcommand and AST parser from `scripts/tracked-files.sh` and remove its invocations, timers, and summary rows from `scripts/gate.sh`, `.github/workflows/verify.yml`, and `.no-mistakes.yaml`.
2. **Preserve 100% of formal `lean-intent` specification-adequacy and executable-linkage checks.**
   - `lean/AcornTools/Intent.lean` (`intent-check`, run in `./scripts/gate.sh`, `.github/workflows/verify.yml`, and `./scripts/verify-host-apps.sh` under `--all-executables`) continues to enforce all three formal `lean-intent` checks over the exact same built libraries, local verification packages, and executables:
     1. **Implementation:** Every declared deliverable (`AcornVerif.Intent.Decisions`) is either implemented by a proved executing constant (`AcornVerif.Intent.Implementations`) or matched exactly against the closed reviewed awaiting list (*AcornIntentCheck.awaiting*, `AcornVerif.Intent.expectedAwaiting_iff`, `AcornVerif.Intent.accounted_of_expectedAwaiting`).
     2. **Required theorems:** Every deliverable has a non-empty typed record in `AcornVerif.Intent.Required` whose adequacy proofs (O1–O5, O2-before-running, non-constancy / degenerate-model refutations), independent blind formalization comparisons, and cited theorems elaborate in built modules.
     3. **Strict execution (`strict := true`):** Every executable compiles `main`, every deliverable is claimed by an executable (`AcornVerif.Intent.Executions`), every non-exempt executable claims a deliverable (*AcornIntentCheck.exemptExecutables*), and every non-awaiting execution claim reaches its computable implementation constant from `main` in compiled IR.
   - `lean/AcornVerif/Intent/Delegation.lean` and the permanent stub `docs/spec-first-pilot.md` remain tracked so existing `AcornVerif.Intent.Decisions`, `AcornVerif.Intent.Hash`, `AcornVerif.Intent.R2A2Cap`, and `AcornVerif.Intent.Required` declarations stay intact without unnecessary churn.
3. **Record the owner's mission-level confirmation and escalation boundary (refined by [ADR-0011](0011-mechanism-backed-autonomy-and-provenance-budget.md)).**
   - Confirm and escalate strictly at the owner's true level: **mission alignment ([MISSION.md](../../MISSION.md)), Rich Sutton and Khurram Javed scientific validity, formal rigor, and genuine one-way doors** (such as protection weakenings, target registrations, parameter promotion from off-repository sweeps under [ADR-0009](0009-band-2-autopsy-and-read-only-phase-0-comparators.md), Band-2/Band-3 run authorizations, or external releases).
   - Never drag the owner into low-level Lean predicate mechanics, fine-grained consequence wording, or court-reporter decision logs when Git history, [MISSION.md](../../MISSION.md), [the mission contract](../mission-contract.md), and [docs/adr/](README.md) carry human intent.
   - Phase-0 discovery clearance under [review protocol Gate U8](../review-protocol.md#a-claim-of-discovery) and [CONTRIBUTING.md](../../CONTRIBUTING.md#phase-0-exploratory-falsification-sandbox) is recorded on the tracking GitHub issue (never in the retired owners' log).

## Rejected alternatives

- **Keeping *OwnersLog.lean*, *Confirmation.Read.check*, and *check-owners-log* unchanged:** Rejected because maintaining a 5.0 MB string-literal Lean file and a ~390-line AST parser burns recurring build, Regula, and `no-comments` time without adding mathematical proof soundness, while incentivizing low-level confirmation ceremony.
- **Retiring `lean-intent` wholesale:** Rejected because adequacy obligations (O1–O5), independent blind formalizations and bidirectional comparisons, implementation refinement proofs, closed awaiting-implementation accounting, and `strict := true` compiled-IR reachability from `main` provide genuine machine-checked protection against vacuous specs and unlinked proofs.
- **Replacing *OwnersLog.lean* with a separate JSON or YAML confirmation ledger:** Rejected because an out-of-band confirmation ledger recreates court-reporter ceremony outside Git history, tracking issues, and [docs/adr/](README.md) with no formal kernel guarantee.

## Consequences, accepted risks, and caller-route accounting

- **Build and gate economy:** Removing 86,871 lines (5.0 MB) of string literals from hot `AcornVerif` and removing the merge-base AST parse step shrinks compilation, Regula replay, `no-comments` elaboration, and `intent-check` work without loosening any formal theorem, axiom pin, frame pin, or execution-reachability check.
- **Caller-route derivation for removed guards:**
  - `lean/AcornTools/Intent.lean` (`./scripts/gate.sh`, `.github/workflows/verify.yml`, `./scripts/verify-host-apps.sh`): no longer calls *LeanIntent.Confirmation.Read.check*; every caller still requires non-empty declared deliverables plus zero findings across the implementation (with closed *AcornIntentCheck.awaiting*), required-theorems, and strict execution checks.
  - `scripts/tracked-files.sh` (*check-owners-log*): the subcommand and its invocations in `scripts/gate.sh` and `.github/workflows/verify.yml` are removed in the same change; any external or legacy caller invoking `./scripts/tracked-files.sh check-owners-log ...` now fails closed with `unknown subcommand: check-owners-log` (exit status `1`), never a silent exit `0`.
  - `.github/CODEOWNERS`: the retired path rule for *lean/AcornVerif/Intent/OwnersLog.lean* is removed in the same change (preserving `AcornDocHygiene.checkCodeowners`'s tracked-rule invariant), while `docs/adr/0010-retire-owners-log-and-keep-formal-intent-checks.md` is added to `.github/CODEOWNERS` and cross-linked from `docs/review-protocol.md` alongside `ADR-0005`, `ADR-0007`, and `ADR-0009`.
- **Accepted risk:** Editing the prose or predicates of an intent record no longer triggers an automatic rendered-revision hash mismatch against *OwnersLog.lean*. That risk is explicitly accepted because: (1) every specification or contract change still requires an independent fresh-session referee report under [review protocol](../review-protocol.md#which-review-a-pull-request-gets) plus blind specification read-back and `AcornVerif.Intent.Required` adequacy/comparison proofs; (2) pinned targets, frames, `docs/review-protocol.md`, `AGENTS.md`, `CONTRIBUTING.md`, `MISSION.md`, and normative ADRs remain guarded by `.github/CODEOWNERS` and `frame-check`; and (3) human-intent provenance remains auditable in Git history, tracking issues, and [docs/adr/](README.md).

## References

- [Mission statement](../../MISSION.md)
- [Working on Acorn — owner escalation boundary](../../AGENTS.md)
- [ADR-0004: Intent-first formal specification at system contracts](0004-intent-first-formal-specification-method.md)
- [ADR-0009: Pre-bundled Band-2 autopsies, read-only unmodified Phase-0 comparators, and the no-parameter-promotion guard](0009-band-2-autopsy-and-read-only-phase-0-comparators.md)
- [ADR-0011: Mechanism-backed autonomy, parameter provenance budget, and Tier-4 hardening](0011-mechanism-backed-autonomy-and-provenance-budget.md)
- [Review protocol](../review-protocol.md)
- [Verification — Lean-intent checks](../verification.md#lean-intent-checks)
- [Intent-check gate tool](../../lean/AcornTools/Intent.lean)
