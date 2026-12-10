# ADR-0008: Band-2 v2 plasticity falsification and causal pivot to OR-4

## Plain-English overview

Imagine finishing a sleek, ultra-lightweight electric rover whose engineering blueprints pass every safety check—compact batteries, reliable steering linkages, and fast onboard processors—and taking it onto a quiet desert test track before spending years proving mathematical theorems about its cross-country navigation habits. On the track, the motors hum cleanly and the battery holds rock steady for a million steps, yet the rover barely learns to follow shifting landmarks and performs worse than a coin-flipping wanderer in a simple corridor.

That exact diagnostic split happened in Acorn's first pre-registered baseline study of its second-generation continual-learning prototype. Rather than hiding negative results or pouring months of formal Lean proof effort into a prototype whose core learning rule stalls, Acorn paused deeper agent-specific proof stacks on that prototype, kept blind competition worlds untouched, and pivoted straight to the root continual-learning bottleneck in line with [Acorn's mission](../../MISSION.md), Rich Sutton's Options and Knowledge architecture, and the Alberta Plan.

## Status

Accepted. Grounded in the immutable completed study record at [docs/studies/v2-baseline-diagnostic/results.md](../studies/v2-baseline-diagnostic/results.md), [protocol.md](../studies/v2-baseline-diagnostic/protocol.md), and [study-manifest.json](../studies/v2-baseline-diagnostic/study-manifest.json) (`#562`, `status: "completed"`, `band: "band2_diagnostic"`, `acceptance_standing: "none"`).

## Context

After *acorn-agent v2* (`packages/acorn-agent-v2/`, `Acorn.V2.Agent.v2WireFactory`, zero handcrafted departures) cleared its Band-1 short-horizon contracts (`frame2Deliverable`, Contract 1 `#213`, Contract 3 `#215`, and Mode-B postcondition `#219`), two major *v2*-specific proof campaigns waited ahead: million-step cross-slot continual campaigns (`#276`) and deeper *v2* subsystem proof stacks (`#464`).

Under Acorn's Three-Band Balance ([ADR-0007](0007-two-stage-discovery-and-zero-run-policy.md)), the owner authorized one pre-registered Band-2 diagnostic study (`Protocol revision 1`, PR `#557`) on unmodified commit *a0cfefb822a421f73c56022985bb7e1e3a2235bf* strictly outside `acorn/`: 400 deterministic runs (`20` SHA-256 seeds × `5` suites × `4` comparators: *v2*, frozen *v0*, `uniform-random`, `constant-action`), totaling 151,678,943 unbroken wire steps.

## Diagnostic findings (negative knowledge)

All 400 runs finished with zero crashes, zero deadline kills, and zero derived-check violations, separating cleanly into two verdicts:

1. **Runtime and memory engineering PASSED (`FALSIFIED-RUNTIME` did not trigger):**
   - *v2* executed at 673–2,831 steps/s (0.35–1.49 ms/step, well below the 50 ms/step bound) inside a flat 4.02–4.36 MiB peak resident memory footprint, with exact 1.0000 memory stability across 25%–100% of the million-step B4 stream (4.05 MiB at every checkpoint).
   - Over the identical wire interface, *v2* ran 13.0×–22.9× faster and used 36.0×–53.9× less memory than frozen *v0*.
2. **Continual-learning capability was decisively FALSIFIED across all five suites (primary causal-order verdict: `FALSIFIED-PLASTICITY`):**
   - **B1 — Drifting contextual bandit (`FALSIFIED-PLASTICITY`, PRIMARY):** Even with zero delayed credit and only 8 tokens, *v2* achieved `+0.00161` mean early excess and `+0.00466` late excess over `uniform-random` (against a `0.05` floor and `0.709` fixed-epsilon oracle), leaving plasticity retention undefined on `20/20` seeds, recovery half-life censored at the full 5,000-step regime length, and losing `0–20` to frozen *v0* (`16,552.10` vs. `18,683.50`), directly implicating `RealSwiftTd` / `CompactTrunk` plasticity and credit assignment.
   - **B2 — Delayed-cue partial observability (`FALSIFIED-MEMORY`, secondary):** *v2* learned corridor traversal (`20–0` over random on total reward) but reached only `0.3449` median T-junction accuracy (below `0.60`), decaying to `0.3031` at gap 12 (below `0.55`), and lost `0–20` to frozen *v0*, implicating `DiagonalRtu` and the instantaneous trunk/RTU gradient boundary.
   - **Suite A — GridWorld repeated visits (`FALSIFIED-ENCODER`, secondary):** Zero reach goals achieved in any arm (`0/20` seeds across all 4 arms); *v2*'s secondary cumulative reward (`23.55`) trailed both `uniform-random` (`25.15`) and frozen *v0* (`29.40`), implicating fixed 16-bucket hashed `Acorn.V2.Agent.encodeObs`.
   - **B3 — Non-stationary corridor options (`FALSIFIED-OPTIONS-PLANNING`, secondary):** *v2* scored `23.50`, losing `0–20` to `uniform-random` (`238.15`—more than 10× worse than a random walk), implicating fixed 1-hot option policies, constant termination (`0.25`), uniform 50/50 SARSA/planner blending, and single-sample Dyna backups.
   - **B4 — Million-step revisiting world (`FALSIFIED-CAPACITY-EXPLORATION`, secondary):** *v2* beat random (`52,199.05` vs. `13,927.30`, `20–0` full stream, `19–1` Visit 3) yet fell below the `0.05` early-learning floor (`+0.03670`, plasticity retention undefined on `16/20` seeds) and lost `0–20` to frozen *v0* (`188,657.75`), implicating fixed epsilon-greedy exploration and 16-slot query overwrite.

## Decisions

1. **Hold *v2*-specific long-horizon proof expansion.** Pause further `v2WireFactory`-specific `~10^6`-step campaign proofs (`#276`) and further *v2*-specific proof stacks (`#464`) rather than paying multi-week Lean formalization cost on falsified baseline mechanisms.
2. **Execute the pre-registered causal-order pivot starting with OR-4 (`#19`).** Sequence disposable off-repo Phase-0 falsification sandboxes in causal dependency order:
   1. **OR-4 (`#19`):** Per-weight structural credit assignment and continual plasticity (first; subsequently yielded Phase-0-cleared candidate R2-A2-Cap, formalized under `Acorn.R2A2Cap.r2a2CapWireFactory` and `lean/AcornVerif/Intent/R2A2Cap.md`).
   2. **OR-1 (`#17`):** Reset-free arbitrary-horizon latching and selective forgetting.
   3. **OR-2 (`#18`):** Closed-loop utility-driven feature, encoder, and reward-respecting subtask/option discovery.
   4. **OR-3 (`#15`):** Drift-resistant planning and search control over a moving nonlinear latent space.
   5. **OR-5 (`#170`):** Continual uncertainty-aware exploration without resets.
3. **Preserve Band-1 and Band-3 boundaries strictly.**
   - Band-1 zero-run formal proof gates (`test_policy: forbid`) and durable agent-agnostic M1 work (`#90`, `#286`) remain completely unaffected and unblocked.
   - Band-3 blind Stage-2 target worlds (`#71` ARC-AGI-3, Microduck, sealed worlds) remain uncontaminated (`UNKNOWN` in `docs/pareto-frontier.json`).
   - Zero hyperparameters of *v2* were tuned against the diagnostic suites, and all negative figures remain published verbatim.

## Rejected alternatives

- **Continuing `#276` and `#464` proof stacks on unmodified *v2*:** Rejected because proving million-step theorems for a prototype that fails single-step drifting contextual bandits produces high-maintenance proof debt without advancing real continual learning.
- **Patching *v2*'s placeholders (`v2OptionPolicy`, fixed termination, hashed encoder) with hand-authored heuristics tuned on B1–B4:** Rejected because tuning against diagnostic worlds violates zero-run / non-overfitting discipline and contradicts the owner's standing ban on speculative heuristics.
- **Running unmodified *v2* on blind Stage-2 worlds (`#71`):** Rejected because Band-2 already falsified the prototype; spending Band-3 blind certification worlds on a falsified baseline wastes and risks contaminating sealed evaluations.

## Consequences and negative-knowledge lessons

- The Three-Band Balance worked as designed: one pre-registered diagnostic validated that Lean-compiled pure continual-learning agents run fast and flat-memory over `10^6` steps, while immediately exposing plasticity collapse before months of formal proof debt accumulated.
- *v2*'s compact, zero-departure Layer-0/1/2 runtime substrate and `wire-agent` transport remain reusable foundations for Phase-0-cleared successors starting from OR-4 (`#19`).

## References

- Immutable study records: [results.md](../studies/v2-baseline-diagnostic/results.md), [protocol.md](../studies/v2-baseline-diagnostic/protocol.md), [study-manifest.json](../studies/v2-baseline-diagnostic/study-manifest.json)
- [Roadmap — Built-right vs. right-agent three-band balance](../roadmap.md#2026-12-07--built-right-vs-right-agent-3-band-balance-active-standing-direction)
- [ADR-0007](0007-two-stage-discovery-and-zero-run-policy.md)
