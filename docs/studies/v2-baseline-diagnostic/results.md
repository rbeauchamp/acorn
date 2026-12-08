# Band-2 baseline diagnostic results for acorn-agent v2

## Overview

Think of testing a newly built Mars rover on a quiet desert test track before spending years proving mathematical guarantees about its steering habits across a million miles—while still keeping the real Martian landing site sealed. Before this study ran, *acorn-agent v2* (`Acorn.V2.Agent.v2WireFactory`, launched via `wire-agent --agent v2`) had already passed its formal blueprints under Acorn's Band-1 zero-run proof gate: Lean 4 theorems prove directly of the executing code that it never sends an illegal action, fits inside a tight memory envelope, runs bounded work per step, plans on every step, and discharges all four top-level mission contracts on short-horizon probes. Those proofs tell us the prototype is **built right**. This Band-2 diagnostic study asks the complementary scientific question at the heart of [Acorn's mission](../../../MISSION.md) and Rich Sutton's *Big World Hypothesis*, *one continuous experience stream*, *Options and Knowledge (OaK)* architecture, and *Alberta Plan for AI Research*: over unbroken streams of 100,000 to 1,000,000 steps with shifting rewards, hidden memory cues, multi-step corridors, and capacity-exceeding world revisits, is this first prototype the **right agent**?

Every single one of the **400 pre-registered runs** (`20` deterministic seeds × `5` diagnostic suites × `4` comparators, totaling **151,678,943** unbroken wire steps) completed cleanly on unmodified commit `a0cfefb822a421f73c56022985bb7e1e3a2235bf` with **0** crashes, **0** deadline kills, and **0** protocol or derived-check violations. The measurement splits cleanly into two sharply contrasting scientific lessons:

1. **Runtime engineering passed cleanly (`FALSIFIED-RUNTIME` did not trigger):** Across all five suites, *acorn-agent v2* ran at **673–2,831 steps/s** (**0.35–1.49 ms/step**, well below the `50 ms/step` bound) inside a flat **4.02–4.36 MiB** peak resident memory footprint—showing exact `1.0000` memory stability from 25% to 100% of the million-step B4 stream (`4.05 MiB` at every checkpoint). Compared with frozen *acorn-baseline* (*v0*) over the exact same wire interface, *v2* ran **13.0×–22.9× faster** and used **36.0×–53.9× less memory**.
2. **Continual-learning performance was decisively falsified across all five learning suites (primary causal-order verdict: `FALSIFIED-PLASTICITY`):** While *v2* beat experience-free baselines slightly on the drifting contextual bandit (B1, `20–0` vs. `uniform-random` by `+312.50` cumulative reward over `100,000` steps), its actual reward excess above chance was tiny (`+0.00161` early and `+0.00466` late against a `0.05` learning floor and a `0.709` fixed-ε oracle ceiling), leaving both plasticity retention (`ρ_plast`) undefined on `20/20` seeds and recovery half-life (`τ_half`) censored at the full `5,000`-step regime length. On the delayed-cue POMDP (B2), *v2* learned to walk down corridors instead of stalling (`20–0` over random on total reward) yet reached only **`0.3449`** median T-junction accuracy (below the `0.60` bar, falling to **`0.3031`** at gap 12). On GridWorld repeated visits (Suite A), **none** of the four arms achieved a single reach goal (`reach_I = 0` on `20/20` seeds), and *v2*'s secondary cumulative reward (`23.55`) trailed both `uniform-random` (`25.15`) and frozen *v0* (`29.40`). On non-stationary multi-step corridors (B3), *v2* scored **`23.50`**—losing **`0–20`** to `uniform-random` (`238.15`, more than 10× worse than a random walk). On the million-step revisiting world (B4), *v2* earned `52,199.05` (~3.75× `uniform-random`'s `13,927.30`, winning `20–0` full-stream and `19–1` on Visit 3), yet still stayed below the `0.05` early-learning threshold (`E_early = 0.03670`, `ρ_plast` defined on only `4/20` seeds) and lost **`0–20`** to frozen *v0* (`188,657.75`). Across B1, B2, and B4, *v2* lost **`0–20`** on full-stream cumulative reward to frozen *v0*.

Far from a setback, this outcome is exactly what Acorn's 2026-12-07 **Built-Right vs. Right-Agent 3-Band Balance** ([roadmap](../../roadmap.md#2026-12-07--built-right-vs-right-agent-3-band-balance-active-standing-direction)) was built to deliver. One pre-registered diagnostic prevented months of formal proof debt on *v2*-specific million-step campaign proofs ([#276](https://github.com/rbeauchamp/acorn/issues/276)) and deeper *v2* proof stacks ([#464](https://github.com/rbeauchamp/acorn/issues/464)) for prototype mechanisms that collapse before reaching real-world difficulty—while keeping Band-1 zero-run formal proof gates untouched and leaving Band-3 blind Stage-2 worlds ([#71](https://github.com/rbeauchamp/acorn/issues/71) ARC-AGI-3 and Microduck) completely uncontaminated. Per the pre-registered causal triage matrix in [protocol.md](protocol.md#falsification-to-or-triage-decision-matrix), Acorn now holds *v2*-specific proof expansion and sequences disposable off-repo Phase-0 falsification sandboxes starting with **OR-4** ([#19](https://github.com/rbeauchamp/acorn/issues/19), per-weight credit assignment and continual plasticity), followed by **OR-1** ([#17](https://github.com/rbeauchamp/acorn/issues/17)), **OR-2** ([#18](https://github.com/rbeauchamp/acorn/issues/18)), **OR-3** ([#15](https://github.com/rbeauchamp/acorn/issues/15)), and **OR-5** ([#170](https://github.com/rbeauchamp/acorn/issues/170)).

---

**Study identity and evidentiary standing:**

- **Protocol:** [protocol.md](protocol.md) (`Protocol revision 1`, immutable after pre-registration).
- **Manifest:** [study-manifest.json](study-manifest.json) (`status: "completed"`, `band: "band2_diagnostic"`, `acceptance_standing: "none"`).
- **Seed list:** [seeds.txt](seeds.txt) (`20` deterministic SHA-256-derived seeds; zero redraws, zero exclusions).
- **Raw archive manifest:** [raw-manifest.sha256](raw-manifest.sha256) (`2,402` unedited raw observation files; SHA-256 `f9536964d760158947531bde7e93dcb156aac7d747a79c571987130f12c1deb5`).
- **Immutable evaluated commit:** `a0cfefb822a421f73c56022985bb7e1e3a2235bf` (verified byte-identical `lean/`, `packages/`, and `scripts/` to registering commit `a6d07e353f9ecc7cb4f037826c611f96cb2f923f`, PR [#557](https://github.com/rbeauchamp/acorn/pull/557)).
- **Primary causal-order triage verdict:** **`FALSIFIED-PLASTICITY`** (secondary flags: `FALSIFIED-MEMORY`, `FALSIFIED-ENCODER`, `FALSIFIED-OPTIONS-PLANNING`, `FALSIFIED-CAPACITY-EXPLORATION`; runtime/RSS check: **PASSED**).

## Causal-order triage verdict

The pre-registered [Falsification-to-OR-triage decision matrix](protocol.md#falsification-to-or-triage-decision-matrix) evaluates six independent fail predicates in causal dependency order: `FALSIFIED-RUNTIME` → `FALSIFIED-PLASTICITY` (B1) → `FALSIFIED-MEMORY` (B2) → `FALSIFIED-ENCODER` (Suite A) → `FALSIFIED-OPTIONS-PLANNING` (B3) → `FALSIFIED-CAPACITY-EXPLORATION` (B4). Every triggered predicate is reported verbatim below; `DIAGNOSTIC-CLEARED` holds only when zero predicates trigger.

| Causal order | Verdict row | Status | Observed trigger values vs. pre-registered threshold | Implicated *v2* subsystem (`PAR-21`–`PAR-25`) | Triage & proof-stack disposition |
|---:|---|---|---|---|---|
| 1 | `FALSIFIED-RUNTIME` | **PASSED** | Max *v2* median latency `1.49 ms/step <= 50 ms/step`; B4 median `RSS_100 / RSS_25 = 1.0000 <= 2.0`; `M_v2 = 0` and `M_c = 0` on all 5 suites | Executable wire transport & Lean runtime | No runtime performance issue blocking Phase-0 sandboxes |
| 2 | `FALSIFIED-PLASTICITY` | **TRIGGERED (PRIMARY)** | B1: `ρ_plast = undefined` (`0/20` seeds reached `δ_B1 = 0.05`; mean early excess `+0.00161`, late `+0.00466`); study median `τ_half = 5000.0 >= 3,500` (censored). (Cleared `uniform-random` `20–0` and `constant-action` `19–1` on raw reward, but lost `0–20` to frozen *v0*.) | `RealSwiftTd` step-size adaptation / `CompactTrunk` ObGD & continual backprop | **Unpark OR-4 ([#19](https://github.com/rbeauchamp/acorn/issues/19)) first** into disposable off-repo Phase-0 sandbox (with **OR-2** [#18](https://github.com/rbeauchamp/acorn/issues/18) if feature collapse dominates). **HOLD** `#276` `v2WireFactory` `10^6`-step proofs & `#464` *v2* proof stacks |
| 3 | `FALSIFIED-MEMORY` | **TRIGGERED (secondary)** | B2: median `acc_J = 0.3449 < 0.60`; median `acc_J(12) = 0.3031 < 0.55` (`D = 4`: `0.3654`, `D = 8`: `0.3252`); `ρ_plast = undefined` (`9/20` seeds reached `δ_B2 = 0.015`). (Cleared random/constant `20–0` on corridor progress reward, `τ_half = 250.0`; lost `0–20` to *v0*.) | `DiagonalRtu` + instantaneous spatial-temporal gradient boundary (`updateTrunkAndRtuCosted`) | Sequence **OR-1** ([#17](https://github.com/rbeauchamp/acorn/issues/17)) in off-repo Phase-0 sandbox; hold recurrent/POMDP *v2* proofs |
| 4 | `FALSIFIED-ENCODER` | **TRIGGERED (secondary)** | Suite A: zero reach-goal achievements in all 4 arms (`reach_I = 0` on `20/20` seeds); *v2* vs. `uniform-random` and `constant-action` both `W = 0 < 15`, `L = 0`, `T = 20`, paired 95% CI `[+0.00, +0.00]` (`<= 0`). Secondary total reward: *v2* `23.55` vs. `uniform-random` `25.15` (`W = 7, L = 12, T = 1`) and *v0* `29.40` (`W = 5, L = 14, T = 1`) | Fixed `16`-bucket hashed observation projection (`Acorn.V2.Agent.encodeObs`) | Scope representation/encoder Phase-0 diagnostic under **OR-2** ([#18](https://github.com/rbeauchamp/acorn/issues/18)); hold GridWorld-specific *v2* proofs |
| 5 | `FALSIFIED-OPTIONS-PLANNING` | **TRIGGERED (secondary)** | B3: *v2* (`23.50`) lost **`0–20`** to `uniform-random` (`238.15`, `W = 0 < 15`, mean diff `−214.65`, 95% CI `[−220.70, −209.20]`); study median `τ_half = 25000.0 >= 17,500`; `ρ_plast = undefined` (`0/20` seeds reached `δ_B3 = 0.005`). (Vs. *v0*: `W = 5, L = 14, T = 1`, `L_v0 = 14 < 15`.) | Fixed 1-hot `v2OptionPolicy`, constant `β = 0.25`, uniform 50/50 SARSA/planner blend, single-sample Dyna backups | Sequence **OR-2** ([#18](https://github.com/rbeauchamp/acorn/issues/18)) and **OR-3** ([#15](https://github.com/rbeauchamp/acorn/issues/15)) in off-repo Phase-0 sandboxes; hold SMDP/option-planning *v2* proofs (`#464`) |
| 6 | `FALSIFIED-CAPACITY-EXPLORATION` | **TRIGGERED (secondary)** | B4: `ρ_plast = undefined` (`4/20` seeds reached `δ_B4 = 0.05`; mean early excess `+0.03670`, late `+0.03620`); study median `τ_half = 5000.0 >= 3,500`. (Cleared `uniform-random` `20–0` full stream and `19–1` Visit 3, and `constant-action` `20–0`; lost `0–20` full stream and `5–15` Visit 3 to frozen *v0*.) | Fixed `ε`-greedy exploration (`RealSwiftSarsaState`), `16`-slot query overwrite, capacity-limited latent interference | Sequence **OR-5** ([#170](https://github.com/rbeauchamp/acorn/issues/170)) alongside **OR-1** / **OR-4** in off-repo Phase-0 sandboxes; hold `#276` `v2WireFactory` `10^6`-step proofs |

### What this study establishes and what it does not establish

- **What it establishes (diagnostic falsification):** Unmodified `Acorn.V2.Agent.v2WireFactory` (`AgentConfig.default`, commit `a0cfefb822a421f73c56022985bb7e1e3a2235bf`) executes stably and compactly over `10^5`–`10^6` wire steps, yet fails every pre-registered continual-learning capability bar across Suite A and Suite B (B1–B4). Even on B1 (a single-step contextual bandit with zero delayed credit and only 8 tokens), *v2* learns barely above uniform random (`0.1655` vs. `0.1624` reward/step) and far below frozen linear tile-coded *v0* (`0.1868`), pointing directly to step-size / gradient / feature plasticity collapse before downstream memory, encoder, option, or exploration failures even become the sole bottleneck. On B3, *v2*'s active option/planning loop harms performance by an order of magnitude relative to uniform random (`23.50` vs. `238.15` rewards per 500,000 steps; *v0* also trails random at `34.20`, confirming that B3's multi-step corridor navigation defeats both unmodified baselines).
- **What it does not establish:** This study carries `acceptance_standing: "none"`. It does not alter any Band-1 formal proof, does not weaken `policy: forbid` for tests-as-evidence in `.no-mistakes.yaml`, does not change [prior-art review](../../prior-art-review.md#current-default-qualification) qualification entries, and does not touch `docs/pareto-frontier.json` Stage-2 cells (all Band-3 Stage-2 cells remain `UNKNOWN`). It does not prove that *v2*'s architecture class cannot be repaired by new mechanisms—only that this unmodified baseline fails and should not receive further multi-week agent-specific proof debt before off-repo Phase-0 falsification identifies replacement mechanisms. Because Suite A saw zero reach-goal achievements across all four arms (`0` of `640` total reach attempts across 4 arms × 20 seeds × 8 attempts), Suite A does not measure post-achievement reach-goal retention once a target is found.

## Suite-level results

### Arm-level performance across all five suites

Every arm completed `20` of `20` pre-registered seeds (`M = 0`, `0` derived-check violations). Suite A steps vary per seed because achieved goals end their attempt early (maximum `136,000` steps); Suite B horizons are exact (`100,000`, `200,000`, `500,000`, and `1,000,000` steps). Bootstrap 95% intervals (`10,000` deterministic resamples seeded with `SHA-256("acorn/v2-baseline-diagnostic/r1/bootstrap")`) are large-sample descriptive uncertainty summaries, not exact finite-sample bounds.

| Suite | Comparator | Valid / 20 | Mean cumulative reward | Median cumulative reward | Range [min, max] | Mean reward/step | Suite-specific diagnostic summary |
|---|---|---:|---:|---:|---|---:|---|
| Suite A (GridWorld) | *v2* | 20/20 (M=0) | 23.55 | 23.00 | [8.00, 40.00] | 0.000331 | reach *I* = 0.00 (med 0.00); reach = 0.00, collect/craft = 15.55, survive = 8.00; mean steps = 90,168.1 |
| Suite A (GridWorld) | *v0* | 20/20 (M=0) | 29.40 | 30.00 | [20.00, 39.00] | 0.000472 | reach *I* = 0.00 (med 0.00); reach = 0.00, collect/craft = 21.40, survive = 8.00; mean steps = 72,432.4 |
| Suite A (GridWorld) | `uniform-random` | 20/20 (M=0) | 25.15 | 24.00 | [13.00, 39.00] | 0.000336 | reach *I* = 0.00 (med 0.00); reach = 0.00, collect/craft = 17.15, survive = 8.00; mean steps = 85,346.7 |
| Suite A (GridWorld) | `constant-action` | 20/20 (M=0) | 8.00 | 8.00 | [8.00, 8.00] | 0.000059 | reach *I* = 0.00 (med 0.00); reach = 0.00, collect/craft = 0.00, survive = 8.00; mean steps = 136,000.0 |
| B1 (Bandit, 100k) | *v2* | 20/20 (M=0) | 16,552.10 | 16,575.50 | [16,231.00, 16,909.00] | 0.165521 | early excess +0.00161, late +0.00466; `τ_half` = 5,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B1 (Bandit, 100k) | *v0* | 20/20 (M=0) | 18,683.50 | 18,777.00 | [16,998.00, 20,257.00] | 0.186835 | early excess +0.01151, late +0.03281; `τ_half` = 5,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B1 (Bandit, 100k) | `uniform-random` | 20/20 (M=0) | 16,239.60 | 16,230.00 | [16,081.00, 16,455.00] | 0.162396 | early excess +0.00000, late +0.00000; `τ_half` = 5,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B1 (Bandit, 100k) | `constant-action` | 20/20 (M=0) | 16,236.50 | 16,257.50 | [15,890.00, 16,389.00] | 0.162365 | early excess +0.00013, late +0.00098; `τ_half` = 5,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B2 (Delayed-Cue, 200k) | *v2* | 20/20 (M=0) | 3,185.10 | 3,303.98 | [1,486.92, 4,618.70] | 0.015925 | med acc_J = 0.3449 (turn 0.5313; D=4/8/12: 0.3654/0.3252/0.3031); `τ_half` = 250.0; `ρ_plast` = undefined (no early learning) (9/20) |
| B2 (Delayed-Cue, 200k) | *v0* | 20/20 (M=0) | 7,800.60 | 8,005.40 | [6,505.50, 8,723.80] | 0.039003 | med acc_J = 0.4577 (turn 0.5004; D=4/8/12: 0.4593/0.4570/0.4661); `τ_half` = 250.0; `ρ_plast` = 1.2553 (20/20) |
| B2 (Delayed-Cue, 200k) | `uniform-random` | 20/20 (M=0) | -435.47 | -440.23 | [-522.56, -356.74] | -0.002177 | med acc_J = 0.2500 (turn 0.4998; D=4/8/12: 0.2504/0.2472/0.2463); `τ_half` = 50,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B2 (Delayed-Cue, 200k) | `constant-action` | 20/20 (M=0) | -505.83 | -510.48 | [-557.48, -453.48] | -0.002529 | med acc_J = 0.4988 (turn 0.4988; D=4/8/12: 0.4993/0.4970/0.5026); `τ_half` = 50,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B3 (Corridor, 500k) | *v2* | 20/20 (M=0) | 23.50 | 24.00 | [2.00, 44.00] | 0.000047 | early excess -0.00042, late -0.00044; `τ_half` = 25,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B3 (Corridor, 500k) | *v0* | 20/20 (M=0) | 34.20 | 39.00 | [3.00, 61.00] | 0.000068 | early excess -0.00039, late -0.00042; `τ_half` = 25,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B3 (Corridor, 500k) | `uniform-random` | 20/20 (M=0) | 238.15 | 239.00 | [220.00, 255.00] | 0.000476 | early excess +0.00000, late +0.00000; `τ_half` = 25,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B3 (Corridor, 500k) | `constant-action` | 20/20 (M=0) | 0.00 | 0.00 | [0.00, 0.00] | 0.000000 | early excess -0.00048, late -0.00048; `τ_half` = 25,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B4 (Revisiting, 1M) | *v2* | 20/20 (M=0) | 52,199.05 | 52,262.00 | [34,924.00, 76,466.00] | 0.052199 | visits r/step [0.05062, 0.05476, 0.05326, 0.05016]; `τ_half` = 5,000.0; `ρ_plast` = undefined (no early learning) (4/20) |
| B4 (Revisiting, 1M) | *v0* | 20/20 (M=0) | 188,657.75 | 201,005.50 | [105,653.00, 255,910.00] | 0.188658 | visits r/step [0.19824, 0.19598, 0.19676, 0.16365]; `τ_half` = 1,878.5; `ρ_plast` = 1.0495 (20/20) |
| B4 (Revisiting, 1M) | `uniform-random` | 20/20 (M=0) | 13,927.30 | 13,958.50 | [13,689.00, 14,166.00] | 0.013927 | visits r/step [0.01392, 0.01391, 0.01393, 0.01395]; `τ_half` = 5,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B4 (Revisiting, 1M) | `constant-action` | 20/20 (M=0) | 0.00 | 0.00 | [0.00, 0.00] | 0.000000 | visits r/step [0.00000, 0.00000, 0.00000, 0.00000]; `τ_half` = 5,000.0; `ρ_plast` = undefined (no early learning) (0/20) |

### Paired comparisons (*v2* minus comparator, 20 paired seeds)

Win counts (*W*), losses (*L*), ties (*T*), and missing pairs (*M*) are exact across the 20 paired seeds. Exact Clopper–Pearson 95% intervals (`[lower(W), upper(W+M)]`, rounded conservatively outward to 3 decimal places per [protocol.md](protocol.md#pre-registered-metrics-and-statistical-uncertainty)) give finite-sample uncertainty on the population win fraction. Mean paired differences and `τ_half` median differences carry descriptive 10,000-resample percentile bootstrap 95% CIs (never exact bounds).

| Suite & metric | Comparator | W / L / T / M | Exact Clopper–Pearson 95% CI | Mean diff *D* (*v2* − comp) | Descriptive bootstrap 95% CI | Median `Δτ_half` [95% CI] |
|---|---|---|---:|---:|---|---|
| Suite A: reach *I* (primary) | `uniform-random` | 0 / 0 / 20 / 0 | [0.000, 0.169] | +0.00 | [+0.00, +0.00] | — |
| Suite A: reach *I* (primary) | `constant-action` | 0 / 0 / 20 / 0 | [0.000, 0.169] | +0.00 | [+0.00, +0.00] | — |
| Suite A: reach *I* (primary) | *v0* | 0 / 0 / 20 / 0 | [0.000, 0.169] | +0.00 | [+0.00, +0.00] | — |
| Suite A: total reward (secondary) | `uniform-random` | 7 / 12 / 1 / 0 | [0.153, 0.593] | −1.60 | [−5.80, +2.50] | — |
| Suite A: total reward (secondary) | `constant-action` | 17 / 0 / 3 / 0 | [0.621, 0.968] | +15.55 | [+11.30, +19.75] | — |
| Suite A: total reward (secondary) | *v0* | 5 / 14 / 1 / 0 | [0.086, 0.492] | −5.85 | [−11.95, +0.35] | — |
| B1: total reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +312.50 | [+246.30, +376.40] | +0.0 [+0.0, +0.0] |
| B1: total reward (primary) | `constant-action` | 19 / 1 / 0 / 0 | [0.751, 0.999] | +315.60 | [+220.50, +413.31] | +0.0 [+0.0, +0.0] |
| B1: total reward (primary) | *v0* | 0 / 20 / 0 / 0 | [0.000, 0.169] | −2,131.40 | [−2,456.21, −1,785.19] | +0.0 [+0.0, +0.0] |
| B2: total reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +3,620.56 | [+3,304.07, +3,912.51] | −49,750.0 [−49,750.0, −49,750.0] |
| B2: total reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +3,690.92 | [+3,389.05, +3,979.53] | −49,750.0 [−49,750.0, −49,750.0] |
| B2: total reward (primary) | *v0* | 0 / 20 / 0 / 0 | [0.000, 0.169] | −4,615.50 | [−4,980.71, −4,228.16] | +0.0 [+0.0, +0.0] |
| B3: total reward (primary) | `uniform-random` | 0 / 20 / 0 / 0 | [0.000, 0.169] | −214.65 | [−220.70, −209.20] | +0.0 [+0.0, +0.0] |
| B3: total reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +23.50 | [+19.05, +27.90] | +0.0 [+0.0, +0.0] |
| B3: total reward (primary) | *v0* | 5 / 14 / 1 / 0 | [0.086, 0.492] | −10.70 | [−20.60, −0.45] | +0.0 [+0.0, +0.0] |
| B4: full-stream reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +38,271.75 | [+33,364.57, +43,271.50] | +0.0 [+0.0, +0.0] |
| B4: full-stream reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +52,199.05 | [+47,283.80, +57,270.95] | +0.0 [+0.0, +0.0] |
| B4: full-stream reward (primary) | *v0* | 0 / 20 / 0 / 0 | [0.000, 0.169] | −136,458.70 | [−154,997.22, −117,862.26] | +3,074.0 [+2,503.5, +3,450.0] |
| B4: Visit 3 reward (primary gate) | `uniform-random` | 19 / 1 / 0 / 0 | [0.751, 0.999] | +9,050.55 | [+6,864.67, +11,164.51] | — |
| B4: Visit 3 reward (primary gate) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +12,539.20 | [+10,396.76, +14,686.41] | — |
| B4: Visit 3 reward (primary gate) | *v0* | 5 / 15 / 0 / 0 | [0.086, 0.492] | −28,372.75 | [−38,555.17, −17,651.84] | — |

### Suite B plasticity, recovery half-life, and delayed-cue memory details

Per [protocol.md](protocol.md#pre-registered-metrics-and-statistical-uncertainty), *E*\_early and *E*\_late measure mean per-step reward excess over paired `uniform-random` in the first and last 25% of regimes (`Δ_plast = E_late − E_early`; `ρ_plast = E_late / E_early` when `E_early >= δ_stream`, else undefined and ordered strictly below finite values in the study-level across-seed median). Censored `τ_half` (never reaching half-asymptote above random when late regime excess stays below `δ_stream`) equals the full regime block length (`5,000` on B1/B4, `50,000` on B2, `25,000` on B3).

| Suite (`δ_stream`, block) | Arm | Mean early excess | Mean late excess | Mean `Δ_plast` [boot 95% CI] | Study med `ρ_plast` (defined/20) | Study med `τ_half` (steps) |
|---|---|---:|---:|---|---|---:|
| B1 (`0.05`, 5k) | *v2* | +0.00161 | +0.00466 | +0.00305 [+0.00085, +0.00525] | undefined (no early learning) (0/20) | 5,000.0 |
| B1 (`0.05`, 5k) | *v0* | +0.01151 | +0.03281 | +0.02130 [+0.01368, +0.02881] | undefined (no early learning) (0/20) | 5,000.0 |
| B1 (`0.05`, 5k) | `uniform-random` | +0.00000 | +0.00000 | +0.00000 [+0.00000, +0.00000] | undefined (no early learning) (0/20) | 5,000.0 |
| B1 (`0.05`, 5k) | `constant-action` | +0.00013 | +0.00098 | +0.00085 [-0.00057, +0.00230] | undefined (no early learning) (0/20) | 5,000.0 |
| B2 (`0.015`, 50k) | *v2* | +0.01601 | +0.01954 | +0.00353 [+0.00222, +0.00488] | undefined (no early learning) (9/20) | 250.0 |
| B2 (`0.015`, 50k) | *v0* | +0.03438 | +0.04401 | +0.00963 [+0.00502, +0.01404] | 1.2553 (20/20) | 250.0 |
| B2 (`0.015`, 50k) | `uniform-random` | +0.00000 | +0.00000 | +0.00000 [+0.00000, +0.00000] | undefined (no early learning) (0/20) | 50,000.0 |
| B2 (`0.015`, 50k) | `constant-action` | -0.00054 | -0.00021 | +0.00032 [-0.00004, +0.00068] | undefined (no early learning) (0/20) | 50,000.0 |
| B3 (`0.005`, 25k) | *v2* | -0.00042 | -0.00044 | -0.00001 [-0.00005, +0.00003] | undefined (no early learning) (0/20) | 25,000.0 |
| B3 (`0.005`, 25k) | *v0* | -0.00039 | -0.00042 | -0.00003 [-0.00007, +0.00002] | undefined (no early learning) (0/20) | 25,000.0 |
| B3 (`0.005`, 25k) | `uniform-random` | +0.00000 | +0.00000 | +0.00000 [+0.00000, +0.00000] | undefined (no early learning) (0/20) | 25,000.0 |
| B3 (`0.005`, 25k) | `constant-action` | -0.00048 | -0.00048 | +0.00001 [-0.00003, +0.00004] | undefined (no early learning) (0/20) | 25,000.0 |
| B4 (`0.05`, 5k) | *v2* | +0.03670 | +0.03620 | -0.00049 [-0.01062, +0.00910] | undefined (no early learning) (4/20) | 5,000.0 |
| B4 (`0.05`, 5k) | *v0* | +0.18432 | +0.14969 | -0.03463 [-0.07325, +0.00258] | 1.0495 (20/20) | 1,878.5 |
| B4 (`0.05`, 5k) | `uniform-random` | +0.00000 | +0.00000 | +0.00000 [+0.00000, +0.00000] | undefined (no early learning) (0/20) | 5,000.0 |
| B4 (`0.05`, 5k) | `constant-action` | -0.01392 | -0.01395 | -0.00003 [-0.00014, +0.00006] | undefined (no early learning) (0/20) | 5,000.0 |

**B2 delayed-cue T-junction accuracy by distractor gap (across-seed medians and means):**

| Comparator | Median overall acc_J (mean) | Median turn-only accuracy (mean) | Gap D = 4 med (mean) | Gap D = 8 med (mean) | Gap D = 12 med (mean) |
|---|---:|---:|---:|---:|---:|
| *v2* | 0.3449 (0.3444) | 0.5313 (0.5335) | 0.3654 (0.3681) | 0.3252 (0.3269) | 0.3031 (0.2936) |
| *v0* | 0.4577 (0.4564) | 0.5004 (0.5013) | 0.4593 (0.4559) | 0.4570 (0.4545) | 0.4661 (0.4648) |
| `uniform-random` | 0.2500 (0.2504) | 0.4998 (0.5016) | 0.2504 (0.2514) | 0.2472 (0.2495) | 0.2463 (0.2477) |
| `constant-action` | 0.4988 (0.4995) | 0.4988 (0.4995) | 0.4993 (0.5005) | 0.4970 (0.4961) | 0.5026 (0.5041) |

*Diagnostic note on B2:* `constant-action` emits action `0` (*left*) on every step, so it automatically picks *left* at every T-junction (`acc_J = 0.4988` across balanced cues) while paying `-0.02` stall penalties down every corridor (`R_cum = -505.83`). Frozen *v0* learns to advance down corridors (`R_cum = +7,800.60`) and selects left/right turns at the junction, yet stays completely cue-blind (`turn_acc = 0.5004`, flat across gaps `D = 4, 8, 12`). *v2* learns corridor traversal (`R_cum = +3,185.10`) and shows a small cue-dependent turn bias (`turn_acc = 0.5313`, decaying monotonically `0.3654 → 0.3252 → 0.3031` as distractor gap grows from `4` to `12`), but remains far below the `0.60` overall and `0.55` gap-12 memory thresholds.

**B4 revisiting-world per-visit mean reward/step and excess over `uniform-random` (cycles 0–3, 50 regimes × 5,000 steps per cycle):**

| Comparator | Visit 0 r/step (excess) | Visit 1 r/step (excess) | Visit 2 r/step (excess) | Visit 3 r/step (excess) |
|---|---:|---:|---:|---:|
| *v2* | 0.05062 (+0.03670) | 0.05476 (+0.04086) | 0.05326 (+0.03933) | 0.05016 (+0.03620) |
| *v0* | 0.19824 (+0.18432) | 0.19598 (+0.18207) | 0.19676 (+0.18283) | 0.16365 (+0.14969) |
| `uniform-random` | 0.01392 (+0.00000) | 0.01391 (+0.00000) | 0.01393 (+0.00000) | 0.01395 (+0.00000) |
| `constant-action` | 0.00000 (-0.01392) | 0.00000 (-0.01391) | 0.00000 (-0.01393) | 0.00000 (-0.01395) |

## Host resource observations

The figures below are **observations of one execution host** (`Apple M5 Max`, `18` CPU cores, `128 GiB` RAM, `macOS 27.2.1` build `26B131`, `8` concurrent worker processes) captured per child process via `/usr/bin/time -l` and host wall-clock timing; they are not formal performance bounds. Across all `400` runs, total host wall-clock elapsed time was **46,608.2 s** (~12.95 hours; cumulative per-run elapsed time `345,349.4 s` = `95.93` core-hours: *v0* `319,508.2 s`, *v2* `19,682.0 s`, `constant-action` `3,592.8 s`, `uniform-random` `2,566.4 s`), with maximum single-run elapsed time `9,152.8 s` (*v0* on B4, well inside the `28,800 s` hard deadline) and `525.4 s` (*v2* on B4).

| Suite | Comparator | Median us/step [min, max] | Median steps/s | Median peak RSS, MiB [min, max] |
|---|---|---|---:|---|
| Suite A (GridWorld) | *v2* | 1,485.1 [1,436.6, 1,520.8] | 673.3 | 4.36 [4.34, 4.39] |
| Suite A (GridWorld) | *v0* | 19,380.2 [18,482.0, 21,887.7] | 51.6 | 234.97 [229.44, 243.19] |
| Suite A (GridWorld) | `uniform-random` | 923.7 [889.5, 968.1] | 1,082.6 | 4.64 [4.64, 4.69] |
| Suite A (GridWorld) | `constant-action` | 926.9 [867.0, 972.7] | 1,078.9 | 4.66 [4.61, 4.67] |
| B1 (Bandit, 100k) | *v2* | 509.6 [504.7, 544.0] | 1,962.5 | 4.07 [4.06, 4.08] |
| B1 (Bandit, 100k) | *v0* | 8,779.1 [8,475.2, 9,485.4] | 113.9 | 203.74 [194.52, 208.19] |
| B1 (Bandit, 100k) | `uniform-random` | 19.9 [19.7, 20.2] | 50,372.3 | 4.31 [4.28, 4.33] |
| B1 (Bandit, 100k) | `constant-action` | 24.0 [19.6, 27.9] | 41,753.0 | 4.31 [4.28, 4.33] |
| B2 (Delayed-Cue, 200k) | *v2* | 353.3 [350.4, 360.1] | 2,830.8 | 4.02 [4.00, 4.02] |
| B2 (Delayed-Cue, 200k) | *v0* | 8,086.0 [7,461.7, 8,448.5] | 123.7 | 144.69 [116.42, 152.25] |
| B2 (Delayed-Cue, 200k) | `uniform-random` | 15.7 [15.4, 16.8] | 63,740.0 | 4.30 [4.28, 4.33] |
| B2 (Delayed-Cue, 200k) | `constant-action` | 21.3 [15.6, 23.2] | 46,844.4 | 4.31 [4.30, 4.33] |
| B3 (Corridor, 500k) | *v2* | 431.3 [428.1, 441.3] | 2,318.4 | 4.03 [4.02, 4.06] |
| B3 (Corridor, 500k) | *v0* | 7,278.7 [6,077.6, 7,777.2] | 137.4 | 171.02 [167.98, 176.12] |
| B3 (Corridor, 500k) | `uniform-random` | 25.0 [21.0, 25.4] | 39,961.6 | 4.30 [4.27, 4.31] |
| B3 (Corridor, 500k) | `constant-action` | 25.0 [23.9, 28.0] | 39,989.9 | 4.31 [4.30, 4.31] |
| B4 (Revisiting, 1M) | *v2* | 507.7 [498.3, 525.4] | 1,969.8 | 4.06 [4.06, 4.09] |
| B4 (Revisiting, 1M) | *v0* | 8,758.6 [7,023.0, 9,152.8] | 114.2 | 202.95 [199.52, 209.19] |
| B4 (Revisiting, 1M) | `uniform-random` | 30.2 [26.2, 32.8] | 33,112.0 | 4.31 [4.28, 4.33] |
| B4 (Revisiting, 1M) | `constant-action` | 32.7 [29.4, 32.9] | 30,580.5 | 4.31 [4.30, 4.33] |

**B4 million-step stability checkpoints (25% / 50% / 75% / 100% of `1,000,000` unbroken steps, across-seed medians):**

| Comparator | RSS @ 25% (MiB) | RSS @ 50% (MiB) | RSS @ 75% (MiB) | RSS @ 100% (MiB) | Median `RSS_100 / RSS_25` | Step rate @ 25/50/75/100% (steps/s) |
|---|---:|---:|---:|---:|---:|---|
| *v2* | 4.05 | 4.05 | 4.05 | 4.05 | 1.0000 | 1,968.2 / 1,967.1 / 1,977.1 / 1,971.2 |
| *v0* | 202.67 | 202.67 | 202.93 | 202.93 | 1.0000 | 112.3 / 115.5 / 116.1 / 117.2 |
| `uniform-random` | 4.30 | 4.30 | 4.30 | 4.30 | 1.0000 | 33,277.3 / 33,114.1 / 33,127.4 / 33,150.5 |
| `constant-action` | 4.30 | 4.30 | 4.30 | 4.30 | 1.0000 | 30,772.4 / 30,638.5 / 30,538.2 / 30,533.9 |

## Authorization, execution provenance, and integrity

The owner recorded explicit run authorization on 2026-12-07 (`10:53 PST`) for `Protocol revision 1` on immutable commit `a0cfefb822a421f73c56022985bb7e1e3a2235bf`. Protocol revision 1 was registered on `main` via PR [#557](https://github.com/rbeauchamp/acorn/pull/557) at commit `a6d07e353f9ecc7cb4f037826c611f96cb2f923f`. Before the first authorized run, all [execution preconditions](protocol.md#execution-preconditions-and-recordkeeping-awaiting-authorization) passed on a clean, full-history checkout of `a6d07e353f9ecc7cb4f037826c611f96cb2f923f`: `git status --porcelain` was empty, `git rev-parse --is-shallow-repository` returned `false`, `git diff --quiet a0cfefb822a421f73c56022985bb7e1e3a2235bf HEAD -- lean packages scripts` exited `0`, and `./scripts/gate.sh` passed completely (`355 s`, zero findings) before pinning the compiled `wire-agent` binary outside the repository.

| Provenance item | Recorded value |
|---|---|
| Evaluated commit | `a0cfefb822a421f73c56022985bb7e1e3a2235bf` |
| Registering commit built & verified (`git rev-parse HEAD`) | `a6d07e353f9ecc7cb4f037826c611f96cb2f923f` |
| Lean toolchain (`lean/lean-toolchain`) | `leanprover/lean4:v4.36.0` |
| Execution host | `Apple M5 Max`, `18` cores, `128 GiB` RAM (`137438953472` bytes), `macOS 27.2.1 (26B131)` |
| Run start timestamp (UTC, recorded in `identity.txt`) | `2026-12-07T20:20:41Z` |
| Compiled `wire-agent` SHA-256 | `d6863985dfdf55819df3a9022626c3a60c82df1ac4402b8b89f1191e25f1cd87` |
| Off-repo `band2-wire-host` SHA-256 | `211f9f83e7d8f064bfbb2a8d67e2142b13e186b5866fdfa24b370c006e40e917` |
| Off-repo `off-repo-wire-peer` SHA-256 | `2e285dbd82974ff491aaa050ea56b973041a194945864291271247f34fb7a2b9` |
| Off-repo `run_study.py` SHA-256 | `f16a04f01d1bde3443d8964153f959114e546a7f6ac2c59f70ff6c10b2c49d39` |
| Off-repo `analyze.py` SHA-256 | `9d65f7c1f01feaa485d49adc54808d8b69a7eabdfd8843cff9007ec708d28a16` |
| `docs/studies/v2-baseline-diagnostic/protocol.md` SHA-256 | `fbe72a0a9dacd7058917e3869f33d2c6cb88cda7d507b1177a1036c434cc5188` |
| Pre-run `docs/studies/v2-baseline-diagnostic/study-manifest.json` SHA-256 | `100cb1de3efac53c3021f360b77907302aa3d5fa2ef21576b6a64b8cbfe4198c` |
| `docs/studies/v2-baseline-diagnostic/seeds.txt` SHA-256 | `199a7482f123e4989a64ea1ef169f4386f9c1bc09bddea7fda89ef626336fda6` |
| Unedited `identity.txt` SHA-256 | `cda7155b7d9a5fcb3c95685cb20396cc26e062881f8433f349abdfec08dee762` |
| Unedited `run-log.json` SHA-256 | `600f029a0c7980c69bf0a2fc67b2cefa23e39a4bd7ed1c458b69f687bf3a0b58` |
| Deterministic `analysis-r1.json` SHA-256 | `4b8cb36bd149b2a14421bb55c28e0fe4b220297bd1cde71d0ce8d996d37235b3` |
| Committed [raw-manifest.sha256](raw-manifest.sha256) SHA-256 (`2,402` raw files) | `f9536964d760158947531bde7e93dcb156aac7d747a79c571987130f12c1deb5` |

*(A content hash is a mutation detector, not formal correctness evidence; [study-manifest.json](study-manifest.json) was updated solely after analysis completed to record `status: "completed"`, `owner_run_authorization: "authorized_2026-12-07"`, results pointers, and the causal-order triage verdict while leaving `protocol.md`, `seeds.txt`, and `docs/pareto-frontier.json` byte-identical.)*

### Prior access and deviations

- **Prior access:** Zero Acorn agents (*v2* or *v0*) and zero seeds from [seeds.txt](seeds.txt) were executed prior to owner authorization and PR [#557](https://github.com/rbeauchamp/acorn/pull/557) merge. Pre-run off-repo driver self-checks exercised only wire codec fixtures (`--codec-self-check`), analyzer math checks (`--check-math`), and short synthetic test seeds outside [seeds.txt](seeds.txt) paired exclusively with experience-free peers (`uniform-random` and `constant-action`).
- **Deviations:** **None.** Every one of the `400` runs exited with status `0`, reached no per-run deadline, experienced zero external interruptions or reruns, emitted zero `WireError` / `protocolError` closes, and passed every fail-closed [derived integrity check](protocol.md#stopping-rule-exclusions-failed-runs-and-derived-checks) (`HandshakeAck` protocol version `1.0`, expected `agentId` and `buildId`, strictly sequential `stepIndex`, legal actions within `available`, exact `SessionClose` normal reason and realized step counts, and Suite A survive goals `0` and `11` completing at `200` and `800` steps in every cycle of every seed and arm). Runs executed with `8` concurrent worker processes strictly outside `acorn/`; per [determinism](protocol.md#what-derivation-settles-and-what-remains-unknown), concurrency alters wall time only and changes no deterministic trajectory or reward. The full raw observation archive (`2,402` files, indexed by [raw-manifest.sha256](raw-manifest.sha256)) stays outside Git per [protocol.md](protocol.md#execution-preconditions-and-recordkeeping-awaiting-authorization).

## Canonical per-seed summary tables

All 20 seeds appear in the exact order of [seeds.txt](seeds.txt), generated programmatically from unedited per-seed wire telemetry summaries. On every suite, `M_v2 = 0` and `M_c = 0` (every listed seed has valid outcomes for all four comparators).

### Suite A — GridWorld repeated visits (per seed)

Every seed and arm had `reach_I = 0` (`0` reach-goal achievements across all 8 reach visits). Columns show secondary cumulative reward across the 52-attempt campaign, realized *v2* steps, and *v2* host resources.

| # | Seed | *v2* reach *I* | *v2* reward | *v0* reward | `uniform-random` reward | `constant-action` reward | *v2* steps | *v2* us/step | *v2* peak RSS (MiB) |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | `15180142905782214743` | 0 | 18.0 | 24.0 | 24.0 | 8.0 | 106,010 | 1,483.0 | 4.39 |
| 2 | `17539927613986648128` | 0 | 8.0 | 39.0 | 31.0 | 8.0 | 136,000 | 1,483.7 | 4.38 |
| 3 | `11719935620993226502` | 0 | 18.0 | 27.0 | 24.0 | 8.0 | 106,219 | 1,480.4 | 4.34 |
| 4 | `11501717492338872043` | 0 | 30.0 | 32.0 | 23.0 | 8.0 | 70,022 | 1,499.0 | 4.36 |
| 5 | `13905404026019057058` | 0 | 24.0 | 22.0 | 16.0 | 8.0 | 88,016 | 1,501.5 | 4.36 |
| 6 | `16703177724961182102` | 0 | 15.0 | 36.0 | 24.0 | 8.0 | 115,899 | 1,494.8 | 4.34 |
| 7 | `12905912917715277546` | 0 | 20.0 | 36.0 | 22.0 | 8.0 | 100,012 | 1,505.3 | 4.38 |
| 8 | `17733592509948335985` | 0 | 8.0 | 30.0 | 22.0 | 8.0 | 136,000 | 1,488.7 | 4.36 |
| 9 | `1674316951560270157` | 0 | 36.0 | 22.0 | 24.0 | 8.0 | 52,991 | 1,436.6 | 4.36 |
| 10 | `8585592128989171350` | 0 | 24.0 | 30.0 | 24.0 | 8.0 | 88,050 | 1,489.9 | 4.36 |
| 11 | `276782838881358080` | 0 | 23.0 | 39.0 | 31.0 | 8.0 | 91,507 | 1,468.8 | 4.36 |
| 12 | `14002406006020995639` | 0 | 36.0 | 20.0 | 37.0 | 8.0 | 54,812 | 1,446.6 | 4.36 |
| 13 | `11461435259159359316` | 0 | 34.0 | 20.0 | 24.0 | 8.0 | 61,729 | 1,479.7 | 4.38 |
| 14 | `15994443972928321840` | 0 | 20.0 | 23.0 | 13.0 | 8.0 | 100,811 | 1,478.0 | 4.34 |
| 15 | `18342040660184321944` | 0 | 40.0 | 20.0 | 24.0 | 8.0 | 41,113 | 1,482.8 | 4.36 |
| 16 | `10077964386676141924` | 0 | 32.0 | 36.0 | 35.0 | 8.0 | 64,451 | 1,516.0 | 4.38 |
| 17 | `1302787821067939764` | 0 | 8.0 | 35.0 | 22.0 | 8.0 | 136,000 | 1,481.8 | 4.36 |
| 18 | `13170598569764997351` | 0 | 23.0 | 39.0 | 20.0 | 8.0 | 92,088 | 1,520.8 | 4.38 |
| 19 | `15276586138294341757` | 0 | 34.0 | 34.0 | 39.0 | 8.0 | 61,619 | 1,501.2 | 4.39 |
| 20 | `8506850886146773879` | 0 | 20.0 | 24.0 | 24.0 | 8.0 | 100,012 | 1,486.5 | 4.36 |

### Suite B1 — Drifting contextual bandit, 100,000 steps (per seed)

| # | Seed | *v2* reward | *v0* reward | `uniform-random` reward | `constant-action` reward | *v2* `τ_half` | *v2* `Δ_plast` | *v2* `ρ_plast` | *v2* us/step | *v2* RSS (MiB) |
|---:|---|---:|---:|---:|---:|---:|---:|---|---:|---:|
| 1 | `15180142905782214743` | 16,584.0 | 17,489.0 | 16,349.0 | 16,389.0 | 5,000 | +0.00456 | undef | 534.6 | 4.08 |
| 2 | `17539927613986648128` | 16,577.0 | 18,876.0 | 16,128.0 | 16,277.0 | 5,000 | +0.00436 | undef | 534.0 | 4.08 |
| 3 | `11719935620993226502` | 16,521.0 | 18,644.0 | 16,178.0 | 16,065.0 | 5,000 | +0.00068 | undef | 534.5 | 4.08 |
| 4 | `11501717492338872043` | 16,733.0 | 16,998.0 | 16,234.0 | 16,201.0 | 5,000 | +0.01448 | undef | 538.9 | 4.08 |
| 5 | `13905404026019057058` | 16,497.0 | 18,535.0 | 16,217.0 | 16,360.0 | 5,000 | -0.00308 | undef | 544.0 | 4.08 |
| 6 | `16703177724961182102` | 16,909.0 | 18,072.0 | 16,337.0 | 16,139.0 | 5,000 | +0.00384 | undef | 532.0 | 4.08 |
| 7 | `12905912917715277546` | 16,508.0 | 18,534.0 | 16,455.0 | 16,365.0 | 5,000 | +0.00008 | undef | 533.8 | 4.08 |
| 8 | `17733592509948335985` | 16,656.0 | 19,297.0 | 16,262.0 | 16,339.0 | 5,000 | -0.00448 | undef | 534.1 | 4.06 |
| 9 | `1674316951560270157` | 16,463.0 | 18,943.0 | 16,139.0 | 16,259.0 | 5,000 | +0.00720 | undef | 506.0 | 4.06 |
| 10 | `8585592128989171350` | 16,576.0 | 19,067.0 | 16,202.0 | 16,183.0 | 5,000 | +0.00460 | undef | 505.4 | 4.06 |
| 11 | `276782838881358080` | 16,597.0 | 19,270.0 | 16,239.0 | 16,223.0 | 5,000 | +0.00744 | undef | 507.6 | 4.08 |
| 12 | `14002406006020995639` | 16,231.0 | 17,825.0 | 16,081.0 | 16,177.0 | 5,000 | +0.00556 | undef | 504.7 | 4.06 |
| 13 | `11461435259159359316` | 16,575.0 | 18,791.0 | 16,105.0 | 16,118.0 | 5,000 | +0.00912 | undef | 505.2 | 4.06 |
| 14 | `15994443972928321840` | 16,629.0 | 18,753.0 | 16,304.0 | 15,890.0 | 5,000 | -0.00064 | undef | 511.3 | 4.06 |
| 15 | `18342040660184321944` | 16,721.0 | 19,136.0 | 16,419.0 | 16,256.0 | 5,000 | +0.00728 | undef | 510.8 | 4.08 |
| 16 | `10077964386676141924` | 16,563.0 | 18,763.0 | 16,285.0 | 16,369.0 | 5,000 | +0.00144 | undef | 506.4 | 4.06 |
| 17 | `1302787821067939764` | 16,237.0 | 19,370.0 | 16,210.0 | 16,363.0 | 5,000 | +0.00192 | undef | 508.4 | 4.06 |
| 18 | `13170598569764997351` | 16,363.0 | 20,257.0 | 16,226.0 | 16,360.0 | 5,000 | +0.00364 | undef | 505.2 | 4.06 |
| 19 | `15276586138294341757` | 16,421.0 | 18,836.0 | 16,275.0 | 16,032.0 | 5,000 | +0.00180 | undef | 507.8 | 4.06 |
| 20 | `8506850886146773879` | 16,681.0 | 18,214.0 | 16,147.0 | 16,365.0 | 5,000 | -0.00884 | undef | 507.0 | 4.08 |

### Suite B2 — Delayed-cue partial-observability stream, 200,000 steps (per seed)

| # | Seed | *v2* reward | *v0* reward | `uniform-random` reward | `constant-action` reward | *v2* acc_J | *v2* D4 / D8 / D12 | *v2* `τ_half` | *v2* `ρ_plast` | *v2* us/step |
|---:|---|---:|---:|---:|---:|---:|---|---:|---|---:|
| 1 | `15180142905782214743` | 3,359.66 | 7,492.46 | -410.76 | -537.48 | 0.3133 | 0.336 / 0.292 / 0.285 | 250 | undef | 357.4 |
| 2 | `17539927613986648128` | 3,149.44 | 7,268.32 | -356.74 | -528.48 | 0.3102 | 0.320 / 0.327 / 0.221 | 250 | undef | 357.2 |
| 3 | `11719935620993226502` | 2,244.24 | 8,162.16 | -491.86 | -530.48 | 0.3878 | 0.427 / 0.335 / 0.366 | 281 | undef | 359.6 |
| 4 | `11501717492338872043` | 4,618.70 | 7,232.78 | -423.18 | -527.48 | 0.3557 | 0.360 / 0.359 / 0.326 | 250 | 1.05 | 356.6 |
| 5 | `13905404026019057058` | 3,628.44 | 8,493.12 | -419.54 | -546.48 | 0.3573 | 0.393 / 0.347 / 0.219 | 250 | 1.15 | 350.4 |
| 6 | `16703177724961182102` | 4,197.02 | 8,213.76 | -449.26 | -493.48 | 0.3682 | 0.362 / 0.382 / 0.360 | 250 | 1.08 | 360.1 |
| 7 | `12905912917715277546` | 3,490.12 | 6,505.50 | -522.56 | -461.48 | 0.3302 | 0.365 / 0.282 / 0.297 | 250 | 1.23 | 351.0 |
| 8 | `17733592509948335985` | 3,966.10 | 8,026.80 | -391.24 | -483.48 | 0.3459 | 0.365 / 0.323 / 0.323 | 250 | 1.40 | 351.1 |
| 9 | `1674316951560270157` | 2,546.22 | 8,125.64 | -456.16 | -489.48 | 0.3553 | 0.384 / 0.361 / 0.229 | 250 | undef | 353.1 |
| 10 | `8585592128989171350` | 2,818.88 | 8,402.30 | -469.68 | -524.48 | 0.3535 | 0.377 / 0.310 / 0.374 | 250 | undef | 351.8 |
| 11 | `276782838881358080` | 2,601.06 | 7,328.38 | -443.14 | -509.48 | 0.3670 | 0.394 / 0.357 / 0.266 | 250 | undef | 352.9 |
| 12 | `14002406006020995639` | 2,648.04 | 8,130.62 | -402.40 | -523.48 | 0.3169 | 0.382 / 0.291 / 0.163 | 255 | undef | 351.6 |
| 13 | `11461435259159359316` | 3,417.32 | 8,251.06 | -437.32 | -456.48 | 0.3392 | 0.352 / 0.346 / 0.264 | 250 | undef | 353.6 |
| 14 | `15994443972928321840` | 3,295.72 | 8,150.62 | -389.72 | -453.48 | 0.3270 | 0.339 / 0.313 / 0.314 | 250 | 1.15 | 353.5 |
| 15 | `18342040660184321944` | 3,312.24 | 7,783.86 | -463.72 | -511.48 | 0.3068 | 0.323 / 0.297 / 0.258 | 250 | undef | 352.7 |
| 16 | `10077964386676141924` | 2,789.42 | 7,761.42 | -485.14 | -473.48 | 0.3398 | 0.332 / 0.356 / 0.333 | 250 | 1.07 | 357.9 |
| 17 | `1302787821067939764` | 1,486.92 | 6,856.08 | -379.24 | -499.48 | 0.3439 | 0.402 / 0.282 / 0.300 | 50,000 | undef | 355.4 |
| 18 | `13170598569764997351` | 3,546.00 | 7,119.22 | -449.88 | -512.48 | 0.3298 | 0.353 / 0.299 / 0.306 | 250 | 1.10 | 351.4 |
| 19 | `15276586138294341757` | 3,508.16 | 8,723.80 | -445.56 | -496.48 | 0.3792 | 0.397 / 0.364 / 0.341 | 250 | undef | 352.6 |
| 20 | `8506850886146773879` | 3,078.20 | 7,984.00 | -422.30 | -557.48 | 0.3614 | 0.400 / 0.317 / 0.327 | 250 | 1.06 | 356.6 |

### Suite B3 — Non-stationary corridor options, 500,000 steps (per seed)

| # | Seed | *v2* reward | *v0* reward | `uniform-random` reward | `constant-action` reward | *v2* `τ_half` | *v2* `Δ_plast` | *v2* `ρ_plast` | *v2* us/step | *v2* RSS (MiB) |
|---:|---|---:|---:|---:|---:|---:|---:|---|---:|---:|
| 1 | `15180142905782214743` | 24.0 | 45.0 | 220.0 | 0.0 | 25,000 | +0.000016 | undef | 431.3 | 4.03 |
| 2 | `17539927613986648128` | 17.0 | 25.0 | 240.0 | 0.0 | 25,000 | -0.000056 | undef | 429.9 | 4.03 |
| 3 | `11719935620993226502` | 33.0 | 36.0 | 255.0 | 0.0 | 25,000 | -0.000056 | undef | 435.4 | 4.05 |
| 4 | `11501717492338872043` | 14.0 | 18.0 | 231.0 | 0.0 | 25,000 | +0.000016 | undef | 429.5 | 4.05 |
| 5 | `13905404026019057058` | 28.0 | 37.0 | 232.0 | 0.0 | 25,000 | +0.000152 | undef | 430.1 | 4.03 |
| 6 | `16703177724961182102` | 28.0 | 18.0 | 248.0 | 0.0 | 25,000 | -0.000056 | undef | 432.3 | 4.03 |
| 7 | `12905912917715277546` | 36.0 | 3.0 | 244.0 | 0.0 | 25,000 | +0.000136 | undef | 431.3 | 4.05 |
| 8 | `17733592509948335985` | 44.0 | 14.0 | 239.0 | 0.0 | 25,000 | -0.000160 | undef | 430.5 | 4.03 |
| 9 | `1674316951560270157` | 34.0 | 41.0 | 246.0 | 0.0 | 25,000 | -0.000144 | undef | 430.6 | 4.03 |
| 10 | `8585592128989171350` | 31.0 | 51.0 | 235.0 | 0.0 | 25,000 | -0.000088 | undef | 433.2 | 4.06 |
| 11 | `276782838881358080` | 20.0 | 57.0 | 246.0 | 0.0 | 25,000 | +0.000064 | undef | 430.8 | 4.02 |
| 12 | `14002406006020995639` | 15.0 | 61.0 | 249.0 | 0.0 | 25,000 | -0.000016 | undef | 428.1 | 4.03 |
| 13 | `11461435259159359316` | 5.0 | 46.0 | 225.0 | 0.0 | 25,000 | -0.000040 | undef | 430.0 | 4.03 |
| 14 | `15994443972928321840` | 31.0 | 41.0 | 239.0 | 0.0 | 25,000 | +0.000064 | undef | 431.3 | 4.03 |
| 15 | `18342040660184321944` | 24.0 | 45.0 | 232.0 | 0.0 | 25,000 | +0.000048 | undef | 437.0 | 4.03 |
| 16 | `10077964386676141924` | 19.0 | 18.0 | 236.0 | 0.0 | 25,000 | +0.000128 | undef | 434.6 | 4.03 |
| 17 | `1302787821067939764` | 2.0 | 59.0 | 255.0 | 0.0 | 25,000 | -0.000024 | undef | 438.8 | 4.03 |
| 18 | `13170598569764997351` | 26.0 | 6.0 | 240.0 | 0.0 | 25,000 | -0.000144 | undef | 441.3 | 4.05 |
| 19 | `15276586138294341757` | 18.0 | 18.0 | 227.0 | 0.0 | 25,000 | +0.000072 | undef | 434.6 | 4.05 |
| 20 | `8506850886146773879` | 21.0 | 45.0 | 224.0 | 0.0 | 25,000 | -0.000144 | undef | 434.6 | 4.03 |

### Suite B4 — Capacity-limited revisiting world, 1,000,000 steps (per seed)

| # | Seed | *v2* full (Visit 3) | *v0* full (Visit 3) | `uniform-random` full (Visit 3) | `constant-action` | *v2* `τ_half` | *v2* `Δ_plast` | *v2* `ρ_plast` | *v2* us/step | *v2* RSS (MiB) |
|---:|---|---:|---:|---:|---:|---:|---:|---|---:|---:|
| 1 | `15180142905782214743` | 46,387 (11,028) | 121,797 (48,120) | 13,938 (3,593) | 0 | 5,000 | -0.00573 | undef | 501.4 | 4.08 |
| 2 | `17539927613986648128` | 57,552 (10,688) | 177,736 (18,583) | 13,894 (3,459) | 0 | 5,000 | -0.02389 | 0.55 | 501.9 | 4.06 |
| 3 | `11719935620993226502` | 51,971 (11,807) | 242,989 (69,510) | 13,874 (3,427) | 0 | 5,000 | -0.00094 | undef | 512.1 | 4.09 |
| 4 | `11501717492338872043` | 67,510 (22,684) | 140,601 (9,322) | 14,002 (3,517) | 0 | 5,000 | +0.03359 | undef | 515.6 | 4.06 |
| 5 | `13905404026019057058` | 61,999 (12,448) | 230,273 (62,232) | 13,991 (3,466) | 0 | 5,000 | -0.01434 | 0.71 | 525.4 | 4.06 |
| 6 | `16703177724961182102` | 46,371 (17,902) | 220,525 (42,610) | 13,829 (3,398) | 0 | 5,000 | +0.03212 | undef | 518.7 | 4.06 |
| 7 | `12905912917715277546` | 53,202 (11,070) | 166,185 (9,426) | 13,808 (3,461) | 0 | 5,000 | -0.01644 | undef | 517.6 | 4.08 |
| 8 | `17733592509948335985` | 52,553 (14,250) | 167,050 (7,721) | 13,987 (3,519) | 0 | 5,000 | +0.01087 | undef | 524.2 | 4.06 |
| 9 | `1674316951560270157` | 76,466 (19,921) | 197,460 (51,027) | 13,996 (3,541) | 0 | 5,000 | +0.01308 | 1.25 | 512.1 | 4.09 |
| 10 | `8585592128989171350` | 61,198 (14,769) | 170,295 (57,237) | 13,796 (3,469) | 0 | 5,000 | +0.01097 | undef | 512.5 | 4.06 |
| 11 | `276782838881358080` | 48,234 (11,544) | 205,514 (51,211) | 13,689 (3,378) | 0 | 5,000 | +0.00895 | undef | 505.6 | 4.08 |
| 12 | `14002406006020995639` | 39,412 (4,777) | 162,572 (38,920) | 13,967 (3,550) | 0 | 5,000 | -0.03762 | undef | 511.4 | 4.06 |
| 13 | `11461435259159359316` | 36,534 (2,649) | 255,910 (73,648) | 14,003 (3,491) | 0 | 5,000 | -0.04436 | undef | 499.1 | 4.06 |
| 14 | `15994443972928321840` | 38,695 (9,702) | 227,680 (49,670) | 13,950 (3,516) | 0 | 5,000 | +0.00447 | undef | 501.7 | 4.06 |
| 15 | `18342040660184321944` | 56,442 (13,669) | 105,653 (7,105) | 14,045 (3,602) | 0 | 5,000 | +0.01982 | undef | 501.4 | 4.06 |
| 16 | `10077964386676141924` | 56,406 (16,327) | 206,864 (11,285) | 14,011 (3,473) | 0 | 5,000 | +0.01381 | undef | 498.3 | 4.06 |
| 17 | `1302787821067939764` | 34,924 (7,309) | 144,074 (49,280) | 13,739 (3,410) | 0 | 5,000 | -0.01542 | undef | 502.4 | 4.08 |
| 18 | `13170598569764997351` | 50,765 (6,616) | 207,502 (60,558) | 14,003 (3,459) | 0 | 5,000 | -0.02725 | undef | 508.1 | 4.06 |
| 19 | `15276586138294341757` | 38,297 (15,083) | 217,924 (65,147) | 14,166 (3,525) | 0 | 5,000 | +0.03434 | undef | 505.1 | 4.06 |
| 20 | `8506850886146773879` | 69,063 (16,541) | 204,551 (35,627) | 13,858 (3,519) | 0 | 4,716 | -0.00593 | 0.90 | 507.2 | 4.08 |
