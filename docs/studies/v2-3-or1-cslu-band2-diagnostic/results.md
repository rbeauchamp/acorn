# Band-2 comparative diagnostic results for composed acorn-agent v2.3 (OR-1 CSLU integration)

## Plain-English overview

Mathematical proofs already showed that placing Acorn's selective-latching recurrent memory learner directly inside the second-generation whole-agent architecture preserved every safety, bounded-memory, once-only learning, checkpoint round-trip, and linear per-step work guarantee—and guaranteed that the assembled whole agent chooses the exact same sequence of actions as the standalone memory learner on every legal experience stream. What proofs alone could not establish was whether the compiled assembled whole agent reproduces delayed-cue memory and continual adaptability cleanly on twenty brand-new worlds it has never seen before, whether exact bit-for-bit agreement holds across tens of millions of live messages in practice, and how fast and memory-flat the compiled whole agent runs while saving and restoring memory state alongside its live background mapping and planning components across a million unbroken steps. That division of labor sits at the heart of [Acorn's mission](../../../MISSION.md) and Rich Sutton's *Big World Hypothesis*, *one continuous experience stream*, *Options and Knowledge* architecture, and *Alberta Plan for Artificial Intelligence Research*: formal proofs remain the sole acceptance gate for every code change, quiet outside-the-repository diagnostics measure compiled learning behavior with zero approval standing, and sealed real-world evaluation environments stay completely untouched.

All **500 pre-registered runs**—five learners across five continual-learning courses on twenty brand-new, never-before-used seeds, totaling 188,689,313 unbroken wire steps—completed cleanly in 11.64 hours (139.63 core-hours, well inside the fourteen-hour wall-clock and one-hundred-sixty core-hour ceilings) with zero crashes, zero timeouts, zero protocol violations, and zero hallway cue leakage across every checked corridor step. The diagnostic answered all four pre-registered questions decisively:

1. **Delayed-cue recurrent memory cleared the primary gate out of sample and swept the frozen original baseline twenty to zero:** On the changing delayed-cue hallway course, the compiled assembled whole agent reached 90.3 percent median overall turn accuracy (94.5 percent median conditional on taking a turn) and held 90.7 percent median accuracy across the longest twelve-step distractor gap while adapting smoothly across all four cue-to-turn inversions. On the exact same twenty streams, every corridor observation passed deterministic cue-omission checks and the frozen original baseline stayed near fifty-fifty guessing (46.0 percent median overall, 50.1 percent conditional on turns), confirming zero cue leakage while the assembled whole agent swept it twenty to zero on both turn accuracy and total reward.

2. **Exact bit-for-bit compiled parity held across all one hundred paired runs:** Across every one of the 37,372,990 paired decision steps spanning twenty fresh seeds and all five courses, the compiled assembled whole agent emitted the exact same action on every single step and earned the exact same reward (zero total reward difference, zero block difference, and one hundred out of one hundred identical action-trace hashes) as the standalone memory learner—confirming zero compilation, state-conversion, or messaging drift.

3. **Continual adaptability and million-step retention stayed strong inside a fast, completely flat memory envelope:** The assembled whole agent swept every experience-free rival and the frozen original baseline twenty to zero on both changing choices and the million-step fifty-world revisiting course while recovering rapidly after regime shifts and maintaining flat to slightly higher late-visit performance. Running live memory-state conversions alongside its active recurrent and option-planning components stayed far inside the fifty-millisecond step ceiling (0.93 to 2.98 milliseconds per step in median across all five courses, roughly 1.8 to 3.0 times the standalone memory learner's step time and still 8.7 to 10.2 times faster than the frozen original baseline) while holding resident memory completely flat near 5.0 megabytes across a full million steps with zero growth.

4. **Expected perception and planning boundaries stayed honest and open:** Sharing the same thirty-two-bucket hashed token encoder and keeping its live planning components decoupled from action choice, the assembled whole agent still did not transfer spatial reach goals in the large grid world or solve multi-step landmark navigation in the shifting corridor rooms—confirming those remain honest open targets for future perception, skill, and planning advances.

Under the pre-registered decision rules, clearing delayed-cue memory, continual adaptability, exact compiled parity, and live-seam runtime stability alongside a clean out-of-sample replication of the standalone memory learner completes this diagnostic cycle and grounds the assembled whole agent empirically—while carrying zero formal acceptance standing and triggering zero direct code changes inside the repository.

---

**Study identity and evidentiary standing:**

- **Protocol:** [protocol.md](protocol.md) (`Protocol revision 1`, immutable after pre-registration).
- **Manifest:** [study-manifest.json](study-manifest.json) (`status: "completed"`, `band: "band2_diagnostic"`, `acceptance_standing: "none"`, `owner_run_authorization: "refereed"` under [ADR-0013](../../adr/0013-radical-governance-simplification.md) via [PR #653](https://github.com/rbeauchamp/acorn/pull/653) and [Referee accept](https://github.com/rbeauchamp/acorn/pull/653#issuecomment-7828684817)).
- **Seed list:** [seeds.txt](seeds.txt) (`20` brand-new deterministic SHA-256-derived seeds strictly disjoint from all `140` seeds across the seven prior tracked studies, `160` unique tracked seeds total; zero redraws, zero exclusions).
- **Raw archive manifest:** [raw-manifest.sha256](raw-manifest.sha256) (`2,002` unedited raw observation files; SHA-256 `cdd5ecb58d98a1bdcec52d1a19d14ba4a87272626e20bfdfed4f9649a145f8cc`).
- **Immutable evaluated commit:** `42a2c6cc85650242f497f9ffd9116b6bb1447add` (atop PR [#631](https://github.com/rbeauchamp/acorn/pull/631) `218865a6`, PR [#638](https://github.com/rbeauchamp/acorn/pull/638) `eff56116`, and PR [#649](https://github.com/rbeauchamp/acorn/pull/649) `42a2c6cc`; verified byte-identical `lean/`, `packages/`, and `scripts/` to registering commit `11d85c14e2c8f70210b1288c3b36f97cf8c863cb`, PR [#653](https://github.com/rbeauchamp/acorn/pull/653)).
- **Per-run integrity audit:** `V_proto = 0` (items 1–3 across all `500` runs), `V_leak = 0` (item 4 verified deterministically across `17,455,990` B2 `pos >= 1` emitted percepts).
- **Compiled parity audit (*v2.3* vs. *cslu*):** **PASSED** (`100/100` exact pairs matched across `37,372,990` paired decision steps; `max |R_v2 - R_cslu| = 0.000000`; Suite A step/CSV mismatches: `0`; B2 T-junction mismatches: `0`; `"action_trace_sha256"` mismatches: `0`).
- **Matrix A (composed *v2.3*, primary candidate subject) verdict:** **`OR1-MEMORY-AND-PLASTICITY-CLEARED`** (secondary flags: `FALSIFIED-ENCODER`, `FALSIFIED-MULTI-STEP-CONTROL`).
- **Matrix B (standalone *cslu*, parity & replication reference) verdict:** **`OR1-MEMORY-AND-PLASTICITY-CLEARED`** (secondary flags: `FALSIFIED-ENCODER`, `FALSIFIED-MULTI-STEP-CONTROL`).
- **Joint comparative disposition:** **`Rule 2 (Cycle 3 clearance — v2.3-or1-cslu empirically grounded at 42a2c6cc, discharging band2_stale for #17 & #464)`**.

## Pre-registered triage verdicts and joint disposition

### Matrix A — Primary candidate subject (composed *v2.3*, `wire-agent --agent v2` = `v2.3-or1-cslu`)

Matrix A evaluates eight strictly total, mutually exclusive rules top-to-bottom (`(1) FALSIFIED-RUNTIME` → `(2) FALSIFIED-PARITY-AUDIT` → `(3) UNEXPECTED-MEMORY-LEAK-AUDIT` → `(4) FALSIFIED-OR1-MEMORY` → `(5) FALSIFIED-OR4-PLASTICITY` → `(6) FALSIFIED-CAPACITY-EXPLORATION` → `(7) ALL-SUITE-DIAGNOSTIC-CLEARED` → `(8) OR1-MEMORY-AND-PLASTICITY-CLEARED`), while recording every triggered predicate and secondary diagnostic flag verbatim.

| Precedence & rule (composed *v2.3*) | Verdict / flag | Status | Observed values vs. pre-registered threshold | Implicated *v2.3* boundary / subsystem | Triage disposition |
|---:|---|---|---|---|---|
| 1 | `FALSIFIED-RUNTIME` | **PASSED** | Max median *v2.3* latency `2.98 ms/step <= 50 ms/step` (range `0.93`–`2.98 ms/step`); B4 median `RSS_100 / RSS_25 = 1.0000 <= 2.0` (`4.89 MiB` flat across all 20 seeds, max ratio `1.0000`); `V_proto = 0`, `M_v2 = 0`, `M_cslu = 0`, max other `M_c = 0 <= 2` | Compiled `Acorn.V2.Agent.v2WireFactory` (`csluStepSnapshotCosted` + live RTRL/proposer + `DiagonalRtu` + `SmdpOptionPlanner` seams) | Flat `4.67`–`5.00 MiB` RSS and `336.1`–`1,079.2 steps/s` with live CSLU+RTU+SMDP seams |
| 2 | `FALSIFIED-PARITY-AUDIT` | **PASSED** | `100/100` paired `(v2, cslu)` runs matched bit-for-bit across `37,372,990` paired decision steps (`max abs(R_v2 - R_cslu) = 0.000000`, `max block diff = 0.000000`, Suite A step/CSV mismatches `0`, B2 TJ mismatches `0`, `"action_trace_sha256"` mismatches `0`) | Compiled `wire-agent` lowering, `CsluSnapshot`, `csluStepSnapshotCosted`, and wire transport | Empirically confirms `v2WireFactory_trace_eq_cslu` with zero compiled drift (`γ_ret = 1.0000`) |
| 3 | `UNEXPECTED-MEMORY-LEAK-AUDIT` | **PASSED** | `V_leak = 0` across `17,455,990` B2 `pos >= 1` emitted percepts; frozen *v0* B2 median `acc_J = 0.4601 < 0.60` (turn-only `0.5005`, `D = 4/8/12`: `0.4592` / `0.4604` / `0.4742`) | Wire driver B2 cue-omission boundary + empirical *v0* historical-chance anomaly audit | Zero cue leakage verified deterministically and confirmed by *v0* historical-chance audit |
| 4 | `FALSIFIED-OR1-MEMORY` | **PASSED** | B2 median `acc_J = 0.9034 >= 0.60` (turn `0.9449`); `acc_J(12) = 0.9066 >= 0.55` (`D = 4/8/12`: `0.8946` / `0.9288` / `0.9066`); `ρ_plast = 1.1781 (20/20) >= 0.70`; B2 *R*_cum `19,984.88` vs. EF `20–0` / `20–0`; vs. *v0* *acc*\_J `20–0–0` (`+0.4459`), *acc*\_J(12) `20–0–0` (`+0.4249`), *R*_cum `20–0–0` (`+11,756.27`) | Integrated `Acorn.Cslu` selective latching (`csluStep32`), online RTRL, Pool-1 cross binding, proposer rewiring | Primary OR-1 delayed-cue memory gate cleared on composed *v2.3* out of sample |
| 5 | `FALSIFIED-OR4-PLASTICITY` | **PASSED** | B1 mean *R*_cum `66,434.25` (`0.6643`/step): vs. `uniform-random` `20–0` (`+50,185.60`), vs. `constant-action` `20–0` (`+50,184.80`), vs. *v0* `20–0` (`+47,973.05`, `L_v0 = 0 < 15`); `ρ_plast = 1.3037 (20/20)`; `τ_half = 722.0 < 3,500` | Integrated `Acorn.Cslu` split-pool bank (`32` Pool-0 + `32` Pool-1) + self-scaling log step sizes | OR-4 B1 continual plasticity preserved with zero regression on composed *v2.3* |
| 6 | `FALSIFIED-CAPACITY-EXPLORATION` | **PASSED** | B4 full-stream *R*_cum `445,744.65` (`0.4457`/step): vs. EF `20–0` / `20–0`, vs. *v0* `20–0` (`L_v0 = 0 < 15`); Visit 3 vs. random `20–0` (`+108,583.65`); `ρ_plast = 1.0143 (20/20)`; `τ_half = 266.0 < 3,500` | Split-pool G&T turnover + adaptive slot rewiring over `50`-regime revisits | Million-step B4 retention across Visits 0–3 preserved on composed *v2.3* |
| 7 | `ALL-SUITE-DIAGNOSTIC-CLEARED` | **NOT MET** | Rules (1)–(6) all passed; secondary flags `FALSIFIED-ENCODER`=TRIGGERED, `FALSIFIED-MULTI-STEP-CONTROL`=TRIGGERED | Shared `32`-bucket hashed encoder (Suite A) & decoupled `SmdpOptionPlanner` (B3) | Partitioned into Rule 8 (`OR1-MEMORY-AND-PLASTICITY-CLEARED`) |
| 8 | `OR1-MEMORY-AND-PLASTICITY-CLEARED` | **ASSIGNED (PRIMARY)** | Rules (1)–(6) all PASSED with secondary flags `FALSIFIED-ENCODER`, `FALSIFIED-MULTI-STEP-CONTROL` | Core OR-1 delayed-cue memory, OR-4 B1/B4 plasticity, exact `100/100` parity, and live-seam runtime/RSS | Clears Band-2 Cycle 3 (Joint Rule 2), grounding `v2.3-or1-cslu` at `42a2c6cc` and discharging `band2_stale` for `#17` / `#464` |
| Sec. 1 | `FALSIFIED-ENCODER` | **TRIGGERED (secondary)** | Suite A primary reach *I*: vs. `uniform-random` `0/1/19`, vs. `constant-action` `0/0/20`, vs. *v0* `0/0/20` (`mean reach_I = 0.00`); secondary total reward `30.85` | Shared `32`-bucket hashed token projection (`encodeObsCosted`) | High-token spatial representation remains open under **OR-2** ([#18](https://github.com/rbeauchamp/acorn/issues/18)) |
| Sec. 2 | `FALSIFIED-MULTI-STEP-CONTROL` | **TRIGGERED (secondary)** | B3 mean `16.90` vs. `uniform-random` `236.80` (`0–20`), vs. *v0* `38.35` (`1–19`); `τ_half = 25,000.0`; `ρ_plast = undefined (no early learning) (0/20)` | Explicit structural boundary: live `SmdpOptionPlanner` backups do not yet feed action choice (`v2Step_action_seam_invariant`) | Multi-step landmark navigation remains open under **OR-2** ([#18](https://github.com/rbeauchamp/acorn/issues/18)) and **OR-3** ([#15](https://github.com/rbeauchamp/acorn/issues/15)) |

### Matrix B — Parity and out-of-sample replication reference (standalone *cslu*, `wire-agent --agent cslu`)

Standalone *cslu* (`cslu-v1`) evaluated independently under the strictly total 7-rule precedence order of [protocol.md](protocol.md#matrix-b--parity-and-out-of-sample-replication-reference-standalone-cslu-wire-agent---agent-cslu) received primary verdict **`OR1-MEMORY-AND-PLASTICITY-CLEARED`** (secondary flags: `FALSIFIED-ENCODER`, `FALSIFIED-MULTI-STEP-CONTROL`; max median latency `1.43 ms/step`, B4 `RSS_100 / RSS_25 = 1.0000`, B1 mean `66,434.25` with `ρ_plast = 1.3037 (20/20)` and `τ_half = 722.0`, B2 mean `19,984.88` with median `acc_J = 0.9034` and `acc_J(12) = 0.9066` and `ρ_plast = 1.1781 (20/20)`, B3 mean `16.90`, B4 mean `445,744.65` with `ρ_plast = 1.0143 (20/20)` and `τ_half = 266.0`). Every trajectory and reward matched composed *v2.3* identically (`100/100` exact pairs).

### Compiled parity audit (*v2.3* vs. *cslu*), descriptive excess retention (`γ_ret`), and live-seam overhead

Descriptive composition excess retention `γ_ret(s) := E_v2(s) / E_cslu(s)` over `uniform-random` across valid seeds with `E_cslu(s) > 0`: **B1** median `1.0000` (mean `1.0000`, range `[1.0000, 1.0000]`, `20/20`); **B2** median `1.0000` (mean `1.0000`, range `[1.0000, 1.0000]`, `20/20`); **B4** median `1.0000` (mean `1.0000`, range `[1.0000, 1.0000]`, `20/20`). Each paired resource column below reports the paired per-seed mean alongside its descriptive 10,000-resample percentile bootstrap 95% CI over that paired per-seed mean, with the across-seed median in parentheses.

| Suite | Valid pairs | Matched pairs | Max `abs(R_v2 - R_cslu)` | Mean latency ratio (`v2 / cslu`) [mean boot 95% CI] (med) | Mean `Δus/step` (`v2 − cslu`) [mean boot 95% CI] (med) | Mean `ΔRSS` MiB (`v2 − cslu`) [mean boot 95% CI] (med) |
|---|---:|---:|---:|---|---|---|
| Suite A (GridWorld) | 20/20 | 20/20 | 0.000000 | 2.04× [2.00×, 2.08×] (2.08×) | +1,493.3 [+1,435.7, +1,544.1] (+1,554.8) | +0.28 [+0.27, +0.29] (+0.27) |
| B1 (Bandit, 100k) | 20/20 | 20/20 | 0.000000 | 2.27× [2.22×, 2.31×] (2.25×) | +631.7 [+610.9, +654.9] (+611.3) | +0.31 [+0.30, +0.32] (+0.32) |
| B2 (Delayed-Cue, 200k) | 20/20 | 20/20 | 0.000000 | 2.03× [1.89×, 2.18×] (1.84×) | +504.0 [+442.6, +571.2] (+420.8) | +0.17 [+0.16, +0.18] (+0.17) |
| B3 (Corridor, 500k) | 20/20 | 20/20 | 0.000000 | 1.96× [1.84×, 2.08×] (1.95×) | +462.3 [+433.5, +491.0] (+470.2) | +0.19 [+0.18, +0.20] (+0.20) |
| B4 (Revisiting, 1M) | 20/20 | 20/20 | 0.000000 | 3.00× [2.83×, 3.18×] (3.01×) | +876.1 [+796.8, +958.8] (+873.8) | +0.31 [+0.30, +0.32] (+0.31) |

### Joint comparative disposition and evidentiary boundaries

- **Joint disposition:** **`Rule 2 (Cycle 3 clearance — v2.3-or1-cslu empirically grounded at 42a2c6cc, discharging band2_stale for #17 & #464)`**.
- **What this study establishes:** At immutable commit `42a2c6cc85650242f497f9ffd9116b6bb1447add` (PR [#631](https://github.com/rbeauchamp/acorn/pull/631) `218865a6` through PR [#649](https://github.com/rbeauchamp/acorn/pull/649) `42a2c6cc`), compiled composed `wire-agent --agent v2` (`v2.3-or1-cslu`) executes with exact zero-divergence parity against standalone `wire-agent --agent cslu` (`cslu-v1`) across `100/100` paired suite-seed runs (`37,372,990` paired decision steps, `0` `"action_trace_sha256"` mismatches, `0` reward, B2 T-junction, or Suite A step/CSV mismatches, `γ_ret = 1.0000`), holds peak RSS flat at `4.67`–`5.00 MiB` (`RSS_100 / RSS_25 = 1.0000` on B4; `+0.17` to `+0.32 MiB` median delta over standalone *cslu*) and median step latency at `0.93`–`2.98 ms/step` (`1.84×`–`3.01×` standalone *cslu*, `8.7×`–`10.2×` faster than frozen *v0*) while running `csluStepSnapshotCosted`, live `DiagonalRtu`, and `SmdpOptionPlanner` (`backupsExecuted > 0`) on every step, and clears `OR1-MEMORY-AND-PLASTICITY-CLEARED` out of sample on `20` fresh seeds alongside a clean standalone *cslu* replication—empirically grounding `v2.3-or1-cslu` and discharging `band2_stale` solvency tracking for `#17` and `#464`.
- **What this study does not establish:** `acceptance_standing: "none"`. It does not alter any Band-1 formal proof, weaken `policy: forbid` in `.no-mistakes.yaml`, change [prior-art review](../../prior-art-review.md#current-default-qualification), populate `docs/pareto-frontier.json` Stage-2 cells, or authorize Class-C hyperparameter promotion ([ADR-0011](../../adr/0011-mechanism-backed-autonomy-and-provenance-budget.md) §3, [ADR-0013](../../adr/0013-radical-governance-simplification.md), and [ADR-0009](../../adr/0009-band-2-autopsy-and-read-only-phase-0-comparators.md) Decision 3).

## Suite-level results

### Arm-level performance across all five suites

All five comparators were evaluated across the `20` pre-registered seeds in [seeds.txt](seeds.txt) (`500/500` runs valid, `0` failed, `188,689,313` total unbroken wire steps). Suite A steps vary per seed because achieved goals end attempts early (maximum `136,000` steps); Suite B horizons are exact (`100,000`, `200,000`, `500,000`, and `1,000,000` steps).

| Suite | Comparator | Valid / 20 | Mean cumulative reward | Median cumulative reward | Range [min, max] | Mean reward/step | Suite-specific diagnostic summary |
|---|---|---:|---:|---:|---|---:|---|
| Suite A (GridWorld) | *v2* | 20/20 (M=0) | 30.85 | 29.50 | [22.00, 40.00] | 0.000493 | reach *I* = 0.00 (med 0.00); reach = 0.00, collect/craft = 22.85, survive = 8.00; mean steps = 68,649.5 |
| Suite A (GridWorld) | *cslu* | 20/20 (M=0) | 30.85 | 29.50 | [22.00, 40.00] | 0.000493 | reach *I* = 0.00 (med 0.00); reach = 0.00, collect/craft = 22.85, survive = 8.00; mean steps = 68,649.5 |
| Suite A (GridWorld) | *v0* | 20/20 (M=0) | 29.10 | 30.50 | [19.00, 40.00] | 0.000449 | reach *I* = -149.95 (med 0.00); reach = 0.05, collect/craft = 21.05, survive = 8.00; mean steps = 73,998.9 |
| Suite A (GridWorld) | `uniform-random` | 20/20 (M=0) | 24.45 | 24.00 | [20.00, 33.00] | 0.000286 | reach *I* = -310.90 (med 0.00); reach = 0.20, collect/craft = 16.25, survive = 8.00; mean steps = 87,167.7 |
| Suite A (GridWorld) | `constant-action` | 20/20 (M=0) | 8.00 | 8.00 | [8.00, 8.00] | 0.000059 | reach *I* = 0.00 (med 0.00); reach = 0.00, collect/craft = 0.00, survive = 8.00; mean steps = 136,000.0 |
| B1 (Bandit, 100k) | *v2* | 20/20 (M=0) | 66,434.25 | 65,598.00 | [61,185.00, 73,210.00] | 0.664342 | early excess +0.40708, late +0.53341; `τ_half` = 722.0; `ρ_plast` = 1.3037 (20/20) |
| B1 (Bandit, 100k) | *cslu* | 20/20 (M=0) | 66,434.25 | 65,598.00 | [61,185.00, 73,210.00] | 0.664342 | early excess +0.40708, late +0.53341; `τ_half` = 722.0; `ρ_plast` = 1.3037 (20/20) |
| B1 (Bandit, 100k) | *v0* | 20/20 (M=0) | 18,461.20 | 18,397.50 | [17,145.00, 19,747.00] | 0.184612 | early excess +0.01089, late +0.02728; `τ_half` = 5,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B1 (Bandit, 100k) | `uniform-random` | 20/20 (M=0) | 16,248.65 | 16,247.00 | [16,060.00, 16,455.00] | 0.162487 | early excess +0.00000, late +0.00000; `τ_half` = 5,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B1 (Bandit, 100k) | `constant-action` | 20/20 (M=0) | 16,249.45 | 16,261.00 | [16,027.00, 16,500.00] | 0.162494 | early excess +0.00112, late -0.00124; `τ_half` = 5,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B2 (Delayed-Cue, 200k) | *v2* | 20/20 (M=0) | 19,984.88 | 19,927.28 | [18,686.90, 20,530.30] | 0.099924 | med acc_J = 0.9034 (turn 0.9449; D=4/8/12: 0.8946/0.9288/0.9066); `τ_half` = 686.5; `ρ_plast` = 1.1781 (20/20) |
| B2 (Delayed-Cue, 200k) | *cslu* | 20/20 (M=0) | 19,984.88 | 19,927.28 | [18,686.90, 20,530.30] | 0.099924 | med acc_J = 0.9034 (turn 0.9449; D=4/8/12: 0.8946/0.9288/0.9066); `τ_half` = 686.5; `ρ_plast` = 1.1781 (20/20) |
| B2 (Delayed-Cue, 200k) | *v0* | 20/20 (M=0) | 8,228.61 | 8,337.90 | [7,529.54, 8,982.28] | 0.041143 | med acc_J = 0.4601 (turn 0.5005; D=4/8/12: 0.4592/0.4604/0.4742); `τ_half` = 250.0; `ρ_plast` = 1.3273 (20/20) |
| B2 (Delayed-Cue, 200k) | `uniform-random` | 20/20 (M=0) | -435.57 | -425.69 | [-515.12, -344.18] | -0.002178 | med acc_J = 0.2504 (turn 0.5014; D=4/8/12: 0.2487/0.2535/0.2455); `τ_half` = 50,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B2 (Delayed-Cue, 200k) | `constant-action` | 20/20 (M=0) | -491.68 | -494.48 | [-555.48, -422.48] | -0.002458 | med acc_J = 0.5012 (turn 0.5012; D=4/8/12: 0.5005/0.5030/0.5073); `τ_half` = 50,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B3 (Corridor, 500k) | *v2* | 20/20 (M=0) | 16.90 | 15.00 | [9.00, 30.00] | 0.000034 | early excess -0.00041, late -0.00047; `τ_half` = 25,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B3 (Corridor, 500k) | *cslu* | 20/20 (M=0) | 16.90 | 15.00 | [9.00, 30.00] | 0.000034 | early excess -0.00041, late -0.00047; `τ_half` = 25,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B3 (Corridor, 500k) | *v0* | 20/20 (M=0) | 38.35 | 39.50 | [7.00, 74.00] | 0.000077 | early excess -0.00036, late -0.00042; `τ_half` = 25,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B3 (Corridor, 500k) | `uniform-random` | 20/20 (M=0) | 236.80 | 237.50 | [211.00, 256.00] | 0.000474 | early excess +0.00000, late +0.00000; `τ_half` = 25,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B3 (Corridor, 500k) | `constant-action` | 20/20 (M=0) | 0.00 | 0.00 | [0.00, 0.00] | 0.000000 | early excess -0.00046, late -0.00049; `τ_half` = 25,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B4 (Revisiting, 1M) | *v2* | 20/20 (M=0) | 445,744.65 | 445,784.50 | [439,223.00, 452,990.00] | 0.445745 | visits r/step [0.44299, 0.44509, 0.44669, 0.44821]; `τ_half` = 266.0; `ρ_plast` = 1.0143 (20/20) |
| B4 (Revisiting, 1M) | *cslu* | 20/20 (M=0) | 445,744.65 | 445,784.50 | [439,223.00, 452,990.00] | 0.445745 | visits r/step [0.44299, 0.44509, 0.44669, 0.44821]; `τ_half` = 266.0; `ρ_plast` = 1.0143 (20/20) |
| B4 (Revisiting, 1M) | *v0* | 20/20 (M=0) | 233,418.35 | 233,722.00 | [164,392.00, 292,793.00] | 0.233418 | visits r/step [0.23277, 0.23913, 0.24354, 0.21824]; `τ_half` = 1,435.0; `ρ_plast` = 0.9476 (20/20) |
| B4 (Revisiting, 1M) | `uniform-random` | 20/20 (M=0) | 13,889.55 | 13,907.50 | [13,673.00, 14,171.00] | 0.013890 | visits r/step [0.01390, 0.01392, 0.01387, 0.01387]; `τ_half` = 5,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B4 (Revisiting, 1M) | `constant-action` | 20/20 (M=0) | 0.00 | 0.00 | [0.00, 0.00] | 0.000000 | visits r/step [0.00000, 0.00000, 0.00000, 0.00000]; `τ_half` = 5,000.0; `ρ_plast` = undefined (no early learning) (0/20) |

### Paired comparisons — primary candidate subject composed *v2.3* (*v2* minus comparator, 20 paired seeds)

Win counts (*W*), losses (*L*), ties (*T*), and missing pairs (*M*) are exact across the 20 paired seeds. Exact Clopper–Pearson 95% intervals (`[lower(W), upper(W+M)]`, conservatively rounded outward to 3 dp) give finite-sample uncertainty on the population win fraction. Mean paired differences and `τ_half` median differences carry descriptive 10,000-resample percentile bootstrap 95% CIs (`SHA-256("acorn/v2-3-or1-cslu-band2-diagnostic/r1/bootstrap")`, never exact bounds).

| Suite & metric | Comparator | W / L / T / M | Exact Clopper–Pearson 95% CI | Mean diff *D* (*v2* − comp) | Descriptive bootstrap 95% CI | Median `Δτ_half` [95% CI] |
|---|---|---|---:|---:|---|---|
| Suite A: reach *I* (primary) | *v0* | 0 / 0 / 20 / 0 | [0.000, 0.169] | +149.95 | [+0.00, +449.85] | — |
| Suite A: reach *I* (primary) | `uniform-random` | 0 / 1 / 19 / 0 | [0.000, 0.169] | +310.90 | [-115.80, +810.05] | — |
| Suite A: reach *I* (primary) | `constant-action` | 0 / 0 / 20 / 0 | [0.000, 0.169] | +0.00 | [+0.00, +0.00] | — |
| Suite A: total reward (secondary) | *v0* | 12 / 8 / 0 / 0 | [0.360, 0.809] | +1.75 | [-1.65, +5.30] | — |
| Suite A: total reward (secondary) | `uniform-random` | 15 / 3 / 2 / 0 | [0.508, 0.914] | +6.40 | [+3.75, +9.05] | — |
| Suite A: total reward (secondary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +22.85 | [+20.55, +25.15] | — |
| B1: total reward (primary) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +47,973.05 | [+46,687.34, +49,351.79] | -4,238.5 [-4,323.0, -2,586.5] |
| B1: total reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +50,185.60 | [+48,937.15, +51,489.88] | -4,278.0 [-4,335.5, -4,230.5] |
| B1: total reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +50,184.80 | [+48,940.78, +51,512.88] | -4,278.0 [-4,335.5, -4,230.5] |
| B2: total reward (primary) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +11,756.27 | [+11,511.82, +12,012.82] | +436.5 [+321.5, +543.0] |
| B2: total reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +20,420.46 | [+20,230.19, +20,586.12] | -49,313.5 [-49,428.5, -49,207.0] |
| B2: total reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +20,476.56 | [+20,276.39, +20,648.22] | -49,313.5 [-49,428.5, -49,207.0] |
| B2: overall acc_J (OR-1 gate) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +0.4459 | [+0.4385, +0.4537] | — |
| B2: longest-gap acc_J(12) (OR-1) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +0.4249 | [+0.4108, +0.4376] | — |
| B3: total reward (primary) | *v0* | 1 / 19 / 0 / 0 | [0.001, 0.249] | -21.45 | [-28.30, -14.00] | +0.0 [+0.0, +0.0] |
| B3: total reward (primary) | `uniform-random` | 0 / 20 / 0 / 0 | [0.000, 0.169] | -219.90 | [-225.35, -214.45] | +0.0 [+0.0, +0.0] |
| B3: total reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +16.90 | [+14.40, +19.60] | +0.0 [+0.0, +0.0] |
| B4: full-stream reward (primary) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +212,326.30 | [+198,396.94, +226,114.75] | -1,169.0 [-1,300.5, -920.0] |
| B4: full-stream reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +431,855.10 | [+430,368.38, +433,374.21] | -4,734.0 [-4,746.0, -4,729.5] |
| B4: full-stream reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +445,744.65 | [+444,253.19, +447,258.76] | -4,734.0 [-4,746.0, -4,729.5] |
| B4: Visit 3 reward (primary gate) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +57,492.50 | [+50,783.07, +65,275.46] | — |
| B4: Visit 3 reward (primary gate) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +108,583.65 | [+108,029.80, +109,099.63] | — |
| B4: Visit 3 reward (primary gate) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +112,051.25 | [+111,476.04, +112,580.27] | — |

### Paired comparisons — parity and replication reference standalone *cslu* (*cslu* minus comparator, 20 paired seeds)

Win counts (*W*), losses (*L*), ties (*T*), and missing pairs (*M*) are exact across the 20 paired seeds. Exact Clopper–Pearson 95% intervals (`[lower(W), upper(W+M)]`, conservatively rounded outward to 3 dp) give finite-sample uncertainty on the population win fraction. Mean paired differences and `τ_half` median differences carry descriptive 10,000-resample percentile bootstrap 95% CIs (`SHA-256("acorn/v2-3-or1-cslu-band2-diagnostic/r1/bootstrap")`, never exact bounds).

| Suite & metric | Comparator | W / L / T / M | Exact Clopper–Pearson 95% CI | Mean diff *D* (*cslu* − comp) | Descriptive bootstrap 95% CI | Median `Δτ_half` [95% CI] |
|---|---|---|---:|---:|---|---|
| Suite A: reach *I* (primary) | *v0* | 0 / 0 / 20 / 0 | [0.000, 0.169] | +149.95 | [+0.00, +449.85] | — |
| Suite A: reach *I* (primary) | `uniform-random` | 0 / 1 / 19 / 0 | [0.000, 0.169] | +310.90 | [-115.80, +807.03] | — |
| Suite A: reach *I* (primary) | `constant-action` | 0 / 0 / 20 / 0 | [0.000, 0.169] | +0.00 | [+0.00, +0.00] | — |
| Suite A: total reward (secondary) | *v0* | 12 / 8 / 0 / 0 | [0.360, 0.809] | +1.75 | [-1.55, +5.35] | — |
| Suite A: total reward (secondary) | `uniform-random` | 15 / 3 / 2 / 0 | [0.508, 0.914] | +6.40 | [+3.80, +9.00] | — |
| Suite A: total reward (secondary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +22.85 | [+20.60, +25.25] | — |
| B1: total reward (primary) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +47,973.05 | [+46,688.00, +49,321.01] | -4,238.5 [-4,323.0, -2,586.5] |
| B1: total reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +50,185.60 | [+48,958.93, +51,472.90] | -4,278.0 [-4,335.5, -4,230.5] |
| B1: total reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +50,184.80 | [+48,946.40, +51,477.35] | -4,278.0 [-4,335.5, -4,230.5] |
| B2: total reward (primary) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +11,756.27 | [+11,513.07, +12,006.53] | +436.5 [+321.5, +543.0] |
| B2: total reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +20,420.46 | [+20,226.99, +20,590.18] | -49,313.5 [-49,428.5, -49,207.0] |
| B2: total reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +20,476.56 | [+20,274.92, +20,657.52] | -49,313.5 [-49,428.5, -49,207.0] |
| B2: overall acc_J (OR-1 gate) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +0.4459 | [+0.4384, +0.4536] | — |
| B2: longest-gap acc_J(12) (OR-1) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +0.4249 | [+0.4110, +0.4375] | — |
| B3: total reward (primary) | *v0* | 1 / 19 / 0 / 0 | [0.001, 0.249] | -21.45 | [-28.30, -14.20] | +0.0 [+0.0, +0.0] |
| B3: total reward (primary) | `uniform-random` | 0 / 20 / 0 / 0 | [0.000, 0.169] | -219.90 | [-225.25, -214.45] | +0.0 [+0.0, +0.0] |
| B3: total reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +16.90 | [+14.40, +19.55] | +0.0 [+0.0, +0.0] |
| B4: full-stream reward (primary) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +212,326.30 | [+198,445.28, +226,209.76] | -1,169.0 [-1,300.5, -920.0] |
| B4: full-stream reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +431,855.10 | [+430,350.54, +433,384.97] | -4,734.0 [-4,746.0, -4,729.5] |
| B4: full-stream reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +445,744.65 | [+444,225.88, +447,232.73] | -4,734.0 [-4,746.0, -4,729.5] |
| B4: Visit 3 reward (primary gate) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +57,492.50 | [+50,842.64, +65,246.24] | — |
| B4: Visit 3 reward (primary gate) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +108,583.65 | [+108,026.70, +109,095.03] | — |
| B4: Visit 3 reward (primary gate) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +112,051.25 | [+111,484.59, +112,574.81] | — |

### Suite B plasticity, recovery half-life, delayed-cue memory, and revisiting dynamics

| Suite (`δ_stream`, block) | Arm | Mean early excess | Mean late excess | Mean `Δ_plast` [boot 95% CI] | Study med `ρ_plast` (defined/20) | Study med `τ_half` (steps) |
|---|---|---:|---:|---|---|---:|
| B1 (`0.05`, 5k) | *v2* | +0.40708 | +0.53341 | +0.12633 [+0.09543, +0.15580] | 1.3037 (20/20) | 722.0 |
| B1 (`0.05`, 5k) | *cslu* | +0.40708 | +0.53341 | +0.12633 [+0.09553, +0.15602] | 1.3037 (20/20) | 722.0 |
| B1 (`0.05`, 5k) | *v0* | +0.01089 | +0.02728 | +0.01639 [+0.00769, +0.02516] | undefined (no early learning) (0/20) | 5,000.0 |
| B1 (`0.05`, 5k) | `uniform-random` | +0.00000 | +0.00000 | +0.00000 [+0.00000, +0.00000] | undefined (no early learning) (0/20) | 5,000.0 |
| B1 (`0.05`, 5k) | `constant-action` | +0.00112 | -0.00124 | -0.00236 [-0.00368, -0.00095] | undefined (no early learning) (0/20) | 5,000.0 |
| B2 (`0.015`, 50k) | *v2* | +0.09003 | +0.10712 | +0.01710 [+0.01513, +0.01912] | 1.1781 (20/20) | 686.5 |
| B2 (`0.015`, 50k) | *cslu* | +0.09003 | +0.10712 | +0.01710 [+0.01516, +0.01912] | 1.1781 (20/20) | 686.5 |
| B2 (`0.015`, 50k) | *v0* | +0.03576 | +0.04694 | +0.01118 [+0.00857, +0.01379] | 1.3273 (20/20) | 250.0 |
| B2 (`0.015`, 50k) | `uniform-random` | +0.00000 | +0.00000 | +0.00000 [+0.00000, +0.00000] | undefined (no early learning) (0/20) | 50,000.0 |
| B2 (`0.015`, 50k) | `constant-action` | -0.00045 | -0.00016 | +0.00029 [-0.00007, +0.00065] | undefined (no early learning) (0/20) | 50,000.0 |
| B3 (`0.005`, 25k) | *v2* | -0.00041 | -0.00047 | -0.00006 [-0.00008, -0.00003] | undefined (no early learning) (0/20) | 25,000.0 |
| B3 (`0.005`, 25k) | *cslu* | -0.00041 | -0.00047 | -0.00006 [-0.00008, -0.00003] | undefined (no early learning) (0/20) | 25,000.0 |
| B3 (`0.005`, 25k) | *v0* | -0.00036 | -0.00042 | -0.00006 [-0.00009, -0.00002] | undefined (no early learning) (0/20) | 25,000.0 |
| B3 (`0.005`, 25k) | `uniform-random` | +0.00000 | +0.00000 | +0.00000 [+0.00000, +0.00000] | undefined (no early learning) (0/20) | 25,000.0 |
| B3 (`0.005`, 25k) | `constant-action` | -0.00046 | -0.00049 | -0.00003 [-0.00006, -0.00001] | undefined (no early learning) (0/20) | 25,000.0 |
| B4 (`0.05`, 5k) | *v2* | +0.42910 | +0.43433 | +0.00524 [+0.00198, +0.00823] | 1.0143 (20/20) | 266.0 |
| B4 (`0.05`, 5k) | *cslu* | +0.42910 | +0.43433 | +0.00524 [+0.00206, +0.00824] | 1.0143 (20/20) | 266.0 |
| B4 (`0.05`, 5k) | *v0* | +0.21887 | +0.20436 | -0.01451 [-0.04838, +0.01551] | 0.9476 (20/20) | 1,435.0 |
| B4 (`0.05`, 5k) | `uniform-random` | +0.00000 | +0.00000 | +0.00000 [+0.00000, +0.00000] | undefined (no early learning) (0/20) | 5,000.0 |
| B4 (`0.05`, 5k) | `constant-action` | -0.01390 | -0.01387 | +0.00003 [-0.00010, +0.00015] | undefined (no early learning) (0/20) | 5,000.0 |

**B2 delayed-cue T-junction accuracy by distractor gap (across-seed medians and means):**

| Comparator | Median overall acc_J (mean) | Median turn-only accuracy (mean) | Gap D = 4 med (mean) | Gap D = 8 med (mean) | Gap D = 12 med (mean) |
|---|---:|---:|---:|---:|---:|
| *v2* | 0.9034 (0.9066) | 0.9449 (0.9445) | 0.8946 (0.8959) | 0.9288 (0.9273) | 0.9066 (0.8976) |
| *cslu* | 0.9034 (0.9066) | 0.9449 (0.9445) | 0.8946 (0.8959) | 0.9288 (0.9273) | 0.9066 (0.8976) |
| *v0* | 0.4601 (0.4606) | 0.5005 (0.5004) | 0.4592 (0.4586) | 0.4604 (0.4595) | 0.4742 (0.4727) |
| `uniform-random` | 0.2504 (0.2498) | 0.5014 (0.5006) | 0.2487 (0.2492) | 0.2535 (0.2530) | 0.2455 (0.2437) |
| `constant-action` | 0.5012 (0.5016) | 0.5012 (0.5016) | 0.5005 (0.5000) | 0.5030 (0.5029) | 0.5073 (0.5059) |

**B4 revisiting-world per-visit mean reward/step and excess over `uniform-random` (cycles 0–3, 50 regimes × 5,000 steps per cycle):**

| Comparator | Visit 0 r/step (excess) | Visit 1 r/step (excess) | Visit 2 r/step (excess) | Visit 3 r/step (excess) |
|---|---:|---:|---:|---:|
| *v2* | 0.44299 (+0.42910) | 0.44509 (+0.43116) | 0.44669 (+0.43282) | 0.44821 (+0.43433) |
| *cslu* | 0.44299 (+0.42910) | 0.44509 (+0.43116) | 0.44669 (+0.43282) | 0.44821 (+0.43433) |
| *v0* | 0.23277 (+0.21887) | 0.23913 (+0.22521) | 0.24354 (+0.22967) | 0.21824 (+0.20436) |
| `uniform-random` | 0.01390 (+0.00000) | 0.01392 (+0.00000) | 0.01387 (+0.00000) | 0.01387 (+0.00000) |
| `constant-action` | 0.00000 (-0.01390) | 0.00000 (-0.01392) | 0.00000 (-0.01387) | 0.00000 (-0.01387) |

### Descriptive cross-seed reference: composed *v2.3* vs. Cycle 2 standalone *cslu* and *v2.2*

Per [protocol.md](protocol.md#pre-registered-metrics-and-statistical-uncertainty), the table below is strictly a **descriptive cross-seed reference** across disjoint 20-seed draws comparing Cycle 3 composed *v2.3* and standalone *cslu* (`42a2c6cc` draw, this study) against Cycle 2 pre-OR-1 *v2.2* and standalone *cslu* in [cslu-or1-band2-diagnostic/results.md](../cslu-or1-band2-diagnostic/results.md) (`a7440973` draw).

| Suite | Cycle 2 *v2.2* (`a7440973` draw) | Cycle 2 *cslu* (`a7440973` draw) | Cycle 3 *v2.3* = *cslu* (`42a2c6cc` draw) | Descriptive shift (*v2.3* vs. Cycle 2 *v2.2*) | Frozen *v0* Cycle 2 → Cycle 3 |
|---|---:|---:|---:|---|---:|
| Suite A (secondary total reward; reach *I*) | 31.60 (`I = -183.05`) | 31.00 (`I = 0.00`) | 30.85 (`I = 0.00`) | -0.75 secondary (reach still falsified) | 32.00 → 29.10 |
| B1 (mean reward; `τ_half`; `ρ_plast`) | 65,826.95 (`620.5`; `1.6606`) | 67,697.35 (`658.5`; `1.3668`) | 66,434.25 (`722.0`; `1.3037 (20/20)`) | +607.30 (`1.009×`) | 18,163.25 → 18,461.20 |
| B2 (mean reward; *acc_J*; *turn_acc*) | 10,549.67 (`0.4784`; `0.4993`) | 19,776.26 (`0.8951`; `0.9389`) | 19,984.88 (`0.9034`; `0.9449`) | +9,435.21 (`1.89×`, OR-1 memory active) | 7,936.92 → 8,228.61 |
| B3 (mean reward; vs. random) | 12.90 (`0–20` vs. `233.10`) | 17.20 (`0–20` vs. `233.10`) | 16.90 (`0–20` vs. `236.80`) | +4.00 (still decoupled planning) | 40.05 → 38.35 |
| B4 (mean reward; `τ_half`; `ρ_plast`) | 436,595.75 (`324.5`; `0.9872`) | 446,645.00 (`256.0`; `1.0090`) | 445,744.65 (`266.0`; `1.0143 (20/20)`) | +9,148.90 (`1.021×`) | 208,795.65 → 233,418.35 |

## Host resource observations

The figures below are **observations of one execution host** (`Apple M5 Max`, `18` CPU cores, `128 GiB` RAM, `macOS 27.2.1 (26B131)`, `12` concurrent worker processes) captured per child process via `/usr/bin/time -l` and host wall-clock timing; they are not formal performance bounds. Across all `500` runs (`188,689,313` unbroken wire steps), total host wall-clock elapsed time was **41,889.9 s** (11.64 hours <= `14` h budget; cumulative per-run elapsed time `502,668.7 s` = `139.63` core-hours <= `160` core-h budget: *v0* `430,944.9 s`, *v2* `46,233.5 s`, *cslu* `18,764.7 s`, `constant-action` `3,800.5 s`, `uniform-random` `2,925.2 s`), with maximum single-run elapsed time `13,799.5 s` (*v0* on B4), `1,648.0 s` (*v2* on B4), and `451.2 s` (*cslu* on B4). Compared with frozen *v0*, composed *v2.3* ran **8.7×–10.2× faster** and used **31.2×–47.3× less memory** (`4.67`–`5.00 MiB` peak RSS; `336.1`–`1,079.2 steps/s`). Running `csluStepSnapshotCosted` round-trips, `DiagonalRtu`, and `SmdpOptionPlanner` (`backupsExecuted > 0`) alongside live `Acorn.Cslu` added `1.84×`–`3.01×` median step-latency ratio and `+0.17` to `+0.32 MiB` median peak RSS delta relative to standalone *cslu* (`4.51`–`4.72 MiB`, `698.5`–`2,298.5 steps/s`).

| Suite | Comparator | Median us/step [min, max] | Median steps/s | Median peak RSS, MiB [min, max] |
|---|---|---|---:|---|
| Suite A (GridWorld) | *v2* | 2,975.6 [2,639.6, 3,062.5] | 336.1 | 5.00 [4.97, 5.03] |
| Suite A (GridWorld) | *cslu* | 1,431.7 [1,386.2, 1,479.8] | 698.5 | 4.72 [4.69, 4.77] |
| Suite A (GridWorld) | *v0* | 26,881.8 [24,722.7, 29,175.5] | 37.2 | 236.73 [232.84, 241.03] |
| Suite A (GridWorld) | `uniform-random` | 1,048.6 [1,001.9, 1,116.0] | 953.7 | 1.84 [1.83, 1.84] |
| Suite A (GridWorld) | `constant-action` | 946.7 [895.9, 999.9] | 1,056.3 | 1.84 [1.84, 1.84] |
| B1 (Bandit, 100k) | *v2* | 1,113.2 [1,074.7, 1,231.1] | 898.3 | 4.91 [4.88, 4.94] |
| B1 (Bandit, 100k) | *cslu* | 499.5 [486.9, 513.6] | 2,002.1 | 4.59 [4.56, 4.64] |
| B1 (Bandit, 100k) | *v0* | 11,155.7 [10,526.6, 11,628.3] | 89.6 | 203.66 [197.45, 212.08] |
| B1 (Bandit, 100k) | `uniform-random` | 32.6 [23.6, 39.1] | 30,662.6 | 1.84 [1.83, 1.84] |
| B1 (Bandit, 100k) | `constant-action` | 34.2 [32.6, 35.7] | 29,265.0 | 1.84 [1.84, 1.84] |
| B2 (Delayed-Cue, 200k) | *v2* | 927.5 [878.0, 1,272.0] | 1,079.2 | 4.67 [4.66, 4.70] |
| B2 (Delayed-Cue, 200k) | *cslu* | 503.7 [458.4, 521.1] | 1,985.5 | 4.51 [4.48, 4.55] |
| B2 (Delayed-Cue, 200k) | *v0* | 9,431.7 [8,507.7, 10,046.6] | 106.0 | 145.84 [142.47, 152.12] |
| B2 (Delayed-Cue, 200k) | `uniform-random` | 33.8 [31.9, 37.3] | 29,554.9 | 1.84 [1.83, 1.84] |
| B2 (Delayed-Cue, 200k) | `constant-action` | 34.2 [31.5, 35.8] | 29,268.3 | 1.84 [1.83, 1.84] |
| B3 (Corridor, 500k) | *v2* | 964.5 [944.7, 1,010.3] | 1,036.8 | 4.72 [4.69, 4.75] |
| B3 (Corridor, 500k) | *cslu* | 493.2 [404.6, 642.1] | 2,027.7 | 4.52 [4.50, 4.55] |
| B3 (Corridor, 500k) | *v0* | 8,792.0 [7,557.9, 11,573.3] | 113.7 | 171.90 [167.28, 176.84] |
| B3 (Corridor, 500k) | `uniform-random` | 33.7 [32.4, 35.0] | 29,676.5 | 1.84 [1.84, 1.84] |
| B3 (Corridor, 500k) | `constant-action` | 34.0 [32.5, 35.5] | 29,396.1 | 1.84 [1.83, 1.84] |
| B4 (Revisiting, 1M) | *v2* | 1,308.0 [1,102.8, 1,648.0] | 764.6 | 4.91 [4.89, 4.94] |
| B4 (Revisiting, 1M) | *cslu* | 435.1 [432.1, 451.2] | 2,298.5 | 4.59 [4.56, 4.62] |
| B4 (Revisiting, 1M) | *v0* | 11,360.3 [10,520.6, 13,799.6] | 88.0 | 203.49 [199.66, 214.25] |
| B4 (Revisiting, 1M) | `uniform-random` | 27.1 [19.9, 30.3] | 36,961.2 | 1.84 [1.83, 1.84] |
| B4 (Revisiting, 1M) | `constant-action` | 32.9 [28.2, 35.1] | 30,365.8 | 1.84 [1.83, 1.84] |

**B4 million-step stability checkpoints (25% / 50% / 75% / 100% of `1,000,000` unbroken steps, across-seed medians):**

| Comparator | RSS @ 25% (MiB) | RSS @ 50% (MiB) | RSS @ 75% (MiB) | RSS @ 100% (MiB) | Median `RSS_100 / RSS_25` | Step rate @ 25/50/75/100% (steps/s) |
|---|---:|---:|---:|---:|---:|---|
| *v2* | 4.89 | 4.89 | 4.89 | 4.89 | 1.0000 | 628.1 / 733.5 / 882.3 / 892.6 |
| *cslu* | 4.58 | 4.58 | 4.58 | 4.58 | 1.0000 | 2,304.3 / 2,296.0 / 2,292.8 / 2,294.1 |
| *v0* | 203.05 | 203.48 | 203.48 | 200.84 | 0.9999 | 89.6 / 85.8 / 87.3 / 86.6 |
| `uniform-random` | 1.83 | 1.83 | 1.83 | 1.83 | 1.0000 | 35,801.0 / 36,341.2 / 38,760.6 / 39,985.3 |
| `constant-action` | 1.83 | 1.83 | 1.83 | 1.83 | 1.0000 | 33,040.3 / 30,918.0 / 29,132.4 / 29,134.6 |

## Authorization, execution provenance, and integrity

Execution proceeded under [ADR-0013](../../adr/0013-radical-governance-simplification.md) (`owner_run_authorization: "refereed"`) after [PR #653](https://github.com/rbeauchamp/acorn/pull/653) passed `./scripts/gate.sh` and `16/16` hosted CI checks, received an unconditional Independent Adversarial Referee `"accept"` verdict ([comment #7828684817](https://github.com/rbeauchamp/acorn/pull/653#issuecomment-7828684817)), and merged onto `main` at commit `11d85c14e2c8f70210b1288c3b36f97cf8c863cb`. Before the first authorized run, all protocol preconditions passed on a clean, full-history off-repository clone of `11d85c14e2c8f70210b1288c3b36f97cf8c863cb` strictly outside `acorn/`: `git status --porcelain` was empty, `git rev-parse --is-shallow-repository` returned `false`, `git diff --quiet 42a2c6cc85650242f497f9ffd9116b6bb1447add HEAD -- lean packages scripts` exited `0`, `./scripts/gate.sh` passed completely (exit `0`), and `wire-agent` built cleanly from the off-repository clone before pinning outside the repository.

| Provenance item | Recorded value |
|---|---|
| Authorization record | `owner_run_authorization: "refereed"` ([ADR-0013](../../adr/0013-radical-governance-simplification.md), [PR #653](https://github.com/rbeauchamp/acorn/pull/653), [Referee accept](https://github.com/rbeauchamp/acorn/pull/653#issuecomment-7828684817)) |
| Evaluated commit (`PR #631` / `PR #638` / `PR #649`) | `42a2c6cc85650242f497f9ffd9116b6bb1447add` |
| Registering commit (`PR #653`) | `11d85c14e2c8f70210b1288c3b36f97cf8c863cb` |
| Lean toolchain (`lean/lean-toolchain`) | `leanprover/lean4:v4.36.0` |
| Execution host | `Apple M5 Max`, `18` cores, `128 GiB` RAM (`137438953472` bytes), `macOS 27.2.1 (26B131)` |
| Run window (UTC, `identity.txt` → `run-log.json`) | `2026-12-18T03:23:20Z` → `2026-12-18T15:01:48Z` |
| Compiled `wire-agent` SHA-256 | `4a2bec90a0672426d5c83c74d0fdfa033e2d83ff15224d174bab8d6319d96567` |
| Off-repo `suite-a-wire-host` SHA-256 | `4f7e1e01e6f0ecb2f5b8693af35511273b91e7ff894bc84a3c9dd81af2f574b4` |
| Off-repo `suite-b-wire-host` SHA-256 | `2c3cea717ed88537a3bcdd0fba86ef756619c8936411e8467c07512400b3be15` |
| Off-repo `off-repo-wire-peer` SHA-256 | `c097774393c7d8460ee847253d7ccf6b21a18649ab8d4e845a742c1ad0975473` |
| Off-repo `run_study.py` SHA-256 | `3c86f3bdc465af1a068aa2273ed46d06ae62a90bd562be4f2fa32658c1088a17` |
| Off-repo `analyze.py` SHA-256 | `d657e3d5aecc11866b4993c2c1151e2f0dddd04ed21e6e0efef43b4136463d20` |
| `docs/studies/v2-3-or1-cslu-band2-diagnostic/protocol.md` SHA-256 | `417d83aba0a622427bfb163c71102d189693337389f61aa4c4eca0a5f8f7b419` |
| Pre-run `study-manifest.json` SHA-256 | `03a0b58c689d617871b737aa672370ac337fee56d61d19999754be6978117742` |
| `docs/studies/v2-3-or1-cslu-band2-diagnostic/seeds.txt` SHA-256 | `6a48bd0716208330755f17531de191257238c6379110206405ebb5c7ecc5681d` |
| Unedited `identity.txt` SHA-256 | `094ec9b599663a7d4d6601b7af11dbcb74129e1aafb1518c1da76878af4dcc05` |
| Unedited `run-log.json` SHA-256 | `c6fcec2afb6ae8c78912786c0e0dee47cd50c7f79eb5bc74bccde29f8ad868d6` |
| Deterministic `analysis-r1.json` SHA-256 | `afbac427ad79da1e3b5a13ddce9a71e7bf74644fbc5a7d87a8bfe3a808ef22d3` |
| Committed [raw-manifest.sha256](raw-manifest.sha256) SHA-256 (`2,002` raw files) | `cdd5ecb58d98a1bdcec52d1a19d14ba4a87272626e20bfdfed4f9649a145f8cc` |

*(A content hash is a mutation detector, not formal correctness evidence; [study-manifest.json](study-manifest.json) was updated solely after analysis completed to record `status: "completed"`, results/raw-manifest references, and Matrix A / Matrix B / parity / joint dispositions while leaving all pre-registration contract fields—including `owner_run_authorization: "refereed"`, `"compute_budget"`, `"post_run_causal_autopsy"`, `"stage2_isolation"`, `acceptance_standing: "none"`, `protocol.md`, `seeds.txt`, and `docs/pareto-frontier.json`—byte-identical.)*

### Prior access and deviations

- **Prior access:** Zero Acorn agents (*v2*, *cslu*, or *v0*) and zero seeds from [seeds.txt](seeds.txt) were executed prior to [PR #653](https://github.com/rbeauchamp/acorn/pull/653) Referee acceptance and merge onto `main`. Pre-run off-repo driver self-checks verified a freshly emitted `216`-byte Lean-to-C99 `Acorn.Wire` v1.0 codec fixture (`"LEAN_C99_WIRE_FIXTURE_BYTE_EXACT_MATCH"`), SHA-256 and B2 cue-leak detector self-checks in both Suite A and Suite B hosts, analyzer math, `160`-seed disjointness, `V_proto`/`V_leak`/parity unit checks, and all `56` Joint Rule cells (`--check-math`), and synthetic seed `12345` (verified outside all `160` tracked seeds) paired exclusively with the experience-free `uniform-random` external peer.
- **Deviations:** **Zero trajectory, seed, comparator, or derived-check deviations.** All `500/500` runs exited with status `0` (`0` failed), reached no per-run deadline, experienced zero interrupted child processes and zero reruns, emitted zero `WireError` / `protocolError` closes, and passed every fail-closed [derived integrity check](protocol.md#stopping-rule-exclusions-failed-runs-and-derived-checks) (`V_proto = 0` across items 1–3: `HandshakeAck` protocol version `1.0`, exact `agentId` / `buildId`, strictly sequential `stepIndex`, legal actions within `available`, exact `SessionClose` normal reason and realized step counts, Suite A survive goals `0` and `11` at `200` and `800` steps; `V_leak = 0` across `17,455,990` B2 `pos >= 1` emitted percepts under item 4; frozen *v0* empirical B2 historical-chance anomaly audit `acc_J = 0.4601 < 0.60`; and `100/100` exact paired `(v2, cslu)` `"action_trace_sha256"`, reward, B2 T-junction, and Suite A CSV parity). Runs executed with `12` concurrent worker processes strictly outside `acorn/` logging directly to file; concurrency alters wall time only and changes no deterministic trajectory or reward. The full raw observation archive (`2,002` files, indexed by [raw-manifest.sha256](raw-manifest.sha256)) stays outside Git per [protocol.md](protocol.md#execution-preconditions-and-recordkeeping-strict-zero-run-lock--awaiting-referee-acceptance-and-merge).

## Canonical per-seed summary tables

All 20 seeds appear in the exact order of [seeds.txt](seeds.txt), generated programmatically from unedited per-seed wire telemetry summaries.

### Suite A — GridWorld repeated visits (per seed)

`5` reach-goal achievements occurred across all `800` reach attempts across the five comparators (row `#1`, seed `16944346139250445403` `uniform-random`: `reach_I = -2,952` (`1` reach hit); row `#3`, seed `9274432086017128004` `uniform-random`: `reach_I = -2,323` (`1` reach hit); row `#5`, seed `12067347757304038570` `uniform-random`: `reach_I = +1,756` (`1` reach hit); row `#8`, seed `14742933617951539520` `uniform-random`: `reach_I = -2,699` (`1` reach hit); row `#16`, seed `16474935046611648288` *v0*: `reach_I = -2,999` (`1` reach hit)); all other seeds and arms recorded `reach_I = 0`.

| # | Seed | *v2* rew (*I*) | *cslu* rew (*I*) | *v0* rew (*I*) | `uniform-random` rew (*I*) | `constant-action` rew | *v2* steps (us/step, MiB) | *cslu* steps (us/step, MiB) | Parity |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---|
| 1 | `16944346139250445403` | 24.0 (0) | 24.0 (0) | 23.0 (0) | 25.0 (-2952) | 8.0 | 88,280 (2,723.4, 4.98) | 88,280 (1,463.7, 4.72) | EXACT |
| 2 | `9179812913763830151` | 23.0 (0) | 23.0 (0) | 31.0 (0) | 23.0 (0) | 8.0 | 91,015 (2,715.6, 5.00) | 91,015 (1,457.5, 4.73) | EXACT |
| 3 | `9274432086017128004` | 26.0 (0) | 26.0 (0) | 21.0 (0) | 25.0 (-2323) | 8.0 | 82,018 (2,681.4, 4.98) | 82,018 (1,429.9, 4.75) | EXACT |
| 4 | `5046818931379606775` | 39.0 (0) | 39.0 (0) | 33.0 (0) | 24.0 (0) | 8.0 | 44,943 (2,639.6, 5.00) | 44,943 (1,393.3, 4.72) | EXACT |
| 5 | `12067347757304038570` | 29.0 (0) | 29.0 (0) | 34.0 (0) | 29.0 (1756) | 8.0 | 73,526 (2,903.5, 5.02) | 73,526 (1,457.3, 4.70) | EXACT |
| 6 | `3255185638788860783` | 37.0 (0) | 37.0 (0) | 24.0 (0) | 23.0 (0) | 8.0 | 51,970 (2,901.9, 4.97) | 51,970 (1,395.0, 4.70) | EXACT |
| 7 | `5330172521870506189` | 32.0 (0) | 32.0 (0) | 23.0 (0) | 25.0 (0) | 8.0 | 66,589 (2,953.2, 5.02) | 66,589 (1,418.1, 4.75) | EXACT |
| 8 | `14742933617951539520` | 34.0 (0) | 34.0 (0) | 33.0 (0) | 25.0 (-2699) | 8.0 | 58,169 (2,963.4, 5.02) | 58,169 (1,456.3, 4.72) | EXACT |
| 9 | `12437844032165685960` | 37.0 (0) | 37.0 (0) | 24.0 (0) | 24.0 (0) | 8.0 | 49,042 (3,016.8, 5.02) | 49,042 (1,461.5, 4.77) | EXACT |
| 10 | `7433174507394488581` | 31.0 (0) | 31.0 (0) | 33.0 (0) | 23.0 (0) | 8.0 | 69,932 (3,000.7, 4.98) | 69,932 (1,444.8, 4.72) | EXACT |
| 11 | `11130053256350225574` | 28.0 (0) | 28.0 (0) | 38.0 (0) | 24.0 (0) | 8.0 | 76,551 (2,987.8, 5.00) | 76,551 (1,433.6, 4.69) | EXACT |
| 12 | `7399367758112766332` | 29.0 (0) | 29.0 (0) | 25.0 (0) | 24.0 (0) | 8.0 | 74,371 (3,021.1, 5.00) | 74,371 (1,447.9, 4.73) | EXACT |
| 13 | `6297059149793953430` | 30.0 (0) | 30.0 (0) | 38.0 (0) | 33.0 (0) | 8.0 | 71,459 (3,018.0, 4.98) | 71,459 (1,448.3, 4.72) | EXACT |
| 14 | `10610452734524786080` | 40.0 (0) | 40.0 (0) | 19.0 (0) | 24.0 (0) | 8.0 | 42,180 (3,028.7, 5.02) | 42,180 (1,427.1, 4.70) | EXACT |
| 15 | `10181222909867256059` | 29.0 (0) | 29.0 (0) | 35.0 (0) | 22.0 (0) | 8.0 | 73,989 (2,999.2, 5.00) | 73,989 (1,408.9, 4.75) | EXACT |
| 16 | `16474935046611648288` | 28.0 (0) | 28.0 (0) | 30.0 (-2999) | 24.0 (0) | 8.0 | 76,020 (2,998.6, 5.02) | 76,020 (1,406.5, 4.70) | EXACT |
| 17 | `17024589408956273439` | 22.0 (0) | 22.0 (0) | 21.0 (0) | 24.0 (0) | 8.0 | 94,014 (2,948.0, 5.00) | 94,014 (1,386.2, 4.72) | EXACT |
| 18 | `3263661396554809458` | 38.0 (0) | 38.0 (0) | 34.0 (0) | 24.0 (0) | 8.0 | 48,771 (3,062.5, 5.00) | 48,771 (1,479.8, 4.72) | EXACT |
| 19 | `3627265315264759124` | 28.0 (0) | 28.0 (0) | 23.0 (0) | 24.0 (0) | 8.0 | 78,124 (2,962.5, 5.03) | 78,124 (1,411.9, 4.73) | EXACT |
| 20 | `4864832261377427391` | 33.0 (0) | 33.0 (0) | 40.0 (0) | 20.0 (0) | 8.0 | 62,027 (2,993.0, 5.02) | 62,027 (1,424.7, 4.70) | EXACT |

### Suite B1 — Drifting contextual bandit, 100,000 steps (per seed)

| # | Seed | *v2* rew | *cslu* rew | *v0* rew | `uniform-random` rew | `constant-action` rew | *v2* `τ_half` / `Δ_plast` / `ρ_plast` | `γ_ret` | Parity |
|---:|---|---:|---:|---:|---:|---:|---|---:|---|
| 1 | `16944346139250445403` | 68,251.0 | 68,251.0 | 18,384.0 | 16,455.0 | 16,337.0 | 755 / +0.10800 / 1.26 | 1.0000 | EXACT |
| 2 | `9179812913763830151` | 64,815.0 | 64,815.0 | 18,872.0 | 16,437.0 | 16,500.0 | 854 / +0.12496 / 1.33 | 1.0000 | EXACT |
| 3 | `9274432086017128004` | 65,722.0 | 65,722.0 | 17,373.0 | 16,266.0 | 16,349.0 | 655 / +0.18352 / 1.49 | 1.0000 | EXACT |
| 4 | `5046818931379606775` | 68,804.0 | 68,804.0 | 18,411.0 | 16,094.0 | 16,347.0 | 629 / +0.05424 / 1.12 | 1.0000 | EXACT |
| 5 | `12067347757304038570` | 65,113.0 | 65,113.0 | 18,185.0 | 16,331.0 | 16,463.0 | 674 / +0.21620 / 1.62 | 1.0000 | EXACT |
| 6 | `3255185638788860783` | 61,185.0 | 61,185.0 | 18,233.0 | 16,252.0 | 16,287.0 | 723 / +0.03316 / 1.07 | 1.0000 | EXACT |
| 7 | `5330172521870506189` | 67,841.0 | 67,841.0 | 17,145.0 | 16,314.0 | 16,233.0 | 768 / +0.05252 / 1.12 | 1.0000 | EXACT |
| 8 | `14742933617951539520` | 64,002.0 | 64,002.0 | 17,906.0 | 16,417.0 | 16,174.0 | 804 / +0.09820 / 1.26 | 1.0000 | EXACT |
| 9 | `12437844032165685960` | 64,169.0 | 64,169.0 | 18,898.0 | 16,138.0 | 16,260.0 | 771 / +0.10660 / 1.28 | 1.0000 | EXACT |
| 10 | `7433174507394488581` | 70,117.0 | 70,117.0 | 18,667.0 | 16,060.0 | 16,132.0 | 652 / +0.15388 / 1.37 | 1.0000 | EXACT |
| 11 | `11130053256350225574` | 71,181.0 | 71,181.0 | 19,120.0 | 16,179.0 | 16,311.0 | 510 / +0.19516 / 1.48 | 1.0000 | EXACT |
| 12 | `7399367758112766332` | 68,141.0 | 68,141.0 | 17,545.0 | 16,336.0 | 16,095.0 | 680 / +0.09068 / 1.20 | 1.0000 | EXACT |
| 13 | `6297059149793953430` | 65,474.0 | 65,474.0 | 18,969.0 | 16,136.0 | 16,071.0 | 866 / +0.14252 / 1.36 | 1.0000 | EXACT |
| 14 | `10610452734524786080` | 67,993.0 | 67,993.0 | 18,815.0 | 16,391.0 | 16,292.0 | 782 / +0.19972 / 1.53 | 1.0000 | EXACT |
| 15 | `10181222909867256059` | 65,150.0 | 65,150.0 | 19,747.0 | 16,119.0 | 16,076.0 | 728 / +0.25336 / 1.77 | 1.0000 | EXACT |
| 16 | `16474935046611648288` | 63,427.0 | 63,427.0 | 19,619.0 | 16,067.0 | 16,262.0 | 841 / +0.10332 / 1.25 | 1.0000 | EXACT |
| 17 | `17024589408956273439` | 63,623.0 | 63,623.0 | 17,485.0 | 16,242.0 | 16,175.0 | 707 / +0.19748 / 1.59 | 1.0000 | EXACT |
| 18 | `3263661396554809458` | 73,210.0 | 73,210.0 | 18,238.0 | 16,164.0 | 16,027.0 | 580 / +0.11796 / 1.25 | 1.0000 | EXACT |
| 19 | `3627265315264759124` | 64,714.0 | 64,714.0 | 19,295.0 | 16,169.0 | 16,236.0 | 721 / -0.04500 / 0.91 | 1.0000 | EXACT |
| 20 | `4864832261377427391` | 65,753.0 | 65,753.0 | 18,317.0 | 16,406.0 | 16,362.0 | 620 / +0.14016 / 1.34 | 1.0000 | EXACT |

### Suite B2 — Delayed-cue partial-observability stream, 200,000 steps (per seed)

| # | Seed | *v2* rew | *cslu* rew | *v0* rew | `uniform-random` rew | `constant-action` rew | *v2* acc_J (D4/D8/D12) | *v0* acc_J | *v2* `ρ_plast` | Parity |
|---:|---|---:|---:|---:|---:|---:|---|---:|---:|---|
| 1 | `16944346139250445403` | 19,693.72 | 19,693.72 | 7,636.16 | -479.82 | -446.48 | 0.8959 (0.881/0.925/0.885) | 0.4611 | 1.21 | EXACT |
| 2 | `9179812913763830151` | 20,320.92 | 20,320.92 | 7,888.70 | -420.24 | -520.48 | 0.9174 (0.916/0.926/0.899) | 0.4503 | 1.15 | EXACT |
| 3 | `9274432086017128004` | 20,485.58 | 20,485.58 | 7,529.54 | -352.26 | -456.48 | 0.9266 (0.920/0.941/0.915) | 0.4491 | 1.09 | EXACT |
| 4 | `5046818931379606775` | 19,681.68 | 19,681.68 | 8,544.76 | -399.62 | -514.48 | 0.8916 (0.886/0.929/0.808) | 0.4592 | 1.20 | EXACT |
| 5 | `12067347757304038570` | 19,655.18 | 19,655.18 | 8,982.28 | -475.40 | -456.48 | 0.8926 (0.877/0.920/0.887) | 0.4703 | 1.22 | EXACT |
| 6 | `3255185638788860783` | 19,709.20 | 19,709.20 | 7,703.24 | -493.62 | -488.48 | 0.8946 (0.884/0.910/0.898) | 0.4561 | 1.26 | EXACT |
| 7 | `5330172521870506189` | 20,404.44 | 20,404.44 | 8,717.18 | -403.70 | -509.48 | 0.9194 (0.911/0.936/0.913) | 0.4682 | 1.12 | EXACT |
| 8 | `14742933617951539520` | 20,313.18 | 20,313.18 | 8,345.00 | -390.40 | -528.48 | 0.9180 (0.908/0.935/0.916) | 0.4546 | 1.14 | EXACT |
| 9 | `12437844032165685960` | 20,429.90 | 20,429.90 | 8,208.68 | -488.50 | -525.48 | 0.9239 (0.918/0.939/0.912) | 0.4693 | 1.16 | EXACT |
| 10 | `7433174507394488581` | 19,809.82 | 19,809.82 | 8,143.22 | -469.72 | -526.48 | 0.9006 (0.890/0.917/0.903) | 0.4556 | 1.21 | EXACT |
| 11 | `11130053256350225574` | 19,767.60 | 19,767.60 | 8,578.04 | -515.12 | -487.48 | 0.8954 (0.870/0.933/0.909) | 0.4693 | 1.27 | EXACT |
| 12 | `7399367758112766332` | 20,332.86 | 20,332.86 | 7,577.76 | -424.14 | -422.48 | 0.9197 (0.908/0.938/0.922) | 0.4520 | 1.18 | EXACT |
| 13 | `6297059149793953430` | 19,741.46 | 19,741.46 | 8,078.12 | -427.24 | -555.48 | 0.8976 (0.895/0.908/0.879) | 0.4381 | 1.16 | EXACT |
| 14 | `10610452734524786080` | 19,990.84 | 19,990.84 | 8,452.56 | -467.96 | -460.48 | 0.9063 (0.891/0.928/0.915) | 0.4683 | 1.26 | EXACT |
| 15 | `10181222909867256059` | 19,702.48 | 19,702.48 | 8,332.68 | -408.10 | -532.48 | 0.8951 (0.878/0.921/0.904) | 0.4754 | 1.15 | EXACT |
| 16 | `16474935046611648288` | 20,402.44 | 20,402.44 | 8,343.12 | -410.02 | -460.48 | 0.9208 (0.912/0.934/0.924) | 0.4675 | 1.16 | EXACT |
| 17 | `17024589408956273439` | 20,530.30 | 20,530.30 | 8,626.88 | -344.18 | -501.48 | 0.9271 (0.922/0.937/0.922) | 0.4576 | 1.18 | EXACT |
| 18 | `3263661396554809458` | 18,686.90 | 18,686.90 | 7,692.96 | -443.60 | -500.48 | 0.8766 (0.860/0.912/0.851) | 0.4560 | 1.36 | EXACT |
| 19 | `3627265315264759124` | 19,863.72 | 19,863.72 | 8,698.36 | -491.82 | -487.48 | 0.8999 (0.897/0.916/0.867) | 0.4615 | 1.13 | EXACT |
| 20 | `4864832261377427391` | 20,175.46 | 20,175.46 | 8,493.00 | -406.02 | -452.48 | 0.9127 (0.894/0.940/0.922) | 0.4734 | 1.25 | EXACT |

### Suite B3 — Non-stationary corridor options, 500,000 steps (per seed)

| # | Seed | *v2* rew | *cslu* rew | *v0* rew | `uniform-random` rew | `constant-action` rew | *v2* `τ_half` / `Δ_plast` | Parity |
|---:|---|---:|---:|---:|---:|---:|---|---|
| 1 | `16944346139250445403` | 22.0 | 22.0 | 44.0 | 242.0 | 0.0 | 25,000 / -0.000112 | EXACT |
| 2 | `9179812913763830151` | 14.0 | 14.0 | 24.0 | 223.0 | 0.0 | 25,000 / -0.000016 | EXACT |
| 3 | `9274432086017128004` | 16.0 | 16.0 | 18.0 | 237.0 | 0.0 | 25,000 / -0.000088 | EXACT |
| 4 | `5046818931379606775` | 26.0 | 26.0 | 7.0 | 254.0 | 0.0 | 25,000 / -0.000112 | EXACT |
| 5 | `12067347757304038570` | 10.0 | 10.0 | 56.0 | 251.0 | 0.0 | 25,000 / +0.000056 | EXACT |
| 6 | `3255185638788860783` | 9.0 | 9.0 | 44.0 | 242.0 | 0.0 | 25,000 / -0.000128 | EXACT |
| 7 | `5330172521870506189` | 12.0 | 12.0 | 38.0 | 228.0 | 0.0 | 25,000 / -0.000104 | EXACT |
| 8 | `14742933617951539520` | 25.0 | 25.0 | 74.0 | 251.0 | 0.0 | 25,000 / -0.000064 | EXACT |
| 9 | `12437844032165685960` | 13.0 | 13.0 | 44.0 | 241.0 | 0.0 | 25,000 / -0.000080 | EXACT |
| 10 | `7433174507394488581` | 12.0 | 12.0 | 15.0 | 211.0 | 0.0 | 25,000 / +0.000040 | EXACT |
| 11 | `11130053256350225574` | 11.0 | 11.0 | 50.0 | 256.0 | 0.0 | 25,000 / -0.000080 | EXACT |
| 12 | `7399367758112766332` | 30.0 | 30.0 | 32.0 | 224.0 | 0.0 | 25,000 / -0.000104 | EXACT |
| 13 | `6297059149793953430` | 24.0 | 24.0 | 38.0 | 229.0 | 0.0 | 25,000 / +0.000048 | EXACT |
| 14 | `10610452734524786080` | 14.0 | 14.0 | 33.0 | 240.0 | 0.0 | 25,000 / -0.000048 | EXACT |
| 15 | `10181222909867256059` | 18.0 | 18.0 | 41.0 | 238.0 | 0.0 | 25,000 / -0.000032 | EXACT |
| 16 | `16474935046611648288` | 22.0 | 22.0 | 44.0 | 244.0 | 0.0 | 25,000 / -0.000112 | EXACT |
| 17 | `17024589408956273439` | 19.0 | 19.0 | 33.0 | 227.0 | 0.0 | 25,000 / -0.000032 | EXACT |
| 18 | `3263661396554809458` | 17.0 | 17.0 | 51.0 | 235.0 | 0.0 | 25,000 / -0.000104 | EXACT |
| 19 | `3627265315264759124` | 12.0 | 12.0 | 47.0 | 233.0 | 0.0 | 25,000 / -0.000024 | EXACT |
| 20 | `4864832261377427391` | 12.0 | 12.0 | 34.0 | 230.0 | 0.0 | 25,000 / -0.000096 | EXACT |

### Suite B4 — Capacity-limited revisiting world, 1,000,000 steps (per seed)

| # | Seed | *v2* full (V3) | *cslu* full (V3) | *v0* full (V3) | `uniform-random` full (V3) | `constant-action` | *v2* `τ_half` / `ρ_plast` | `γ_ret` | Parity |
|---:|---|---:|---:|---:|---:|---:|---|---:|---|
| 1 | `16944346139250445403` | 444,484 (111,983) | 444,484 (111,983) | 225,008 (64,968) | 13,791 (3,448) | 0 | 286 / 1.01 | 1.0000 | EXACT |
| 2 | `9179812913763830151` | 449,055 (113,020) | 449,055 (113,020) | 222,604 (50,748) | 13,931 (3,527) | 0 | 271 / 1.01 | 1.0000 | EXACT |
| 3 | `9274432086017128004` | 443,128 (109,092) | 443,128 (109,092) | 253,989 (62,480) | 13,955 (3,575) | 0 | 255 / 0.97 | 1.0000 | EXACT |
| 4 | `5046818931379606775` | 444,185 (111,365) | 444,185 (111,365) | 231,597 (54,633) | 13,817 (3,474) | 0 | 286 / 1.02 | 1.0000 | EXACT |
| 5 | `12067347757304038570` | 447,026 (112,142) | 447,026 (112,142) | 207,534 (36,307) | 13,915 (3,401) | 0 | 250 / 1.01 | 1.0000 | EXACT |
| 6 | `3255185638788860783` | 445,071 (112,025) | 445,071 (112,025) | 164,392 (4,971) | 13,900 (3,502) | 0 | 266 / 1.03 | 1.0000 | EXACT |
| 7 | `5330172521870506189` | 439,700 (112,524) | 439,700 (112,524) | 235,847 (56,420) | 13,948 (3,529) | 0 | 277 / 1.02 | 1.0000 | EXACT |
| 8 | `14742933617951539520` | 449,198 (113,666) | 449,198 (113,666) | 248,588 (64,106) | 14,015 (3,489) | 0 | 255 / 1.01 | 1.0000 | EXACT |
| 9 | `12437844032165685960` | 449,293 (112,241) | 449,293 (112,241) | 263,584 (62,616) | 13,823 (3,388) | 0 | 250 / 0.99 | 1.0000 | EXACT |
| 10 | `7433174507394488581` | 442,701 (112,277) | 442,701 (112,277) | 201,092 (34,820) | 13,848 (3,448) | 0 | 269 / 1.05 | 1.0000 | EXACT |
| 11 | `11130053256350225574` | 445,352 (112,202) | 445,352 (112,202) | 238,490 (56,760) | 13,794 (3,414) | 0 | 272 / 1.01 | 1.0000 | EXACT |
| 12 | `7399367758112766332` | 445,380 (113,472) | 445,380 (113,472) | 224,496 (53,411) | 13,923 (3,407) | 0 | 253 / 1.03 | 1.0000 | EXACT |
| 13 | `6297059149793953430` | 452,990 (113,842) | 452,990 (113,842) | 200,885 (45,321) | 13,719 (3,526) | 0 | 250 / 1.02 | 1.0000 | EXACT |
| 14 | `10610452734524786080` | 446,627 (112,881) | 446,627 (112,881) | 241,537 (58,890) | 14,076 (3,566) | 0 | 250 / 1.02 | 1.0000 | EXACT |
| 15 | `10181222909867256059` | 439,223 (110,371) | 439,223 (110,371) | 254,948 (52,588) | 14,171 (3,560) | 0 | 269 / 1.01 | 1.0000 | EXACT |
| 16 | `16474935046611648288` | 450,424 (113,387) | 450,424 (113,387) | 292,793 (85,659) | 14,011 (3,480) | 0 | 250 / 1.02 | 1.0000 | EXACT |
| 17 | `17024589408956273439` | 446,703 (111,201) | 446,703 (111,201) | 211,291 (66,409) | 13,952 (3,404) | 0 | 266 / 1.00 | 1.0000 | EXACT |
| 18 | `3263661396554809458` | 446,641 (112,028) | 446,641 (112,028) | 199,390 (42,699) | 13,673 (3,411) | 0 | 258 / 1.02 | 1.0000 | EXACT |
| 19 | `3627265315264759124` | 441,523 (109,584) | 441,523 (109,584) | 292,625 (71,243) | 13,729 (3,352) | 0 | 273 / 0.99 | 1.0000 | EXACT |
| 20 | `4864832261377427391` | 446,189 (111,722) | 446,189 (111,722) | 257,677 (66,126) | 13,800 (3,451) | 0 | 270 / 1.00 | 1.0000 | EXACT |
