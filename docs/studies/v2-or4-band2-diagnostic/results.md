# Band-2 comparative diagnostic results for upgraded acorn-agent v2.2 (OR-4 R2-A2-Cap integration)

## Plain-English overview

Mathematical proofs already showed that wiring Acorn's self-scaling continual learner directly into the second-generation whole-agent architecture preserved every safety, memory, and per-step work bound—and guaranteed that the upgraded whole agent chooses the exact same sequence of actions as the standalone continual learner on every legal experience stream. What proofs alone could not establish was whether the compiled program keeps adapting cleanly out of sample on twenty brand-new seeds, how fast and memory-stable it runs while simultaneously executing its live recurrent and planning seams across one-million-step sessions, whether zero divergence holds across tens of millions of compiled wire steps in practice, and whether it confirms the expected pre-memory baseline before testing recurrent memory in the next diagnostic cycle. That division of labor anchors [Acorn's mission](../../../MISSION.md) and Rich Sutton's *Big World Hypothesis*, *one continuous experience stream*, *Options and Knowledge* architecture, and *Alberta Plan for Artificial Intelligence Research*: formal proofs remain the sole correctness gate, quiet outside-the-repository diagnostics measure compiled learning behavior with zero approval standing, and sealed evaluation worlds stay completely untouched.

All **500 pre-registered runs**—five learners across five continual-learning courses on twenty brand-new, never-before-used seeds, totaling 188,283,622 unbroken wire steps—completed cleanly in 8.50 hours (136.02 core-hours, well inside the fourteen-hour wall-clock and one-hundred-sixty core-hour ceilings) with zero crashes, zero timeouts, and zero protocol violations. The diagnostic answered all four pre-registered questions cleanly:

1. **Exact bit-for-bit compiled parity held across all one hundred paired runs:** Across every one of the 37,332,978 paired decision steps spanning twenty seeds and all five courses, the compiled upgraded whole agent emitted the exact same action on every single step and earned the exact same reward (zero total reward difference, zero block difference, and one hundred out of one hundred identical action-trace hashes) as the standalone continual learner—confirming zero native compilation, snapshot conversion, or wire transport drift.

2. **Upgraded whole-agent adaptability cleared the primary gate across all twenty fresh seeds:** Sweeping every experience-free rival and the frozen original baseline twenty to zero on changing choices, hallway traversal, and the million-step fifty-world revisiting course, the upgraded whole agent stayed adaptable rather than slowing down across shifting regimes and flat across all four visits of the million-step course—replacing the earlier prototype's plasticity failure.

3. **Live recurrent and planning seams stayed fast and completely memory-flat across a million steps:** Running the live recurrent and planning components alongside the continual learner stayed far inside the fifty-millisecond step budget (under 1.93 milliseconds per step across every course, roughly 1.5 to 4.8 times the standalone learner's step time and still 12.4 to 20.7 times faster than the frozen original baseline) while holding resident memory completely flat near 4.6 megabytes across a full million steps with zero memory growth.

4. **Expected pre-memory, perception, and planning boundaries stayed honest and unchanged:** Because the live recurrent and planning seams do not yet feed action selection, the upgraded whole agent again guessed at exact fifty-fifty chance once a hallway clue vanished several steps before a turn—confirming zero data leakage and locking the exact pre-memory baseline needed for the upcoming recurrent-memory diagnostic cycle. Likewise, spatial reach transfer in the large grid world and multi-step landmark navigation in the shifting corridor rooms remain honestly open for future representation, option, and planning work.

Under the pre-registered decision rules, clearing the primary adaptability, runtime, and compiled-parity gates closes the first autonomous diagnostic cycle cleanly and establishes the upgraded whole agent as the validated pre-memory baseline for the second cycle—while carrying zero formal acceptance standing and triggering zero direct code changes inside the repository.

---

**Study identity and evidentiary standing:**

- **Protocol:** [protocol.md](protocol.md) (`Protocol revision 1`, immutable after pre-registration).
- **Manifest:** [study-manifest.json](study-manifest.json) (`status: "completed"`, `band: "band2_diagnostic"`, `acceptance_standing: "none"`, `owner_run_authorization: "standing_refereed_adr0011"` via [PR #620](https://github.com/rbeauchamp/acorn/pull/620), [Referee accept](https://github.com/rbeauchamp/acorn/pull/620#issuecomment-7670367674), and [issue #606 delegation Item 3](https://github.com/rbeauchamp/acorn/issues/606#issuecomment-7664266763)).
- **Seed list:** [seeds.txt](seeds.txt) (`20` brand-new deterministic SHA-256-derived seeds strictly disjoint from all `100` seeds across the five prior tracked studies; zero redraws, zero exclusions).
- **Raw archive manifest:** [raw-manifest.sha256](raw-manifest.sha256) (`2,002` unedited raw observation files; SHA-256 `b3da8c457fa6bee1799ff3b0ed263a04c37beaf47d1e9e0acf2ed7f81a0b788d`).
- **Immutable evaluated commit:** `28d66db71c1e6df65fb10507d56b654562e4b074` (landing PR [#615](https://github.com/rbeauchamp/acorn/pull/615); verified byte-identical `lean/`, `packages/`, and `scripts/` to registering commit `c8e0157ead106d90c2e9746309bf8c8b367c8868`, PR [#620](https://github.com/rbeauchamp/acorn/pull/620)).
- **Compiled parity audit (*v2.2* vs. *r2a2cap*):** **PASSED** (`100/100` exact pairs matched across `37,332,978` paired decision steps; `max |R_v2 - R_r2a2cap| = 0.000000`; Suite A step/CSV mismatches: `0`; `"action_trace_sha256"` mismatches: `0`).
- **Matrix A (upgraded *v2.2*, primary subject) verdict:** **`OR4-PLASTICITY-CLEARED`** (secondary flags: `EXPECTED-MEMORY-ABSENT`, `FALSIFIED-ENCODER`, `FALSIFIED-MULTI-STEP-CONTROL`).
- **Matrix B (standalone *r2a2cap*, parity control) verdict:** **`OR4-PLASTICITY-CLEARED`** (secondary flags: `EXPECTED-MEMORY-ABSENT`, `FALSIFIED-ENCODER`, `FALSIFIED-MULTI-STEP-CONTROL`).
- **Joint comparative disposition:** **`Rule 2 (Cycle 1/2 clearance — #464 OR-4 empirically grounded, validated pre-OR-1 baseline ready for Band-2 Cycle 2/2)`**.

## Pre-registered triage verdicts and joint disposition

### Matrix A — Primary subject (upgraded *v2.2*, `wire-agent --agent v2`)

Matrix A evaluates eight strictly total, mutually exclusive rules top-to-bottom (`(1) FALSIFIED-RUNTIME` → `(2) FALSIFIED-PARITY-AUDIT` → `(3) UNEXPECTED-MEMORY-LEAK-AUDIT` → `(4) FALSIFIED-OR4-PLASTICITY` → `(5) FALSIFIED-FEEDFORWARD-CORRIDOR` → `(6) FALSIFIED-CAPACITY-EXPLORATION` → `(7) ALL-SUITE-DIAGNOSTIC-CLEARED` → `(8) OR4-PLASTICITY-CLEARED`), while recording every triggered predicate and secondary diagnostic/structural-control flag verbatim.

| Precedence & rule (upgraded *v2.2*) | Verdict / flag | Status | Observed values vs. pre-registered threshold | Implicated *v2.2* boundary / subsystem | Triage disposition |
|---:|---|---|---|---|---|
| 1 | `FALSIFIED-RUNTIME` | **PASSED** | Max median *v2.2* latency `1.93 ms/step <= 50 ms/step` (range `0.55`–`1.93 ms/step`); B4 median `RSS_100 / RSS_25 = 1.0000 <= 2.0` (`4.39 MiB` flat across all 20 seeds, max ratio `1.0000`); `M_v2 = 0`, `M_r2a2cap = 0`, other `M_c = 0` | Compiled `Acorn.V2.Agent.v2WireFactory` (`R2A2CapSnapshot` + `DiagonalRtu` + `SmdpOptionPlanner` live seams) | Flat `4.19`–`4.56 MiB` RSS and `519.3`–`1,828.6 steps/s` with live RTU+SMDP seams |
| 2 | `FALSIFIED-PARITY-AUDIT` | **PASSED** | `100/100` paired `(v2, r2a2cap)` runs matched bit-for-bit across `37,332,978` paired decision steps (`max abs(R_v2 - R_r2a2cap) = 0.000000`, `max block diff = 0.000000`, Suite A step/CSV mismatches `0`, `"action_trace_sha256"` mismatches `0`) | Compiled `wire-agent` lowering, `R2A2CapSnapshot`, and wire transport | Empirically confirms `v2WireFactory_trace_eq_r2a2Cap` with zero compiled drift |
| 3 | `UNEXPECTED-MEMORY-LEAK-AUDIT` | **PASSED** | B2 median `acc_J = 0.4782 < 0.60` (turn-only `0.5000`, flat across `D = 4/8/12`: `0.4716` / `0.4878` / `0.4834`) | Wire driver / B2 stream generator | Zero cue leakage; structurally feedforward action seam confirmed |
| 4 | `FALSIFIED-OR4-PLASTICITY` | **PASSED** | B1 mean *R*_cum `65,491.95` (`0.6549`/step): vs. `uniform-random` `20–0–0` (`+49,249.85`), vs. `constant-action` `20–0–0` (`+49,243.65`), vs. *v0* `20–0–0` (`+46,773.20`, `L_v0 = 0 < 15`); `ρ_plast = 1.6766 (20/20)`; `τ_half = 630.0 < 3,500` | Integrated `AcornPrimitives.R2A2Cap` inside `acorn-agent-v2` (PR [#615](https://github.com/rbeauchamp/acorn/pull/615)) | Replaces historical *v2.0* `FALSIFIED-PLASTICITY` on `#464` out of sample |
| 5 | `FALSIFIED-FEEDFORWARD-CORRIDOR` | **PASSED** | B2 mean *R*_cum `10,556.11`: vs. `uniform-random` `20–0` (`+11,007.35`), vs. `constant-action` `20–0` (`+11,044.34`), vs. *v0* `20–0` (`+2,706.33`); `τ_half = 250.0`, `ρ_plast = 1.1288 (20/20)` | 1-step SARSA corridor traversal under distractors | Near-ceiling feedforward corridor progress confirmed |
| 6 | `FALSIFIED-CAPACITY-EXPLORATION` | **PASSED** | B4 full-stream *R*_cum `436,828.50` (`0.4368`/step): vs. `uniform-random` `20–0` (`+422,907.90`), vs. `constant-action` `20–0`, vs. *v0* `20–0` (`+217,114.65`); Visit 3 vs. random `20–0` (`+104,407.30`); `ρ_plast = 0.9756 (20/20)`; `τ_half = 332.0 < 3,500` | Sparse bank + self-scaling capped step sizes + G&T over `50`-regime revisits | Flat million-step retention across Visits 0–3 confirmed |
| 7 | `ALL-SUITE-DIAGNOSTIC-CLEARED` | **NOT MET** | Rules (1)–(6) all passed; secondary flags `FALSIFIED-ENCODER`=TRIGGERED, `FALSIFIED-MULTI-STEP-CONTROL`=TRIGGERED | High-token hashed encoder (Suite A) & decoupled `SmdpOptionPlanner` (B3) | Partitioned into Rule 8 (`OR4-PLASTICITY-CLEARED`) |
| 8 | `OR4-PLASTICITY-CLEARED` | **ASSIGNED (PRIMARY)** | Rules (1)–(6) all PASSED with secondary flags `EXPECTED-MEMORY-ABSENT`, `FALSIFIED-ENCODER`, `FALSIFIED-MULTI-STEP-CONTROL` | Core OR-4 plasticity, B2 corridor progress, B4 retention, runtime, and exact compiled parity | Clears Band-2 Cycle `1/2` (Joint Rule 2) and locks validated pre-OR-1 baseline for Cycle `2/2` |
| Sec. 1 | `EXPECTED-MEMORY-ABSENT` | **RECORDED (structural control)** | Rules (1)–(3) passed and B2 median `acc_J = 0.4782 < 0.60` (descriptive `acc_J(12) = 0.4834`) | Explicit structural boundary: `v2Step_action_seam_invariant` keeps `DiagonalRtu` out of action choice | Locks empirical pre-OR-1 baseline ahead of Band-2 Cycle `2/2` (`--agent cslu` vs. upgraded `--agent v2` on [#17](https://github.com/rbeauchamp/acorn/issues/17)) |
| Sec. 2 | `FALSIFIED-ENCODER` | **TRIGGERED (secondary)** | Suite A primary reach *I*: vs. `uniform-random` `0/0/20`, vs. `constant-action` `0/0/20`, vs. *v0* `0/0/20` (`mean reach_I = 0.00`); secondary total reward `31.80` | Fixed `32`-bucket hashed token projection (`encodeObsCosted`) | High-token spatial representation remains open under **OR-2** ([#18](https://github.com/rbeauchamp/acorn/issues/18)) |
| Sec. 3 | `FALSIFIED-MULTI-STEP-CONTROL` | **TRIGGERED (secondary)** | B3 mean `10.20` vs. `uniform-random` `237.00` (`0–20`), vs. *v0* `40.10` (`0–19`); `τ_half = 25,000.0`; `ρ_plast = undefined (no early learning) (0/20)` | Explicit structural boundary: live `SmdpOptionPlanner` backups do not yet feed action choice | Multi-step landmark navigation remains open under **OR-2** ([#18](https://github.com/rbeauchamp/acorn/issues/18)) and **OR-3** ([#15](https://github.com/rbeauchamp/acorn/issues/15)) |

### Matrix B — Parity control subject (standalone *r2a2cap*, `wire-agent --agent r2a2cap`)

Standalone *r2a2cap* evaluated under the exact 7-rule Matrix A of [r2a2cap-or4-band2-diagnostic](../r2a2cap-or4-band2-diagnostic/protocol.md#matrix-a--primary-candidate-subject-r2a2cap-or-4) against experience-free baselines and frozen *v0* received primary verdict **`OR4-PLASTICITY-CLEARED`** (secondary flags: `EXPECTED-MEMORY-ABSENT`, `FALSIFIED-ENCODER`, `FALSIFIED-MULTI-STEP-CONTROL`; max median latency `1.31 ms/step`, B4 `RSS_100 / RSS_25 = 1.0000`, B1 mean `65,491.95`, B2 mean `10,556.11` with `acc_J = 0.4782`, B3 mean `10.20`, B4 mean `436,828.50`). Every trajectory and reward matched upgraded *v2.2* identically (`100/100` exact pairs).

### Compiled parity audit (*v2.2* vs. *r2a2cap*) and live-seam overhead

Each live-seam overhead column reports the paired per-seed mean alongside its descriptive 10,000-resample percentile bootstrap 95% CI over that paired per-seed mean (mean of per-seed `us_v2 / us_r2a2cap`, mean of per-seed `us_v2 − us_r2a2cap`, and mean of per-seed `RSS_v2 − RSS_r2a2cap` across the 20 paired seeds, deterministic from `analysis-r1.json`), with the across-seed median in parentheses.

| Suite | Valid pairs | Matched pairs | Max `abs(R_v2 - R_r2a2cap)` | Mean latency ratio (`v2 / r2a2cap`) [mean boot 95% CI] (med) | Mean `Δus/step` (`v2 − r2a2cap`) [mean boot 95% CI] (med) | Mean `ΔRSS` MiB (`v2 − r2a2cap`) [mean boot 95% CI] (med) |
|---|---:|---:|---:|---|---|---|
| Suite A (GridWorld) | 20/20 | 20/20 | 0.000000 | 1.47× [1.46×, 1.48×] (1.47×) | +615.9 [+607.1, +624.7] (+614.1) | +0.20 [+0.19, +0.21] (+0.20) |
| B1 (Bandit, 100k) | 20/20 | 20/20 | 0.000000 | 3.30× [3.20×, 3.39×] (3.34×) | +527.5 [+519.1, +535.5] (+535.1) | +0.26 [+0.25, +0.27] (+0.27) |
| B2 (Delayed-Cue, 200k) | 20/20 | 20/20 | 0.000000 | 2.81× [2.72×, 2.89×] (2.88×) | +351.2 [+343.6, +357.3] (+357.4) | +0.13 [+0.13, +0.14] (+0.13) |
| B3 (Corridor, 500k) | 20/20 | 20/20 | 0.000000 | 3.58× [3.42×, 3.78×] (3.40×) | +500.9 [+468.7, +538.9] (+465.3) | +0.20 [+0.19, +0.21] (+0.20) |
| B4 (Revisiting, 1M) | 20/20 | 20/20 | 0.000000 | 4.82× [4.71×, 4.95×] (4.77×) | +777.2 [+753.3, +802.0] (+767.9) | +0.25 [+0.24, +0.26] (+0.25) |

### Joint comparative disposition and evidentiary boundaries

- **Joint disposition:** **`Rule 2 (Cycle 1/2 clearance — #464 OR-4 empirically grounded, validated pre-OR-1 baseline ready for Band-2 Cycle 2/2)`**.
- **What this study establishes:** At immutable commit `28d66db71c1e6df65fb10507d56b654562e4b074` (PR [#615](https://github.com/rbeauchamp/acorn/pull/615)), compiled `wire-agent --agent v2` (`v2.2-or4-r2a2cap`) executes with exact zero-divergence parity against standalone `wire-agent --agent r2a2cap` across `100/100` paired suite-seed runs (`37,332,978` paired decision steps, `0` `"action_trace_sha256"` mismatches, `0` reward or Suite A step/CSV mismatches), holds peak RSS flat at `4.19`–`4.56 MiB` (`RSS_100 / RSS_25 = 1.0000` on B4; `+0.13` to `+0.27 MiB` across-seed median delta over standalone *r2a2cap*) and median step latency at `0.55`–`1.93 ms/step` (`1.47×`–`4.77×` across-seed median ratio over standalone *r2a2cap*, `12.4×`–`20.7×` faster than frozen *v0*) while running live `DiagonalRtu` and `SmdpOptionPlanner` seams on every step, and clears `OR4-PLASTICITY-CLEARED` out of sample on `20` fresh seeds while confirming `EXPECTED-MEMORY-ABSENT` on B2 ahead of Band-2 Cycle `2/2` (`#17`).
- **What this study does not establish:** `acceptance_standing: "none"`. It does not alter any Band-1 formal proof, weaken `policy: forbid` in `.no-mistakes.yaml`, change [prior-art review](../../prior-art-review.md#current-default-qualification), populate `docs/pareto-frontier.json` Stage-2 cells, or authorize Class-C hyperparameter promotion without explicit human-owner confirmation ([ADR-0011](../../adr/0011-mechanism-backed-autonomy-and-provenance-budget.md) §3 and [ADR-0009](../../adr/0009-band-2-autopsy-and-read-only-phase-0-comparators.md) Decision 3).

## Suite-level results

### Arm-level performance across all five suites

All five comparators were evaluated across the `20` pre-registered seeds in [seeds.txt](seeds.txt) (`500/500` runs valid, `0` failed, `188,283,622` total unbroken wire steps). Suite A steps vary per seed because achieved goals end attempts early (maximum `136,000` steps); Suite B horizons are exact (`100,000`, `200,000`, `500,000`, and `1,000,000` steps).

| Suite | Comparator | Valid / 20 | Mean cumulative reward | Median cumulative reward | Range [min, max] | Mean reward/step | Suite-specific diagnostic summary |
|---|---|---:|---:|---:|---|---:|---|
| Suite A (GridWorld) | *v2* | 20/20 (M=0) | 31.80 | 31.50 | [23.00, 40.00] | 0.000532 | reach *I* = 0.00 (med 0.00); reach = 0.00, collect/craft = 23.80, survive = 8.00; mean steps = 66,648.9 |
| Suite A (GridWorld) | *r2a2cap* | 20/20 (M=0) | 31.80 | 31.50 | [23.00, 40.00] | 0.000532 | reach *I* = 0.00 (med 0.00); reach = 0.00, collect/craft = 23.80, survive = 8.00; mean steps = 66,648.9 |
| Suite A (GridWorld) | *v0* | 20/20 (M=0) | 30.45 | 31.50 | [18.00, 40.00] | 0.000485 | reach *I* = 0.00 (med 0.00); reach = 0.00, collect/craft = 22.45, survive = 8.00; mean steps = 70,423.9 |
| Suite A (GridWorld) | `uniform-random` | 20/20 (M=0) | 28.90 | 25.00 | [12.00, 41.00] | 0.000481 | reach *I* = -364.45 (med 0.00); reach = 0.25, collect/craft = 20.65, survive = 8.00; mean steps = 74,459.4 |
| Suite A (GridWorld) | `constant-action` | 20/20 (M=0) | 8.00 | 8.00 | [8.00, 8.00] | 0.000059 | reach *I* = 0.00 (med 0.00); reach = 0.00, collect/craft = 0.00, survive = 8.00; mean steps = 136,000.0 |
| B1 (Bandit, 100k) | *v2* | 20/20 (M=0) | 65,491.95 | 65,757.00 | [57,607.00, 69,026.00] | 0.654919 | early excess +0.33004, late +0.53841; `τ_half` = 630.0; `ρ_plast` = 1.6766 (20/20) |
| B1 (Bandit, 100k) | *r2a2cap* | 20/20 (M=0) | 65,491.95 | 65,757.00 | [57,607.00, 69,026.00] | 0.654919 | early excess +0.33004, late +0.53841; `τ_half` = 630.0; `ρ_plast` = 1.6766 (20/20) |
| B1 (Bandit, 100k) | *v0* | 20/20 (M=0) | 18,718.75 | 18,800.00 | [17,505.00, 19,905.00] | 0.187188 | early excess +0.01298, late +0.02948; `τ_half` = 5,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B1 (Bandit, 100k) | `uniform-random` | 20/20 (M=0) | 16,242.10 | 16,243.50 | [16,057.00, 16,536.00] | 0.162421 | early excess +0.00000, late +0.00000; `τ_half` = 5,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B1 (Bandit, 100k) | `constant-action` | 20/20 (M=0) | 16,248.30 | 16,227.50 | [16,092.00, 16,425.00] | 0.162483 | early excess -0.00008, late -0.00024; `τ_half` = 5,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B2 (Delayed-Cue, 200k) | *v2* | 20/20 (M=0) | 10,556.11 | 10,537.40 | [10,306.24, 10,930.58] | 0.052781 | med acc_J = 0.4782 (turn 0.5000; D=4/8/12: 0.4716/0.4878/0.4834); `τ_half` = 250.0; `ρ_plast` = 1.1288 (20/20) |
| B2 (Delayed-Cue, 200k) | *r2a2cap* | 20/20 (M=0) | 10,556.11 | 10,537.40 | [10,306.24, 10,930.58] | 0.052781 | med acc_J = 0.4782 (turn 0.5000; D=4/8/12: 0.4716/0.4878/0.4834); `τ_half` = 250.0; `ρ_plast` = 1.1288 (20/20) |
| B2 (Delayed-Cue, 200k) | *v0* | 20/20 (M=0) | 7,849.78 | 7,823.50 | [6,938.96, 9,115.00] | 0.039249 | med acc_J = 0.4538 (turn 0.4992; D=4/8/12: 0.4490/0.4573/0.4530); `τ_half` = 250.0; `ρ_plast` = 1.2377 (20/20) |
| B2 (Delayed-Cue, 200k) | `uniform-random` | 20/20 (M=0) | -451.24 | -456.18 | [-531.40, -338.90] | -0.002256 | med acc_J = 0.2484 (turn 0.4991; D=4/8/12: 0.2487/0.2499/0.2446); `τ_half` = 50,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B2 (Delayed-Cue, 200k) | `constant-action` | 20/20 (M=0) | -488.23 | -481.98 | [-555.48, -400.48] | -0.002441 | med acc_J = 0.5030 (turn 0.5030; D=4/8/12: 0.5004/0.5056/0.4940); `τ_half` = 50,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B3 (Corridor, 500k) | *v2* | 20/20 (M=0) | 10.20 | 11.00 | [1.00, 14.00] | 0.000020 | early excess -0.00045, late -0.00045; `τ_half` = 25,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B3 (Corridor, 500k) | *r2a2cap* | 20/20 (M=0) | 10.20 | 11.00 | [1.00, 14.00] | 0.000020 | early excess -0.00045, late -0.00045; `τ_half` = 25,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B3 (Corridor, 500k) | *v0* | 20/20 (M=0) | 40.10 | 36.00 | [13.00, 82.00] | 0.000080 | early excess -0.00037, late -0.00040; `τ_half` = 25,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B3 (Corridor, 500k) | `uniform-random` | 20/20 (M=0) | 237.00 | 235.50 | [225.00, 259.00] | 0.000474 | early excess +0.00000, late +0.00000; `τ_half` = 25,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B3 (Corridor, 500k) | `constant-action` | 20/20 (M=0) | 0.00 | 0.00 | [0.00, 0.00] | 0.000000 | early excess -0.00048, late -0.00047; `τ_half` = 25,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B4 (Revisiting, 1M) | *v2* | 20/20 (M=0) | 436,828.50 | 437,008.00 | [427,471.00, 441,805.00] | 0.436829 | visits r/step [0.44017, 0.44187, 0.43374, 0.43153]; `τ_half` = 332.0; `ρ_plast` = 0.9756 (20/20) |
| B4 (Revisiting, 1M) | *r2a2cap* | 20/20 (M=0) | 436,828.50 | 437,008.00 | [427,471.00, 441,805.00] | 0.436829 | visits r/step [0.44017, 0.44187, 0.43374, 0.43153]; `τ_half` = 332.0; `ρ_plast` = 0.9756 (20/20) |
| B4 (Revisiting, 1M) | *v0* | 20/20 (M=0) | 219,713.85 | 237,110.00 | [104,296.00, 274,570.00] | 0.219714 | visits r/step [0.23260, 0.22709, 0.21201, 0.20716]; `τ_half` = 1,415.5; `ρ_plast` = 0.9847 (20/20) |
| B4 (Revisiting, 1M) | `uniform-random` | 20/20 (M=0) | 13,920.60 | 13,926.00 | [13,697.00, 14,237.00] | 0.013921 | visits r/step [0.01395, 0.01388, 0.01396, 0.01390]; `τ_half` = 5,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B4 (Revisiting, 1M) | `constant-action` | 20/20 (M=0) | 0.00 | 0.00 | [0.00, 0.00] | 0.000000 | visits r/step [0.00000, 0.00000, 0.00000, 0.00000]; `τ_half` = 5,000.0; `ρ_plast` = undefined (no early learning) (0/20) |

### Paired comparisons — primary subject upgraded *v2.2* (*v2* minus comparator, 20 paired seeds)

Win counts (*W*), losses (*L*), ties (*T*), and missing pairs (*M*) are exact across the 20 paired seeds. Exact Clopper–Pearson 95% intervals (`[lower(W), upper(W+M)]`, conservatively rounded outward to 3 dp) give finite-sample uncertainty on the population win fraction. Mean paired differences and `τ_half` median differences carry descriptive 10,000-resample percentile bootstrap 95% CIs (`SHA-256("acorn/v2-or4-band2-diagnostic/r1/bootstrap")`, never exact bounds).

| Suite & metric | Comparator | W / L / T / M | Exact Clopper–Pearson 95% CI | Mean diff *D* (*v2* − comp) | Descriptive bootstrap 95% CI | Median `Δτ_half` [95% CI] |
|---|---|---|---:|---:|---|---|
| Suite A: reach *I* (primary) | *v0* | 0 / 0 / 20 / 0 | [0.000, 0.169] | +0.00 | [+0.00, +0.00] | — |
| Suite A: reach *I* (primary) | `uniform-random` | 0 / 0 / 20 / 0 | [0.000, 0.169] | +364.45 | [-10.60, +801.00] | — |
| Suite A: reach *I* (primary) | `constant-action` | 0 / 0 / 20 / 0 | [0.000, 0.169] | +0.00 | [+0.00, +0.00] | — |
| Suite A: total reward (secondary) | *v0* | 11 / 7 / 2 / 0 | [0.315, 0.770] | +1.35 | [-1.45, +4.10] | — |
| Suite A: total reward (secondary) | `uniform-random` | 11 / 5 / 4 / 0 | [0.315, 0.770] | +2.90 | [+0.00, +6.20] | — |
| Suite A: total reward (secondary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +23.80 | [+21.40, +26.15] | — |
| B1: total reward (primary) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +46,773.20 | [+45,543.80, +47,881.39] | -4,344.5 [-4,386.5, -3,160.5] |
| B1: total reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +49,249.85 | [+48,045.84, +50,278.73] | -4,370.0 [-4,403.5, -4,340.5] |
| B1: total reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +49,243.65 | [+48,032.92, +50,271.26] | -4,370.0 [-4,403.5, -4,340.5] |
| B2: total reward (primary) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +2,706.33 | [+2,465.86, +2,933.20] | +0.0 [+0.0, +0.0] |
| B2: total reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +11,007.35 | [+10,927.53, +11,090.26] | -49,750.0 [-49,750.0, -49,750.0] |
| B2: total reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +11,044.34 | [+10,976.65, +11,116.69] | -49,750.0 [-49,750.0, -49,750.0] |
| B3: total reward (primary) | *v0* | 0 / 19 / 1 / 0 | [0.000, 0.169] | -29.90 | [-37.90, -22.55] | +0.0 [+0.0, +0.0] |
| B3: total reward (primary) | `uniform-random` | 0 / 20 / 0 / 0 | [0.000, 0.169] | -226.80 | [-230.50, -223.35] | +0.0 [+0.0, +0.0] |
| B3: total reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +10.20 | [+8.85, +11.40] | +0.0 [+0.0, +0.0] |
| B4: full-stream reward (primary) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +217,114.65 | [+200,597.76, +236,436.72] | -1,069.5 [-1,219.0, -958.5] |
| B4: full-stream reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +422,907.90 | [+421,218.98, +424,449.27] | -4,668.0 [-4,682.5, -4,651.0] |
| B4: full-stream reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +436,828.50 | [+435,162.30, +438,397.00] | -4,668.0 [-4,682.5, -4,651.0] |
| B4: Visit 3 reward (primary gate) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +56,093.00 | [+47,484.89, +65,799.30] | — |
| B4: Visit 3 reward (primary gate) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +104,407.30 | [+103,620.23, +105,229.67] | — |
| B4: Visit 3 reward (primary gate) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +107,882.70 | [+107,078.96, +108,684.46] | — |

### Paired comparisons — parity control standalone *r2a2cap* (*r2a2cap* minus comparator, 20 paired seeds)

Win counts (*W*), losses (*L*), ties (*T*), and missing pairs (*M*) are exact across the 20 paired seeds. Exact Clopper–Pearson 95% intervals (`[lower(W), upper(W+M)]`, conservatively rounded outward to 3 dp) give finite-sample uncertainty on the population win fraction. Mean paired differences and `τ_half` median differences carry descriptive 10,000-resample percentile bootstrap 95% CIs (`SHA-256("acorn/v2-or4-band2-diagnostic/r1/bootstrap")`, never exact bounds).

| Suite & metric | Comparator | W / L / T / M | Exact Clopper–Pearson 95% CI | Mean diff *D* (*r2a2cap* − comp) | Descriptive bootstrap 95% CI | Median `Δτ_half` [95% CI] |
|---|---|---|---:|---:|---|---|
| Suite A: reach *I* (primary) | *v0* | 0 / 0 / 20 / 0 | [0.000, 0.169] | +0.00 | [+0.00, +0.00] | — |
| Suite A: reach *I* (primary) | `uniform-random` | 0 / 0 / 20 / 0 | [0.000, 0.169] | +364.45 | [-10.60, +780.85] | — |
| Suite A: reach *I* (primary) | `constant-action` | 0 / 0 / 20 / 0 | [0.000, 0.169] | +0.00 | [+0.00, +0.00] | — |
| Suite A: total reward (secondary) | *v0* | 11 / 7 / 2 / 0 | [0.315, 0.770] | +1.35 | [-1.40, +4.05] | — |
| Suite A: total reward (secondary) | `uniform-random` | 11 / 5 / 4 / 0 | [0.315, 0.770] | +2.90 | [+0.10, +6.20] | — |
| Suite A: total reward (secondary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +23.80 | [+21.35, +26.20] | — |
| B1: total reward (primary) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +46,773.20 | [+45,485.92, +47,882.44] | -4,344.5 [-4,386.5, -3,160.5] |
| B1: total reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +49,249.85 | [+48,070.57, +50,278.76] | -4,370.0 [-4,403.5, -4,340.5] |
| B1: total reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +49,243.65 | [+48,046.99, +50,273.35] | -4,370.0 [-4,403.5, -4,340.5] |
| B2: total reward (primary) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +2,706.33 | [+2,469.83, +2,935.52] | +0.0 [+0.0, +0.0] |
| B2: total reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +11,007.35 | [+10,927.49, +11,092.23] | -49,750.0 [-49,750.0, -49,750.0] |
| B2: total reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +11,044.34 | [+10,975.77, +11,115.26] | -49,750.0 [-49,750.0, -49,750.0] |
| B3: total reward (primary) | *v0* | 0 / 19 / 1 / 0 | [0.000, 0.169] | -29.90 | [-37.90, -22.35] | +0.0 [+0.0, +0.0] |
| B3: total reward (primary) | `uniform-random` | 0 / 20 / 0 / 0 | [0.000, 0.169] | -226.80 | [-230.55, -223.40] | +0.0 [+0.0, +0.0] |
| B3: total reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +10.20 | [+8.80, +11.40] | +0.0 [+0.0, +0.0] |
| B4: full-stream reward (primary) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +217,114.65 | [+200,791.32, +236,563.38] | -1,069.5 [-1,219.0, -958.5] |
| B4: full-stream reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +422,907.90 | [+421,241.60, +424,485.86] | -4,668.0 [-4,682.5, -4,651.0] |
| B4: full-stream reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +436,828.50 | [+435,168.43, +438,396.16] | -4,668.0 [-4,682.5, -4,651.0] |
| B4: Visit 3 reward (primary gate) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +56,093.00 | [+47,314.50, +65,678.94] | — |
| B4: Visit 3 reward (primary gate) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +104,407.30 | [+103,597.60, +105,231.58] | — |
| B4: Visit 3 reward (primary gate) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +107,882.70 | [+107,107.04, +108,684.60] | — |

### Suite B plasticity, recovery half-life, delayed-cue memory, and revisiting dynamics

| Suite (`δ_stream`, block) | Arm | Mean early excess | Mean late excess | Mean `Δ_plast` [boot 95% CI] | Study med `ρ_plast` (defined/20) | Study med `τ_half` (steps) |
|---|---|---:|---:|---|---|---:|
| B1 (`0.05`, 5k) | *v2* | +0.33004 | +0.53841 | +0.20837 [+0.17722, +0.23805] | 1.6766 (20/20) | 630.0 |
| B1 (`0.05`, 5k) | *r2a2cap* | +0.33004 | +0.53841 | +0.20837 [+0.17674, +0.23763] | 1.6766 (20/20) | 630.0 |
| B1 (`0.05`, 5k) | *v0* | +0.01298 | +0.02948 | +0.01650 [+0.01027, +0.02283] | undefined (no early learning) (0/20) | 5,000.0 |
| B1 (`0.05`, 5k) | `uniform-random` | +0.00000 | +0.00000 | +0.00000 [+0.00000, +0.00000] | undefined (no early learning) (0/20) | 5,000.0 |
| B1 (`0.05`, 5k) | `constant-action` | -0.00008 | -0.00024 | -0.00016 [-0.00217, +0.00196] | undefined (no early learning) (0/20) | 5,000.0 |
| B2 (`0.015`, 50k) | *v2* | +0.05057 | +0.05674 | +0.00617 [+0.00514, +0.00719] | 1.1288 (20/20) | 250.0 |
| B2 (`0.015`, 50k) | *r2a2cap* | +0.05057 | +0.05674 | +0.00617 [+0.00510, +0.00719] | 1.1288 (20/20) | 250.0 |
| B2 (`0.015`, 50k) | *v0* | +0.03512 | +0.04373 | +0.00861 [+0.00456, +0.01237] | 1.2377 (20/20) | 250.0 |
| B2 (`0.015`, 50k) | `uniform-random` | +0.00000 | +0.00000 | +0.00000 [+0.00000, +0.00000] | undefined (no early learning) (0/20) | 50,000.0 |
| B2 (`0.015`, 50k) | `constant-action` | -0.00029 | -0.00026 | +0.00003 [-0.00030, +0.00035] | undefined (no early learning) (0/20) | 50,000.0 |
| B3 (`0.005`, 25k) | *v2* | -0.00045 | -0.00045 | -0.00001 [-0.00004, +0.00002] | undefined (no early learning) (0/20) | 25,000.0 |
| B3 (`0.005`, 25k) | *r2a2cap* | -0.00045 | -0.00045 | -0.00001 [-0.00004, +0.00002] | undefined (no early learning) (0/20) | 25,000.0 |
| B3 (`0.005`, 25k) | *v0* | -0.00037 | -0.00040 | -0.00002 [-0.00006, +0.00002] | undefined (no early learning) (0/20) | 25,000.0 |
| B3 (`0.005`, 25k) | `uniform-random` | +0.00000 | +0.00000 | +0.00000 [+0.00000, +0.00000] | undefined (no early learning) (0/20) | 25,000.0 |
| B3 (`0.005`, 25k) | `constant-action` | -0.00048 | -0.00047 | +0.00001 [-0.00002, +0.00004] | undefined (no early learning) (0/20) | 25,000.0 |
| B4 (`0.05`, 5k) | *v2* | +0.42623 | +0.41763 | -0.00860 [-0.01316, -0.00387] | 0.9756 (20/20) | 332.0 |
| B4 (`0.05`, 5k) | *r2a2cap* | +0.42623 | +0.41763 | -0.00860 [-0.01321, -0.00371] | 0.9756 (20/20) | 332.0 |
| B4 (`0.05`, 5k) | *v0* | +0.21865 | +0.19326 | -0.02540 [-0.06409, +0.01141] | 0.9847 (20/20) | 1,415.5 |
| B4 (`0.05`, 5k) | `uniform-random` | +0.00000 | +0.00000 | +0.00000 [+0.00000, +0.00000] | undefined (no early learning) (0/20) | 5,000.0 |
| B4 (`0.05`, 5k) | `constant-action` | -0.01395 | -0.01390 | +0.00005 [-0.00011, +0.00021] | undefined (no early learning) (0/20) | 5,000.0 |

**B2 delayed-cue T-junction accuracy by distractor gap (across-seed medians and means):**

| Comparator | Median overall acc_J (mean) | Median turn-only accuracy (mean) | Gap D = 4 med (mean) | Gap D = 8 med (mean) | Gap D = 12 med (mean) |
|---|---:|---:|---:|---:|---:|
| *v2* | 0.4782 (0.4772) | 0.5000 (0.5008) | 0.4716 (0.4698) | 0.4878 (0.4873) | 0.4834 (0.4833) |
| *r2a2cap* | 0.4782 (0.4772) | 0.5000 (0.5008) | 0.4716 (0.4698) | 0.4878 (0.4873) | 0.4834 (0.4833) |
| *v0* | 0.4538 (0.4513) | 0.4992 (0.4991) | 0.4490 (0.4477) | 0.4573 (0.4560) | 0.4530 (0.4545) |
| `uniform-random` | 0.2484 (0.2487) | 0.4991 (0.4987) | 0.2487 (0.2485) | 0.2499 (0.2509) | 0.2446 (0.2438) |
| `constant-action` | 0.5030 (0.5021) | 0.5030 (0.5021) | 0.5004 (0.5019) | 0.5056 (0.5047) | 0.4940 (0.4956) |

**B4 revisiting-world per-visit mean reward/step and excess over `uniform-random` (cycles 0–3, 50 regimes × 5,000 steps per cycle):**

| Comparator | Visit 0 r/step (excess) | Visit 1 r/step (excess) | Visit 2 r/step (excess) | Visit 3 r/step (excess) |
|---|---:|---:|---:|---:|
| *v2* | 0.44017 (+0.42623) | 0.44187 (+0.42799) | 0.43374 (+0.41978) | 0.43153 (+0.41763) |
| *r2a2cap* | 0.44017 (+0.42623) | 0.44187 (+0.42799) | 0.43374 (+0.41978) | 0.43153 (+0.41763) |
| *v0* | 0.23260 (+0.21865) | 0.22709 (+0.21321) | 0.21201 (+0.19805) | 0.20716 (+0.19326) |
| `uniform-random` | 0.01395 (+0.00000) | 0.01388 (+0.00000) | 0.01396 (+0.00000) | 0.01390 (+0.00000) |
| `constant-action` | 0.00000 (-0.01395) | 0.00000 (-0.01388) | 0.00000 (-0.01396) | 0.00000 (-0.01390) |

### Descriptive cross-seed reference: upgraded *v2.2* vs. historical *v2.0* and prior *r2a2cap*

Per [protocol.md](protocol.md#pre-registered-metrics-and-statistical-uncertainty), the table below is strictly a **descriptive cross-seed reference** across disjoint 20-seed draws comparing upgraded *v2.2* (`28d66db7`, this study) against historical pre-OR-4 *v2.0* and standalone *r2a2cap* in [r2a2cap-or4-band2-diagnostic/results.md](../r2a2cap-or4-band2-diagnostic/results.md) (`692dd2aa`).

| Suite | Historical *v2.0* (`692dd2aa` draw) | Upgraded *v2.2* (`28d66db7` draw) | Descriptive shift (*v2.2* vs. *v2.0*) | Standalone *r2a2cap* prior → this draw | Frozen *v0* prior → this draw |
|---|---:|---:|---|---:|---:|
| Suite A (secondary total reward; reach *I*) | 20.10 (`I = +149.95`) | 31.80 (`I = 0.00`) | +11.70 secondary (reach still falsified) | 31.15 → 31.80 | 29.15 → 30.45 |
| B1 (mean reward; `τ_half`; `ρ_plast`) | 24,207.40 (`724.0`; undefined `2/20`) | 65,491.95 (`630.0`; `1.6766 (20/20)`) | +41,284.55 (`2.71×`) | 64,957.30 → 65,491.95 | 18,547.80 → 18,718.75 |
| B2 (mean reward; *acc_J*; *turn_acc*) | 4,697.21 (`0.4509`; `0.5005`) | 10,556.11 (`0.4782`; `0.5000`) | +5,858.90 (`2.25×`, still feedforward) | 10,564.63 → 10,556.11 | 8,029.09 → 7,849.78 |
| B3 (mean reward; vs. random) | 19.30 (`0–20` vs. `237.80`) | 10.20 (`0–20` vs. `237.00`) | -9.10 (still decoupled planning) | 10.00 → 10.20 | 30.25 → 40.10 |
| B4 (mean reward; `τ_half`; `ρ_plast`) | 91,454.10 (`3,805.0`; `0.6182 (20/20)`) | 436,828.50 (`332.0`; `0.9756 (20/20)`) | +345,374.40 (`4.78×`) | 434,914.50 → 436,828.50 | 226,196.25 → 219,713.85 |

## Host resource observations

The figures below are **observations of one execution host** (`Apple M5 Max`, `18` CPU cores, `128 GiB` RAM, `macOS 27.2.1 (26B131)`, `16` concurrent worker processes) captured per child process via `/usr/bin/time -l` and host wall-clock timing; they are not formal performance bounds. Across all `500` runs (`188,283,622` unbroken wire steps), total host wall-clock elapsed time was **30,606.6 s** (8.50 hours <= `14` h budget; cumulative per-run elapsed time `489,688.8 s` = `136.02` core-hours <= `160` core-h budget: *v0* `440,964.6 s`, *v2* `32,891.9 s`, *r2a2cap* `9,059.4 s`, `constant-action` `3,913.9 s`, `uniform-random` `2,858.9 s`), with maximum single-run elapsed time `13,109.5 s` (*v0* on B4), `1,076.8 s` (*v2* on B4), and `206.2 s` (*r2a2cap* on B4). Compared with frozen *v0*, upgraded *v2.2* ran **12.4×–20.7× faster** and used **34.3×–51.7× less memory** (`4.19`–`4.56 MiB` peak RSS; `519.3`–`1,828.6 steps/s`). Running `R2A2CapSnapshot` round-trips, `DiagonalRtu`, and `SmdpOptionPlanner` (`backupsExecuted > 0`) alongside `R2A2Cap` gave across-seed median overhead of `1.47×`–`4.77×` step-latency ratio and `+0.13` to `+0.27 MiB` peak RSS relative to standalone *r2a2cap* (`4.05`–`4.36 MiB`, `761.3`–`5,258.8 steps/s`).

| Suite | Comparator | Median us/step [min, max] | Median steps/s | Median peak RSS, MiB [min, max] |
|---|---|---|---:|---|
| Suite A (GridWorld) | *v2* | 1,925.9 [1,880.2, 1,991.1] | 519.3 | 4.56 [4.52, 4.58] |
| Suite A (GridWorld) | *r2a2cap* | 1,313.6 [1,270.0, 1,347.2] | 761.3 | 4.36 [4.31, 4.39] |
| Suite A (GridWorld) | *v0* | 30,166.0 [27,243.2, 33,202.4] | 33.2 | 235.99 [231.72, 244.09] |
| Suite A (GridWorld) | `uniform-random` | 934.9 [880.7, 970.5] | 1,069.7 | 1.84 [1.83, 1.84] |
| Suite A (GridWorld) | `constant-action` | 936.8 [879.7, 983.2] | 1,067.5 | 1.84 [1.83, 1.84] |
| B1 (Bandit, 100k) | *v2* | 760.6 [747.6, 767.8] | 1,314.7 | 4.41 [4.39, 4.44] |
| B1 (Bandit, 100k) | *r2a2cap* | 226.8 [210.5, 263.2] | 4,410.2 | 4.16 [4.12, 4.19] |
| B1 (Bandit, 100k) | *v0* | 12,859.8 [9,932.0, 14,402.9] | 77.8 | 201.66 [173.47, 208.02] |
| B1 (Bandit, 100k) | `uniform-random` | 37.7 [31.0, 43.0] | 26,561.4 | 1.84 [1.83, 1.84] |
| B1 (Bandit, 100k) | `constant-action` | 43.0 [41.2, 43.9] | 23,249.7 | 1.84 [1.83, 1.84] |
| B2 (Delayed-Cue, 200k) | *v2* | 546.9 [543.3, 551.6] | 1,828.6 | 4.19 [4.17, 4.22] |
| B2 (Delayed-Cue, 200k) | *r2a2cap* | 190.2 [182.9, 239.2] | 5,258.8 | 4.06 [4.03, 4.08] |
| B2 (Delayed-Cue, 200k) | *v0* | 11,321.5 [10,484.4, 12,565.5] | 88.3 | 143.66 [116.39, 146.12] |
| B2 (Delayed-Cue, 200k) | `uniform-random` | 42.5 [42.2, 43.2] | 23,515.8 | 1.84 [1.83, 1.84] |
| B2 (Delayed-Cue, 200k) | `constant-action` | 42.3 [41.6, 43.0] | 23,661.2 | 1.84 [1.83, 1.84] |
| B3 (Corridor, 500k) | *v2* | 658.7 [646.8, 918.7] | 1,518.1 | 4.25 [4.22, 4.28] |
| B3 (Corridor, 500k) | *r2a2cap* | 194.3 [192.5, 196.1] | 5,147.4 | 4.05 [4.02, 4.09] |
| B3 (Corridor, 500k) | *v0* | 8,890.3 [8,330.9, 9,399.4] | 112.5 | 171.12 [168.95, 175.62] |
| B3 (Corridor, 500k) | `uniform-random` | 42.3 [41.2, 43.0] | 23,668.3 | 1.84 [1.84, 1.84] |
| B3 (Corridor, 500k) | `constant-action` | 35.4 [19.3, 41.4] | 28,271.9 | 1.84 [1.83, 1.84] |
| B4 (Revisiting, 1M) | *v2* | 971.7 [892.1, 1,076.8] | 1,029.1 | 4.41 [4.38, 4.44] |
| B4 (Revisiting, 1M) | *r2a2cap* | 203.1 [201.2, 206.2] | 4,922.7 | 4.16 [4.14, 4.20] |
| B4 (Revisiting, 1M) | *v0* | 12,020.8 [10,708.1, 13,109.6] | 83.2 | 203.12 [195.25, 212.45] |
| B4 (Revisiting, 1M) | `uniform-random` | 38.2 [26.9, 42.5] | 26,204.8 | 1.84 [1.83, 1.84] |
| B4 (Revisiting, 1M) | `constant-action` | 36.7 [24.7, 42.1] | 27,247.2 | 1.84 [1.83, 1.84] |

**B4 million-step stability checkpoints (25% / 50% / 75% / 100% of `1,000,000` unbroken steps, across-seed medians):**

| Comparator | RSS @ 25% (MiB) | RSS @ 50% (MiB) | RSS @ 75% (MiB) | RSS @ 100% (MiB) | Median `RSS_100 / RSS_25` | Step rate @ 25/50/75/100% (steps/s) |
|---|---:|---:|---:|---:|---:|---|
| *v2* | 4.39 | 4.39 | 4.39 | 4.39 | 1.0000 | 864.1 / 1,042.7 / 1,049.2 / 1,260.8 |
| *r2a2cap* | 4.14 | 4.14 | 4.14 | 4.14 | 1.0000 | 4,923.2 / 4,923.9 / 4,928.4 / 4,930.1 |
| *v0* | 203.11 | 203.11 | 203.11 | 203.11 | 1.0000 | 84.4 / 83.7 / 82.7 / 81.2 |
| `uniform-random` | 1.83 | 1.83 | 1.83 | 1.83 | 1.0000 | 23,997.2 / 23,845.3 / 26,001.1 / 33,805.8 |
| `constant-action` | 1.83 | 1.83 | 1.83 | 1.83 | 1.0000 | 33,640.1 / 28,948.7 / 25,066.2 / 23,716.9 |

## Authorization, execution provenance, and integrity

Execution proceeded under standing refereed [ADR-0011](../../adr/0011-mechanism-backed-autonomy-and-provenance-budget.md) §4 Band-2 Cycle `1/2` authorization (`owner_run_authorization: "standing_refereed_adr0011"`) and bounded owner delegation ([issue #606 Item 3](https://github.com/rbeauchamp/acorn/issues/606#issuecomment-7664266763)) after [PR #620](https://github.com/rbeauchamp/acorn/pull/620) passed `./scripts/gate.sh` and `15/15` hosted CI checks, received an unconditional Independent Adversarial Referee `"accept"` verdict ([comment #7670367674](https://github.com/rbeauchamp/acorn/pull/620#issuecomment-7670367674)), and merged onto `main` at commit `c8e0157ead106d90c2e9746309bf8c8b367c8868`. Before the first authorized run, all protocol preconditions passed on a clean, full-history off-repository clone of `c8e0157ead106d90c2e9746309bf8c8b367c8868` strictly outside `acorn/`: `git status --porcelain` was empty, `git rev-parse --is-shallow-repository` returned `false`, `git diff --quiet 28d66db71c1e6df65fb10507d56b654562e4b074 HEAD -- lean packages scripts` exited `0`, `./scripts/gate.sh` passed completely (exit `0`), and `wire-agent` built cleanly from the off-repository clone before pinning outside the repository.

| Provenance item | Recorded value |
|---|---|
| Authorization record | `owner_run_authorization: "standing_refereed_adr0011"` ([PR #620](https://github.com/rbeauchamp/acorn/pull/620), [Referee accept](https://github.com/rbeauchamp/acorn/pull/620#issuecomment-7670367674), [issue #606 Item 3](https://github.com/rbeauchamp/acorn/issues/606#issuecomment-7664266763)) |
| Evaluated commit (`PR #615`) | `28d66db71c1e6df65fb10507d56b654562e4b074` |
| Registering commit (`PR #620`) | `c8e0157ead106d90c2e9746309bf8c8b367c8868` |
| Lean toolchain (`lean/lean-toolchain`) | `leanprover/lean4:v4.36.0` |
| Execution host | `Apple M5 Max`, `18` cores, `128 GiB` RAM (`137438953472` bytes), `macOS 27.2.1 (26B131)` |
| Run window (UTC, `identity.txt` → `run-log.json`) | `2026-12-13T10:26:07Z` → `2026-12-13T18:59:54Z` |
| Compiled `wire-agent` SHA-256 | `ed760fc0624c45d21f5f531e77ddf80420072ea419aa6838b13443dc7da1c509` |
| Off-repo `suite-a-wire-host` SHA-256 | `2365515e8ad7b364946968a08b2b2e882948f0e31c2bebfed809bf8b6e0ff11e` |
| Off-repo `suite-b-wire-host` SHA-256 | `f70b5b5e65b0ac2ccc8ca54b58ca99fbd9748319cb7cbb81951b3ae32585f648` |
| Off-repo `off-repo-wire-peer` SHA-256 | `68af16e8d2458f0a3c03f806e1f1032c739292e91424f244121afd3051738cac` |
| Off-repo `run_study.py` SHA-256 | `942e3e0b6cd76eccfbbb505d56794302eb0ffa2c64f28b0cbe0baafbd38d5c53` |
| Off-repo `analyze.py` SHA-256 | `fb106e4bd5c3a3131875a0a4ae0e355f22101d845783f3f8d7ff1d45fa149ea3` |
| `docs/studies/v2-or4-band2-diagnostic/protocol.md` SHA-256 | `c9880f9c0fda73647936ef75ec755d609bfcbbf7646503803f78742f2aed571e` |
| Pre-run `study-manifest.json` SHA-256 | `b746c499e106257de4212033f16fac2da3bf45b01318613318bf2247b8b44b4b` |
| `docs/studies/v2-or4-band2-diagnostic/seeds.txt` SHA-256 | `e120b3a2bae767763641bf7e53c514c20290c3f223b8f6757c4ac0216563c0f7` |
| Unedited `identity.txt` SHA-256 | `70b36051b52f30ce26924e20f99bed7a09034de96f006a41bb205cb8f8489690` |
| Unedited `run-log.json` SHA-256 | `d177981d39a6a4b9c1053dbb3b30f33ab672848b59e7524a754c04570c7b49a5` |
| Deterministic `analysis-r1.json` SHA-256 | `18af93221f248317ebf65912f55cb7417232599701035c046d3cfd22b22bab02` |
| Committed [raw-manifest.sha256](raw-manifest.sha256) SHA-256 (`2,002` raw files) | `b3da8c457fa6bee1799ff3b0ed263a04c37beaf47d1e9e0acf2ed7f81a0b788d` |

*(A content hash is a mutation detector, not formal correctness evidence; [study-manifest.json](study-manifest.json) was updated solely after analysis completed to record `status: "completed"`, results/raw-manifest references, and Matrix A / Matrix B / parity / joint dispositions while leaving all pre-registration contract fields—including `owner_run_authorization: "standing_refereed_adr0011"`, `"compute_budget"`, `"post_run_causal_autopsy"`, `"stage2_isolation"`, `acceptance_standing: "none"`, `protocol.md`, `seeds.txt`, and `docs/pareto-frontier.json`—byte-identical.)*

### Prior access and deviations

- **Prior access:** Zero Acorn agents (*v2*, *r2a2cap*, or *v0*) and zero seeds from [seeds.txt](seeds.txt) were executed prior to [PR #620](https://github.com/rbeauchamp/acorn/pull/620) Referee acceptance and merge onto `main`. Pre-run off-repo driver self-checks verified a freshly emitted `216`-byte Lean-to-C99 `Acorn.Wire` v1.0 codec fixture (`"LEAN_C99_WIRE_FIXTURE_BYTE_EXACT_MATCH"`), SHA-256 self-checks in both Suite A and Suite B hosts, analyzer math and `120`-seed disjointness checks (`--check-math`), and synthetic seed `12345` (verified outside [seeds.txt](seeds.txt)) paired exclusively with experience-free external peers (`uniform-random` and `constant-action`).
- **Deviations:** **Zero trajectory, seed, comparator, or derived-check deviations.** All `500/500` runs exited with status `0` (`0` failed), reached no per-run deadline, experienced zero interrupted child processes and zero reruns, emitted zero `WireError` / `protocolError` closes, and passed every fail-closed [derived integrity check](protocol.md#stopping-rule-exclusions-failed-runs-and-derived-checks) (`HandshakeAck` protocol version `1.0`, exact `agentId` / `buildId`, strictly sequential `stepIndex`, legal actions within `available`, exact `SessionClose` normal reason and realized step counts, Suite A survive goals `0` and `11` at `200` and `800` steps, and `100/100` exact paired `(v2, r2a2cap)` `"action_trace_sha256"` and reward parity). Runs executed with `16` concurrent worker processes strictly outside `acorn/` logging directly to file; concurrency alters wall time only and changes no deterministic trajectory or reward. The full raw observation archive (`2,002` files, indexed by [raw-manifest.sha256](raw-manifest.sha256)) stays outside Git per [protocol.md](protocol.md#execution-preconditions-and-recordkeeping-strict-zero-run-lock--awaiting-referee-acceptance-and-merge).

## Canonical per-seed summary tables

All 20 seeds appear in the exact order of [seeds.txt](seeds.txt), generated programmatically from unedited per-seed wire telemetry summaries.

### Suite A — GridWorld repeated visits (per seed)

`5` reach-goal achievements occurred across all `800` reach attempts across the five comparators (row `#1`, seed `12537909079058356672` `uniform-random`: `reach_I = -2,903` (`1` reach hit); row `#11`, seed `17574963289316489482` `uniform-random`: `reach_I = +212` (`2` reach hits); row `#14`, seed `4674256793494537710` `uniform-random`: `reach_I = -2,310` (`1` reach hit); row `#18`, seed `9606979904703699667` `uniform-random`: `reach_I = -2,288` (`1` reach hit)); all other seeds and arms recorded `reach_I = 0`.

| # | Seed | *v2* rew (*I*) | *r2a2cap* rew (*I*) | *v0* rew (*I*) | `uniform-random` rew (*I*) | `constant-action` rew | *v2* steps (us/step, MiB) | *r2a2cap* steps (us/step, MiB) | Parity |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---|
| 1 | `12537909079058356672` | 36.0 (0) | 36.0 (0) | 36.0 (0) | 32.0 (-2903) | 8.0 | 55,490 (1,939.7, 4.53) | 55,490 (1,304.9, 4.31) | EXACT |
| 2 | `5840076891181893616` | 27.0 (0) | 27.0 (0) | 30.0 (0) | 22.0 (0) | 8.0 | 79,019 (1,926.8, 4.52) | 79,019 (1,308.5, 4.36) | EXACT |
| 3 | `2349222633710030007` | 25.0 (0) | 25.0 (0) | 20.0 (0) | 24.0 (0) | 8.0 | 89,997 (1,906.9, 4.56) | 89,997 (1,297.6, 4.34) | EXACT |
| 4 | `11407175447156663126` | 39.0 (0) | 39.0 (0) | 34.0 (0) | 40.0 (0) | 8.0 | 43,031 (1,905.4, 4.55) | 43,031 (1,270.0, 4.36) | EXACT |
| 5 | `11382128439602951649` | 23.0 (0) | 23.0 (0) | 24.0 (0) | 24.0 (0) | 8.0 | 91,015 (1,908.9, 4.58) | 91,015 (1,296.4, 4.34) | EXACT |
| 6 | `18315899011727797113` | 29.0 (0) | 29.0 (0) | 25.0 (0) | 24.0 (0) | 8.0 | 75,361 (1,880.2, 4.58) | 75,361 (1,274.3, 4.34) | EXACT |
| 7 | `14948926831452857884` | 35.0 (0) | 35.0 (0) | 40.0 (0) | 37.0 (0) | 8.0 | 57,478 (1,914.7, 4.58) | 57,478 (1,334.5, 4.38) | EXACT |
| 8 | `17937714708525707388` | 35.0 (0) | 35.0 (0) | 28.0 (0) | 24.0 (0) | 8.0 | 56,457 (1,929.0, 4.56) | 56,457 (1,339.7, 4.34) | EXACT |
| 9 | `2725159181794680706` | 38.0 (0) | 38.0 (0) | 24.0 (0) | 24.0 (0) | 8.0 | 46,030 (1,902.6, 4.56) | 46,030 (1,319.5, 4.38) | EXACT |
| 10 | `16758403147786703908` | 31.0 (0) | 31.0 (0) | 26.0 (0) | 28.0 (0) | 8.0 | 68,948 (1,915.7, 4.58) | 68,948 (1,327.1, 4.36) | EXACT |
| 11 | `17574963289316489482` | 26.0 (0) | 26.0 (0) | 36.0 (0) | 26.0 (212) | 8.0 | 85,527 (1,928.9, 4.56) | 85,527 (1,322.0, 4.38) | EXACT |
| 12 | `2293595253584619069` | 27.0 (0) | 27.0 (0) | 18.0 (0) | 22.0 (0) | 8.0 | 80,987 (1,924.7, 4.56) | 80,987 (1,313.4, 4.38) | EXACT |
| 13 | `2539466575576767114` | 36.0 (0) | 36.0 (0) | 35.0 (0) | 12.0 (0) | 8.0 | 56,238 (1,916.8, 4.53) | 56,238 (1,301.1, 4.39) | EXACT |
| 14 | `4674256793494537710` | 40.0 (0) | 40.0 (0) | 31.0 (0) | 40.0 (-2310) | 8.0 | 42,797 (1,924.9, 4.56) | 42,797 (1,322.5, 4.38) | EXACT |
| 15 | `577092468831773267` | 24.0 (0) | 24.0 (0) | 35.0 (0) | 24.0 (0) | 8.0 | 88,016 (1,934.4, 4.55) | 88,016 (1,303.1, 4.34) | EXACT |
| 16 | `10965413397669108221` | 27.0 (0) | 27.0 (0) | 34.0 (0) | 24.0 (0) | 8.0 | 80,845 (1,991.1, 4.55) | 80,845 (1,347.2, 4.38) | EXACT |
| 17 | `4447510488983572601` | 39.0 (0) | 39.0 (0) | 37.0 (0) | 39.0 (0) | 8.0 | 45,027 (1,942.7, 4.58) | 45,027 (1,313.8, 4.38) | EXACT |
| 18 | `9606979904703699667` | 29.0 (0) | 29.0 (0) | 25.0 (0) | 41.0 (-2288) | 8.0 | 73,021 (1,954.0, 4.56) | 73,021 (1,305.2, 4.34) | EXACT |
| 19 | `8675999034318506543` | 32.0 (0) | 32.0 (0) | 32.0 (0) | 31.0 (0) | 8.0 | 67,640 (1,972.0, 4.55) | 67,640 (1,332.9, 4.38) | EXACT |
| 20 | `9529115895888340386` | 38.0 (0) | 38.0 (0) | 39.0 (0) | 40.0 (0) | 8.0 | 50,054 (1,966.3, 4.58) | 50,054 (1,334.4, 4.36) | EXACT |

### Suite B1 — Drifting contextual bandit, 100,000 steps (per seed)

| # | Seed | *v2* rew | *r2a2cap* rew | *v0* rew | `uniform-random` rew | `constant-action` rew | *v2* `τ_half` / `Δ_plast` / `ρ_plast` | Parity |
|---:|---|---:|---:|---:|---:|---:|---|---|
| 1 | `12537909079058356672` | 65,281.0 | 65,281.0 | 18,753.0 | 16,536.0 | 16,326.0 | 695 / +0.10700 / 1.29 | EXACT |
| 2 | `5840076891181893616` | 65,375.0 | 65,375.0 | 19,139.0 | 16,124.0 | 16,092.0 | 664 / +0.23120 / 1.66 | EXACT |
| 3 | `2349222633710030007` | 62,496.0 | 62,496.0 | 18,488.0 | 16,434.0 | 16,397.0 | 624 / +0.22244 / 1.72 | EXACT |
| 4 | `11407175447156663126` | 67,865.0 | 67,865.0 | 17,945.0 | 16,340.0 | 16,343.0 | 580 / +0.16932 / 1.44 | EXACT |
| 5 | `11382128439602951649` | 65,242.0 | 65,242.0 | 17,505.0 | 16,057.0 | 16,220.0 | 636 / +0.22728 / 1.71 | EXACT |
| 6 | `18315899011727797113` | 65,654.0 | 65,654.0 | 17,716.0 | 16,325.0 | 16,252.0 | 648 / +0.15988 / 1.42 | EXACT |
| 7 | `14948926831452857884` | 67,408.0 | 67,408.0 | 18,780.0 | 16,072.0 | 16,137.0 | 642 / +0.19768 / 1.55 | EXACT |
| 8 | `17937714708525707388` | 61,611.0 | 61,611.0 | 18,873.0 | 16,058.0 | 16,367.0 | 708 / +0.02124 / 1.06 | EXACT |
| 9 | `2725159181794680706` | 65,992.0 | 65,992.0 | 19,497.0 | 16,099.0 | 16,128.0 | 600 / +0.24936 / 1.80 | EXACT |
| 10 | `16758403147786703908` | 57,607.0 | 57,607.0 | 18,865.0 | 16,278.0 | 16,207.0 | 567 / +0.32328 / 2.41 | EXACT |
| 11 | `17574963289316489482` | 64,635.0 | 64,635.0 | 19,610.0 | 16,267.0 | 16,363.0 | 725 / +0.21384 / 1.69 | EXACT |
| 12 | `2293595253584619069` | 69,026.0 | 69,026.0 | 18,524.0 | 16,199.0 | 16,184.0 | 571 / +0.19664 / 1.55 | EXACT |
| 13 | `2539466575576767114` | 65,829.0 | 65,829.0 | 18,820.0 | 16,286.0 | 16,425.0 | 586 / +0.23872 / 1.78 | EXACT |
| 14 | `4674256793494537710` | 66,706.0 | 66,706.0 | 19,559.0 | 16,363.0 | 16,154.0 | 706 / +0.23008 / 1.74 | EXACT |
| 15 | `577092468831773267` | 66,304.0 | 66,304.0 | 19,905.0 | 16,260.0 | 16,278.0 | 624 / +0.34292 / 2.39 | EXACT |
| 16 | `10965413397669108221` | 67,932.0 | 67,932.0 | 19,325.0 | 16,227.0 | 16,371.0 | 603 / +0.13968 / 1.35 | EXACT |
| 17 | `4447510488983572601` | 65,685.0 | 65,685.0 | 17,980.0 | 16,278.0 | 16,235.0 | 663 / +0.19872 / 1.60 | EXACT |
| 18 | `9606979904703699667` | 68,016.0 | 68,016.0 | 17,774.0 | 16,214.0 | 16,122.0 | 537 / +0.17556 / 1.45 | EXACT |
| 19 | `8675999034318506543` | 63,923.0 | 63,923.0 | 19,376.0 | 16,219.0 | 16,220.0 | 656 / +0.24384 / 1.88 | EXACT |
| 20 | `9529115895888340386` | 67,252.0 | 67,252.0 | 17,941.0 | 16,206.0 | 16,145.0 | 593 / +0.27876 / 1.96 | EXACT |

### Suite B2 — Delayed-cue partial-observability stream, 200,000 steps (per seed)

| # | Seed | *v2* rew | *r2a2cap* rew | *v0* rew | `uniform-random` rew | `constant-action` rew | *v2* acc_J (D4/D8/D12) | *v2* `ρ_plast` | Parity |
|---:|---|---:|---:|---:|---:|---:|---|---|---|
| 1 | `12537909079058356672` | 10,642.82 | 10,642.82 | 8,619.40 | -498.18 | -477.48 | 0.4788 (0.474/0.490/0.470) | 1.13 | EXACT |
| 2 | `5840076891181893616` | 10,817.30 | 10,817.30 | 7,455.08 | -453.28 | -541.48 | 0.4845 (0.481/0.485/0.498) | 1.08 | EXACT |
| 3 | `2349222633710030007` | 10,548.76 | 10,548.76 | 8,396.90 | -443.80 | -533.48 | 0.4781 (0.473/0.484/0.484) | 1.00 | EXACT |
| 4 | `11407175447156663126` | 10,541.24 | 10,541.24 | 7,976.26 | -473.60 | -486.48 | 0.4762 (0.464/0.492/0.487) | 1.16 | EXACT |
| 5 | `11382128439602951649` | 10,515.12 | 10,515.12 | 7,925.42 | -427.90 | -515.48 | 0.4738 (0.465/0.480/0.496) | 1.08 | EXACT |
| 6 | `18315899011727797113` | 10,306.24 | 10,306.24 | 7,337.60 | -377.88 | -463.48 | 0.4692 (0.455/0.487/0.486) | 1.26 | EXACT |
| 7 | `14948926831452857884` | 10,359.56 | 10,359.56 | 7,806.08 | -394.94 | -492.48 | 0.4706 (0.457/0.488/0.486) | 1.10 | EXACT |
| 8 | `17937714708525707388` | 10,497.80 | 10,497.80 | 9,115.00 | -468.26 | -449.48 | 0.4758 (0.467/0.488/0.483) | 1.15 | EXACT |
| 9 | `2725159181794680706` | 10,930.58 | 10,930.58 | 7,694.30 | -531.40 | -452.48 | 0.4879 (0.485/0.500/0.471) | 1.09 | EXACT |
| 10 | `16758403147786703908` | 10,611.78 | 10,611.78 | 8,067.62 | -436.48 | -495.48 | 0.4794 (0.469/0.490/0.496) | 1.12 | EXACT |
| 11 | `17574963289316489482` | 10,426.00 | 10,426.00 | 7,293.40 | -440.88 | -550.48 | 0.4718 (0.458/0.492/0.481) | 1.14 | EXACT |
| 12 | `2293595253584619069` | 10,746.16 | 10,746.16 | 8,236.06 | -431.04 | -461.48 | 0.4802 (0.470/0.490/0.501) | 1.17 | EXACT |
| 13 | `2539466575576767114` | 10,533.56 | 10,533.56 | 6,938.96 | -474.52 | -461.48 | 0.4800 (0.476/0.487/0.478) | 1.09 | EXACT |
| 14 | `4674256793494537710` | 10,516.82 | 10,516.82 | 7,875.26 | -459.08 | -539.48 | 0.4755 (0.473/0.482/0.469) | 1.08 | EXACT |
| 15 | `577092468831773267` | 10,650.86 | 10,650.86 | 8,538.96 | -463.42 | -446.48 | 0.4794 (0.477/0.481/0.489) | 1.14 | EXACT |
| 16 | `10965413397669108221` | 10,721.04 | 10,721.04 | 7,178.28 | -483.24 | -400.48 | 0.4827 (0.475/0.488/0.506) | 1.15 | EXACT |
| 17 | `4447510488983572601` | 10,516.14 | 10,516.14 | 7,745.48 | -490.20 | -533.48 | 0.4782 (0.475/0.486/0.470) | 1.15 | EXACT |
| 18 | `9606979904703699667` | 10,337.14 | 10,337.14 | 7,840.92 | -338.90 | -465.48 | 0.4712 (0.461/0.489/0.469) | 1.15 | EXACT |
| 19 | `8675999034318506543` | 10,356.92 | 10,356.92 | 7,403.86 | -510.98 | -442.48 | 0.4703 (0.465/0.479/0.472) | 1.12 | EXACT |
| 20 | `9529115895888340386` | 10,546.40 | 10,546.40 | 7,550.74 | -426.82 | -555.48 | 0.4795 (0.475/0.489/0.475) | 1.11 | EXACT |

### Suite B3 — Non-stationary corridor options, 500,000 steps (per seed)

| # | Seed | *v2* rew | *r2a2cap* rew | *v0* rew | `uniform-random` rew | `constant-action` rew | *v2* `τ_half` / `Δ_plast` | Parity |
|---:|---|---:|---:|---:|---:|---:|---|---|
| 1 | `12537909079058356672` | 8.0 | 8.0 | 36.0 | 239.0 | 0.0 | 25,000 / +0.000056 | EXACT |
| 2 | `5840076891181893616` | 8.0 | 8.0 | 36.0 | 225.0 | 0.0 | 25,000 / +0.000048 | EXACT |
| 3 | `2349222633710030007` | 12.0 | 12.0 | 45.0 | 232.0 | 0.0 | 25,000 / -0.000024 | EXACT |
| 4 | `11407175447156663126` | 13.0 | 13.0 | 36.0 | 246.0 | 0.0 | 25,000 / -0.000064 | EXACT |
| 5 | `11382128439602951649` | 12.0 | 12.0 | 48.0 | 234.0 | 0.0 | 25,000 / -0.000072 | EXACT |
| 6 | `18315899011727797113` | 7.0 | 7.0 | 33.0 | 243.0 | 0.0 | 25,000 / -0.000152 | EXACT |
| 7 | `14948926831452857884` | 7.0 | 7.0 | 35.0 | 236.0 | 0.0 | 25,000 / +0.000008 | EXACT |
| 8 | `17937714708525707388` | 12.0 | 12.0 | 53.0 | 225.0 | 0.0 | 25,000 / -0.000024 | EXACT |
| 9 | `2725159181794680706` | 9.0 | 9.0 | 51.0 | 229.0 | 0.0 | 25,000 / +0.000016 | EXACT |
| 10 | `16758403147786703908` | 9.0 | 9.0 | 42.0 | 234.0 | 0.0 | 25,000 / -0.000104 | EXACT |
| 11 | `17574963289316489482` | 11.0 | 11.0 | 66.0 | 248.0 | 0.0 | 25,000 / -0.000040 | EXACT |
| 12 | `2293595253584619069` | 10.0 | 10.0 | 30.0 | 238.0 | 0.0 | 25,000 / +0.000144 | EXACT |
| 13 | `2539466575576767114` | 13.0 | 13.0 | 19.0 | 235.0 | 0.0 | 25,000 / +0.000088 | EXACT |
| 14 | `4674256793494537710` | 11.0 | 11.0 | 33.0 | 240.0 | 0.0 | 25,000 / -0.000040 | EXACT |
| 15 | `577092468831773267` | 10.0 | 10.0 | 51.0 | 259.0 | 0.0 | 25,000 / -0.000008 | EXACT |
| 16 | `10965413397669108221` | 1.0 | 1.0 | 82.0 | 231.0 | 0.0 | 25,000 / +0.000024 | EXACT |
| 17 | `4447510488983572601` | 14.0 | 14.0 | 32.0 | 241.0 | 0.0 | 25,000 / +0.000112 | EXACT |
| 18 | `9606979904703699667` | 11.0 | 11.0 | 47.0 | 241.0 | 0.0 | 25,000 / -0.000000 | EXACT |
| 19 | `8675999034318506543` | 14.0 | 14.0 | 14.0 | 232.0 | 0.0 | 25,000 / -0.000024 | EXACT |
| 20 | `9529115895888340386` | 12.0 | 12.0 | 13.0 | 232.0 | 0.0 | 25,000 / -0.000072 | EXACT |

### Suite B4 — Capacity-limited revisiting world, 1,000,000 steps (per seed)

| # | Seed | *v2* full (V3) | *r2a2cap* full (V3) | *v0* full (V3) | `uniform-random` full (V3) | `constant-action` | *v2* `τ_half` / `ρ_plast` | Parity |
|---:|---|---:|---:|---:|---:|---:|---|---|
| 1 | `12537909079058356672` | 440,497 (107,982) | 440,497 (107,982) | 158,927 (6,693) | 13,894 (3,525) | 0 | 311 / 0.98 | EXACT |
| 2 | `5840076891181893616` | 441,134 (111,026) | 441,134 (111,026) | 225,946 (55,571) | 13,944 (3,513) | 0 | 317 / 0.99 | EXACT |
| 3 | `2349222633710030007` | 441,805 (111,971) | 441,805 (111,971) | 215,085 (48,418) | 13,774 (3,337) | 0 | 295 / 1.02 | EXACT |
| 4 | `11407175447156663126` | 434,302 (108,799) | 434,302 (108,799) | 239,565 (56,165) | 13,908 (3,491) | 0 | 395 / 1.00 | EXACT |
| 5 | `11382128439602951649` | 436,356 (107,434) | 436,356 (107,434) | 195,530 (45,400) | 14,092 (3,471) | 0 | 352 / 0.98 | EXACT |
| 6 | `18315899011727797113` | 431,957 (104,838) | 431,957 (104,838) | 138,254 (28,643) | 13,784 (3,496) | 0 | 320 / 0.95 | EXACT |
| 7 | `14948926831452857884` | 438,328 (108,893) | 438,328 (108,893) | 253,543 (71,180) | 13,950 (3,396) | 0 | 318 / 1.01 | EXACT |
| 8 | `17937714708525707388` | 435,082 (108,093) | 435,082 (108,093) | 104,296 (3,594) | 13,961 (3,475) | 0 | 304 / 1.03 | EXACT |
| 9 | `2725159181794680706` | 439,467 (106,885) | 439,467 (106,885) | 242,704 (66,651) | 13,697 (3,440) | 0 | 332 / 0.96 | EXACT |
| 10 | `16758403147786703908` | 441,419 (109,346) | 441,419 (109,346) | 274,570 (81,329) | 14,237 (3,549) | 0 | 302 / 0.97 | EXACT |
| 11 | `17574963289316489482` | 431,841 (106,016) | 431,841 (106,016) | 237,813 (57,047) | 13,964 (3,451) | 0 | 335 / 0.96 | EXACT |
| 12 | `2293595253584619069` | 437,245 (108,353) | 437,245 (108,353) | 236,570 (35,548) | 14,074 (3,533) | 0 | 346 / 0.98 | EXACT |
| 13 | `2539466575576767114` | 436,771 (107,001) | 436,771 (107,001) | 206,209 (57,519) | 13,854 (3,483) | 0 | 335 / 0.96 | EXACT |
| 14 | `4674256793494537710` | 436,051 (105,342) | 436,051 (105,342) | 247,182 (57,364) | 13,837 (3,490) | 0 | 370 / 0.95 | EXACT |
| 15 | `577092468831773267` | 439,267 (108,741) | 439,267 (108,741) | 213,553 (57,413) | 13,832 (3,372) | 0 | 332 / 0.97 | EXACT |
| 16 | `10965413397669108221` | 427,471 (107,273) | 427,471 (107,273) | 207,219 (34,339) | 13,878 (3,548) | 0 | 398 / 1.00 | EXACT |
| 17 | `4447510488983572601` | 433,313 (105,764) | 433,313 (105,764) | 237,650 (47,561) | 13,754 (3,550) | 0 | 365 / 0.95 | EXACT |
| 18 | `9606979904703699667` | 439,132 (109,929) | 439,132 (109,929) | 247,386 (86,206) | 14,061 (3,471) | 0 | 330 / 1.02 | EXACT |
| 19 | `8675999034318506543` | 440,675 (108,121) | 440,675 (108,121) | 265,077 (67,684) | 13,964 (3,460) | 0 | 301 / 0.98 | EXACT |
| 20 | `9529115895888340386` | 434,457 (105,847) | 434,457 (105,847) | 247,198 (71,469) | 13,953 (3,457) | 0 | 376 / 0.95 | EXACT |
