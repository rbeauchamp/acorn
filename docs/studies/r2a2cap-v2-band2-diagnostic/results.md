# Band-2 comparative diagnostic results for R2-A2-Cap and repaired acorn-agent v2

## Plain-English overview

Imagine taking two experimental desert rovers out onto the same quiet proving ground after their blueprints have already passed every structural safety proof—knowing the real competition terrain remains sealed, and asking a simpler, sharper question: when trails wash out, landmarks move, and the desert stretches across a million steps, do these learning controllers actually keep adapting? That question anchors [Acorn's mission](../../../MISSION.md) and Rich Sutton's *Big World Hypothesis*, *one continuous experience stream*, *Options and Knowledge* architecture, and *Alberta Plan for Artificial Intelligence Research*. Mathematical proofs verify that an agent is **built right**; pre-registered off-repository diagnostic tracks reveal early whether its learning rules make it the **right agent** before anyone invests months writing million-step formal proofs about a broken mechanism.

Every single one of the **500 pre-registered runs**—five learners across five continual-learning courses over twenty brand-new seeds, totaling nearly 190 million unbroken steps—completed cleanly with zero crashes, zero timeouts, and zero protocol errors. Both active prototypes ran swiftly inside a flat four-megabyte memory envelope across a full million unbroken steps, showing zero memory growth and running dozens of times faster and leaner than the frozen original baseline. Yet their learning behavior split into a striking, informative surprise that immediately justified running a head-to-head comparison before wiring anything into the full agent:

1. **The new continual-learning prototype dominated the million-step revisiting course and hallway navigation, yet tripped a pre-registered hard hold on the shorter changing-choice course:** On the hardest long-horizon capacity test—one million unbroken steps cycling through fifty shifting worlds four times over—the new learner crushed every rival across all twenty seeds, earning more than four times the reward of the repaired second-generation prototype, nearly double the frozen original baseline, and thirty times a random baseline, while recovering roughly four times faster after every world shift and actually **gaining** adaptability across the million steps instead of decaying. It also beat every rival on all twenty seeds at walking smoothly down changing hallways without stalling, while honestly matching the expected guessing ceiling for a memoryless learner when a clue disappears several steps before the turn. Surprisingly, however, on the shorter hundred-thousand-step changing-choice course, it adapted noticeably more slowly than on the million-step course and trailed the repaired second-generation prototype on fifteen of twenty seeds—crossing the exact pre-registered threshold that puts integration on hold until a formal causal autopsy explains why the same learner thrived across fifty shifting two-step lock worlds yet lagged on twenty shifting eight-situation worlds.

2. **The two combined changes to the second-generation prototype coincided with large descriptive adaptability gains, yet left every single failure gate open:** Compared with the earlier baseline study on a separate set of twenty seeds, the repaired second-generation prototype—which bundled a new spread of fast-to-slow memory decay rates together with removing its alternating-step action bug, leaving their separate effects to single-change causal autopsy—jumped dramatically on shifting rewards, beat the frozen original baseline across all twenty seeds on the changing-choice course, and nearly doubled its million-step revisiting score. Even so, it still fell below the early-adaptation bar on seventeen of twenty seeds on the changing-choice course, fell back to guessing when a clue disappeared before a turn despite those new memory decay rates, performed more than ten times worse than random moves in shifting multi-step landmark rooms, and lost adaptability steadily across the million-step revisiting course.

3. **Rich spatial grids and multi-step landmark rooms remain unsolved by every unmodified learner:** Neither active prototype nor the frozen original baseline achieved a single repeated-visit reach goal in the spatial grid world, and all three learning agents wandered far worse than random moves through the shifting two-hallway landmark rooms.

Far from being a dead end, this outcome is exactly what Acorn's three-band scientific discipline was designed to produce. One clean diagnostic run showed that the new continual learner sustained million-step continual adaptability inside four megabytes of memory across all twenty seeds, observed large descriptive reward gains in the second-generation prototype following its two combined changes without rescuing its short-term memory or long-horizon retention (pending single-change causal autopsy to separate their effects), and caught an unexpected hundred-thousand-step changing-choice anomaly **before** writing months of integration code or agent-specific proof stacks. Under the pre-registered decision rules, integration stays held pending a strict causal autopsy of the changing-choice surprise and those combined shifts, while off-repository exploration of genuine short-term memory stays open and every formal proof gate and blind evaluation arena remains completely untouched.

---

**Study identity and evidentiary standing:**

- **Protocol:** [protocol.md](protocol.md) (`Protocol revision 1`, immutable after pre-registration).
- **Manifest:** [study-manifest.json](study-manifest.json) (`status: "completed"`, `band: "band2_diagnostic"`, `acceptance_standing: "none"`, `owner_run_authorization: "authorized_2026-12-10"`).
- **Seed list:** [seeds.txt](seeds.txt) (`20` brand-new deterministic SHA-256-derived seeds; zero redraws, zero exclusions).
- **Raw archive manifest:** [raw-manifest.sha256](raw-manifest.sha256) (`2,002` unedited raw observation files; SHA-256 `72cc4c8497ff4f1b308d9bbbff7c18cadfe8f529f80b663cb8529675bd5b3f83`).
- **Immutable evaluated commit:** `8150a5325ef32c6636ba2d955a8985260c56946a` (verified byte-identical `lean/`, `packages/`, and `scripts/` to registering commit `30a3cc81b4ae68e991234f4f2f4289872ac17b78`, PR [#584](https://github.com/rbeauchamp/acorn/pull/584)).
- **Matrix A (*r2a2cap*, OR-4) primary verdict:** **`FALSIFIED-OR4-PLASTICITY`** (secondary flags: `EXPECTED-MEMORY-ABSENT`, `FALSIFIED-ENCODER`, `FALSIFIED-MULTI-STEP-CONTROL`; runtime/RSS check: **PASSED**; B2 leakage check: **PASSED**; B2 corridor progress: **PASSED**; B4 million-step revisiting: **PASSED**).
- **Matrix B (post-#566 *v2*) primary verdict:** **`FALSIFIED-PLASTICITY`** (triggered verdicts in causal order: `FALSIFIED-PLASTICITY`, `FALSIFIED-MEMORY`, `FALSIFIED-ENCODER`, `FALSIFIED-OPTIONS-PLANNING`, `FALSIFIED-CAPACITY-EXPLORATION`; runtime/RSS check: **PASSED**).
- **Joint comparative disposition:** **`Rule 5 (Hard hold)`**; **`OR-1 (#17) remains unparked for off-repo Phase-0 exploration`**.

## Pre-registered triage verdicts and joint disposition

### Matrix A — Primary candidate subject (*r2a2cap*, OR-4)

Matrix A evaluates seven strictly total, mutually exclusive rules top-to-bottom (`(1) FALSIFIED-RUNTIME` → `(2) UNEXPECTED-MEMORY-LEAK-AUDIT` → `(3) FALSIFIED-OR4-PLASTICITY` → `(4) FALSIFIED-FEEDFORWARD-CORRIDOR` → `(5) FALSIFIED-CAPACITY-EXPLORATION` → `(6) ALL-SUITE-DIAGNOSTIC-CLEARED` → `(7) OR4-PLASTICITY-CLEARED`), while recording every triggered predicate and secondary diagnostic/structural-control flag verbatim.

| Precedence & rule (*r2a2cap*) | Verdict / flag | Status | Observed values vs. pre-registered threshold | Implicated *r2a2cap* subsystem | Triage disposition |
|---:|---|---|---|---|---|
| 1 | `FALSIFIED-RUNTIME` | **PASSED** | Max median latency `1.16 ms/step <= 50 ms/step` (range `0.16`–`1.16 ms/step`); B4 median `RSS_100 / RSS_25 = 1.0000 <= 2.0` (`4.08 MiB` flat); `M_r2a2cap = 0`, all `M_c = 0` | `AcornPrimitives.R2A2Cap` runtime & wire transport | Runtime/memory envelope verified clean |
| 2 | `UNEXPECTED-MEMORY-LEAK-AUDIT` | **PASSED** | B2 median `acc_J = 0.4798 < 0.60` (turn-only `0.4982`, flat across `D = 4/8/12`: `0.4776` / `0.4823` / `0.4833`) | Wire driver / B2 stream generator | Zero cue leakage; structurally feedforward control confirmed |
| 3 | `FALSIFIED-OR4-PLASTICITY` | **TRIGGERED (PRIMARY)** | **Single clause tripped:** decisively trailed post-#566 *v2* on B1 *R*_cum (`L_v2 = 15 >= 15`, `W = 5`, mean diff `-634.95`, 95% CI `[-1,187.30, -106.20]`). All four other B1 clauses **PASSED**: cleared `uniform-random` (`20–0`, `+6,892.25`) and `constant-action` (`20–0`, `+6,910.55`), crushed *v0* (`20–0`, `+4,430.20`), `ρ_plast = 1.0565 >= 0.70` (`18/20`), `τ_half = 1,192.0 < 3,500` | Sparse bank / capped log step-size updates / G&T (`AcornPrimitives.R2A2Cap`) | **Hard hold (Joint Rule 5):** hold `#19` → `#464` integration and `#276`/`#464` proofs pending mandatory `hard-to-vary` B1 autopsy |
| 4 | `FALSIFIED-FEEDFORWARD-CORRIDOR` | **PASSED** | B2 *R*_cum cleared `uniform-random` (`20–0`, `+9,846.25`), `constant-action` (`20–0`, `+9,927.57`), *v0* (`20–0`, `+1,368.77`), and post-#566 *v2* (`20–0`, `+4,270.69`); `τ_half = 250.0`, `ρ_plast = 1.4182` (`20/20`) | 1-step SARSA corridor traversal under distractors | Best corridor-progress learner in the study (`9,419.39` vs. `8,050.63` *v0* and `5,148.70` *v2*) |
| 5 | `FALSIFIED-CAPACITY-EXPLORATION` | **PASSED** | B4 full-stream *R*_cum `418,319.85` cleared `uniform-random` (`20–0`, `+404,394.35`), `constant-action` (`20–0`), *v0* (`20–0`, `+205,669.20`), and *v2* (`20–0`, `+322,689.95`); Visit 3 beat `uniform-random` (`20–0`, `+102,722.6`); `ρ_plast = 1.0789 >= 0.70` (`20/20`); `τ_half = 406.5 < 3,500` | Sparse bank + capped log step sizes + G&T over `50`-regime revisits | Strongest continual learner across `1,000,000` steps (`4.37×` *v2*, `1.97×` *v0*, rising plasticity `ρ = 1.0789`) |
| Sec. 1 | `EXPECTED-MEMORY-ABSENT` | **RECORDED (structural control)** | Rules (1)–(2) passed and B2 median `acc_J = 0.4798 < 0.60` (descriptive `acc_J(12) = 0.4833`) | Explicit feedforward boundary (zero recurrent RTU state) | Confirms empirically that **OR-1** ([#17](https://github.com/rbeauchamp/acorn/issues/17)) recurrent latching remains mandatory beside `R2A2Cap` |
| Sec. 2 | `FALSIFIED-ENCODER` | **TRIGGERED (secondary)** | Suite A: `0` reach-goal achievements (`reach_I = 0` on `20/20` seeds; vs. `uniform-random` and `constant-action` both `W = 0 < 15`, `T = 20`); secondary total reward `22.25` vs. `uniform-random` `27.30` (`6/12/2`) and *v0* `28.65` (`5/13/2`) | Fixed `32`-bucket hashed token projection (`encodeObsCosted`) | High-token observation representation remains open under **OR-2** ([#18](https://github.com/rbeauchamp/acorn/issues/18)) |
| Sec. 3 | `FALSIFIED-MULTI-STEP-CONTROL` | **TRIGGERED (secondary)** | B3: `18.70` lost **`0–20`** to `uniform-random` (`236.15`, `W = 0 < 15`) and **`3–17`** to *v0* (`39.55`, `L_v0 = 17 >= 15`); `τ_half = 25,000.0 >= 17,500`; `ρ_plast = undefined` (`0/20`) | Explicit structural boundary (zero options / planning + 1-step SARSA) | Multi-step landmark navigation remains open under **OR-2** ([#18](https://github.com/rbeauchamp/acorn/issues/18)) and **OR-3** ([#15](https://github.com/rbeauchamp/acorn/issues/15)) |

### Matrix B — Co-primary subject (post-#566 *v2*, exact comparability to baseline study)

Matrix B applies the exact six-predicate causal-order matrix of [v2-baseline-diagnostic](../v2-baseline-diagnostic/protocol.md#falsification-to-or-triage-decision-matrix) with zero goalpost movement.

| Causal order | Verdict row | Status | Observed trigger values vs. pre-registered threshold | Direct PR #566 causal question answered |
|---:|---|---|---|---|
| 1 | `FALSIFIED-RUNTIME` | **PASSED** | Max *v2* median latency `1.57 ms/step <= 50 ms/step` (`0.37`–`1.57 ms/step`); B4 median `RSS_100 / RSS_25 = 1.0000 <= 2.0` (`4.07 MiB` flat); `M_v2 = 0`, all `M_c = 0` | PR #566 preserved flat `~4.1 MiB` RSS and fast step throughput |
| 2 | `FALSIFIED-PLASTICITY` | **TRIGGERED (PRIMARY)** | B1: `ρ_plast = undefined` (`3/20` seeds reached `δ_B1 = 0.05`; mean early excess `+0.03886`, late `+0.09298`). Notably, post-#566 *v2* achieved higher B1 reward than pre-#566 *v2* in the descriptive cross-seed reference (`23,773.50` vs. `16,552.10`; `20–0` over random, constant, and *v0*; `τ_half = 746.5 < 3,500`), yet slow early-block warmup left `17/20` seeds below `δ_B1 = 0.05` | Unexpected descriptive shift: PR #566's combined two changes (`v2InitialNuLog` and `v2DefaultActionBonus_eq_none`) coincided with higher cross-seed B1 reward and lower `τ_half` pending single-mechanism autopsy isolation, yet unchanged `CompactTrunk` still failed the early-learning `ρ_plast` gate |
| 3 | `FALSIFIED-MEMORY` | **TRIGGERED (secondary)** | B2: median `acc_J = 0.4602 < 0.60`; median `acc_J(12) = 0.4483 < 0.55` (`D = 4/8/12`: `0.4630` / `0.4645` / `0.4483`); turn-only accuracy `0.4995` (exact chance). Cleared baselines on corridor reward (`20–0`), `ρ_plast = 0.9972` (`19/20`), `τ_half = 250.0`, yet lost `0–20` to both *v0* and *r2a2cap* | Direct negative answer: PR #566's multi-timescale RTU poles (`v2InitialNuLog`) did **not** rescue delayed-cue memory under instantaneous `updateTrunkAndRtuCosted` (`turn_acc = 0.4995`) |
| 4 | `FALSIFIED-ENCODER` | **TRIGGERED (secondary)** | Suite A: `0` reach-goal achievements (`reach_I = 0` on `20/20` seeds; vs. random and constant `W = 0 < 15`, `T = 20`); secondary total reward `21.05` vs. random `27.30` (`4/15/1`) and *v0* `28.65` (`5/14/1`) | Expected control: unchanged `16`-bucket hashed encoder remained falsified |
| 5 | `FALSIFIED-OPTIONS-PLANNING` | **TRIGGERED (secondary)** | B3: `16.70` lost **`0–20`** to `uniform-random` (`236.15`, `W = 0 < 15`) and **`2–18`** to *v0* (`39.55`, `L_v0 = 18 >= 15`); `τ_half = 25,000.0 >= 17,500`; `ρ_plast = undefined` (`0/20`) | Direct negative answer: removing the odd-step option-value hijack did **not** rescue B3 (`16.70` vs. pre-#566 `23.50`, descriptive cross-seed reference) |
| 6 | `FALSIFIED-CAPACITY-EXPLORATION` | **TRIGGERED (secondary)** | B4: `τ_half = 3,734.5 >= 3,500`; `ρ_plast = 0.7307` (`20/20`, decaying `0.1095 → 0.0990 → 0.0886 → 0.0854`, `Δ_plast = -0.02408`). Cleared `uniform-random` (`20–0` full, `19–1` Visit 3) and `constant-action` (`20–0`), yet lost **`1–19`** to *v0* and **`0–20`** to *r2a2cap* | Descriptive cross-seed reference: nearly doubled pre-#566 B4 reward (`95,630` vs. `52,199`) under PR #566's combined two changes pending single-mechanism autopsy isolation, yet still failed `τ_half`, decayed across revisits, and trailed *r2a2cap* by `4.37×` |

### Joint comparative disposition

- **Integration disposition:** **`Rule 5 (Hard hold)`** — Because *r2a2cap* triggered Matrix A Rule 3 (`FALSIFIED-OR4-PLASTICITY`) solely via decisively trailing post-#566 *v2* on B1 cumulative reward (`W = 5, L = 15, T = 0`, mean diff `−634.95`, 95% CI `[−1,187.30, −106.20]`, `Δτ_half = +360.0` steps), `#19` (`R2A2Cap`) integration into *v2* and `#276`/`#464` agent-specific proof stacks stay **held** until a mandatory `hard-to-vary` (*EMPIRICAL* mode) causal autopsy diagnoses the B1 deficit relative to *r2a2cap*'s overwhelming dominance on B2 (`+4,270.69`, `20–0`) and B4 (`+322,689.95`, `20–0`).
- **OR-1 sequencing disposition:** **`OR-1 (#17) remains unparked for off-repo Phase-0 exploration`** — Matrix A Rules 1–2 and Matrix B `FALSIFIED-RUNTIME` all cleared cleanly, while post-#566 *v2* tripped `FALSIFIED-MEMORY` on B2 (`acc_J = 0.4602 < 0.60`, `acc_J(12) = 0.4483 < 0.55`, `turn_acc = 0.4995`) and feedforward *r2a2cap* recorded `EXPECTED-MEMORY-ABSENT` (`acc_J = 0.4798`, `turn_acc = 0.4982`). Neither active prototype currently possesses working delayed-cue recurrent memory.

### What this study establishes and what it does not establish

- **What it establishes (comparative diagnostic falsification):** At immutable commit `8150a5325ef32c6636ba2d955a8985260c56946a`, both `Acorn.R2A2Cap.r2a2CapWireFactory` and post-#566 `Acorn.V2.Agent.v2WireFactory` execute stably across `10^5`–`10^6` unbroken wire steps inside a flat `4.0`–`4.4 MiB` RSS envelope with zero crashes or protocol violations. On long-horizon continual plasticity (B4, `1,000,000` steps across `50` revisited regimes) and distractor corridor traversal (B2, `200,000` steps), unmodified *r2a2cap* decisively beats **every** comparator `20–0` (`0.4183` vs. `0.2127` *v0* and `0.0956` *v2* on B4; `9,419` vs. `8,051` *v0* and `5,149` *v2* on B2) with rising plasticity (`ρ_plast = 1.0789` on B4, `1.4182` on B2) and `τ_half = 406.5` steps on B4. Yet on B1 (`100,000` steps, `8` contexts × `8` actions), *r2a2cap* attains only `0.2314` reward/step (`τ_half = 1,192.0`) and loses `5–15` to post-#566 *v2* (`0.2377` reward/step, `τ_half = 746.5`), tripping `FALSIFIED-OR4-PLASTICITY` and Joint Rule 5 (`Hard hold`). Simultaneously, post-#566 *v2* shows large reward gains over pre-#566 *v2* on B1, B2, and B4 (descriptive cross-seed reference), yet remains falsified on all five learning predicates: its multi-timescale RTU poles remain cue-blind on B2 (`turn_acc = 0.4995`), removing the odd-step hijack did not rescue B3 (`16.70` vs. `236.15` random), early B1 warmup stayed below `δ_B1 = 0.05` on `17/20` seeds, and B4 decayed across revisits (`ρ_plast = 0.7307`, `τ_half = 3,734.5`).
- **What it does not establish:** This study carries `acceptance_standing: "none"`. It does not alter any Band-1 formal proof, does not weaken `policy: forbid` for tests-as-evidence in `.no-mistakes.yaml`, does not change [prior-art review](../../prior-art-review.md#current-default-qualification), and does not touch `docs/pareto-frontier.json` Stage-2 cells (all Band-3 Stage-2 cells remain `UNKNOWN`). It does not authorize immediate `#19` → `#464` integration edits or additional unauthorized learner runs; any single-mechanism counterfactual stepping copies of Acorn learners requires separate explicit owner run authorization per [protocol.md](protocol.md#mandatory-post-run-causal-autopsy-hard-to-vary-empirical-mode). Because Suite A saw zero reach-goal achievements by any learning arm (`0` across `600` learner reach attempts; `2` accidental Visit-0 hits by `uniform-random` yielding negative reach *I*), Suite A does not measure post-achievement reach retention.

## Suite-level results

### Arm-level performance across all five suites

Every arm completed `20` of `20` pre-registered seeds (`M = 0`, `0` derived-check violations, `189,613,401` total unbroken wire steps). Suite A steps vary per seed because achieved goals end attempts early (maximum `136,000` steps); Suite B horizons are exact (`100,000`, `200,000`, `500,000`, and `1,000,000` steps).

| Suite | Comparator | Valid / 20 | Mean cumulative reward | Median cumulative reward | Range [min, max] | Mean reward/step | Suite-specific diagnostic summary |
|---|---|---:|---:|---:|---|---:|---|
| Suite A (GridWorld) | *r2a2cap* | 20/20 (M=0) | 22.25 | 23.50 | [10.00, 37.00] | 0.000286 | reach *I* = 0.00 (med 0.00); reach = 0.00, collect/craft = 14.25, survive = 8.00; mean steps = 93,830.1 |
| Suite A (GridWorld) | *v2* | 20/20 (M=0) | 21.05 | 21.00 | [8.00, 40.00] | 0.000273 | reach *I* = 0.00 (med 0.00); reach = 0.00, collect/craft = 13.05, survive = 8.00; mean steps = 97,170.4 |
| Suite A (GridWorld) | *v0* | 20/20 (M=0) | 28.65 | 29.50 | [16.00, 40.00] | 0.000439 | reach *I* = 0.00 (med 0.00); reach = 0.00, collect/craft = 20.65, survive = 8.00; mean steps = 74,621.6 |
| Suite A (GridWorld) | `uniform-random` | 20/20 (M=0) | 27.30 | 24.00 | [15.00, 40.00] | 0.000422 | reach *I* = -229.20 (med 0.00); reach = 0.10, collect/craft = 19.20, survive = 8.00; mean steps = 79,047.9 |
| Suite A (GridWorld) | `constant-action` | 20/20 (M=0) | 8.00 | 8.00 | [8.00, 8.00] | 0.000059 | reach *I* = 0.00 (med 0.00); reach = 0.00, collect/craft = 0.00, survive = 8.00; mean steps = 136,000.0 |
| B1 (Bandit, 100k) | *r2a2cap* | 20/20 (M=0) | 23,138.55 | 23,066.00 | [20,841.00, 25,297.00] | 0.231386 | early excess +0.07434, late +0.08073; `τ_half` = 1,192.0; `ρ_plast` = 1.0565 (18/20) |
| B1 (Bandit, 100k) | *v2* | 20/20 (M=0) | 23,773.50 | 24,063.50 | [20,949.00, 25,286.00] | 0.237735 | early excess +0.03886, late +0.09298; `τ_half` = 746.5; `ρ_plast` = undefined (no early learning) (3/20) |
| B1 (Bandit, 100k) | *v0* | 20/20 (M=0) | 18,708.35 | 18,792.50 | [17,351.00, 20,337.00] | 0.187084 | early excess +0.01166, late +0.03206; `τ_half` = 5,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B1 (Bandit, 100k) | `uniform-random` | 20/20 (M=0) | 16,246.30 | 16,232.00 | [16,074.00, 16,472.00] | 0.162463 | early excess +0.00000, late +0.00000; `τ_half` = 5,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B1 (Bandit, 100k) | `constant-action` | 20/20 (M=0) | 16,228.00 | 16,235.00 | [16,058.00, 16,407.00] | 0.162280 | early excess +0.00096, late -0.00054; `τ_half` = 5,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B2 (Delayed-Cue, 200k) | *r2a2cap* | 20/20 (M=0) | 9,419.39 | 9,435.21 | [9,082.02, 9,527.68] | 0.047097 | med acc_J = 0.4798 (turn 0.4982; D=4/8/12: 0.4776/0.4823/0.4833); `τ_half` = 250.0; `ρ_plast` = 1.4182 (20/20) |
| B2 (Delayed-Cue, 200k) | *v2* | 20/20 (M=0) | 5,148.70 | 5,562.62 | [3,032.38, 6,254.92] | 0.025744 | med acc_J = 0.4602 (turn 0.4995; D=4/8/12: 0.4630/0.4645/0.4483); `τ_half` = 250.0; `ρ_plast` = 0.9972 (19/20) |
| B2 (Delayed-Cue, 200k) | *v0* | 20/20 (M=0) | 8,050.63 | 8,191.16 | [6,023.30, 8,997.20] | 0.040253 | med acc_J = 0.4548 (turn 0.5011; D=4/8/12: 0.4521/0.4627/0.4674); `τ_half` = 250.0; `ρ_plast` = 1.1587 (20/20) |
| B2 (Delayed-Cue, 200k) | `uniform-random` | 20/20 (M=0) | -426.86 | -416.10 | [-539.02, -354.70] | -0.002134 | med acc_J = 0.2520 (turn 0.5037; D=4/8/12: 0.2510/0.2518/0.2540); `τ_half` = 50,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B2 (Delayed-Cue, 200k) | `constant-action` | 20/20 (M=0) | -508.18 | -509.48 | [-588.48, -438.48] | -0.002541 | med acc_J = 0.4990 (turn 0.4990; D=4/8/12: 0.4971/0.5060/0.5007); `τ_half` = 50,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B3 (Corridor, 500k) | *r2a2cap* | 20/20 (M=0) | 18.70 | 19.50 | [11.00, 26.00] | 0.000037 | early excess -0.00041, late -0.00045; `τ_half` = 25,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B3 (Corridor, 500k) | *v2* | 20/20 (M=0) | 16.70 | 16.50 | [6.00, 32.00] | 0.000033 | early excess -0.00045, late -0.00044; `τ_half` = 25,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B3 (Corridor, 500k) | *v0* | 20/20 (M=0) | 39.55 | 37.50 | [4.00, 76.00] | 0.000079 | early excess -0.00039, late -0.00041; `τ_half` = 25,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B3 (Corridor, 500k) | `uniform-random` | 20/20 (M=0) | 236.15 | 236.50 | [214.00, 260.00] | 0.000472 | early excess +0.00000, late +0.00000; `τ_half` = 25,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B3 (Corridor, 500k) | `constant-action` | 20/20 (M=0) | 0.00 | 0.00 | [0.00, 0.00] | 0.000000 | early excess -0.00049, late -0.00047; `τ_half` = 25,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B4 (Revisiting, 1M) | *r2a2cap* | 20/20 (M=0) | 418,319.85 | 417,374.50 | [410,037.00, 426,986.00] | 0.418320 | visits r/step [0.39396, 0.42829, 0.42622, 0.42481]; `τ_half` = 406.5; `ρ_plast` = 1.0789 (20/20) |
| B4 (Revisiting, 1M) | *v2* | 20/20 (M=0) | 95,629.90 | 96,016.00 | [46,031.00, 134,342.00] | 0.095630 | visits r/step [0.10949, 0.09900, 0.08861, 0.08543]; `τ_half` = 3,734.5; `ρ_plast` = 0.7307 (20/20) |
| B4 (Revisiting, 1M) | *v0* | 20/20 (M=0) | 212,650.65 | 211,758.00 | [105,246.00, 285,524.00] | 0.212651 | visits r/step [0.23245, 0.22281, 0.21159, 0.18375]; `τ_half` = 1,744.5; `ρ_plast` = 0.8388 (20/20) |
| B4 (Revisiting, 1M) | `uniform-random` | 20/20 (M=0) | 13,925.50 | 13,910.50 | [13,679.00, 14,162.00] | 0.013925 | visits r/step [0.01390, 0.01392, 0.01396, 0.01392]; `τ_half` = 5,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B4 (Revisiting, 1M) | `constant-action` | 20/20 (M=0) | 0.00 | 0.00 | [0.00, 0.00] | 0.000000 | visits r/step [0.00000, 0.00000, 0.00000, 0.00000]; `τ_half` = 5,000.0; `ρ_plast` = undefined (no early learning) (0/20) |

### Paired comparisons — primary candidate (*r2a2cap* minus comparator, 20 paired seeds)

Win counts (*W*), losses (*L*), ties (*T*), and missing pairs (*M*) are exact across the 20 paired seeds. Exact Clopper–Pearson 95% intervals (`[lower(W), upper(W+M)]`, rounded conservatively outward to 3 decimal places per [protocol.md](protocol.md#pre-registered-metrics-and-statistical-uncertainty)) give finite-sample uncertainty on the population win fraction. Mean paired differences and `τ_half` median differences carry descriptive 10,000-resample percentile bootstrap 95% CIs (`SHA-256("acorn/r2a2cap-v2-band2-diagnostic/r1/bootstrap")`, never exact bounds).

| Suite & metric | Comparator | W / L / T / M | Exact Clopper–Pearson 95% CI | Mean diff *D* (*r2a2cap* − comp) | Descriptive bootstrap 95% CI | Median `Δτ_half` [95% CI] |
|---|---|---|---:|---:|---|---|
| Suite A: reach *I* (primary) | *v2* | 0 / 0 / 20 / 0 | [0.000, 0.169] | +0.00 | [+0.00, +0.00] | — |
| Suite A: reach *I* (primary) | *v0* | 0 / 0 / 20 / 0 | [0.000, 0.169] | +0.00 | [+0.00, +0.00] | — |
| Suite A: reach *I* (primary) | `uniform-random` | 0 / 0 / 20 / 0 | [0.000, 0.169] | +229.20 | [+0.00, +599.90] | — |
| Suite A: reach *I* (primary) | `constant-action` | 0 / 0 / 20 / 0 | [0.000, 0.169] | +0.00 | [+0.00, +0.00] | — |
| Suite A: total reward (secondary) | *v2* | 10 / 8 / 2 / 0 | [0.271, 0.729] | +1.20 | [-4.40, +6.80] | — |
| Suite A: total reward (secondary) | *v0* | 5 / 13 / 2 / 0 | [0.086, 0.492] | -6.40 | [-11.40, -1.25] | — |
| Suite A: total reward (secondary) | `uniform-random` | 6 / 12 / 2 / 0 | [0.118, 0.543] | -5.05 | [-9.65, -0.80] | — |
| Suite A: total reward (secondary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +14.25 | [+10.60, +17.95] | — |
| B1: total reward (primary) | *v2* | 5 / 15 / 0 / 0 | [0.086, 0.492] | -634.95 | [-1,187.30, -106.20] | +360.0 [+147.5, +565.5] |
| B1: total reward (primary) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +4,430.20 | [+3,842.30, +5,046.76] | -3,366.5 [-3,740.0, -845.0] |
| B1: total reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +6,892.25 | [+6,400.53, +7,364.46] | -3,808.0 [-3,973.5, -3,662.5] |
| B1: total reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +6,910.55 | [+6,424.57, +7,371.20] | -3,808.0 [-3,973.5, -3,662.5] |
| B2: total reward (primary) | *v2* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +4,270.69 | [+3,900.57, +4,678.63] | +0.0 [+0.0, +0.0] |
| B2: total reward (primary) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +1,368.77 | [+1,058.51, +1,730.97] | +0.0 [+0.0, +0.0] |
| B2: total reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +9,846.25 | [+9,790.41, +9,890.45] | -49,750.0 [-49,750.0, -49,750.0] |
| B2: total reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +9,927.57 | [+9,875.37, +9,971.85] | -49,750.0 [-49,750.0, -49,750.0] |
| B3: total reward (primary) | *v2* | 11 / 8 / 1 / 0 | [0.315, 0.770] | +2.00 | [-1.70, +5.75] | +0.0 [+0.0, +0.0] |
| B3: total reward (primary) | *v0* | 3 / 17 / 0 / 0 | [0.032, 0.379] | -20.85 | [-29.10, -12.85] | +0.0 [+0.0, +0.0] |
| B3: total reward (primary) | `uniform-random` | 0 / 20 / 0 / 0 | [0.000, 0.169] | -217.45 | [-222.80, -212.10] | +0.0 [+0.0, +0.0] |
| B3: total reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +18.70 | [+16.90, +20.45] | +0.0 [+0.0, +0.0] |
| B4: full-stream reward (primary) | *v2* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +322,689.95 | [+312,837.49, +333,611.48] | -3,295.0 [-4,122.0, -2,804.0] |
| B4: full-stream reward (primary) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +205,669.20 | [+189,568.71, +222,826.18] | -1,323.5 [-1,470.0, -1,106.0] |
| B4: full-stream reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +404,394.35 | [+402,265.17, +406,590.10] | -4,593.5 [-4,648.5, -4,573.0] |
| B4: full-stream reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +418,319.85 | [+416,271.23, +420,445.03] | -4,593.5 [-4,648.5, -4,573.0] |
| B4: Visit 3 reward (primary gate) | *v2* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +84,846.90 | [+81,114.95, +88,918.25] | — |
| B4: Visit 3 reward (primary gate) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +60,266.00 | [+51,629.51, +69,731.95] | — |
| B4: Visit 3 reward (primary gate) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +102,722.65 | [+102,035.44, +103,376.66] | — |
| B4: Visit 3 reward (primary gate) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +106,203.30 | [+105,519.10, +106,875.51] | — |

### Paired comparisons — co-primary post-#566 *v2* (*v2* minus comparator, 20 paired seeds)

Win counts (*W*), losses (*L*), ties (*T*), and missing pairs (*M*) are exact across the 20 paired seeds. Exact Clopper–Pearson 95% intervals (`[lower(W), upper(W+M)]`, rounded conservatively outward to 3 decimal places per [protocol.md](protocol.md#pre-registered-metrics-and-statistical-uncertainty)) give finite-sample uncertainty on the population win fraction. Mean paired differences and `τ_half` median differences carry descriptive 10,000-resample percentile bootstrap 95% CIs (`SHA-256("acorn/r2a2cap-v2-band2-diagnostic/r1/bootstrap")`, never exact bounds).

| Suite & metric | Comparator | W / L / T / M | Exact Clopper–Pearson 95% CI | Mean diff *D* (*v2* − comp) | Descriptive bootstrap 95% CI | Median `Δτ_half` [95% CI] |
|---|---|---|---:|---:|---|---|
| Suite A: reach *I* (primary) | *v0* | 0 / 0 / 20 / 0 | [0.000, 0.169] | +0.00 | [+0.00, +0.00] | — |
| Suite A: reach *I* (primary) | `uniform-random` | 0 / 0 / 20 / 0 | [0.000, 0.169] | +229.20 | [+0.00, +599.90] | — |
| Suite A: reach *I* (primary) | `constant-action` | 0 / 0 / 20 / 0 | [0.000, 0.169] | +0.00 | [+0.00, +0.00] | — |
| Suite A: total reward (secondary) | *v0* | 5 / 14 / 1 / 0 | [0.086, 0.492] | -7.60 | [-12.15, -2.90] | — |
| Suite A: total reward (secondary) | `uniform-random` | 4 / 15 / 1 / 0 | [0.057, 0.437] | -6.25 | [-10.90, -1.65] | — |
| Suite A: total reward (secondary) | `constant-action` | 17 / 0 / 3 / 0 | [0.621, 0.968] | +13.05 | [+9.15, +17.10] | — |
| B1: total reward (primary) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +5,065.15 | [+4,266.74, +5,804.60] | -4,151.5 [-4,275.5, -979.5] |
| B1: total reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +7,527.20 | [+6,954.63, +8,054.50] | -4,253.5 [-4,312.5, -4,212.5] |
| B1: total reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +7,545.50 | [+6,976.80, +8,073.92] | -4,253.5 [-4,312.5, -4,205.0] |
| B2: total reward (primary) | *v0* | 0 / 20 / 0 / 0 | [0.000, 0.169] | -2,901.93 | [-3,413.64, -2,383.86] | +0.0 [+0.0, +0.0] |
| B2: total reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +5,575.56 | [+5,173.21, +5,955.40] | -49,750.0 [-49,750.0, -49,750.0] |
| B2: total reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +5,656.88 | [+5,227.84, +6,030.20] | -49,750.0 [-49,750.0, -49,750.0] |
| B3: total reward (primary) | *v0* | 2 / 18 / 0 / 0 | [0.012, 0.317] | -22.85 | [-32.20, -13.05] | +0.0 [+0.0, +0.0] |
| B3: total reward (primary) | `uniform-random` | 0 / 20 / 0 / 0 | [0.000, 0.169] | -219.45 | [-225.80, -213.25] | +0.0 [+0.0, +0.0] |
| B3: total reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +16.70 | [+13.75, +19.85] | +0.0 [+0.0, +0.0] |
| B4: full-stream reward (primary) | *v0* | 1 / 19 / 0 / 0 | [0.001, 0.249] | -117,020.75 | [-135,059.83, -97,592.24] | +1,917.5 [+1,382.0, +2,914.0] |
| B4: full-stream reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +81,704.40 | [+72,067.00, +91,216.37] | -1,265.5 [-1,703.0, -451.5] |
| B4: full-stream reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +95,629.90 | [+85,798.64, +105,162.57] | -1,265.5 [-1,703.0, -451.5] |
| B4: Visit 3 reward (primary gate) | *v0* | 4 / 16 / 0 / 0 | [0.057, 0.437] | -24,580.90 | [-34,353.28, -14,093.33] | — |
| B4: Visit 3 reward (primary gate) | `uniform-random` | 19 / 1 / 0 / 0 | [0.751, 0.999] | +17,875.75 | [+14,215.39, +21,330.31] | — |
| B4: Visit 3 reward (primary gate) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +21,356.40 | [+17,646.43, +24,768.76] | — |

### Suite B plasticity, recovery half-life, delayed-cue memory, and revisiting dynamics

Per [protocol.md](protocol.md#pre-registered-metrics-and-statistical-uncertainty), *E*_early and *E*_late measure mean per-step reward excess over paired `uniform-random` in the first and last 25% of regimes (`Δ_plast = E_late − E_early`; `ρ_plast = E_late / E_early` when `E_early >= δ_stream`, else undefined and ordered strictly below finite values in the study-level across-seed median). Censored `τ_half` equals the full regime block length (`5,000` on B1/B4, `50,000` on B2, `25,000` on B3).

| Suite (`δ_stream`, block) | Arm | Mean early excess | Mean late excess | Mean `Δ_plast` [boot 95% CI] | Study med `ρ_plast` (defined/20) | Study med `τ_half` (steps) |
|---|---|---:|---:|---|---|---:|
| B1 (`0.05`, 5k) | *r2a2cap* | +0.07434 | +0.08073 | +0.00640 [-0.00256, +0.01501] | 1.0565 (18/20) | 1,192.0 |
| B1 (`0.05`, 5k) | *v2* | +0.03886 | +0.09298 | +0.05412 [+0.04109, +0.06670] | undefined (no early learning) (3/20) | 746.5 |
| B1 (`0.05`, 5k) | *v0* | +0.01166 | +0.03206 | +0.02040 [+0.01338, +0.02778] | undefined (no early learning) (0/20) | 5,000.0 |
| B1 (`0.05`, 5k) | `uniform-random` | +0.00000 | +0.00000 | +0.00000 [+0.00000, +0.00000] | undefined (no early learning) (0/20) | 5,000.0 |
| B1 (`0.05`, 5k) | `constant-action` | +0.00096 | -0.00054 | -0.00151 [-0.00314, +0.00013] | undefined (no early learning) (0/20) | 5,000.0 |
| B2 (`0.015`, 50k) | *r2a2cap* | +0.03769 | +0.05420 | +0.01651 [+0.01578, +0.01731] | 1.4182 (20/20) | 250.0 |
| B2 (`0.015`, 50k) | *v2* | +0.02749 | +0.02847 | +0.00098 [-0.00004, +0.00209] | 0.9972 (19/20) | 250.0 |
| B2 (`0.015`, 50k) | *v0* | +0.03697 | +0.04344 | +0.00647 [+0.00291, +0.01010] | 1.1587 (20/20) | 250.0 |
| B2 (`0.015`, 50k) | `uniform-random` | +0.00000 | +0.00000 | +0.00000 [+0.00000, +0.00000] | undefined (no early learning) (0/20) | 50,000.0 |
| B2 (`0.015`, 50k) | `constant-action` | -0.00073 | -0.00032 | +0.00041 [+0.00007, +0.00076] | undefined (no early learning) (0/20) | 50,000.0 |
| B3 (`0.005`, 25k) | *r2a2cap* | -0.00041 | -0.00045 | -0.00003 [-0.00006, -0.00000] | undefined (no early learning) (0/20) | 25,000.0 |
| B3 (`0.005`, 25k) | *v2* | -0.00045 | -0.00044 | +0.00001 [-0.00002, +0.00004] | undefined (no early learning) (0/20) | 25,000.0 |
| B3 (`0.005`, 25k) | *v0* | -0.00039 | -0.00041 | -0.00002 [-0.00005, +0.00002] | undefined (no early learning) (0/20) | 25,000.0 |
| B3 (`0.005`, 25k) | `uniform-random` | +0.00000 | +0.00000 | +0.00000 [+0.00000, +0.00000] | undefined (no early learning) (0/20) | 25,000.0 |
| B3 (`0.005`, 25k) | `constant-action` | -0.00049 | -0.00047 | +0.00002 [-0.00001, +0.00004] | undefined (no early learning) (0/20) | 25,000.0 |
| B4 (`0.05`, 5k) | *r2a2cap* | +0.38006 | +0.41089 | +0.03083 [+0.02772, +0.03409] | 1.0789 (20/20) | 406.5 |
| B4 (`0.05`, 5k) | *v2* | +0.09558 | +0.07150 | -0.02408 [-0.03967, -0.01023] | 0.7307 (20/20) | 3,734.5 |
| B4 (`0.05`, 5k) | *v0* | +0.21855 | +0.16983 | -0.04873 [-0.08870, -0.01048] | 0.8388 (20/20) | 1,744.5 |
| B4 (`0.05`, 5k) | `uniform-random` | +0.00000 | +0.00000 | +0.00000 [+0.00000, +0.00000] | undefined (no early learning) (0/20) | 5,000.0 |
| B4 (`0.05`, 5k) | `constant-action` | -0.01390 | -0.01392 | -0.00002 [-0.00015, +0.00012] | undefined (no early learning) (0/20) | 5,000.0 |

**B2 delayed-cue T-junction accuracy by distractor gap (across-seed medians and means):**

| Comparator | Median overall acc_J (mean) | Median turn-only accuracy (mean) | Gap D = 4 med (mean) | Gap D = 8 med (mean) | Gap D = 12 med (mean) |
|---|---:|---:|---:|---:|---:|
| *r2a2cap* | 0.4798 (0.4788) | 0.4982 (0.4975) | 0.4776 (0.4760) | 0.4823 (0.4827) | 0.4833 (0.4811) |
| *v2* | 0.4602 (0.4597) | 0.4995 (0.5004) | 0.4630 (0.4610) | 0.4645 (0.4631) | 0.4483 (0.4408) |
| *v0* | 0.4548 (0.4554) | 0.5011 (0.5008) | 0.4521 (0.4510) | 0.4627 (0.4592) | 0.4674 (0.4645) |
| `uniform-random` | 0.2520 (0.2509) | 0.5037 (0.5029) | 0.2510 (0.2503) | 0.2518 (0.2514) | 0.2540 (0.2532) |
| `constant-action` | 0.4990 (0.4992) | 0.4990 (0.4992) | 0.4971 (0.4962) | 0.5060 (0.5034) | 0.5007 (0.5017) |

*Diagnostic note on B2:* Feedforward *r2a2cap* behaves exactly as its zero-recurrence structural boundary predicts—it masters corridor advance without stalling (`R_cum = 9,419.39`, beating *v0* `20–0` and *v2* `20–0`) and selects left/right turns at `~96%` of T-junctions (`acc_J = 0.4798`) with exact chance turn accuracy (`turn_acc = 0.4982`, flat across `D = 4, 8, 12`), cleanly confirming `EXPECTED-MEMORY-ABSENT` and zero cue leakage. Post-#566 *v2* shows higher corridor reward than pre-#566 *v2* (`5,148.70` vs. `3,185.10`, descriptive cross-seed reference) and higher valid-turn rate at junctions (`acc_J = 0.4602`), yet its turn-only accuracy sits at exact chance (`0.4995` median / `0.5004` mean across all gaps `D = 4, 8, 12`), showing zero working delayed-cue retention despite PR [#566](https://github.com/rbeauchamp/acorn/pull/566)'s multi-timescale RTU poles.

**B4 revisiting-world per-visit mean reward/step and excess over `uniform-random` (cycles 0–3, 50 regimes × 5,000 steps per cycle):**

| Comparator | Visit 0 r/step (excess) | Visit 1 r/step (excess) | Visit 2 r/step (excess) | Visit 3 r/step (excess) |
|---|---:|---:|---:|---:|
| *r2a2cap* | 0.39396 (+0.38006) | 0.42829 (+0.41437) | 0.42622 (+0.41226) | 0.42481 (+0.41089) |
| *v2* | 0.10949 (+0.09558) | 0.09900 (+0.08508) | 0.08861 (+0.07465) | 0.08543 (+0.07150) |
| *v0* | 0.23245 (+0.21855) | 0.22281 (+0.20889) | 0.21159 (+0.19763) | 0.18375 (+0.16983) |
| `uniform-random` | 0.01390 (+0.00000) | 0.01392 (+0.00000) | 0.01396 (+0.00000) | 0.01392 (+0.00000) |
| `constant-action` | 0.00000 (-0.01390) | 0.00000 (-0.01392) | 0.00000 (-0.01396) | 0.00000 (-0.01392) |

### Descriptive cross-seed reference: post-#566 *v2* vs. pre-#566 *v2*

Per [protocol.md](protocol.md#pre-registered-metrics-and-statistical-uncertainty), the table below is strictly a **descriptive cross-seed reference** comparing post-#566 *v2* (`8150a532`, this study's 20 seeds) against pre-#566 *v2* (`a0cfefb8`, [v2-baseline-diagnostic/results.md](../v2-baseline-diagnostic/results.md)'s disjoint 20 seeds), alongside frozen *v0* across both seed draws as a cross-study calibration check.

| Suite | Pre-#566 *v2* (`a0cfefb8`) | Post-#566 *v2* (`8150a532`) | Descriptive shift (*v2*) | Frozen *v0* prior draw | Frozen *v0* this draw |
|---|---:|---:|---|---:|---:|
| Suite A (total reward; reach *I*) | 23.55 (`I = 0`) | 21.05 (`I = 0`) | -2.50 (still `I = 0`) | 29.40 | 28.65 |
| B1 (mean reward; `τ_half`; `ρ_plast`) | 16,552.10 (`5,000`; undef `0/20`) | 23,773.50 (`746.5`; undef `3/20`) | +7,221.40 (`τ_half −4,253.5`) | 18,683.50 | 18,708.35 |
| B2 (mean reward; *acc_J*; *turn_acc*) | 3,185.10 (`0.3449`; `0.5313`) | 5,148.70 (`0.4602`; `0.4995`) | +1,963.60 (`turn_acc −0.0318`) | 7,800.60 | 8,050.63 |
| B3 (mean reward; vs. random) | 23.50 (`0–20` vs. `238.15`) | 16.70 (`0–20` vs. `236.15`) | -6.80 (still `~14×` worse than random) | 34.20 | 39.55 |
| B4 (mean reward; `τ_half`; `ρ_plast`) | 52,199.05 (`5,000`; undef `4/20`) | 95,629.90 (`3,734.5`; `0.7307` `20/20`) | +43,430.85 (`+83.2%`, still fails `τ_half` & decays) | 188,657.75 | 212,650.65 |

## Host resource observations

The figures below are **observations of one execution host** (`Apple M5 Max`, `18` CPU cores, `128 GiB` RAM, `macOS 27.2.1 (26B131)`, `12` concurrent worker processes) captured per child process via `/usr/bin/time -l` and host wall-clock timing; they are not formal performance bounds. Across all `500` runs (`189,613,401` unbroken wire steps), total host wall-clock elapsed time was **37,042.5 s** (~10.29 hours; cumulative per-run elapsed time `444,502.6 s` = `123.47` core-hours: *v0* `408,900.8 s`, *v2* `20,893.2 s`, *r2a2cap* `8,781.6 s`, `constant-action` `3,404.9 s`, `uniform-random` `2,522.1 s`), with maximum single-run elapsed time `12,682.8 s` (*v0* on B4, well inside the `28,800 s` hard deadline), `538.0 s` (*v2* on B4), and `193.2 s` (*r2a2cap* on B4). Compared with frozen *v0* over the identical wire interface, *r2a2cap* ran **20.5×–62.2× faster** and used **35.8×–54.2× less memory** (`4.03`–`4.37 MiB` peak RSS; `860.0`–`6,067.7 steps/s`).

| Suite | Comparator | Median us/step [min, max] | Median steps/s | Median peak RSS, MiB [min, max] |
|---|---|---|---:|---|
| Suite A (GridWorld) | *r2a2cap* | 1,162.7 [1,071.8, 1,221.2] | 860.0 | 4.37 [4.34, 4.39] |
| Suite A (GridWorld) | *v2* | 1,568.4 [1,507.1, 1,616.4] | 637.6 | 4.39 [4.36, 4.41] |
| Suite A (GridWorld) | *v0* | 23,791.0 [21,988.7, 25,509.4] | 42.0 | 236.67 [229.56, 246.48] |
| Suite A (GridWorld) | `uniform-random` | 862.4 [809.2, 910.3] | 1,159.5 | 1.84 [1.83, 1.84] |
| Suite A (GridWorld) | `constant-action` | 876.8 [819.0, 923.9] | 1,140.5 | 1.84 [1.84, 1.84] |
| B1 (Bandit, 100k) | *r2a2cap* | 178.3 [175.6, 182.1] | 5,607.8 | 4.08 [4.03, 4.12] |
| B1 (Bandit, 100k) | *v2* | 529.1 [521.1, 561.4] | 1,890.1 | 4.09 [4.05, 4.12] |
| B1 (Bandit, 100k) | *v0* | 10,037.4 [9,169.8, 10,587.0] | 99.6 | 202.67 [198.72, 210.70] |
| B1 (Bandit, 100k) | `uniform-random` | 30.4 [20.1, 32.6] | 32,912.6 | 1.84 [1.84, 1.84] |
| B1 (Bandit, 100k) | `constant-action` | 30.9 [30.6, 31.6] | 32,326.1 | 1.84 [1.84, 1.84] |
| B2 (Delayed-Cue, 200k) | *r2a2cap* | 164.8 [162.6, 168.1] | 6,067.7 | 4.03 [4.02, 4.09] |
| B2 (Delayed-Cue, 200k) | *v2* | 374.3 [371.1, 380.9] | 2,671.9 | 4.03 [4.00, 4.06] |
| B2 (Delayed-Cue, 200k) | *v0* | 9,450.0 [8,916.9, 9,872.5] | 105.8 | 144.39 [141.14, 152.91] |
| B2 (Delayed-Cue, 200k) | `uniform-random` | 31.0 [30.7, 31.5] | 32,209.8 | 1.84 [1.84, 1.84] |
| B2 (Delayed-Cue, 200k) | `constant-action` | 30.9 [30.5, 31.3] | 32,401.8 | 1.84 [1.84, 1.84] |
| B3 (Corridor, 500k) | *r2a2cap* | 174.6 [171.8, 177.9] | 5,727.6 | 4.05 [4.02, 4.08] |
| B3 (Corridor, 500k) | *v2* | 460.0 [453.7, 466.0] | 2,174.0 | 4.06 [4.03, 4.09] |
| B3 (Corridor, 500k) | *v0* | 8,209.1 [7,524.4, 8,601.6] | 121.8 | 170.98 [167.92, 180.45] |
| B3 (Corridor, 500k) | `uniform-random` | 31.1 [30.9, 31.5] | 32,134.6 | 1.84 [1.84, 1.84] |
| B3 (Corridor, 500k) | `constant-action` | 31.0 [30.7, 31.4] | 32,293.1 | 1.84 [1.84, 1.84] |
| B4 (Revisiting, 1M) | *r2a2cap* | 190.0 [187.4, 193.2] | 5,262.0 | 4.09 [4.08, 4.12] |
| B4 (Revisiting, 1M) | *v2* | 531.6 [525.5, 538.0] | 1,881.0 | 4.09 [4.08, 4.11] |
| B4 (Revisiting, 1M) | *v0* | 11,816.5 [10,740.7, 12,682.8] | 84.6 | 204.17 [196.95, 209.33] |
| B4 (Revisiting, 1M) | `uniform-random` | 31.1 [30.9, 31.3] | 32,148.9 | 1.84 [1.84, 1.84] |
| B4 (Revisiting, 1M) | `constant-action` | 26.5 [17.5, 31.1] | 37,876.4 | 1.84 [1.84, 1.84] |

**B4 million-step stability checkpoints (25% / 50% / 75% / 100% of `1,000,000` unbroken steps, across-seed medians):**

| Comparator | RSS @ 25% (MiB) | RSS @ 50% (MiB) | RSS @ 75% (MiB) | RSS @ 100% (MiB) | Median `RSS_100 / RSS_25` | Step rate @ 25/50/75/100% (steps/s) |
|---|---:|---:|---:|---:|---:|---|
| *r2a2cap* | 4.08 | 4.08 | 4.08 | 4.08 | 1.0000 | 5,267.3 / 5,254.5 / 5,268.5 / 5,271.7 |
| *v2* | 4.07 | 4.07 | 4.07 | 4.07 | 1.0000 | 1,861.6 / 1,887.3 / 1,894.4 / 1,883.1 |
| *v0* | 203.66 | 204.15 | 204.16 | 204.16 | 1.0000 | 83.6 / 84.9 / 86.8 / 84.2 |
| `uniform-random` | 1.83 | 1.83 | 1.83 | 1.83 | 1.0000 | 32,299.3 / 32,077.3 / 32,118.2 / 32,084.7 |
| `constant-action` | 1.83 | 1.83 | 1.83 | 1.83 | 1.0000 | 47,854.4 / 39,385.1 / 35,137.8 / 32,716.7 |

## Authorization, execution provenance, and integrity

The owner recorded explicit run authorization on 2026-12-10 for `Protocol revision 1` on immutable commit `8150a5325ef32c6636ba2d955a8985260c56946a`. Protocol revision 1 was registered on `main` via PR [#584](https://github.com/rbeauchamp/acorn/pull/584) at commit `30a3cc81b4ae68e991234f4f2f4289872ac17b78` (both commits passed full CI `./scripts/gate.sh` on merge). Before the first authorized run, commit parity and build hygiene passed on a clean, full-history disposable clone of `8150a5325ef32c6636ba2d955a8985260c56946a` strictly outside the repository: `git status --porcelain` was empty, `git rev-parse --is-shallow-repository` returned `false`, `git diff --quiet 8150a5325ef32c6636ba2d955a8985260c56946a 30a3cc81b4ae68e991234f4f2f4289872ac17b78 -- lean packages scripts` exited `0`, and `wire-agent` built cleanly via `./scripts/lean.sh build wire-agent` (227 Lake jobs, exit `0`) before pinning the compiled binary outside the repository.

| Provenance item | Recorded value |
|---|---|
| Evaluated commit | `8150a5325ef32c6636ba2d955a8985260c56946a` |
| Registering commit (`PR #584`) | `30a3cc81b4ae68e991234f4f2f4289872ac17b78` |
| Lean toolchain (`lean/lean-toolchain`) | `leanprover/lean4:v4.36.0` |
| Execution host | `Apple M5 Max`, `18` cores, `128 GiB` RAM (`137438953472` bytes), `macOS 27.2.1 (26B131)` |
| Run window (UTC, `identity.txt` → `run-log.json`) | `2026-12-10T22:05:43Z` → `2026-12-11T08:23:06Z` |
| Compiled `wire-agent` SHA-256 | `431d5a804e28eb8b7c8dd6da6cd4694f6bd350023f2f8a90563899edd35fed32` |
| Off-repo `suite-a-wire-host` SHA-256 | `088658368308eb134b0e9ed4a0b66a5e0fe036fdba04b2afe5bb9c79de5587ec` |
| Off-repo `suite-b-wire-host` SHA-256 | `b9522af27d2c6deb99ec718544ef367a1d803c4448a478d18177af270912916d` |
| Off-repo `off-repo-wire-peer` SHA-256 | `c097774393c7d8460ee847253d7ccf6b21a18649ab8d4e845a742c1ad0975473` |
| Off-repo `run_study.py` SHA-256 | `3b14db7c03f02ba41840a91010de3c761b96ba0120f6afc5995b5a8a916db6c4` |
| Off-repo `analyze.py` SHA-256 | `bcfa8294f1613e84e145545040b89a5159aa6ffa309868797e576f856c7b2a83` |
| `docs/studies/r2a2cap-v2-band2-diagnostic/protocol.md` SHA-256 | `a9617ab0b5609b06d620d549f904338db16b0998d2db3315925d8683e561ce25` |
| Pre-run `study-manifest.json` SHA-256 | `ff5920aee7fe3cbb36fb83e66d9c0bda49169494e0786ba1bada565fd7390928` |
| `docs/studies/r2a2cap-v2-band2-diagnostic/seeds.txt` SHA-256 | `e2e0e75c39ddc0ecf5d41ea64e7a1bf88002e79646d7a683a5bb23894378c2ad` |
| Unedited `identity.txt` SHA-256 | `3f07d9dded4617352ecc6130a0266d0ac966148a2d39cc1d80ad06e8e79bf6e1` |
| Unedited `run-log.json` SHA-256 | `60c99f118c71f68fd2c99d2980d673c206c66f050362fd818117f2212208f2f8` |
| Deterministic `analysis-r1.json` SHA-256 | `2a47c5d47d748de22e95181661bcda01befc605ec2b3c9545474bacd2fea9e90` |
| Committed [raw-manifest.sha256](raw-manifest.sha256) SHA-256 (`2,002` raw files) | `72cc4c8497ff4f1b308d9bbbff7c18cadfe8f529f80b663cb8529675bd5b3f83` |

*(A content hash is a mutation detector, not formal correctness evidence; [study-manifest.json](study-manifest.json) was updated solely after analysis completed to record `status: "completed"`, `owner_run_authorization: "authorized_2026-12-10"`, results/raw-manifest references, and the Matrix A / Matrix B / joint dispositions while leaving all pre-registration contract fields, `protocol.md`, `seeds.txt`, and `docs/pareto-frontier.json` byte-identical.)*

### Prior access and deviations

- **Prior access:** Zero Acorn agents (*r2a2cap*, *v2*, or *v0*) and zero seeds from [seeds.txt](seeds.txt) were executed prior to owner authorization and PR [#584](https://github.com/rbeauchamp/acorn/pull/584) merge. Pre-run off-repo driver self-checks verified a `216`-byte Lean-to-C99 `Acorn.Wire` v1.0 codec fixture ("LEAN_C99_WIRE_FIXTURE_BYTE_EXACT_MATCH"), analyzer math checks (`--check-math`), grandchild RSS checkpoint probing, and synthetic seed `12345` (outside [seeds.txt](seeds.txt)) paired exclusively with experience-free peers (`uniform-random` and `constant-action`).
- **Deviations:** **None.** Every one of the `500` runs exited with status `0`, reached no per-run deadline, experienced zero external interruptions or reruns, emitted zero `WireError` / `protocolError` closes, and passed every fail-closed [derived integrity check](protocol.md#stopping-rule-exclusions-failed-runs-and-derived-checks) (`HandshakeAck` protocol version `1.0`, expected `agentId` and `buildId`, strictly sequential `stepIndex`, legal actions within `available`, exact `SessionClose` normal reason and realized step counts, and Suite A survive goals `0` and `11` completing at `200` and `800` steps in every cycle of every seed and arm). Runs executed with `12` concurrent worker processes strictly outside `acorn/`; concurrency alters wall time only and changes no deterministic trajectory or reward. The full raw observation archive (`2,002` files, indexed by [raw-manifest.sha256](raw-manifest.sha256)) stays outside Git per [protocol.md](protocol.md#execution-preconditions-and-recordkeeping-strict-zero-run-lock--awaiting-owner-authorization).

## Canonical per-seed summary tables

All 20 seeds appear in the exact order of [seeds.txt](seeds.txt), generated programmatically from unedited per-seed wire telemetry summaries. On every suite, `M_r2a2cap = 0`, `M_v2 = 0`, and all `M_c = 0`.

### Suite A — GridWorld repeated visits (per seed)

All three learning arms and `constant-action` recorded `reach_I = 0` (`0` reach-goal achievements across `20/20` seeds); `uniform-random` recorded two Visit-0 accidental hits (row `#2`, seed `7231685765837422779`: `reach_I = -1,754`; row `#13`, seed `11532952767017247678`: `reach_I = -2,830`). Columns show secondary cumulative reward across the 52-attempt campaign plus *r2a2cap* and *v2* host resources.

| # | Seed | *r2a2cap* rew (*I*) | *v2* rew (*I*) | *v0* rew | `uniform-random` rew (*I*) | `constant-action` rew | *r2a2cap* steps (us/step, MiB) | *v2* steps (us/step, MiB) |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | `18349330128954480316` | 30.0 (0) | 33.0 (0) | 35.0 | 39.0 (0) | 8.0 | 70,022 (1,113.3, 4.39) | 61,453 (1,568.2, 4.39) |
| 2 | `7231685765837422779` | 24.0 (0) | 24.0 (0) | 24.0 | 32.0 (-1754) | 8.0 | 88,016 (1,124.1, 4.36) | 88,016 (1,555.1, 4.38) |
| 3 | `1459677750573366508` | 36.0 (0) | 17.0 (0) | 40.0 | 40.0 (0) | 8.0 | 52,715 (1,093.5, 4.36) | 109,512 (1,546.4, 4.36) |
| 4 | `51711166171990078` | 19.0 (0) | 21.0 (0) | 31.0 | 22.0 (0) | 8.0 | 103,011 (1,071.8, 4.34) | 97,872 (1,507.1, 4.41) |
| 5 | `9533504228020315806` | 20.0 (0) | 14.0 (0) | 28.0 | 24.0 (0) | 8.0 | 100,012 (1,132.9, 4.38) | 118,789 (1,572.9, 4.38) |
| 6 | `8849136579285597143` | 10.0 (0) | 40.0 (0) | 36.0 | 24.0 (0) | 8.0 | 130,944 (1,122.4, 4.36) | 41,641 (1,518.6, 4.38) |
| 7 | `13891736579599572557` | 36.0 (0) | 8.0 (0) | 20.0 | 24.0 (0) | 8.0 | 53,881 (1,124.2, 4.38) | 136,000 (1,577.6, 4.39) |
| 8 | `18045463349342122092` | 22.0 (0) | 16.0 (0) | 38.0 | 20.0 (0) | 8.0 | 94,591 (1,210.5, 4.36) | 112,008 (1,616.4, 4.38) |
| 9 | `1522787227083813115` | 24.0 (0) | 14.0 (0) | 33.0 | 24.0 (0) | 8.0 | 88,016 (1,210.0, 4.36) | 118,006 (1,616.1, 4.39) |
| 10 | `5289065198894068649` | 11.0 (0) | 22.0 (0) | 34.0 | 25.0 (0) | 8.0 | 127,140 (1,172.3, 4.38) | 94,014 (1,570.3, 4.39) |
| 11 | `2112540162945220049` | 24.0 (0) | 14.0 (0) | 24.0 | 20.0 (0) | 8.0 | 88,427 (1,155.2, 4.38) | 118,006 (1,558.0, 4.41) |
| 12 | `664920812527268667` | 15.0 (0) | 8.0 (0) | 34.0 | 40.0 (0) | 8.0 | 116,016 (1,179.5, 4.36) | 136,000 (1,568.6, 4.38) |
| 13 | `11532952767017247678` | 37.0 (0) | 32.0 (0) | 24.0 | 30.0 (-2830) | 8.0 | 49,853 (1,165.6, 4.36) | 64,070 (1,567.5, 4.41) |
| 14 | `12880882304384494017` | 24.0 (0) | 24.0 (0) | 16.0 | 24.0 (0) | 8.0 | 89,168 (1,159.9, 4.38) | 88,016 (1,546.4, 4.39) |
| 15 | `17573691394801505032` | 11.0 (0) | 32.0 (0) | 24.0 | 40.0 (0) | 8.0 | 127,003 (1,221.2, 4.38) | 64,975 (1,594.9, 4.36) |
| 16 | `15400816280995248271` | 25.0 (0) | 21.0 (0) | 31.0 | 36.0 (0) | 8.0 | 85,432 (1,210.3, 4.39) | 97,013 (1,603.1, 4.38) |
| 17 | `9522129001049228163` | 14.0 (0) | 19.0 (0) | 28.0 | 24.0 (0) | 8.0 | 118,688 (1,135.3, 4.36) | 103,011 (1,537.3, 4.36) |
| 18 | `3098710513786470775` | 12.0 (0) | 21.0 (0) | 32.0 | 15.0 (0) | 8.0 | 124,218 (1,180.0, 4.38) | 97,389 (1,577.7, 4.39) |
| 19 | `428554199450393489` | 28.0 (0) | 33.0 (0) | 23.0 | 22.0 (0) | 8.0 | 76,103 (1,182.0, 4.34) | 61,617 (1,573.1, 4.41) |
| 20 | `1862820126748796672` | 23.0 (0) | 8.0 (0) | 18.0 | 21.0 (0) | 8.0 | 93,347 (1,184.7, 4.38) | 136,000 (1,546.6, 4.39) |

### Suite B1 — Drifting contextual bandit, 100,000 steps (per seed)

| # | Seed | *r2a2cap* rew | *v2* rew | *v0* rew | `uniform-random` rew | `constant-action` rew | *r2a2cap* `τ_half` / `Δ_plast` / `ρ_plast` | *v2* `τ_half` / `Δ_plast` / `ρ_plast` |
|---:|---|---:|---:|---:|---:|---:|---|---|
| 1 | `18349330128954480316` | 23,178.0 | 25,015.0 | 19,343.0 | 16,399.0 | 16,125.0 | 759 / +0.00636 / 1.10 | 642 / +0.06312 / undef |
| 2 | `7231685765837422779` | 22,328.0 | 22,529.0 | 19,050.0 | 16,472.0 | 16,217.0 | 956 / +0.01972 / 1.28 | 778 / +0.05508 / undef |
| 3 | `1459677750573366508` | 24,295.0 | 23,826.0 | 17,351.0 | 16,116.0 | 16,195.0 | 1,308 / -0.02252 / 0.80 | 669 / +0.04708 / undef |
| 4 | `51711166171990078` | 22,954.0 | 23,228.0 | 17,702.0 | 16,260.0 | 16,253.0 | 1,228 / -0.01080 / 0.87 | 692 / -0.00540 / 0.90 |
| 5 | `9533504228020315806` | 20,841.0 | 20,949.0 | 18,466.0 | 16,311.0 | 16,316.0 | 1,432 / +0.00604 / 1.12 | 1,536 / +0.04380 / undef |
| 6 | `8849136579285597143` | 24,228.0 | 25,118.0 | 19,145.0 | 16,189.0 | 16,326.0 | 1,232 / +0.00532 / 1.06 | 795 / +0.08948 / undef |
| 7 | `13891736579599572557` | 22,881.0 | 24,328.0 | 20,033.0 | 16,420.0 | 16,316.0 | 987 / +0.02076 / 1.40 | 955 / +0.05580 / undef |
| 8 | `18045463349342122092` | 23,361.0 | 24,012.0 | 18,212.0 | 16,236.0 | 16,341.0 | 1,367 / -0.01004 / 0.90 | 472 / +0.02900 / 1.53 |
| 9 | `1522787227083813115` | 22,851.0 | 22,542.0 | 19,914.0 | 16,074.0 | 16,407.0 | 1,506 / -0.01552 / 0.85 | 548 / -0.00556 / 0.91 |
| 10 | `5289065198894068649` | 24,590.0 | 24,860.0 | 19,196.0 | 16,186.0 | 16,267.0 | 1,066 / +0.03892 / 1.57 | 748 / +0.10012 / undef |
| 11 | `2112540162945220049` | 23,677.0 | 21,526.0 | 20,337.0 | 16,349.0 | 16,263.0 | 937 / -0.00368 / 0.96 | 1,387 / +0.04312 / undef |
| 12 | `664920812527268667` | 22,763.0 | 23,132.0 | 19,604.0 | 16,206.0 | 16,058.0 | 1,113 / +0.01072 / 1.15 | 1,552 / +0.03968 / undef |
| 13 | `11532952767017247678` | 23,517.0 | 24,115.0 | 19,174.0 | 16,141.0 | 16,097.0 | 944 / +0.02636 / 1.39 | 683 / +0.03948 / undef |
| 14 | `12880882304384494017` | 23,961.0 | 24,934.0 | 17,981.0 | 16,207.0 | 16,175.0 | 1,292 / -0.03376 / 0.64 | 750 / +0.05072 / undef |
| 15 | `17573691394801505032` | 23,789.0 | 23,416.0 | 18,657.0 | 16,144.0 | 16,128.0 | 1,156 / +0.00452 / 1.06 | 919 / +0.05672 / undef |
| 16 | `15400816280995248271` | 22,390.0 | 24,466.0 | 17,683.0 | 16,228.0 | 16,289.0 | 1,835 / +0.01672 / undef | 682 / +0.06028 / undef |
| 17 | `9522129001049228163` | 25,297.0 | 25,286.0 | 17,854.0 | 16,168.0 | 16,257.0 | 745 / +0.03496 / 1.47 | 745 / +0.09024 / undef |
| 18 | `3098710513786470775` | 22,444.0 | 24,913.0 | 17,452.0 | 16,281.0 | 16,193.0 | 1,122 / -0.01716 / 0.77 | 720 / +0.10244 / undef |
| 19 | `428554199450393489` | 22,333.0 | 22,391.0 | 18,928.0 | 16,272.0 | 16,128.0 | 1,369 / +0.00884 / 1.17 | 780 / +0.04060 / undef |
| 20 | `1862820126748796672` | 21,093.0 | 24,884.0 | 18,085.0 | 16,267.0 | 16,209.0 | 2,094 / +0.04216 / undef | 729 / +0.08656 / undef |

### Suite B2 — Delayed-cue partial-observability stream, 200,000 steps (per seed)

| # | Seed | *r2a2cap* rew | *v2* rew | *v0* rew | `uniform-random` rew | `constant-action` rew | *r2a2cap* acc_J (D4/D8/D12) | *v2* acc_J (D4/D8/D12) | *v2* `ρ_plast` |
|---:|---|---:|---:|---:|---:|---:|---|---|---|
| 1 | `18349330128954480316` | 9,527.68 | 3,882.48 | 8,575.94 | -364.10 | -551.48 | 0.4839 (0.487/0.481/0.476) | 0.4357 (0.435/0.438/0.433) | 1.06 |
| 2 | `7231685765837422779` | 9,438.18 | 4,742.74 | 6,276.30 | -413.72 | -544.48 | 0.4795 (0.472/0.490/0.486) | 0.4592 (0.466/0.457/0.424) | 0.97 |
| 3 | `1459677750573366508` | 9,513.36 | 5,550.78 | 7,435.88 | -386.26 | -464.48 | 0.4826 (0.479/0.487/0.487) | 0.4638 (0.462/0.476/0.435) | 1.01 |
| 4 | `51711166171990078` | 9,527.02 | 5,711.98 | 8,248.20 | -408.64 | -517.48 | 0.4831 (0.480/0.486/0.491) | 0.4597 (0.463/0.459/0.448) | 0.96 |
| 5 | `9533504228020315806` | 9,082.02 | 4,618.10 | 7,775.70 | -364.38 | -492.48 | 0.4610 (0.452/0.473/0.471) | 0.4351 (0.433/0.461/0.346) | 1.13 |
| 6 | `8849136579285597143` | 9,506.20 | 5,629.62 | 8,878.94 | -437.02 | -547.48 | 0.4837 (0.478/0.493/0.487) | 0.4607 (0.455/0.474/0.449) | 0.97 |
| 7 | `13891736579599572557` | 9,374.08 | 6,236.66 | 8,147.38 | -482.86 | -582.48 | 0.4763 (0.474/0.478/0.483) | 0.4677 (0.467/0.467/0.474) | 0.93 |
| 8 | `18045463349342122092` | 9,414.68 | 5,940.80 | 7,744.64 | -418.48 | -519.48 | 0.4794 (0.474/0.481/0.502) | 0.4658 (0.463/0.470/0.470) | 0.99 |
| 9 | `1522787227083813115` | 9,496.00 | 6,093.02 | 7,777.10 | -362.56 | -536.48 | 0.4824 (0.477/0.494/0.472) | 0.4656 (0.474/0.451/0.466) | 0.95 |
| 10 | `5289065198894068649` | 9,482.60 | 5,755.04 | 8,724.36 | -442.42 | -494.48 | 0.4823 (0.478/0.489/0.484) | 0.4516 (0.459/0.459/0.397) | 1.10 |
| 11 | `2112540162945220049` | 9,392.74 | 4,835.40 | 8,060.32 | -492.12 | -495.48 | 0.4760 (0.473/0.485/0.464) | 0.4565 (0.468/0.440/0.442) | 1.08 |
| 12 | `664920812527268667` | 9,437.34 | 5,384.72 | 8,853.52 | -492.50 | -537.48 | 0.4815 (0.480/0.481/0.491) | 0.4595 (0.458/0.464/0.452) | 1.01 |
| 13 | `11532952767017247678` | 9,351.20 | 5,574.46 | 8,090.42 | -406.66 | -588.48 | 0.4771 (0.474/0.481/0.479) | 0.4799 (0.471/0.485/0.503) | 1.17 |
| 14 | `12880882304384494017` | 9,332.38 | 5,685.40 | 8,997.20 | -387.46 | -506.48 | 0.4756 (0.472/0.483/0.472) | 0.4706 (0.473/0.471/0.462) | 1.04 |
| 15 | `17573691394801505032` | 9,414.04 | 5,675.82 | 6,023.30 | -539.02 | -488.48 | 0.4785 (0.479/0.481/0.468) | 0.4723 (0.473/0.474/0.461) | 0.98 |
| 16 | `15400816280995248271` | 9,357.46 | 3,820.38 | 8,604.78 | -453.50 | -454.48 | 0.4757 (0.474/0.474/0.487) | 0.4645 (0.476/0.467/0.401) | 0.99 |
| 17 | `9522129001049228163` | 9,495.70 | 3,032.38 | 8,234.94 | -354.70 | -512.48 | 0.4819 (0.482/0.486/0.472) | 0.4475 (0.460/0.457/0.366) | undef |
| 18 | `3098710513786470775` | 9,433.08 | 4,520.68 | 8,579.06 | -418.66 | -451.48 | 0.4801 (0.481/0.473/0.495) | 0.4596 (0.463/0.454/0.459) | 1.33 |
| 19 | `428554199450393489` | 9,481.38 | 4,028.66 | 7,653.52 | -508.34 | -438.48 | 0.4813 (0.481/0.484/0.472) | 0.4447 (0.431/0.465/0.447) | 1.09 |
| 20 | `1862820126748796672` | 9,330.74 | 6,254.92 | 8,331.06 | -403.74 | -439.48 | 0.4736 (0.472/0.473/0.484) | 0.4731 (0.471/0.474/0.481) | 0.97 |

### Suite B3 — Non-stationary corridor options, 500,000 steps (per seed)

| # | Seed | *r2a2cap* rew | *v2* rew | *v0* rew | `uniform-random` rew | `constant-action` rew | *r2a2cap* `τ_half` / `Δ_plast` | *v2* `τ_half` / `Δ_plast` |
|---:|---|---:|---:|---:|---:|---:|---|---|
| 1 | `18349330128954480316` | 21.0 | 13.0 | 50.0 | 235.0 | 0.0 | 25,000 / +0.000016 | 25,000 / +0.000080 |
| 2 | `7231685765837422779` | 22.0 | 31.0 | 42.0 | 230.0 | 0.0 | 25,000 / +0.000000 | 25,000 / +0.000104 |
| 3 | `1459677750573366508` | 12.0 | 15.0 | 23.0 | 237.0 | 0.0 | 25,000 / -0.000040 | 25,000 / +0.000048 |
| 4 | `51711166171990078` | 12.0 | 18.0 | 20.0 | 247.0 | 0.0 | 25,000 / -0.000064 | 25,000 / -0.000008 |
| 5 | `9533504228020315806` | 21.0 | 13.0 | 35.0 | 221.0 | 0.0 | 25,000 / -0.000064 | 25,000 / -0.000088 |
| 6 | `8849136579285597143` | 11.0 | 18.0 | 30.0 | 223.0 | 0.0 | 25,000 / +0.000112 | 25,000 / +0.000128 |
| 7 | `13891736579599572557` | 21.0 | 16.0 | 63.0 | 244.0 | 0.0 | 25,000 / +0.000016 | 25,000 / +0.000096 |
| 8 | `18045463349342122092` | 23.0 | 7.0 | 20.0 | 260.0 | 0.0 | 25,000 / -0.000120 | 25,000 / -0.000072 |
| 9 | `1522787227083813115` | 17.0 | 32.0 | 4.0 | 255.0 | 0.0 | 25,000 / -0.000080 | 25,000 / +0.000032 |
| 10 | `5289065198894068649` | 24.0 | 11.0 | 40.0 | 234.0 | 0.0 | 25,000 / -0.000120 | 25,000 / -0.000056 |
| 11 | `2112540162945220049` | 18.0 | 17.0 | 22.0 | 230.0 | 0.0 | 25,000 / -0.000072 | 25,000 / -0.000008 |
| 12 | `664920812527268667` | 26.0 | 20.0 | 38.0 | 221.0 | 0.0 | 25,000 / +0.000016 | 25,000 / +0.000032 |
| 13 | `11532952767017247678` | 19.0 | 21.0 | 16.0 | 241.0 | 0.0 | 25,000 / -0.000032 | 25,000 / +0.000016 |
| 14 | `12880882304384494017` | 20.0 | 8.0 | 67.0 | 236.0 | 0.0 | 25,000 / -0.000040 | 25,000 / -0.000080 |
| 15 | `17573691394801505032` | 19.0 | 6.0 | 63.0 | 243.0 | 0.0 | 25,000 / -0.000008 | 25,000 / -0.000024 |
| 16 | `15400816280995248271` | 17.0 | 26.0 | 76.0 | 220.0 | 0.0 | 25,000 / -0.000064 | 25,000 / -0.000024 |
| 17 | `9522129001049228163` | 13.0 | 13.0 | 59.0 | 214.0 | 0.0 | 25,000 / +0.000064 | 25,000 / +0.000080 |
| 18 | `3098710513786470775` | 21.0 | 10.0 | 33.0 | 243.0 | 0.0 | 25,000 / -0.000024 | 25,000 / -0.000008 |
| 19 | `428554199450393489` | 16.0 | 19.0 | 53.0 | 243.0 | 0.0 | 25,000 / -0.000128 | 25,000 / -0.000088 |
| 20 | `1862820126748796672` | 21.0 | 20.0 | 37.0 | 246.0 | 0.0 | 25,000 / +0.000016 | 25,000 / +0.000088 |

### Suite B4 — Capacity-limited revisiting world, 1,000,000 steps (per seed)

| # | Seed | *r2a2cap* full (V3) | *v2* full (V3) | *v0* full (V3) | `uniform-random` full (V3) | `constant-action` | *r2a2cap* `τ_half` / `ρ_plast` | *v2* `τ_half` / `ρ_plast` |
|---:|---|---:|---:|---:|---:|---:|---|---|
| 1 | `18349330128954480316` | 426,835 (108,556) | 76,170 (2,111) | 232,294 (59,666) | 13,909 (3,521) | 0 | 343 / 1.08 | 5,000 / -0.05 |
| 2 | `7231685765837422779` | 419,106 (105,563) | 100,012 (26,694) | 180,095 (5,346) | 13,954 (3,507) | 0 | 402 / 1.07 | 2,000 / 1.12 |
| 3 | `1459677750573366508` | 413,114 (104,867) | 91,034 (24,667) | 190,448 (27,248) | 14,056 (3,563) | 0 | 482 / 1.09 | 3,860 / 0.97 |
| 4 | `51711166171990078` | 423,885 (107,058) | 105,458 (18,273) | 222,741 (56,317) | 13,862 (3,478) | 0 | 307 / 1.07 | 2,619 / 0.54 |
| 5 | `9533504228020315806` | 418,895 (105,881) | 70,703 (13,089) | 275,531 (68,975) | 13,904 (3,480) | 0 | 432 / 1.08 | 5,000 / 0.54 |
| 6 | `8849136579285597143` | 416,085 (105,278) | 105,580 (26,291) | 232,146 (73,531) | 13,912 (3,431) | 0 | 399 / 1.08 | 4,097 / 0.97 |
| 7 | `13891736579599572557` | 412,634 (104,097) | 114,021 (30,925) | 222,032 (65,051) | 14,061 (3,482) | 0 | 413 / 1.06 | 3,358 / 1.26 |
| 8 | `18045463349342122092` | 413,492 (106,469) | 99,010 (21,775) | 231,104 (55,880) | 13,755 (3,428) | 0 | 500 / 1.11 | 3,387 / 0.66 |
| 9 | `1522787227083813115` | 418,704 (107,439) | 116,439 (19,286) | 105,246 (5,543) | 13,829 (3,478) | 0 | 408 / 1.12 | 2,254 / 0.62 |
| 10 | `5289065198894068649` | 416,760 (105,308) | 84,754 (21,033) | 177,553 (7,554) | 14,162 (3,561) | 0 | 357 / 1.08 | 3,481 / 0.78 |
| 11 | `2112540162945220049` | 426,986 (108,728) | 46,031 (8,167) | 209,554 (47,253) | 13,679 (3,373) | 0 | 346 / 1.09 | 5,000 / 0.36 |
| 12 | `664920812527268667` | 425,398 (107,923) | 129,528 (35,872) | 260,242 (65,536) | 13,782 (3,470) | 0 | 279 / 1.07 | 2,110 / 1.18 |
| 13 | `11532952767017247678` | 415,488 (106,458) | 93,022 (26,044) | 205,462 (34,283) | 13,885 (3,447) | 0 | 339 / 1.13 | 5,000 / 0.66 |
| 14 | `12880882304384494017` | 410,037 (102,256) | 121,816 (29,787) | 190,334 (23,921) | 13,802 (3,471) | 0 | 515 / 1.04 | 3,236 / 0.84 |
| 15 | `17573691394801505032` | 413,315 (105,762) | 68,480 (10,770) | 213,962 (57,522) | 14,010 (3,486) | 0 | 454 / 1.10 | 5,000 / 0.35 |
| 16 | `15400816280995248271` | 417,612 (106,456) | 114,928 (27,910) | 237,415 (50,193) | 14,001 (3,449) | 0 | 422 / 1.07 | 3,634 / 1.00 |
| 17 | `9522129001049228163` | 417,137 (106,330) | 74,957 (16,199) | 201,892 (56,038) | 14,147 (3,519) | 0 | 434 / 1.08 | 3,835 / 0.67 |
| 18 | `3098710513786470775` | 423,502 (108,115) | 75,572 (19,300) | 202,743 (50,526) | 14,006 (3,514) | 0 | 318 / 1.08 | 5,000 / 0.92 |
| 19 | `428554199450393489` | 420,850 (106,686) | 134,342 (26,932) | 285,524 (65,878) | 13,934 (3,510) | 0 | 405 / 1.06 | 2,396 / 0.68 |
| 20 | `1862820126748796672` | 416,562 (104,836) | 90,741 (22,003) | 176,695 (42,485) | 13,860 (3,445) | 0 | 411 / 1.06 | 3,941 / 1.13 |
