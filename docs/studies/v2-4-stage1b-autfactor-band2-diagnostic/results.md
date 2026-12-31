# Band-2 Cycle 6 diagnostic results for post-#694 Stage-1B AutFactor acorn-agent v2.4 (Lean v4.37.1)

## Plain-English overview

Imagine stress-testing an autonomous explorer right after engineers install a selective noise filter inside its online map-maker. In the previous diagnostic cycle, Acorn's upgraded continual-learning agent solved shifting four-room mazes roughly nine hundred times better than earlier builds while keeping delayed-cue memory, bandit plasticity, and million-step stability intact. Yet two honest gaps still stood in the way: an external bandit course generator bug had tripped a literal startup-parity hold in Cycle 5, and whenever a cluttered world flooded the planner with hundreds of flickering noisy gauges, those distractors overflowed the planner's fixed-size map and collapsed planning below random chance.

Since Cycle 5, Acorn added a quiet overflow-gated filter called Stage-1B AutFactor directly into the compiled planner. On compact worlds that never fill the map, the filter stays completely dormant—matching the earlier planner step for step by formal proof. The moment the fixed-size map evicts its first state, the filter switches on permanently and admits only sensory gauges that both respond reliably to actions and repeat deterministically when revisited, using exact integer fixed-point counters and double-precision confidence bounds so noisy channels stay out of the map key. Formal Lean proofs already certify every engineering safety fence—legal actions, fixed memory limits, version-6 lossless tagged checkpoints, strict single-pass learning with zero replay, bounded per-step work, exact fixed-point arithmetic bounds, and bit-for-bit agreement between the assembled agent and its standalone core—yet proofs alone cannot measure how the compiled agent behaves under 448 live channels or confirm a spotless full pass with the repaired bandit generator.

This sixth pre-registered diagnostic cycle reflects [Acorn's mission](../../../MISSION.md), radical simplicity, and Rich Sutton's *Big World Hypothesis*, *one continuous experience stream*, *Options and Knowledge* architecture, and *Alberta Plan for Artificial Intelligence Research*. Keeping all five original courses and their locked cutoffs strictly untouched while repairing the external bandit generator with a machine-checked horizon-independence proof and adding one 448-channel high-distractor switchboard course (3 clean controllable factors plus 445 noisy distractors), all **140 full pre-registered runs** (120 for the assembled agent across all six courses plus 20 for a live random-choice comparator on the large grid world) and **6 paired 1,000-step startup agreement checks**—totaling 41,197,085 unbroken wire steps across twenty brand-new, unseen seeds—finished in **2.84 wall-hours** (**28.26 core-hours**, far inside the 24 wall-hour and 160 core-hour ceilings) with zero crashes, zero timeouts, zero messaging errors, zero hallway cue leaks, steady peak memory under 75 megabytes per worker, and median step latency under four milliseconds on every course (2.54 milliseconds per step on the 448-channel course).

Under the immutable pre-registered decision table, Cycle 6 cleared cleanly across all five non-visual continual-learning courses and resolved Cycle 5's parity-audit hold, leaving only the secondary large-grid encoder flag open. All six startup agreement checks matched bit-for-bit between the assembled agent and its standalone core and matched the opening thousand steps of the full runs identically. On the new 448-channel switchboard, the compiled overflow filter activated cleanly and swept every analytical baseline twenty to zero—averaging 4,164.95 reward against a 75.09 random expectation (over fifty-five times random chance, with even the lowest seed beating the conservative random upper bound), recovering after regime shifts in a median 1,810 steps, sustaining 0.9665 median late-to-early plasticity, and achieving 94.75% average commit accuracy (96.18% median). Every earlier non-visual continual-learning course—bandit plasticity, delayed-cue memory, shifting four-room maze planning, and million-step revisiting retention—cleared twenty to zero with zero regression.

Full scientific honesty preserves three clear boundaries alongside that clearance. First, spatial reach transfer on the large procedural grid world stayed unresolved (the sole secondary encoder flag, leaving long-range sparse exploration and spatial perception open before app wiring and default promotion). Second, the 448-channel switchboard intentionally reuses an earlier offline design stream family on twenty brand-new unseen seeds specifically to verify compiled overflow activation, 448-channel speed and memory behavior, and out-of-sample seed clearance—not generalization to unseen world families. Third, a post-run inspection of the external course generator found an off-by-one loop bound in its shared array shuffler affecting the bandit and million-step courses—leaving the last element unshuffled so bandit regime shifts fell back to deterministic cyclic shifts repeating every eight regimes and one of fifty-six million-step lock pairs never appeared—while leaving all analytical chance baselines, startup parity, and the other four courses unaffected; the archived Cycle 6 results stay unedited and the shuffler bound will be repaired before any future cycle. Because every gating predicate cleared cleanly, the pre-bundled external causal autopsy was not triggered (zero autopsy runs executed). Like every diagnostic study in this directory, these measurements carry zero formal acceptance standing, authorize zero direct code or parameter edits inside the repository, and leave all sealed blind evaluation worlds completely untouched and unknown.

---

## Part 1 — Study identity, evidentiary standing, and Matrix A verdict

- **Protocol:** [protocol.md](protocol.md) (`Protocol revision 1`, byte-identical to PR `#700`, immutable after pre-registration; SHA-256 `3023f176f32ba8ae57177af0fc248f54214e35b4607610de74d865705bc4b698`).
- **Manifest:** [study-manifest.json](study-manifest.json) (`status: "completed"`, `band: "band2_diagnostic"`, `acceptance_standing: "none"`, `owner_run_authorization: "refereed"`).
- **Seed list:** [seeds.txt](seeds.txt) (`20` brand-new SHA-256 seeds strictly disjoint from all `200` prior tracked seeds; `220` unique tracked seeds total; byte-identical to PR `#700`; SHA-256 `a06f49aafabec68725e39f3532ac3d837bc5b517ef6b1877ac77a20ae42cedbd`).
- **Raw archive manifest:** [raw-manifest.sha256](raw-manifest.sha256) (`514` hashed files; SHA-256 `a5966dafd46860ea0f16f1bedf7d5841bc23319cb095c6c48dc19414a6fb4e86`).
- **Immutable evaluated commit:** `9541d1eef0f909836b04ed6b4047ea2bbfce9fd4` (registering commit PR `#700` `b7d0754493b9b27507f3fdbc9ba82b8132d502d4`, byte-identical `lean/`, `packages/`, `scripts/`).
- **Toolchain:** `leanprover/lean4:v4.37.1`.
- **Per-run integrity audit:** `V_proto = 0`, `V_leak = 0`, `M_v2 = 0`, `M_smoke = 0`, `M_rand_A = 0` (`3,521,658` full-run + `1,660` smoke-run B2 `pos >= 1` emitted percepts verified; `11/11` off-repo pure Lean 4 theorems including *b1Init_fixed_online_rng_nuis_independent_of_horizon*, *b2Percept_zero_cue_leakage*, *b5MakeObs_tokens_le_448*, *b5Init_horizon_independent*, and *b5_constAction_movePerm_zero_reward* verified in *Harness/SuiteB.lean* + `axiom-check.txt` with standard axioms only).
- **Smoke parity audit (`6 × 1,000` steps, seed `00`):** `(v2, cslu-or2-or3)` equal-horizon pairs **6/6 EXACT**; smoke-vs-full seed-`00` `1,000`-step prefix **6/6 EXACT** (cleanly resolving Cycle 5's off-repo *b1Init* hold).
- **Matrix A primary verdict:** **`OR1-OR3-STAGE1B-CLEARED`** (Rule 8a).
- **Secondary diagnostic flags:** **`FALSIFIED-ENCODER`** (`FALSIFIED-MULTI-STEP-CONTROL` **NOT triggered**; `FALSIFIED-STAGE1B-OVERFLOW` **NOT triggered**).
- **Final disposition:** **`Rule 2 (Cycle 6 full OR-1..OR-4 + B3 planning + Stage-1B B5 overflow clearance — v2.4-or2-or3 grounded at 9541d1ee, discharging band2_stale and clearing both FALSIFIED-MULTI-STEP-CONTROL and FALSIFIED-STAGE1B-OVERFLOW)`**.
- **Pre-bundled `ADR-0009` Decision 2 `hard-to-vary` causal autopsy:** **NOT TRIGGERED** (`0` runs, `0` batches, `0.0` CPU-h; Rules 1–6, B3 multi-step control, and B5 Stage-1B overflow all cleared cleanly with `V_proto = 0`, `V_leak = 0`, `6/6` smoke and prefix parity, and `11/11` off-repo proofs).

### Matrix A — Primary candidate subject (post-`#694` Stage-1B *AutFactor* *v2.4-or2-or3*, `wire-agent --agent v2`)

Precedence evaluated strictly top-to-bottom `(1) -> (2) -> (3) -> (4) -> (5) -> (6) -> (7) -> (8a) -> (8b) -> (8c)`. Rules (1)–(6), `FALSIFIED-MULTI-STEP-CONTROL`, and `FALSIFIED-STAGE1B-OVERFLOW` all pass while `FALSIFIED-ENCODER` triggers honestly, selecting **Rule 8a (`OR1-OR3-STAGE1B-CLEARED`)** and **Final Disposition Rule 2**.

| Precedence & rule | Verdict / flag | Status | Observed values vs. pre-registered threshold |
|---:|---|---|---|
| 1 | `FALSIFIED-RUNTIME` | **PASSED** | Max median *v2.4-or2-or3* latency `3.854 ms/step <= 50 ms/step` (B3; 448-ch B5 `2.540 ms/step`); B4 median `RSS_100 / RSS_25 = 1.0012 <= 2.0` (max `1.0014`); max peak RSS `74.09 MiB < 512 MiB` (B5 max `62.38 MiB`); `V_proto = 0`, `M_v2 = 0`, `M_smoke = 0`, `M_rand_A = 0 <= 2` |
| 2 | `FALSIFIED-PARITY-AUDIT` | **PASSED** | `6/6` paired `(v2, cslu-or2-or3)` `1,000`-step seed-`00` smoke pairs `EXACT` (`0` reward diff, `6/6` identical `action_trace_sha256` & payload bytes); `6/6` smoke-vs-full seed-`00` `1,000`-step prefixes `EXACT`; `11/11` off-repo Lean 4 proofs standard-axioms-only (incl. *b1Init_fixed_online_rng_nuis_independent_of_horizon* & *b5Init_horizon_independent*) |
| 3 | `UNEXPECTED-MEMORY-LEAK-AUDIT` | **PASSED** | Universal off-repo proof *b2Percept_zero_cue_leakage* valid (`11/11` theorems standard-axioms-only); `V_leak = 0` across `3,521,658` full + `1,660` smoke B2 `pos >= 1` percepts |
| 4 | `FALSIFIED-OR1-MEMORY` | **PASSED** | B2 med `acc_J = 0.9068` (`>= 0.60`), turn `0.9349`, `acc_J(12) = 0.8363` (`>= 0.55`), `ρ_plast = 1.1190 (20/20)` (`>= 0.70`), `R_cum` mean `19,981.50` vs. `U_rand` `20-0` / `U_const` `20-0`, `acc_J` vs. `U_acc_const` `20-0` |
| 5 | `FALSIFIED-OR4-PLASTICITY` | **PASSED** | B1 mean `64,160.90` vs. `U_B1` `20-0` / `E_B1` `20-0`, `ρ_plast = 1.7371 (20/20)` (`>= 0.70`), `τ_half = 638.0` (`< 3,500`) |
| 6 | `FALSIFIED-CAPACITY-EXPLORATION` | **PASSED** | B4 full mean `457,019.65` vs. `U_1M` `20-0` / `E_1M` `20-0` / `const = 0` `20-0`; V3 mean `114,440.25` vs. `U_V3` `20-0` / `E_V3` `20-0` / `const = 0` `20-0`; `ρ_plast = 1.0048 (20/20)` (`>= 0.70`); `τ_half = 250.0` (`< 3,500`) |
| 7 | `ALL-SUITE-DIAGNOSTIC-CLEARED` | **NOT MET** | Secondary flag `FALSIFIED-ENCODER` triggered on Suite A |
| 8a | `OR1-OR3-STAGE1B-CLEARED` | **SELECTED (PRIMARY — RULE 2 CLEARANCE)** | Rules (1)–(6) all passed, `FALSIFIED-MULTI-STEP-CONTROL` passed (B3 cleared), `FALSIFIED-STAGE1B-OVERFLOW` passed (B5 cleared), and `FALSIFIED-ENCODER` triggered honestly on Suite A |
| 8b | `OR1-OR3-PLANNING-CLEARED` | **NOT MET** | `FALSIFIED-STAGE1B-OVERFLOW` did not trigger (B5 cleared `20-0`) |
| 8c | `OR1-MEMORY-AND-PLASTICITY-CLEARED` | **NOT MET** | `FALSIFIED-MULTI-STEP-CONTROL` did not trigger (B3 cleared `20-0`) |
| Sec. 1 | `FALSIFIED-ENCODER` | **TRIGGERED (secondary)** | Suite A *reach*\_*I*: vs. `uniform-random` `0/0/20/0` boot CI `[-30.65, +1,004.00]`; vs. `const = 0` `0/0/20/0` boot CI `[-93.30, +0.00]` (*v2* mean `-31.10`, med `0.00`) |
| Sec. 2 | `FALSIFIED-MULTI-STEP-CONTROL` | **PASSED (not triggered)** | B3 mean `18,320.40` `[13,167.00, 24,823.00]` vs. `E_stat` `20-0` / `U_B3_rand(s)` `20-0` / `const = 0` `20-0`; `τ_half = 3,914.5` (`< 17,500`); `ρ_plast = 1.3018 (20/20)` (`>= 0.70`) |
| Sec. 3 | `FALSIFIED-STAGE1B-OVERFLOW` | **PASSED (not triggered)** | B5 mean `4,164.95` (med `4,510.5`, `[877.0, 7,070.0]`) vs. `E_B5_rand` `20-0` / `U_B5_rand` `20-0` / `U_B5_const = 2.0` `20-0`; `τ_half = 1,810.0` (`< 8,750`); `ρ_plast = 0.9665 (20/20)` (`>= 0.70`); commit acc mean `0.9475` (med `0.9618`) |

### Compiler-TCB parity smoke check (`6 × 1,000` steps, seed `00`)

| Suite | Smoke `action_trace_sha256` (first 1,000 steps) | *v2* vs. *cslu-or2-or3* | vs. full *v2* seed-`00` prefix | `abs(R_v2 - R_cslu)` | Smoke payload match | Smoke reward (full prefix) | `us/step` (*v2* / *cslu-or2-or3*) |
|---|---|---|---|---:|---|---:|---|
| A | `3a6339ae8d36711d0bfb10cab461c05bd887936fcac99e04b34f18e6e8adf0f2` | `MATCH` | `MATCH` | 0.000000 | `EXACT` (`attempts.csv` + `f32`) | 1.00 (1.00) | 2346.8 / 1645.9 |
| B1 | `09306e9dd27d452bbb25b4742517a4ee2c27e50c16c0c819a0c0ea7da6ccc890` | `MATCH` | `MATCH` | 0.000000 | `EXACT` (`rewards.f32`) | 242.00 (242.00) | 3274.1 / 2696.9 |
| B2 | `46143bade5e7d713c1a0e0e4c7e59d205280b7fe7f4c550081776d74fd108214` | `MATCH` | `MATCH` | 0.000000 | `EXACT` (`rewards.f32`) | 23.34 (23.34) | 2240.2 / 1880.0 |
| B3 | `cf6ff48b4a0f4de3a330748d8101b1a30c1b9dcba27f9939460d6c3d53af7553` | `MATCH` | `MATCH` | 0.000000 | `EXACT` (`rewards.f32`) | 0.00 (0.00) | 3848.5 / 3370.3 |
| B4 | `d81e44b08d7a335eb45da14d709b85b70e9448895e5ca995f4289c87e310d558` | `MATCH` | `MATCH` | 0.000000 | `EXACT` (`rewards.f32`) | 321.00 (321.00) | 2086.7 / 1429.7 |
| B5 | `14a039d9824b671aabfa6f2ad0412b9ad541284ad37d4982e914d7f8c0d38e99` | `MATCH` | `MATCH` | 0.000000 | `EXACT` (`rewards.f32`) | 0.00 (0.00) | 1844.9 / 1229.7 |

---

## Part 2 — Verbatim Cycle 6 empirical results across all `140` full runs

### Suite-level results

| Suite | Arm | Valid / 20 | Mean cumulative reward | Median | Range [min, max] | Mean r/step | Suite-specific summary |
|---|---|---:|---:|---:|---|---:|---|
| Suite A | *v2* | 20/20 | 24.25 | 24.00 | [8.00, 39.00] | 0.000353 | *reach*\_*I* mean -31.10 (med 0.00); reach 0.05; collect/craft 16.20; survive 8.00 |
| Suite A | `uniform-random` | 20/20 | 30.10 | 27.50 | [22.00, 41.00] | 0.000505 | *reach*\_*I* mean -458.50 (med 0.00); reach 0.30; collect/craft 21.80; survive 8.00 |
| B1 (100k) | *v2* | 20/20 | 64,160.90 | 64,272.50 | [58,116.00, 74,839.00] | 0.641609 | `τ_half` = 638.0; `ρ_plast` = 1.7371 (20/20); mean `Δ_plast` = +0.23122 |
| B2 (200k) | *v2* | 20/20 | 19,981.50 | 20,037.04 | [18,494.38, 20,485.34] | 0.099907 | med `acc_J` = 0.9068 (mean 0.9023; turn 0.9349; D=4/8/12: 0.9160/0.9175/0.8363); `τ_half` = 572.5; `ρ_plast` = 1.1190 (20/20) |
| B3 (500k) | *v2* | 20/20 | 18,320.40 | 18,235.00 | [13,167.00, 24,823.00] | 0.036641 | `τ_half` = 3,914.5 (`< 17,500`); `ρ_plast` = 1.3018 (20/20); mean `Δ_plast` = +0.007447 |
| B4 (1M) | *v2* | 20/20 | 457,019.65 | 457,217.00 | [454,372.00, 458,652.00] | 0.457020 | V3 mean 114,440.25 (med 114,396.50); visits r/step [0.45571, 0.45715, 0.45745, 0.45776]; `τ_half` = 250.0; `ρ_plast` = 1.0048 (20/20) |
| B5 (100k, 448-ch) | *v2* | 20/20 | 4,164.95 | 4,510.50 | [877.00, 7,070.00] | 0.041649 | `τ_half` = 1,810.0 (`< 8,750`); `ρ_plast` = 0.9665 (20/20); mean `Δ_plast` = -0.000994; commit acc mean 0.9475 (med 0.9618; hits/att 4,164.95/4,334.75) |

### All `23` pre-registered contrasts (`α_seed = 0.0005`, 20-seed union `<= 0.01`)

Exact binomial sign test reports one-sided `P(Bin(20, 1/2) >= W)` (`20/20` yields exact `1 / 1,048,576 ≈ 0.000001`). Exact Clopper–Pearson 95% intervals (`[lower(W), upper(W + M)]`, outward-rounded to 3 dp) are exact finite-sample bounds; 10,000-resample percentile bootstrap 95% CIs (domain-separated per metric from `SHA-256("acorn/v2-4-stage1b-autfactor-band2-diagnostic/r1/bootstrap/<tag>")`) are descriptive only.

| # | Metric vs. comparator / analytical threshold | W / L / T / M | Exact sign p | Clopper–Pearson 95% CI | Mean (*v2* − cmp) | Descriptive bootstrap 95% CI | Clears? |
|---:|---|---:|---:|---:|---:|---|---|
| 1 | Suite A *reach*\_*I* vs. live `uniform-random` | 0 / 0 / 20 / 0 | 1.0000 | [0.000, 0.169] | +427.40 | [-30.65, +1,004.00] | **NO** |
| 2 | Suite A *reach*\_*I* vs. `constant-action = 0` | 0 / 0 / 20 / 0 | 1.0000 | [0.000, 0.169] | -31.10 | [-93.30, +0.00] | **NO** |
| 3 | B1 vs. `E_B1 = 16,250.00` | 20 / 0 / 0 / 0 | 0.000001 | [0.831, 1.000] | +47,910.90 | [+46,572.00, +49,489.25] | **YES** |
| 4 | B1 vs. `U_B1 = 16,866.48` | 20 / 0 / 0 / 0 | 0.000001 | [0.831, 1.000] | +47,294.42 | [+45,926.57, +48,906.27] | **YES** |
| 5 | B2 vs. `E_B2_rand = -437.55` | 20 / 0 / 0 / 0 | 0.000001 | [0.831, 1.000] | +20,419.05 | [+20,212.28, +20,592.27] | **YES** |
| 6 | B2 vs. `U_B2_rand = +434.28` | 20 / 0 / 0 / 0 | 0.000001 | [0.831, 1.000] | +19,547.22 | [+19,335.01, +19,720.94] | **YES** |
| 7 | B2 vs. `E_B2_const = -502.48` | 20 / 0 / 0 / 0 | 0.000001 | [0.831, 1.000] | +20,483.98 | [+20,273.14, +20,655.34] | **YES** |
| 8 | B2 vs. `U_B2_const = -342.60` | 20 / 0 / 0 / 0 | 0.000001 | [0.831, 1.000] | +20,324.10 | [+20,113.09, +20,497.66] | **YES** |
| 9 | B2 `acc_J` vs. `0.5000` | 20 / 0 / 0 / 0 | 0.000001 | [0.831, 1.000] | +0.4023 | [+0.3960, +0.4074] | **YES** |
| 10 | B2 `acc_J` vs. `U_acc_const = 0.5238` | 20 / 0 / 0 / 0 | 0.000001 | [0.831, 1.000] | +0.3785 | [+0.3724, +0.3836] | **YES** |
| 11 | B3 vs. per-seed `E_stat[R_500k(s)]` | 20 / 0 / 0 / 0 | 0.000001 | [0.831, 1.000] | +18,083.50 | [+16,972.97, +19,226.63] | **YES** |
| 12 | B3 vs. per-seed `U_B3_rand(s)` | 20 / 0 / 0 / 0 | 0.000001 | [0.831, 1.000] | +17,679.32 | [+16,599.96, +18,823.14] | **YES** |
| 13 | B3 vs. `constant-action = 0.0` | 20 / 0 / 0 / 0 | 0.000001 | [0.831, 1.000] | +18,320.40 | [+17,254.80, +19,466.00] | **YES** |
| 14 | B4 full vs. `E_1M = 13,888.89` | 20 / 0 / 0 / 0 | 0.000001 | [0.831, 1.000] | +443,130.76 | [+442,611.31, +443,612.16] | **YES** |
| 15 | B4 full vs. `U_1M = 15,838.47` | 20 / 0 / 0 / 0 | 0.000001 | [0.831, 1.000] | +441,181.18 | [+440,660.58, +441,663.78] | **YES** |
| 16 | B4 full vs. `constant-action = 0.0` | 20 / 0 / 0 / 0 | 0.000001 | [0.831, 1.000] | +457,019.65 | [+456,495.40, +457,503.90] | **YES** |
| 17 | B4 V3 vs. `E_V3 = 3,472.22` | 20 / 0 / 0 / 0 | 0.000001 | [0.831, 1.000] | +110,968.03 | [+110,744.03, +111,170.78] | **YES** |
| 18 | B4 V3 vs. `U_V3 = 4,447.07` | 20 / 0 / 0 / 0 | 0.000001 | [0.831, 1.000] | +109,993.18 | [+109,767.68, +110,191.93] | **YES** |
| 19 | B4 V3 vs. `constant-action = 0.0` | 20 / 0 / 0 / 0 | 0.000001 | [0.831, 1.000] | +114,440.25 | [+114,213.10, +114,642.30] | **YES** |
| 20 | B5 vs. `E_B5_rand = 75.09` | 20 / 0 / 0 / 0 | 0.000001 | [0.831, 1.000] | +4,089.86 | [+3,222.56, +4,908.86] | **YES** |
| 21 | B5 vs. `U_B5_rand = 785.35` | 20 / 0 / 0 / 0 | 0.000001 | [0.831, 1.000] | +3,379.60 | [+2,544.10, +4,210.60] | **YES** |
| 22 | B5 vs. `E_B5_const = 0.01` (descriptive) | 20 / 0 / 0 / 0 | 0.000001 | [0.831, 1.000] | +4,164.94 | [+3,318.29, +4,989.54] | **YES** |
| 23 | B5 vs. `U_B5_const = 2.00` (gating) | 20 / 0 / 0 / 0 | 0.000001 | [0.831, 1.000] | +4,162.95 | [+3,323.50, +4,992.35] | **YES** |

### Descriptive unpaired cross-seed historical references (zero live *v2.3*, pre-`#694` *v2.4*, or *v0* runs)

Strictly descriptive unpaired references across disjoint 20-seed draws (Cycle 3 `42a2c6cc` *v2.3*, Cycle 4 `87ba24f8` *v2.3*, Cycle 5 `94b55fba` pre-`#694` *v2.4-or2-or3*, Cycle 6 `9541d1ee` post-`#694` Stage-1B *v2.4-or2-or3* [this study], and the `120`-seed `6`-study frozen *v0* archive):

| Suite | Cycle 3 *v2.3* (`42a2c6cc`, unpaired) | Cycle 4 *v2.3* (`87ba24f8`, unpaired) | Cycle 5 *v2.4-or2-or3* (`94b55fba`, unpaired) | Cycle 6 post-`#694` *v2.4-or2-or3* (`9541d1ee`, this study) | Frozen *v0* 6-study archive range (120 seeds, unpaired) |
|---|---|---|---|---|---|
| Suite A (sec. reward; *reach*\_*I*) | 30.85 (`I = 0.00`) | 29.35 (`I = -114.50`) | 30.10 (`I = -142.95`, med `0.00`) | 24.25 (`I = -31.10`, med `0.00`) | 28.65–32.00 (med `I = 0.00`) |
| B1 (mean reward; `τ_half`; `ρ_plast`) | 66,434.25 (`722.0`; `1.3037`) | 68,453.60 (`677.5`; `1.3111 (20/20)`) | 63,654.15 (`670.0`; `1.7379 (20/20)`) | **64,160.90** (`638.0`; `1.7371 (20/20)`) | 18,163.25–18,718.75 (`5,000.0`; `undef`) |
| B2 (mean reward; `acc_J`; turn; D=12) | 19,984.88 (`0.9034`; `0.9449`; `0.9066`) | 19,789.78 (`0.9051`; `0.9425`; `0.8905`) | 19,894.62 (`0.8968`; `0.9278`; `0.8444`) | **19,981.50** (`0.9068`; `0.9349`; `0.8363`) | 7,800.60–8,228.61 (`0.4533–0.4616`; `0.4992–0.5011`; `0.4530–0.4742`) |
| B3 (mean reward; `τ_half`; `ρ_plast`) | 16.90 (`25,000.0`; `undef`) | 19.95 (`25,000.0`; `undef`) | 18,502.30 (`4,400.0`; `1.2463 (20/20)`) | **18,320.40** (`3,914.5`; `1.3018 (20/20)`) | 30.25–40.10 (max seed `82.00`; `25,000.0`; `undef`) |
| B4 (mean reward; `τ_half`; `ρ_plast`) | 445,744.65 (`266.0`; `1.0143`) | 443,788.80 (`283.0`; `1.0104 (20/20)`) | 456,744.25 (`250.0`; `1.0062 (20/20)`) | **457,019.65** (`250.0`; `1.0048 (20/20)`) | 188,657.75–233,418.35 (`1,415.5–1,878.5`; `0.8388–1.0938`) |
| B5 (mean reward; `τ_half`; `ρ_plast`; commit acc) | — (added in Cycle 6) | — (added in Cycle 6) | — (added in Cycle 6) | **4,164.95** (`1,810.0`; `0.9665 (20/20)`; `0.9475`) | — (added in Cycle 6) |

### Host resource observations

Observations on one Apple M5 Max (`18` CPU cores, `128 GiB` RAM, macOS `27.3.1` arm64) under `10` concurrent workers (`nice -n 15`): total wall-clock **10,209.6 s** (**2.8360 h** `<= 24` h ceiling); cumulative per-run time **101,734.5 s** (**28.2596 core-h** `<= 160` core-h ceiling); full-run window UTC `2026-12-31T03:39:29Z` → `2026-12-31T06:29:39Z` (smoke pairs UTC `2026-12-31T03:39:15Z` → `2026-12-31T03:39:19Z`); total wire steps **41,197,085** (`41,185,085` full + `12,000` smoke); max worker peak RSS **74.09 MiB** (`< 512 MiB` ceiling); max across-seed median latency **3.854 ms/step** (`<= 50 ms/step` gate).

| Suite | Arm | Median `us/step` [min, max] | Median `steps/s` | Median peak RSS MiB [min, max] |
|---|---|---|---:|---|
| Suite A | *v2* | 2788.4 [2667.8, 2852.0] | 358.6 | 72.08 [69.98, 74.09] |
| Suite A | `uniform-random` | 911.2 [832.8, 963.6] | 1097.4 | 4.34 [4.34, 4.38] |
| B1 | *v2* | 3015.2 [2955.7, 3056.4] | 331.7 | 51.88 [49.91, 53.91] |
| B2 | *v2* | 2036.8 [2012.6, 2074.3] | 491.0 | 49.41 [47.48, 51.62] |
| B3 | *v2* | 3854.0 [3816.6, 3918.8] | 259.5 | 51.97 [51.94, 54.02] |
| B4 | *v2* | 1885.9 [1845.0, 1916.9] | 530.3 | 55.33 [55.28, 57.27] |
| B5 (448-ch) | *v2* | 2539.8 [2518.2, 2580.7] | 393.7 | 60.31 [60.20, 62.38] |

**B4 million-step stability checkpoints (across-seed medians):** RSS @ 25/50/75/100% = `55.25 / 55.30 / 55.31 / 55.31 MiB` (`RSS_100 / RSS_25` med = `1.0012`, max = `1.0014 <= 2.0`); rate @ 25/50/75/100% = `538.1 / 527.2 / 526.5 / 530.3 steps/s`.

### Provenance, Lean 4 proof digest, and honest limitations

| Provenance item | SHA-256 / value |
|---|---|
| Evaluated commit | `9541d1eef0f909836b04ed6b4047ea2bbfce9fd4` |
| Registering commit (`PR #700`) | `b7d0754493b9b27507f3fdbc9ba82b8132d502d4` |
| Compiled `wire-agent` SHA-256 | `20a7391478924169d4a77485f63226fddf3bd6b9b82ef6730c06e8a4b27cb897` |
| Off-repo pure Lean 4 *suite-a-wire-host* SHA-256 | `43ed072bdc6164467fa2cb08e3f976365731e80e596ad413ad6d5b9d8b0917fd` |
| Off-repo pure Lean 4 *suite-b-wire-host* SHA-256 | `8fc59d179597cb76bad7cd538204e01193800fcdce1a81962eb07bf4688d0d57` |
| Off-repo pure Lean 4 *off-repo-wire-peer* SHA-256 | `d5a00de3af1771cbf961b8d58bf9e01dc0da2be789777c9cc9816ddd2ab9dcf8` |
| Off-repo *Harness/SuiteB.lean* (`11` theorems source) | `dd78c66eb6d6359dfdfa250f516dd8791efc89824229ef9a33e592bf3c4511ac` |
| Off-repo *Harness/AxiomCheck.lean* | `cf2d2a5bc3b4c8f7c707228e500027962565bb4d090432d92093d8a673b688bb` |
| Off-repo *Harness/Sha256.lean* | `287c55a5fb957610813a5a2b9bf6f7bd5d214c2f043b1386343fd799a1930b2b` |
| Off-repo *Harness/WireIO.lean* | `d5dd88d0d1f51936f8583009ea2f04d4d3389432836e1c71ecaed7ef096e3e3e` |
| Off-repo *GridMain.lean* | `8dd83b2a223af3080d708cc1c520c0c6477dd0f3e0a88d69413451d74121085c` |
| Off-repo *SuiteBMain.lean* | `185ed0d100c05a87805efdb44bf530d811ac0cd7febbd2400274f29387462e18` |
| Off-repo *UniformRandomPeerMain.lean* | `47c8258eebc7aa6518338e201b55260cf718b8d6cf838e482a8e7ce8451892af` |
| Off-repo *run_study.py* | `58f9bd0d7897b5a83d84114dc06f09ebe578afe67c11f6bd47df36105997533b` |
| Off-repo *analyze.py* | `705f90adb5cd7d93c78934636c2af8778da49375e0c32c7914a32ce4d9a384f7` |
| `#print axioms` verification output (`axiom-check.txt`) | `44bbfc58d89888dc719bddc5ab6cd7bcb56e6c3db5f79dd6452169c9589bd034` |
| `protocol.md` SHA-256 (immutable) | `3023f176f32ba8ae57177af0fc248f54214e35b4607610de74d865705bc4b698` |
| Pre-run `study-manifest.json` SHA-256 | `e09000a8638a7cc951067466f927ff6adb190506aa23246bbf107b21eb180138` |
| `seeds.txt` SHA-256 (immutable) | `a06f49aafabec68725e39f3532ac3d837bc5b517ef6b1877ac77a20ae42cedbd` |
| `lean/lean-toolchain` SHA-256 (`leanprover/lean4:v4.37.1`) | `8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205` |
| Unedited `identity.txt` SHA-256 | `22530408aa1bb0ead2864090adc923efb31dce58aa4c5c7e956d41a79f289df5` |
| Unedited `smoke-log.json` SHA-256 | `f6c19fa31ef5c316a3cc96967d882a811e58d4b96623f3ff50de34e2649e59eb` |
| Unedited `run-log.json` SHA-256 | `ff9b1adcff638b0768634cf3395f0223d742936aeb5c166884131135c7aec73b` |
| Unedited `summary.json` SHA-256 | `4b7daba407e6853373c9d06cf5b59e97e46a4f9368e9e4f22d3f3b34d1da1947` |
| `raw-manifest.sha256` (`514` entries) | `a5966dafd46860ea0f16f1bedf7d5841bc23319cb095c6c48dc19414a6fb4e86` |

**Verified `#print axioms` output (`axiom-check.txt`, all `11` theorems, standard axioms only, zero *sorryAx*, zero custom axioms):**

```
'Harness.SuiteB.b1Init_fixed_online_rng_nuis_independent_of_horizon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Harness.SuiteB.b2Percept_zero_cue_leakage' depends on axioms: [propext, Classical.choice, Quot.sound]
'Harness.SuiteB.b2GuardCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Harness.SuiteB.b2GuardCheck_rejects_ch1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Harness.SuiteB.b2GuardCheck_rejects_nonzero_s2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Harness.SuiteB.b2MakeObs_tokens_le_6' depends on axioms: [propext]
'Harness.SuiteB.b3_constAction_zero_reward' depends on axioms: [propext, Classical.choice, Quot.sound]
'Harness.SuiteB.b4_constAction_full_zero_reward' depends on axioms: [propext, Classical.choice, Quot.sound]
'Harness.SuiteB.b5MakeObs_tokens_le_448' depends on axioms: [propext, Classical.choice, Quot.sound]
'Harness.SuiteB.b5Init_horizon_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Harness.SuiteB.b5_constAction_movePerm_zero_reward' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### Honest limitations

- `acceptance_standing: "none"`: Band-2 diagnostic observations never accept PRs, modify Band-1 proofs, weaken `policy: forbid`, populate Stage-2 `docs/pareto-frontier.json` cells, or authorize Class-C parameter retuning.
- **Honest Suite B5 stream-family disclosure and per-seed dispersion:** Additive Suite B5 (`B5-high-distractor-overflow`) is a pure Lean 4 port of the Phase-0 *O*\_novel\_s1b stream family run on `20` brand-new disjoint seeds. Clearing B5 establishes compiled Lean 4 `wire-agent` Stage-1B *AutFactor* overflow activation, `448`-channel runtime efficiency (`2.540 ms/step` median, `60.31 MiB` median / `62.38 MiB` max peak RSS), and out-of-sample seed clearance (`20–0` vs. all analytical baselines, min seed `877.0 > U_B5_rand = 785.35`)—NOT unseen-family generalization. Three individual B5 seeds (`#3` `877.0`, `#9` `1,262.0`, `#13` `1,314.0`) hit the regime-length median recovery cap (`τ_half = 12,500`) across shifted blocks and mean `Δ_plast` was slightly negative (`-0.000994`) while across-seed medians cleanly cleared both gates (`τ_half = 1,810.0 < 8,750`, `ρ_plast = 0.9665 >= 0.70`, `20/20` finite).
- **Disclosed off-repo *fisherYates* off-by-one defect in B1 and B4:** Post-run inspection of the archived off-repo driver *harness/Harness/SuiteB.lean:81-95* (SHA-256 `dd78c66eb6d6359dfdfa250f516dd8791efc89824229ef9a33e592bf3c4511ac`) identified an off-by-one `arr.size - 2` bound in *fisherYates* (since *fisherYatesAux* swaps index `i + 1`, index `arr.size - 1` is never swapped, whereas *b5FisherYates* at lines `867-882` correctly passes `arr.size - 1`): on **B1** (*b1InitPerms*, calling *sampleDerangedPerm* at line `110`), `perms[0][7] = 7` on all `20/20` seeds and all `380/380` regime shifts (`r = 1..19`) exhaust *sampleDerangedPerm* fuel (`10,000` retries with `cand[7] = prev[7]`) and fall back to deterministic `+1 mod 8` cyclic shifts with exact period `8` (`perms[8..15] = perms[0..7]`, `perms[16..19] = perms[0..3]`); on **B4** (*b4Init*, lines `599` and `604`), lock `(7, 6)` at index `55` of *b4AllLocks* is dropped by `.extract 0 50` on all `20/20` seeds (appearing in `0/20` seeds, departing from the incorporated uniform-over-`56`-pairs specification) and `order[49] = 49` is fixed on all `20/20` seeds. Suites B2, B3, B5, Suite A, `V_proto`, `V_leak`, `6/6` smoke and seed-`00` prefix parity, `11/11` off-repo `#print axioms` proofs, and all analytical chance baselines (`E_B1`/`U_B1`, `E_1M`/`U_1M`, `E_V3`/`U_V3`, `const = 0`) remain unaffected (every B1 regime is still a bijection and derangement over uniform `ctx`, and every B4 lock still satisfies `a_1 != a_2` across `50` distinct locks per seed). Cycle 6's immutable archive (`protocol.md`, `seeds.txt`, `raw-manifest.sha256`, `study-manifest.json`, and `lean/AcornTools/Corpus/Studies.lean`) and Matrix A verdict (`OR1-OR3-STAGE1B-CLEARED`, Final Disposition Rule 2) are preserved verbatim without re-running; *fisherYates* must be fixed to `arr.size - 1` before any future Band-2 Cycle 7+ harness execution.
- **Suite A remains open (`FALSIFIED-ENCODER`):** Post-`#694` *v2.4-or2-or3* did not clear Suite A GridWorld spatial reach transfer (`0/0/20/0` vs. live `uniform-random`, `0/0/20/0` vs. `const = 0`, median *reach*\_*I* `= 0.00`, mean `-31.10`, `1` reach hit across `20` seeds), leaving **OR-2** ([#18](https://github.com/rbeauchamp/acorn/issues/18)) / **OR-5** ([#170](https://github.com/rbeauchamp/acorn/issues/170)) spatial perception and exploration as the sole open internal diagnostic blocker before opt-in host wiring ([#676](https://github.com/rbeauchamp/acorn/issues/676)) and default promotion ([#677](https://github.com/rbeauchamp/acorn/issues/677)).
- **Band-3 blind evaluation worlds remain strictly `UNKNOWN`:** Zero ARC-AGI-3 games, Microduck scenes, or sealed Stage-2 holdouts were touched or executed.
- **Pre-bundled autopsy not triggered:** Because Matrix A cleared Rule 8a (`OR1-OR3-STAGE1B-CLEARED`) and Final Disposition Rule 2 with `V_proto = 0`, `V_leak = 0`, `6/6` smoke and prefix parity, and `11/11` off-repo Lean 4 proofs, `0` pre-bundled `hard-to-vary` autopsy runs were executed.
- Comparisons to Cycle 5 *v2.4-or2-or3* (`94b55fba`), Cycle 4 *v2.3* (`87ba24f8`), Cycle 3 *v2.3* (`42a2c6cc`), and the `120`-seed `6`-study frozen *v0* archive are unpaired descriptive cross-seed references on disjoint seed draws.
- Host timing and RSS reflect one execution machine under `10`-worker concurrency (`nice -n 15`, affecting wall time only, not deterministic trajectories or rewards).
- All `11` off-repo Suite B driver theorems (*b1Init_fixed_online_rng_nuis_independent_of_horizon*, *b2Percept_zero_cue_leakage*, *b5MakeObs_tokens_le_448*, *b5Init_horizon_independent*, *b5_constAction_movePerm_zero_reward*, and companions) are proved in pure Lean 4 (`axiom-check.txt` above); native binary lowering, OS pipes, and Lean runtime GC remain explicit trust boundaries.

---

## Canonical per-seed tables

### Suite A — GridWorld repeated visits

| # | Seed | *v2* rew (*I*) | `uniform-random` rew (*I*) | *v2* steps (us/step, MiB) | `uniform-random` steps (us/step, MiB) |
|---:|---|---:|---:|---:|---:|
| 1 | `2115599430552917397` | 23.0 (0) | 28.0 (0) | 93,208 (2781.2, 72.00) | 80,201 (889.7, 4.34) |
| 2 | `17090287549719752163` | 24.0 (0) | 24.0 (0) | 88,016 (2803.0, 72.06) | 88,459 (910.4, 4.34) |
| 3 | `4703713954875341567` | 36.0 (0) | 40.0 (0) | 53,962 (2846.8, 72.09) | 41,805 (916.2, 4.34) |
| 4 | `559026151373950563` | 30.0 (0) | 39.0 (0) | 70,022 (2813.6, 71.89) | 43,031 (914.0, 4.36) |
| 5 | `13646898790196246103` | 24.0 (0) | 24.0 (0) | 90,389 (2785.1, 72.00) | 88,966 (912.0, 4.36) |
| 6 | `1528823275484820906` | 8.0 (0) | 40.0 (0) | 136,000 (2803.8, 73.38) | 41,015 (910.5, 4.34) |
| 7 | `4271690266266126956` | 8.0 (0) | 27.0 (0) | 136,000 (2852.0, 73.77) | 79,422 (963.6, 4.34) |
| 8 | `8214534692415074659` | 35.0 (0) | 30.0 (0) | 58,765 (2809.0, 71.95) | 70,022 (934.2, 4.34) |
| 9 | `9759504829951075327` | 27.0 (0) | 22.0 (-2537) | 79,019 (2818.8, 73.95) | 94,476 (949.6, 4.34) |
| 10 | `158174509916669697` | 39.0 (0) | 40.0 (0) | 43,589 (2791.6, 72.17) | 40,263 (929.8, 4.38) |
| 11 | `8681553773143251065` | 37.0 (-622) | 24.0 (0) | 55,301 (2777.1, 69.98) | 88,016 (905.5, 4.34) |
| 12 | `12959256255161018365` | 30.0 (0) | 25.0 (-1233) | 70,041 (2754.0, 73.89) | 87,542 (927.2, 4.38) |
| 13 | `12339151980745251288` | 23.0 (0) | 37.0 (0) | 91,015 (2821.7, 74.00) | 49,345 (939.4, 4.34) |
| 14 | `3258118065449127887` | 12.0 (0) | 24.0 (-4385) | 124,004 (2744.4, 71.78) | 89,629 (888.9, 4.38) |
| 15 | `13048350562579243150` | 8.0 (0) | 41.0 (953) | 136,000 (2717.1, 73.78) | 40,272 (870.5, 4.34) |
| 16 | `17626591993374397519` | 24.0 (0) | 24.0 (0) | 88,404 (2826.7, 73.89) | 88,016 (916.3, 4.34) |
| 17 | `3491760468991066920` | 38.0 (0) | 33.0 (-1968) | 46,030 (2667.8, 74.09) | 67,532 (881.2, 4.36) |
| 18 | `9688213318106271885` | 24.0 (0) | 24.0 (0) | 88,016 (2738.5, 72.06) | 88,160 (832.8, 4.34) |
| 19 | `7994532852713009497` | 24.0 (0) | 24.0 (0) | 88,123 (2740.5, 70.89) | 90,070 (840.5, 4.34) |
| 20 | `4774264490627635982` | 11.0 (0) | 32.0 (0) | 127,003 (2756.3, 71.91) | 65,936 (888.0, 4.34) |

### Suite B1 — Drifting contextual bandit (100,000 steps)

| # | Seed | *v2* rew | `U_B1` | *v2* `τ_half` / `Δ_plast` / `ρ_plast` | us/step (MiB) |
|---:|---|---:|---:|---|---|
| 1 | `2115599430552917397` | 61,715.0 | 16,866.5 | 685 / +0.27120 / 1.90 | 3046.5 (51.86) |
| 2 | `17090287549719752163` | 60,802.0 | 16,866.5 | 510 / +0.28008 / 2.01 | 2988.1 (51.89) |
| 3 | `4703713954875341567` | 66,422.0 | 16,866.5 | 582 / +0.25916 / 1.82 | 3056.4 (53.81) |
| 4 | `559026151373950563` | 62,082.0 | 16,866.5 | 700 / +0.22096 / 1.64 | 3004.2 (52.94) |
| 5 | `13646898790196246103` | 61,782.0 | 16,866.5 | 745 / +0.21604 / 1.78 | 3019.5 (51.86) |
| 6 | `1528823275484820906` | 63,514.0 | 16,866.5 | 712 / +0.23912 / 1.80 | 2992.9 (51.88) |
| 7 | `4271690266266126956` | 64,157.0 | 16,866.5 | 722 / +0.24744 / 1.84 | 2993.0 (51.88) |
| 8 | `8214534692415074659` | 64,911.0 | 16,866.5 | 732 / +0.22864 / 1.67 | 3029.2 (53.91) |
| 9 | `9759504829951075327` | 65,330.0 | 16,866.5 | 580 / +0.22560 / 1.68 | 3043.1 (49.91) |
| 10 | `158174509916669697` | 68,628.0 | 16,866.5 | 697 / +0.25384 / 1.71 | 2993.6 (51.89) |
| 11 | `8681553773143251065` | 61,878.0 | 16,866.5 | 776 / +0.25752 / 1.80 | 2975.3 (51.86) |
| 12 | `12959256255161018365` | 61,194.0 | 16,866.5 | 643 / +0.14396 / 1.40 | 3014.6 (51.86) |
| 13 | `12339151980745251288` | 64,690.0 | 16,866.5 | 584 / +0.23440 / 1.76 | 3020.5 (51.84) |
| 14 | `3258118065449127887` | 63,714.0 | 16,866.5 | 604 / +0.21824 / 1.64 | 2973.9 (51.81) |
| 15 | `13048350562579243150` | 64,388.0 | 16,866.5 | 552 / +0.16420 / 1.45 | 3015.7 (51.86) |
| 16 | `17626591993374397519` | 65,191.0 | 16,866.5 | 697 / +0.23764 / 1.64 | 3033.0 (53.83) |
| 17 | `3491760468991066920` | 64,544.0 | 16,866.5 | 633 / +0.27612 / 2.02 | 3051.1 (51.88) |
| 18 | `9688213318106271885` | 58,116.0 | 16,866.5 | 586 / +0.13548 / 1.42 | 2997.8 (51.86) |
| 19 | `7994532852713009497` | 65,321.0 | 16,866.5 | 527 / +0.25388 / 1.78 | 3050.0 (51.88) |
| 20 | `4774264490627635982` | 74,839.0 | 16,866.5 | 479 / +0.26092 / 1.61 | 2955.7 (53.47) |

### Suite B2 — Delayed-cue POMDP (200,000 steps)

| # | Seed | *v2* rew | *v2* `acc_J` (D4/D8/D12) | `ρ_plast` | `τ_half` | checked steps (leaks) |
|---:|---|---:|---|---:|---:|---|
| 1 | `2115599430552917397` | 20,012.72 | 0.8957 (0.900/0.900/0.861) | 1.10 | 543 | 176032 (0) |
| 2 | `17090287549719752163` | 20,472.50 | 0.9145 (0.918/0.928/0.857) | 1.10 | 715 | 175925 (0) |
| 3 | `4703713954875341567` | 20,286.40 | 0.9107 (0.917/0.919/0.850) | 1.15 | 522 | 176090 (0) |
| 4 | `559026151373950563` | 20,061.36 | 0.9051 (0.917/0.906/0.840) | 1.11 | 665 | 176138 (0) |
| 5 | `13646898790196246103` | 20,182.00 | 0.9127 (0.921/0.916/0.857) | 1.09 | 601 | 176286 (0) |
| 6 | `1528823275484820906` | 20,170.64 | 0.9102 (0.916/0.921/0.846) | 1.12 | 618 | 176223 (0) |
| 7 | `4271690266266126956` | 19,772.90 | 0.9001 (0.908/0.906/0.833) | 1.19 | 324 | 175968 (0) |
| 8 | `8214534692415074659` | 20,120.00 | 0.9065 (0.913/0.921/0.823) | 1.11 | 568 | 176017 (0) |
| 9 | `9759504829951075327` | 20,478.92 | 0.9163 (0.926/0.922/0.849) | 1.12 | 377 | 176053 (0) |
| 10 | `158174509916669697` | 18,494.38 | 0.8609 (0.893/0.896/0.536) | 1.17 | 748 | 176280 (0) |
| 11 | `8681553773143251065` | 19,763.56 | 0.8889 (0.886/0.922/0.805) | 1.23 | 646 | 176017 (0) |
| 12 | `12959256255161018365` | 19,711.36 | 0.8988 (0.916/0.898/0.807) | 1.21 | 565 | 176230 (0) |
| 13 | `12339151980745251288` | 19,673.76 | 0.9017 (0.914/0.913/0.793) | 1.10 | 426 | 176026 (0) |
| 14 | `3258118065449127887` | 19,923.82 | 0.9077 (0.920/0.911/0.830) | 1.15 | 464 | 176115 (0) |
| 15 | `13048350562579243150` | 19,977.22 | 0.9071 (0.917/0.921/0.813) | 1.16 | 639 | 176193 (0) |
| 16 | `17626591993374397519` | 20,148.92 | 0.9097 (0.915/0.922/0.843) | 1.12 | 577 | 176108 (0) |
| 17 | `3491760468991066920` | 20,476.00 | 0.9156 (0.917/0.922/0.887) | 1.07 | 604 | 176047 (0) |
| 18 | `9688213318106271885` | 19,701.92 | 0.8830 (0.900/0.889/0.776) | 1.12 | 269 | 175962 (0) |
| 19 | `7994532852713009497` | 19,716.26 | 0.8922 (0.917/0.899/0.738) | 1.21 | 580 | 175953 (0) |
| 20 | `4774264490627635982` | 20,485.34 | 0.9076 (0.902/0.925/0.883) | 1.13 | 334 | 175995 (0) |

### Suite B3 — Non-stationary corridor options (500,000 steps)

| # | Seed | *v2* rew | `E_stat` / `U_B3_rand(s)` | `τ_half` / `Δ_plast` / `ρ_plast` | us/step (MiB) |
|---:|---|---:|---|---|---|
| 1 | `2115599430552917397` | 20,879.0 | 236.42 / 640.59 | 3053 / +0.009982 / 1.26 | 3835.6 (53.94) |
| 2 | `17090287549719752163` | 18,911.0 | 235.42 / 639.60 | 3174 / +0.012376 / 1.53 | 3839.5 (51.95) |
| 3 | `4703713954875341567` | 13,167.0 | 237.83 / 642.00 | 9624 / -0.013994 / 0.60 | 3882.2 (51.94) |
| 4 | `559026151373950563` | 20,050.0 | 238.75 / 642.93 | 2692 / +0.019710 / 1.78 | 3817.7 (53.92) |
| 5 | `13646898790196246103` | 16,415.0 | 234.43 / 638.61 | 5573 / -0.013445 / 0.62 | 3904.5 (51.95) |
| 6 | `1528823275484820906` | 17,195.0 | 237.12 / 641.30 | 1838 / +0.020931 / 1.93 | 3859.0 (52.00) |
| 7 | `4271690266266126956` | 16,370.0 | 237.76 / 641.94 | 5143 / -0.011688 / 0.64 | 3849.0 (51.94) |
| 8 | `8214534692415074659` | 15,417.0 | 234.37 / 638.54 | 6200 / -0.000994 / 0.97 | 3874.3 (51.97) |
| 9 | `9759504829951075327` | 22,369.0 | 243.49 / 647.67 | 3058 / +0.020365 / 1.65 | 3918.8 (51.95) |
| 10 | `158174509916669697` | 18,172.0 | 234.72 / 638.90 | 5742 / +0.005395 / 1.22 | 3878.8 (51.97) |
| 11 | `8681553773143251065` | 18,298.0 | 234.37 / 638.54 | 5277 / -0.003728 / 0.88 | 3831.0 (51.97) |
| 12 | `12959256255161018365` | 19,066.0 | 241.51 / 645.69 | 4291 / +0.021744 / 2.29 | 3839.1 (51.94) |
| 13 | `12339151980745251288` | 19,313.0 | 236.77 / 640.95 | 3192 / +0.008539 / 1.29 | 3844.9 (53.91) |
| 14 | `3258118065449127887` | 15,697.0 | 234.08 / 638.25 | 5163 / +0.014237 / 1.55 | 3870.9 (51.98) |
| 15 | `13048350562579243150` | 17,755.0 | 234.43 / 638.61 | 3523 / +0.021400 / 2.48 | 3886.7 (54.02) |
| 16 | `17626591993374397519` | 24,823.0 | 241.51 / 645.69 | 2372 / +0.006253 / 1.13 | 3823.8 (51.98) |
| 17 | `3491760468991066920` | 19,445.0 | 236.77 / 640.95 | 2992 / -0.010301 / 0.75 | 3867.0 (51.97) |
| 18 | `9688213318106271885` | 17,509.0 | 233.73 / 637.90 | 5740 / +0.018525 / 1.78 | 3827.8 (51.95) |
| 19 | `7994532852713009497` | 19,421.0 | 240.16 / 644.34 | 3538 / +0.011638 / 1.31 | 3865.5 (53.91) |
| 20 | `4774264490627635982` | 16,136.0 | 234.37 / 638.54 | 7436 / +0.011997 / 1.55 | 3816.6 (51.95) |

### Suite B4 — Revisiting world (1,000,000 steps)

| # | Seed | *v2* full (V3) | `τ_half` / `ρ_plast` | `RSS_100 / RSS_25` | us/step (MiB) |
|---:|---|---:|---|---:|---|
| 1 | `2115599430552917397` | 456,965 (114,417) | 250 / 1.01 | 1.0014 | 1906.8 (57.25) |
| 2 | `17090287549719752163` | 454,372 (113,061) | 250 / 0.99 | 1.0014 | 1916.9 (57.22) |
| 3 | `4703713954875341567` | 458,085 (114,758) | 250 / 1.00 | 1.0014 | 1904.2 (57.27) |
| 4 | `559026151373950563` | 456,688 (114,303) | 250 / 1.00 | 1.0014 | 1911.2 (55.33) |
| 5 | `13646898790196246103` | 457,294 (114,836) | 250 / 1.01 | 1.0014 | 1906.9 (55.33) |
| 6 | `1528823275484820906` | 455,877 (114,177) | 250 / 1.01 | 1.0014 | 1906.3 (55.33) |
| 7 | `4271690266266126956` | 454,949 (114,105) | 250 / 1.01 | 1.0014 | 1916.0 (56.39) |
| 8 | `8214534692415074659` | 456,858 (114,376) | 250 / 1.00 | 1.0014 | 1914.6 (55.34) |
| 9 | `9759504829951075327` | 457,285 (114,198) | 250 / 1.00 | 1.0014 | 1908.6 (55.28) |
| 10 | `158174509916669697` | 457,329 (114,884) | 250 / 1.01 | 1.0014 | 1907.0 (55.31) |
| 11 | `8681553773143251065` | 458,652 (115,002) | 250 / 1.01 | 1.0006 | 1845.0 (55.31) |
| 12 | `12959256255161018365` | 457,149 (114,866) | 250 / 1.01 | 1.0008 | 1854.5 (55.30) |
| 13 | `12339151980745251288` | 455,721 (113,644) | 250 / 0.99 | 1.0008 | 1855.5 (55.30) |
| 14 | `3258118065449127887` | 457,841 (115,077) | 250 / 1.01 | 1.0008 | 1847.0 (55.31) |
| 15 | `13048350562579243150` | 458,422 (114,850) | 250 / 1.01 | 1.0011 | 1852.2 (55.30) |
| 16 | `17626591993374397519` | 458,487 (114,686) | 250 / 1.00 | 1.0011 | 1848.4 (55.34) |
| 17 | `3491760468991066920` | 458,035 (114,241) | 250 / 1.00 | 1.0008 | 1845.8 (57.27) |
| 18 | `9688213318106271885` | 457,900 (114,812) | 250 / 1.01 | 1.0008 | 1847.7 (57.27) |
| 19 | `7994532852713009497` | 456,056 (114,333) | 250 / 1.00 | 1.0011 | 1848.9 (57.27) |
| 20 | `4774264490627635982` | 456,428 (114,179) | 250 / 1.00 | 1.0008 | 1867.6 (55.31) |

### Suite B5 — High-distractor overflow (100,000 steps, 448 channels)

| # | Seed | *v2* rew | Commit hits / attempts (acc) | `τ_half` / `Δ_plast` / `ρ_plast` | act0 sem | us/step (MiB) |
|---:|---|---:|---|---|---:|---|
| 1 | `2115599430552917397` | 4,520.0 | 4,520 / 4,637 (0.9748) | 1769 / -0.002840 / 0.95 | 6 | 2518.2 (60.33) |
| 2 | `17090287549719752163` | 4,325.0 | 4,325 / 4,506 (0.9598) | 2472 / +0.041680 / 2.43 | 1 | 2527.6 (60.23) |
| 3 | `4703713954875341567` | 877.0 | 877 / 964 (0.9098) | 12500 / -0.028240 / 0.09 | 0 | 2523.5 (60.20) |
| 4 | `559026151373950563` | 1,768.0 | 1,768 / 1,928 (0.9170) | 4594 / -0.008640 / 0.64 | 3 | 2528.1 (60.39) |
| 5 | `13646898790196246103` | 4,512.0 | 4,512 / 4,702 (0.9596) | 1261 / +0.016840 / 1.52 | 6 | 2536.0 (62.36) |
| 6 | `1528823275484820906` | 5,475.0 | 5,475 / 5,602 (0.9773) | 809 / -0.010160 / 0.81 | 3 | 2568.1 (60.28) |
| 7 | `4271690266266126956` | 6,054.0 | 6,054 / 6,173 (0.9807) | 845 / +0.014920 / 1.33 | 6 | 2547.3 (60.30) |
| 8 | `8214534692415074659` | 4,947.0 | 4,947 / 5,086 (0.9727) | 2141 / -0.029480 / 0.51 | 4 | 2527.7 (60.31) |
| 9 | `9759504829951075327` | 1,262.0 | 1,262 / 1,444 (0.8740) | 12500 / -0.016440 / 0.45 | 3 | 2523.1 (60.27) |
| 10 | `158174509916669697` | 4,509.0 | 4,509 / 4,702 (0.9590) | 1851 / -0.001000 / 0.98 | 7 | 2532.7 (60.25) |
| 11 | `8681553773143251065` | 3,635.0 | 3,635 / 3,772 (0.9637) | 3964 / +0.030760 / 2.70 | 3 | 2532.8 (60.36) |
| 12 | `12959256255161018365` | 4,012.0 | 4,012 / 4,403 (0.9112) | 1862 / -0.007680 / 0.88 | 2 | 2547.6 (62.31) |
| 13 | `12339151980745251288` | 1,314.0 | 1,314 / 1,458 (0.9012) | 12500 / -0.016560 / 0.51 | 2 | 2556.6 (60.25) |
| 14 | `3258118065449127887` | 2,399.0 | 2,399 / 2,778 (0.8636) | 1634 / -0.051440 / 0.10 | 0 | 2544.6 (60.31) |
| 15 | `13048350562579243150` | 7,036.0 | 7,036 / 7,189 (0.9787) | 1011 / +0.028200 / 1.39 | 4 | 2550.9 (60.30) |
| 16 | `17626591993374397519` | 6,190.0 | 6,190 / 6,354 (0.9742) | 834 / +0.006440 / 1.10 | 6 | 2543.6 (60.30) |
| 17 | `3491760468991066920` | 7,070.0 | 7,070 / 7,191 (0.9832) | 1098 / +0.027680 / 1.50 | 7 | 2550.2 (62.23) |
| 18 | `9688213318106271885` | 1,983.0 | 1,983 / 2,116 (0.9371) | 3885 / -0.033080 / 0.19 | 6 | 2557.1 (62.38) |
| 19 | `7994532852713009497` | 5,717.0 | 5,717 / 5,846 (0.9779) | 1492 / +0.019640 / 1.47 | 3 | 2533.5 (62.30) |
| 20 | `4774264490627635982` | 5,694.0 | 5,694 / 5,844 (0.9743) | 1051 / -0.000480 / 0.99 | 4 | 2580.7 (60.34) |
