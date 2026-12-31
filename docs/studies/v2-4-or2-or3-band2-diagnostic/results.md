# Band-2 Cycle 5 diagnostic results for composed OR-2 + OR-3 acorn-agent v2.4 (post-#688/#689, Lean v4.37.1)

## Plain-English overview

Imagine testing an autonomous explorer after engineers upgraded its brain with two new capabilities it never had before: a feature-finder that carves out dedicated learned cues from crowded sensory streams on the fly, and an online map-and-planner that discovers which readings respond to its own actions and looks several steps ahead to steer its choices—alongside a memory-handling speedup that avoids wasteful array copies. Mathematical proofs already guarantee every engineering safety fence: legal actions, fixed memory limits, lossless tagged checkpoints, strict single-pass learning with zero episode replay, bounded per-step work, and exact agreement with the standalone learning core. Yet proofs alone cannot reveal whether the compiled learner actually solves shifting four-room mazes on unseen courses, whether the new machinery disturbs delayed-cue memory or million-step adaptability, or how it behaves on a large procedural grid world.

This fifth pre-registered diagnostic cycle reflects [Acorn's mission](../../../MISSION.md), radical simplicity, and Rich Sutton's *Big World Hypothesis*, *one continuous experience stream*, *Options and Knowledge* architecture, and *Alberta Plan for Artificial Intelligence Research*. Following the zero-redundant-sampling convention adopted in Cycle 4, provable and closed-form properties were discharged by universal Lean 4 proofs, exact probability and Markov formulas, and a brief startup agreement check, focusing all real compute strictly on the newly compiled agent's irreducibly empirical behavior across twenty brand-new, unseen seeds. All **120 full pre-registered runs** (100 for the upgraded assembled agent and 20 for a live random-choice comparator on the large grid world) plus **5 paired 1,000-step startup checks**—totaling 39,106,977 unbroken wire steps—finished in **3.20 wall-hours** (**31.81 core-hours**, well inside the 24 wall-hour and 160 core-hour ceilings) with zero crashes, zero timeouts, zero messaging errors, zero hallway cue leaks, steady peak memory under 76 megabytes per worker, and median step latency under five milliseconds on every course.

Strict scientific honesty requires reporting the exact, unedited outcome of the locked pre-registered decision table first. Under the immutable precedence rules, the primary verdict is a **parity-audit hard hold** (alongside the secondary large-grid encoder flag): although the two compiled agent binaries agreed bit-for-bit on all five startup checks and four of the five courses matched the opening thousand steps of their full runs identically, the brief 1,000-step startup check on the drifting contextual bandit disagreed with the opening 1,000 steps of the 100,000-step full run. Rather than hiding or relabeling that hold, a pre-bundled independent causal autopsy ran seventy controlled experiments on five fresh seeds strictly outside the repository and pinned down the culprit completely: the external bandit course generator drew its per-regime tables from the same random stream used to initialize live sensory noise, so asking for a shorter horizon shifted the course's starting observations before the agent even saw step zero. With a single-line separation of that generator's random stream—and the compiled Acorn agent binary left untouched byte for byte—every mismatch vanished across all horizons, confirming zero parity defects in the compiled agent itself.

Separately from that literal decision-table hold, the underlying 120 full runs revealed a major continual-learning milestone: on the shifting four-room corridor maze where every previous Acorn build fell far short of uniform random, the upgraded agent scored roughly 927 times Cycle 4's average, swept every analytical baseline twenty to zero, recovered swiftly after regime shifts, and retained rising late-stage plasticity—clearing every multi-step control predicate while cleanly preserving delayed-cue memory, bandit plasticity, and million-step revisiting stability. At the same time, spatial reach transfer on the large grid world remained honestly unresolved, keeping encoder and exploration research open and leaving default-agent promotion deferred. Like every diagnostic study in this directory, these measurements carry zero formal acceptance standing, authorize zero direct code or parameter changes inside the repository, and leave all sealed blind evaluation worlds completely untouched.

---

## Part 1 — Study identity, evidentiary standing, and literal unedited Matrix A verdict

- **Protocol:** [protocol.md](protocol.md) (`Protocol revision 1`, byte-identical to PR `#690`, immutable after pre-registration).
- **Manifest:** [study-manifest.json](study-manifest.json) (`status: "completed"`, `band: "band2_diagnostic"`, `acceptance_standing: "none"`, `owner_run_authorization: "refereed"`).
- **Seed list:** [seeds.txt](seeds.txt) (`20` brand-new SHA-256 seeds strictly disjoint from all `180` prior tracked seeds; `200` unique tracked seeds total; byte-identical to PR `#690`).
- **Raw archive manifest:** [raw-manifest.sha256](raw-manifest.sha256) (`448` hashed files; SHA-256 `f6239cea7fdd27e7d74fd16d5bf1f54f4d7e6e066c55568ab976ac12cf7e2deb`).
- **Immutable evaluated commit:** `94b55fbabd0893fe4b796b640942b5df8d2f7e96` (registering commit PR `#690` `7ab2148976b34199fb887a378a45ccb098219b8f`, byte-identical `lean/`, `packages/`, `scripts/`).
- **Toolchain:** `leanprover/lean4:v4.37.1`.
- **Per-run integrity audit:** `V_proto = 0`, `V_leak = 0` (`3,521,899` full-run + `1,680` smoke-run B2 `pos >= 1` emitted percepts verified; `7/7` off-repo Lean 4 theorems including *b2Percept_zero_cue_leakage* verified in *Harness/SuiteB.lean* + `axiom-check.txt` with standard axioms only).
- **Smoke parity audit (`5 × 1,000` steps, seed `00`):** `(v2, cslu-or2-or3)` equal-horizon pairs **5/5 EXACT**; smoke-vs-full seed-`00` `1,000`-step prefix **4/5 EXACT, 1/5 MISMATCH** (Suite B1 only: smoke `c95047f9...` `262.0` vs. full `641a0a08...` `241.0`; see Part 2 autopsy).
- **Literal unedited Matrix A primary verdict:** **`FALSIFIED-PARITY-AUDIT`** (Rule 2 triggered; **never suppressed or relabeled**).
- **Secondary diagnostic flags:** **`FALSIFIED-ENCODER`** (`FALSIFIED-MULTI-STEP-CONTROL` **NOT triggered** — every B3 predicate passed).
- **Literal unedited final disposition:** **`Rule 5 (Hard hold — FALSIFIED-PARITY-AUDIT)`**.

### Matrix A — Primary candidate subject (post-`#688`/`#689` *v2.4-or2-or3*, `wire-agent --agent v2`)

Precedence evaluated strictly top-to-bottom `(1) -> (2) -> (3) -> (4) -> (5) -> (6) -> (7) -> (8a) -> (8b)`. Rule 2 matches first and fixes the primary verdict as **`FALSIFIED-PARITY-AUDIT`**; every downstream predicate across Rules (3)–(6) and both secondary flags is recorded verbatim below without relabeling Rule 2.

| Precedence & rule | Verdict / flag | Status | Observed values vs. pre-registered threshold |
|---:|---|---|---|
| 1 | `FALSIFIED-RUNTIME` | **PASSED** | Max median *v2.4-or2-or3* latency `4.647 ms/step <= 50 ms/step`; B4 median `RSS_100 / RSS_25 = 1.0020 <= 2.0` (max `1.0023`); max peak RSS `75.31 MiB < 512 MiB`; `V_proto = 0`, `M_v2 = 0`, `M_smoke = 0`, `M_rand_A = 0 <= 2` |
| 2 | `FALSIFIED-PARITY-AUDIT` | **TRIGGERED (PRIMARY — HARD HOLD)** | `5/5` paired `(v2, cslu-or2-or3)` `1,000`-step seed-`00` smoke pairs: `EXACT` (`0` reward diff, `5/5` identical hashes). `4/5` smoke-vs-full seed-`00` prefixes (`A`, `B2`, `B3`, `B4`): `EXACT`. **B1 smoke-vs-full seed-`00` prefix MISMATCH:** smoke `c95047f9...` (`R = 262.0`) vs. full seed-`00` prefix `641a0a08...` (`R_1000 = 241.0`) — diagnosed as off-repo *b1Init* harness bug in Part 2 |
| 3 | `UNEXPECTED-MEMORY-LEAK-AUDIT` | **PASSED** | Universal off-repo proof *b2Percept_zero_cue_leakage* valid (`7/7` theorems standard-axioms-only); `V_leak = 0` across `3,521,899` full + `1,680` smoke B2 `pos >= 1` percepts |
| 4 | `FALSIFIED-OR1-MEMORY` | **PASSED** | B2 med `acc_J = 0.8968` (`>= 0.60`), turn `0.9278`, `acc_J(12) = 0.8444` (`>= 0.55`), `ρ_plast = 1.1192 (20/20)` (`>= 0.70`), `R_cum` mean `19,894.62` vs. `U_rand` `20-0` / `U_const` `20-0`, `acc_J` vs. `U_acc_const` `20-0` |
| 5 | `FALSIFIED-OR4-PLASTICITY` | **PASSED** | B1 mean `63,654.15` vs. `U_B1` `20-0` / `E_B1` `20-0`, `ρ_plast = 1.7379 (20/20)` (`>= 0.70`), `τ_half = 670.0` (`< 3,500`) |
| 6 | `FALSIFIED-CAPACITY-EXPLORATION` | **PASSED** | B4 full mean `456,744.25` vs. `U_1M` `20-0` / `E_1M` `20-0` / `const = 0` `20-0`; V3 mean `114,433.45` vs. `U_V3` `20-0` / `E_V3` `20-0` / `const = 0` `20-0`; `ρ_plast = 1.0062 (20/20)` (`>= 0.70`); `τ_half = 250.0` (`< 3,500`) |
| 7 | `ALL-SUITE-DIAGNOSTIC-CLEARED` | **NOT MET** | Preempted by Rule 2 (and secondary flag `FALSIFIED-ENCODER` triggered) |
| 8a | `OR1-OR3-PLANNING-CLEARED` | **PREEMPTED BY RULE 2** | Not assigned because Rule 2 takes precedence; Rules 1, 3–6 and B3 multi-step control (`Sec. 2`) all passed while `Sec. 1` (`FALSIFIED-ENCODER`) triggered |
| 8b | `OR1-MEMORY-AND-PLASTICITY-CLEARED` | **NOT MET** | Preempted by Rule 2 (and `FALSIFIED-MULTI-STEP-CONTROL` did not trigger) |
| Sec. 1 | `FALSIFIED-ENCODER` | **TRIGGERED (secondary)** | Suite A *reach*\_*I*: vs. `uniform-random` `0/0/20/0` boot CI `[-234.40, +804.85]`; vs. `const = 0` `0/1/19/0` boot CI `[-321.25, +0.00]` |
| Sec. 2 | `FALSIFIED-MULTI-STEP-CONTROL` | **PASSED (not triggered)** | B3 mean `18,502.30` `[15,376.00, 23,030.00]` vs. `E_stat` `20-0` / `U_B3_rand(s)` `20-0` / `const = 0` `20-0`; `τ_half = 4,400.0` (`< 17,500`); `ρ_plast = 1.2463 (20/20)` (`>= 0.70`) |

### Compiler-TCB parity smoke check (`5 × 1,000` steps, seed `00`)

| Suite | Smoke `action_trace_sha256` (first 1,000 steps) | *v2* vs. *cslu-or2-or3* | vs. full *v2* seed-`00` prefix | `abs(R_v2 - R_cslu)` | Smoke payload match | Smoke reward (full prefix) | `us/step` (*v2* / *cslu-or2-or3*) |
|---|---|---|---|---:|---|---:|---|
| A | `0da9e303ff15ebfce5cfd19c9bb5fed0e0efb0d9c7ebda56b498060c367e6656` | `MATCH` | `MATCH` | 0.000000 | `EXACT` (`attempts.csv` + `f32`) | 2.00 (2.00) | 2626.6 / 1835.7 |
| B1 | `c95047f9615544d8258a12ead1166f4eac4c8c84cbbb2cf4b95b8e70eabb878b` | `MATCH` | **`MISMATCH`** (`641a0a08...`) | 0.000000 | `EXACT` (`rewards.f32`) | **262.00 (241.00)** | 4342.8 / 3561.9 |
| B2 | `b4cca9987e15c77991a9705806c65abad32a8d49668dcbbc8259e425fb2d1d5a` | `MATCH` | `MATCH` | 0.000000 | `EXACT` (`rewards.f32`) | 37.42 (37.42) | 3218.4 / 2710.1 |
| B3 | `f1df61dec51486832137092fb5089fbe0f7bfcb8a964d0efd72048b6e339b4d4` | `MATCH` | `MATCH` | 0.000000 | `EXACT` (`rewards.f32`) | 1.00 (1.00) | 5190.2 / 4591.8 |
| B4 | `90b77916e07dbcc00199f6a164db705b974a3fc1fab9742ec1ef15af7c6ac3fd` | `MATCH` | `MATCH` | 0.000000 | `EXACT` (`rewards.f32`) | 27.00 (27.00) | 2889.4 / 2117.6 |

---

## Part 2 — Pre-bundled `ADR-0009` Decision 2 `hard-to-vary` causal autopsy (`VERIFIED 5/5`)

Strictly separate from the literal unedited Cycle 5 verdict in Part 1, the protocol's pre-bundled [ADR-0009](../../adr/0009-band-2-autopsy-and-read-only-phase-0-comparators.md) Decision 2 causal-autopsy clause was executed off-repository using `hard-to-vary 0.4.0` (`MODE: EMPIRICAL`, `acceptance_standing: "none"`, `0` edits to `acorn/` or to Cycle 5's immutable raw archive, `0` Band-3 worlds, `0` parameter promotions):

- **Pre-execution Batch 1 manifest (logged BEFORE running any binary):** [rbeauchamp/acorn#15 comment 8167005650](https://github.com/rbeauchamp/acorn/issues/15#issuecomment-8167005650) (cross-linked to [#18](https://github.com/rbeauchamp/acorn/issues/18) and [#464](https://github.com/rbeauchamp/acorn/issues/464)).
- **Verbatim completion report:** [rbeauchamp/acorn#15 comment 8167255132](https://github.com/rbeauchamp/acorn/issues/15#issuecomment-8167255132).
- **Verdict & resource receipt:** **`hard-to-vary 0.4.0` `VERIFIED 5/5`** (`MODE: EMPIRICAL`, `EXECUTED: true`, `REPAIR_ROUNDS_USED: 0/3`); **`70 / 70`** runs exited `0` (`1` batch of `<= 2`, `70` runs of `<= 120`) on **`5` fresh disjoint SHA-256 seeds** (`11623105244650938869`, `17221385426292707577`, `16689792597449589257`, `17415396217760723924`, `18306355046029363647`; `seeds.txt` SHA-256 `e02e156795a0e2eddbe09e441a2f364241b0e9da2934c15aeaa1e776ce05fcae`, `0` overlap vs. all `200` tracked seeds and `29,124` off-repo archive files); `V_proto = 0`, `V_leak = 0` (`97,196` B2 `pos >= 1` checks); `1.097` CPU-h (`1.205` core-h, `<= 16` CPU-h cap) in `471.6 s` wall time; off-repo report SHA-256 `71e095ebf22906bddb0ec0017994294bd03413453c9e06c70a3366441fac194b`, off-repo `raw-manifest.sha256` (`223` files) SHA-256 `91cdb890b98fd6057814537aa8e2735d6000963b2a677aa9e98cbc10cad522a3`.
- **Root cause confirmed (`H_1`) and rivals refuted (`H_0`, `H_2`):**
  1. **Machine-checked code premises (Lean `v4.37.1`, standard axioms only, zero *sorryAx*):** In the off-repo Suite B wire-host driver (*Harness/SuiteB.lean:106-122*, SHA-256 `81d9c99fe5f97e05395b76ac0ec00e9feadc46e0dd7a7a5cf1e6b2328300498d`), *b1Init* computes `*nReg* := (horizon + 4999) / 5000` and draws all `*nReg*` regime permutations from the **same** *SplitMix64* state subsequently used to draw initial *nuisanceVals* and seed online *B1State.rng* (`ctx`, scalar noise, reward coins). Universal Lean theorems *b1Init_depends_only_on_nReg* (yielding *b1Init_1000_eq_5000* and *b1Init_5001_eq_10000*), *b3Init_depends_only_on_nReg*, and *b1Init_fixed_online_rng_nuis_independent_of_horizon* proved the exact block-boundary step function and its single-change elimination, while *b2Init* and *b4Init* take no `horizon` parameter.
  2. **Part A — Unfixed *b1Init* sharp boundary confirmation (`26` runs, `5` fresh seeds):** Equal-horizon `1,000`-step `(v2, cslu-or2-or3)` matched **`5/5` bit-for-bit** (`0` diffs), refuting agent-side divergence (`H_0`). Pre-registered rival-splitting *O*\_novel predictions confirmed the exact step function: **`5/5` exact `0`-diff** for `1,000` vs. `5,000` (`*nReg* = 1` vs. `1`, `+4,000` steps, refuting generic horizon divergence `H_2`) and **`5/5` exact `0`-diff** for `5,001` vs. `10,000` (`*nReg* = 2` vs. `2`, `+4,999` steps), versus **`5/5` immediate step-`0` divergence** for `1,000` vs. `5,001` (`*nReg* = 1 -> 2`, `+1` step, `|ΔR_1000| ∈ {38.0, 13.0, 57.0, 68.0, 2.0}`), plus `seed-00` `1,000` vs. `100,000` replication (`217.0` vs. `205.0`).
  3. **Part B — Single-change counterfactual with decoupled *permRng* (`30` runs, `5` fresh seeds, untouched compiled `94b55fba` `wire-agent` SHA-256 `b899dca01050...`):** Applying strictly the `+5/-4`-line *b1Init* patch (`b1init-fix.patch` SHA-256 `fe47b00aaff15014804856a67ab817d778d3615aab1925c83cfb70ddd7516a46`) decoupling *permRng* from online *rng* produced **`5/5` seeds with `0` diffs across ALL tested horizons** `{1000 (v2 & cslu-or2-or3), 5000, 5001, 10000, 100000}` — including `cslu-or2-or3` at `1,000` vs. `v2` at `100,000` — proving **`0` parity defects in compiled `wire-agent` at `94b55fba`**.
  4. **Part C — Active cross-suite boundary-falsification probe on unfixed `B2`, `B3`, `B4` (`14` runs, fresh `seed-00`):** Deliberately probing unfixed `suite-b-wire-host` across `{1000, 5000, 5001, 100000}` on `B2`/`B4` and `{1000, 5000, 5001, 25000, 25001, 100000}` on `B3` (crossing B3's own `25000 -> 25001` regime boundary) returned **`11/11` exact `0`-diff matches** (`B2` `3/3`, `B3` `5/5`, `B4` `3/3`; `V_leak = 0`).
- **Scope boundary:** The autopsy proves that Cycle 5's Rule 2 hard hold stemmed strictly from the off-repo B1 smoke-horizon RNG wrapper bug rather than any defect in `94b55fba` `wire-agent`, while preserving Cycle 5's immutable raw archive and literal Rule 2 Matrix A verdict verbatim.

---

## Part 3 — Verbatim Cycle 5 empirical results across all `120` full runs

### Suite-level results

| Suite | Arm | Valid / 20 | Mean cumulative reward | Median | Range [min, max] | Mean r/step | Suite-specific summary |
|---|---|---:|---:|---:|---|---:|---|
| Suite A | *v2* | 20/20 | 30.10 | 31.00 | [21.00, 40.00] | 0.000499 | *reach*\_*I* mean -142.95 (med 0.00); reach 0.15; collect/craft 21.95; survive 8.00 |
| Suite A | `uniform-random` | 20/20 | 25.65 | 24.00 | [8.00, 42.00] | 0.000415 | *reach*\_*I* mean -353.10 (med 0.00); reach 0.25; collect/craft 17.40; survive 8.00 |
| B1 (100k) | *v2* | 20/20 | 63,654.15 | 62,771.00 | [57,389.00, 71,621.00] | 0.636542 | `τ_half` = 670.0; `ρ_plast` = 1.7379 (20/20); mean `Δ_plast` = +0.22805 |
| B2 (200k) | *v2* | 20/20 | 19,894.62 | 19,966.81 | [19,411.40, 20,408.34] | 0.099473 | med `acc_J` = 0.8968 (turn 0.9278; D=4/8/12: 0.9058/0.9113/0.8444); `τ_half` = 600.5; `ρ_plast` = 1.1192 (20/20) |
| B3 (500k) | *v2* | 20/20 | 18,502.30 | 18,082.00 | [15,376.00, 23,030.00] | 0.037005 | `τ_half` = 4,400.0 (`< 17,500`); `ρ_plast` = 1.2463 (20/20); mean `Δ_plast` = +0.006407 (`~927×` Cycle 4) |
| B4 (1M) | *v2* | 20/20 | 456,744.25 | 456,785.50 | [454,792.00, 458,255.00] | 0.456744 | V3 mean 114,433.45 (med 114,465.50); visits r/step [0.45527, 0.45658, 0.45739, 0.45773]; `τ_half` = 250.0; `ρ_plast` = 1.0062 (20/20) |

### All `19` pre-registered contrasts (`α_seed = 0.0005`, 20-seed union `<= 0.01`)

Exact binomial sign test reports one-sided `P(Bin(20, 1/2) >= W)`. Exact Clopper–Pearson 95% intervals (`[lower(W), upper(W + M)]`, outward-rounded to 3 dp) are exact finite-sample bounds; 10,000-resample percentile bootstrap 95% CIs (domain-separated per metric from `SHA-256("acorn/v2-4-or2-or3-band2-diagnostic/r1/bootstrap/<tag>")`) are descriptive only.

| # | Metric vs. comparator / analytical threshold | W / L / T / M | Exact sign p | Clopper–Pearson 95% CI | Mean (*v2* − cmp) | Descriptive bootstrap 95% CI | Clears? |
|---:|---|---:|---:|---:|---:|---|---|
| 1 | Suite A *reach*\_*I* vs. live `uniform-random` | 0 / 0 / 20 / 0 | 1.0000 | [0.000, 0.169] | +210.15 | [-234.40, +804.85] | **NO** |
| 2 | Suite A *reach*\_*I* vs. `constant-action = 0` | 0 / 1 / 19 / 0 | 1.0000 | [0.000, 0.169] | -142.95 | [-321.25, +0.00] | **NO** |
| 3 | B1 vs. `E_B1 = 16,250.00` | 20 / 0 / 0 / 0 | 0.0000 | [0.831, 1.000] | +47,404.15 | [+46,149.60, +48,770.05] | **YES** |
| 4 | B1 vs. `U_B1 = 16,866.48` | 20 / 0 / 0 / 0 | 0.0000 | [0.831, 1.000] | +46,787.67 | [+45,534.27, +48,179.32] | **YES** |
| 5 | B2 vs. `E_B2_rand = -437.55` | 20 / 0 / 0 / 0 | 0.0000 | [0.831, 1.000] | +20,332.17 | [+20,195.52, +20,466.95] | **YES** |
| 6 | B2 vs. `U_B2_rand = +434.28` | 20 / 0 / 0 / 0 | 0.0000 | [0.831, 1.000] | +19,460.34 | [+19,327.02, +19,593.91] | **YES** |
| 7 | B2 vs. `E_B2_const = -502.48` | 20 / 0 / 0 / 0 | 0.0000 | [0.831, 1.000] | +20,397.10 | [+20,264.58, +20,532.24] | **YES** |
| 8 | B2 vs. `U_B2_const = -342.60` | 20 / 0 / 0 / 0 | 0.0000 | [0.831, 1.000] | +20,237.22 | [+20,103.92, +20,375.34] | **YES** |
| 9 | B2 `acc_J` vs. `0.5000` | 20 / 0 / 0 / 0 | 0.0000 | [0.831, 1.000] | +0.3991 | [+0.3940, +0.4041] | **YES** |
| 10 | B2 `acc_J` vs. `U_acc_const = 0.5238` | 20 / 0 / 0 / 0 | 0.0000 | [0.831, 1.000] | +0.3753 | [+0.3702, +0.3804] | **YES** |
| 11 | B3 vs. per-seed `E_stat[R_500k(s)]` | 20 / 0 / 0 / 0 | 0.0000 | [0.831, 1.000] | +18,266.61 | [+17,462.73, +19,151.75] | **YES** |
| 12 | B3 vs. per-seed `U_B3_rand(s)` | 20 / 0 / 0 / 0 | 0.0000 | [0.831, 1.000] | +17,862.43 | [+17,067.10, +18,755.24] | **YES** |
| 13 | B3 vs. `constant-action = 0.0` | 20 / 0 / 0 / 0 | 0.0000 | [0.831, 1.000] | +18,502.30 | [+17,717.15, +19,366.60] | **YES** |
| 14 | B4 full vs. `E_1M = 13,888.89` | 20 / 0 / 0 / 0 | 0.0000 | [0.831, 1.000] | +442,855.36 | [+442,422.41, +443,277.21] | **YES** |
| 15 | B4 full vs. `U_1M = 15,838.47` | 20 / 0 / 0 / 0 | 0.0000 | [0.831, 1.000] | +440,905.78 | [+440,469.83, +441,317.73] | **YES** |
| 16 | B4 full vs. `constant-action = 0.0` | 20 / 0 / 0 / 0 | 0.0000 | [0.831, 1.000] | +456,744.25 | [+456,310.05, +457,158.60] | **YES** |
| 17 | B4 V3 vs. `E_V3 = 3,472.22` | 20 / 0 / 0 / 0 | 0.0000 | [0.831, 1.000] | +110,961.23 | [+110,806.33, +111,099.73] | **YES** |
| 18 | B4 V3 vs. `U_V3 = 4,447.07` | 20 / 0 / 0 / 0 | 0.0000 | [0.831, 1.000] | +109,986.38 | [+109,835.63, +110,128.83] | **YES** |
| 19 | B4 V3 vs. `constant-action = 0.0` | 20 / 0 / 0 / 0 | 0.0000 | [0.831, 1.000] | +114,433.45 | [+114,279.80, +114,574.45] | **YES** |

### Descriptive unpaired cross-seed historical references (zero live *v2.3* or *v0* runs)

Strictly descriptive unpaired references across disjoint 20-seed draws (`Cycle 4` `87ba24f8` *v2.3*, `Cycle 3` `42a2c6cc` *v2.3*, and the `120`-seed `6`-study frozen *v0* archive):

| Suite | Cycle 3 *v2.3* (`42a2c6cc`, unpaired) | Cycle 4 *v2.3* (`87ba24f8`, unpaired) | Cycle 5 *v2.4-or2-or3* (`94b55fba`, this study) | Frozen *v0* 6-study archive range (120 seeds, unpaired) |
|---|---|---|---|---|
| Suite A (sec. reward; *reach*\_*I*) | 30.85 (`I = 0.00`) | 29.35 (`I = -114.50`) | 30.10 (`I = -142.95`, med `0.00`) | 28.65–32.00 (med `I = 0.00`) |
| B1 (mean reward; `τ_half`; `ρ_plast`) | 66,434.25 (`722.0`; `1.3037`) | 68,453.60 (`677.5`; `1.3111 (20/20)`) | 63,654.15 (`670.0`; `1.7379 (20/20)`) | 18,163.25–18,718.75 (`5,000.0`; `undef`) |
| B2 (mean reward; `acc_J`; turn; D=12) | 19,984.88 (`0.9034`; `0.9449`; `0.9066`) | 19,789.78 (`0.9051`; `0.9425`; `0.8905`) | 19,894.62 (`0.8968`; `0.9278`; `0.8444`) | 7,800.60–8,228.61 (`0.4533–0.4616`; `0.4992–0.5011`; `0.4530–0.4742`) |
| B3 (mean reward; `τ_half`; `ρ_plast`) | 16.90 (`25,000.0`; `undef`) | 19.95 (`25,000.0`; `undef`) | **18,502.30** (`4,400.0`; `1.2463 (20/20)`) | 30.25–40.10 (max seed `82.00`; `25,000.0`; `undef`) |
| B4 (mean reward; `τ_half`; `ρ_plast`) | 445,744.65 (`266.0`; `1.0143`) | 443,788.80 (`283.0`; `1.0104 (20/20)`) | **456,744.25** (`250.0`; `1.0062 (20/20)`) | 188,657.75–233,418.35 (`1,415.5–1,878.5`; `0.8388–1.0938`) |

### Host resource observations

Observations on one Apple M5 Max (`18` CPU cores, `128 GiB` RAM, macOS `27.3.1` arm64) under `10` concurrent workers (`nice -n 15`): total wall-clock **11,508.0 s** (**3.1967 h** <= `24` h ceiling); cumulative per-run time **114,525.3 s** (**31.8126 core-h** <= `160` core-h ceiling); full-run window UTC `2026-12-28T19:36:21Z` → `2026-12-28T22:48:09Z` (smoke pairs UTC `2026-12-28T19:35:59Z` → `19:36:08Z`); max worker peak RSS **75.31 MiB** (`< 512 MiB` ceiling); max across-seed median latency **4.647 ms/step** (`<= 50 ms/step` gate).

| Suite | Arm | Median `us/step` [min, max] | Median `steps/s` | Median peak RSS MiB [min, max] |
|---|---|---|---:|---|
| Suite A | *v2* | 3325.0 [3228.1, 3406.2] | 300.8 | 72.64 [72.20, 75.31] |
| Suite A | `uniform-random` | 1176.0 [1058.0, 1232.4] | 850.4 | 4.34 [4.31, 4.39] |
| B1 | *v2* | 3612.2 [3577.7, 3641.9] | 276.8 | 52.67 [49.98, 55.50] |
| B2 | *v2* | 2450.1 [2426.3, 2492.4] | 408.2 | 49.36 [49.28, 52.27] |
| B3 | *v2* | 4647.0 [4617.5, 4676.2] | 215.2 | 52.79 [49.91, 55.84] |
| B4 | *v2* | 2212.2 [2195.3, 2224.8] | 452.0 | 56.36 [53.39, 58.92] |

**B4 million-step stability checkpoints (across-seed medians):** RSS @ 25/50/75/100% = `56.22 / 56.30 / 56.34 / 56.34 MiB` (`RSS_100 / RSS_25` med = `1.0020`, max = `1.0023 <= 2.0`); rate @ 25/50/75/100% = `450.3 / 450.3 / 452.0 / 452.0 steps/s`.

### Provenance, Lean 4 proof digest, and honest limitations

| Provenance item | SHA-256 / value |
|---|---|
| Evaluated commit | `94b55fbabd0893fe4b796b640942b5df8d2f7e96` |
| Registering commit (`PR #690`) | `7ab2148976b34199fb887a378a45ccb098219b8f` |
| Compiled `wire-agent` SHA-256 | `b899dca01050ed80f51b5fdc20f31b20e58c9a748c2659d2e8b6868588393ede` |
| Off-repo pure Lean 4 *suite-a-wire-host* SHA-256 | `1268b8b847c0ff08f03f43a349507b2b223ab9d834716a748e748796ed9cd532` |
| Off-repo pure Lean 4 *suite-b-wire-host* SHA-256 | `7ff499674c36909e423f6d3359550095f2fb9ac6849b8fd797d23b590c9bcb6d` |
| Off-repo pure Lean 4 *off-repo-wire-peer* SHA-256 | `96543ccfca19c9ef59f754a280aeea317b508c8159420fe705dcaeb7817b4e7b` |
| Off-repo *Harness/SuiteB.lean* (*b2Percept_zero_cue_leakage* source) | `81d9c99fe5f97e05395b76ac0ec00e9feadc46e0dd7a7a5cf1e6b2328300498d` |
| Off-repo *Harness/AxiomCheck.lean* | `ae91b50f2ca7b7c925ead011088c11d3ad1d900b95df52f05b3078a47aa83e88` |
| Off-repo *Harness/Sha256.lean* | `287c55a5fb957610813a5a2b9bf6f7bd5d214c2f043b1386343fd799a1930b2b` |
| Off-repo *Harness/WireIO.lean* | `d5dd88d0d1f51936f8583009ea2f04d4d3389432836e1c71ecaed7ef096e3e3e` |
| Off-repo *GridMain.lean* / *SuiteBMain.lean* / *UniformRandomPeerMain.lean* | `8dd83b2a...` / `15976bd6...` / `c25afa27...` |
| Off-repo *run_study.py* / *analyze.py* | `4b416ff4d069d13845a241700c932659c1faa3f900a1a2e964aa9c582d96d961` / `27b62f6bb1153c4f6f643d5ff42a571caac6348ddafa968e62a9ac797cfa17c4` |
| `#print axioms` verification output (`axiom-check.txt`) | `a7ecf6a8a150f111c2bc2d4f50528a4855969dc0260238d5d6eee2a9d646aedb` |
| `protocol.md` SHA-256 (immutable) | `1616a3d3b3cfcd849ffefc67d70a651b354b84106a2b1c27afaf9e412619c0db` |
| Pre-run `study-manifest.json` SHA-256 | `b18e25c4bf87f8a2345c5680d36da8c8ba63648dd055b0efda3644352809c508` |
| `seeds.txt` SHA-256 (immutable) | `b05f7d55045f23d095b92ad675634ca860997fc451f7ddbe68f00f753674ebb7` |
| `lean/lean-toolchain` SHA-256 (`leanprover/lean4:v4.37.1`) | `8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205` |
| Unedited `identity.txt` SHA-256 | `d7adc5db0e61327a271f94c9a5f4449aaf757a79808dc602e6e44ec3276e163b` |
| Unedited `run-log.json` SHA-256 | `e0d2dea34839c9796abb0432c6e52dc6438266134a045c03285dbf6fca9c8287` |
| Unedited `summary.json` SHA-256 | `8099ef6a2e9a1918f2f702f14d5325fa2ac967f818658ce2bbeb7268727cb539` |
| `raw-manifest.sha256` (`448` entries) | `f6239cea7fdd27e7d74fd16d5bf1f54f4d7e6e066c55568ab976ac12cf7e2deb` |

**Verified `#print axioms` output (`axiom-check.txt`, standard axioms only, zero *sorryAx*, zero custom axioms):**

```
'Harness.SuiteB.b2Percept_zero_cue_leakage' depends on axioms: [propext, Classical.choice, Quot.sound]
'Harness.SuiteB.b2GuardCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Harness.SuiteB.b2GuardCheck_rejects_ch1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Harness.SuiteB.b2GuardCheck_rejects_nonzero_s2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Harness.SuiteB.b2MakeObs_tokens_le_6' depends on axioms: [propext]
'Harness.SuiteB.b3_constAction_zero_reward' depends on axioms: [propext, Classical.choice, Quot.sound]
'Harness.SuiteB.b4_constAction_full_zero_reward' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### Honest limitations

- `acceptance_standing: "none"`: Band-2 diagnostic observations and pre-bundled autopsies never accept PRs, modify Band-1 proofs, weaken `policy: forbid`, populate Stage-2 `docs/pareto-frontier.json` cells, or authorize Class-C parameter retuning.
- **Literal Rule 2 verdict preserved verbatim:** The Cycle 5 raw archive and its literal Matrix A primary verdict (`FALSIFIED-PARITY-AUDIT`, Final Disposition Rule 5 hard hold) are published unedited. Although the pre-bundled `#15` `hard-to-vary` EMPIRICAL autopsy (`VERIFIED 5/5`, Part 2) proved that the sole trigger was the off-repo *b1Init* horizon-coupled RNG wrapper bug with `0` parity defects in `94b55fba` `wire-agent`, this results publication never retroactively alters raw data or relabels Rule 2.
- **Suite A remains open (`FALSIFIED-ENCODER`):** *v2.4-or2-or3* did not clear Suite A GridWorld spatial reach transfer (`0/0/20/0` vs. live `uniform-random`, `0/1/19/0` vs. `const = 0`, median *reach*\_*I* `= 0.00`, mean `-142.95`), keeping spatial perception / exploration work (**OR-2** [#18](https://github.com/rbeauchamp/acorn/issues/18) / **OR-5** [#170](https://github.com/rbeauchamp/acorn/issues/170)) and downstream host/default-promotion issues ([#676](https://github.com/rbeauchamp/acorn/issues/676), [#677](https://github.com/rbeauchamp/acorn/issues/677)) open.
- Comparisons to Cycle 4 *v2.3* (`87ba24f8`), Cycle 3 *v2.3* (`42a2c6cc`), and the `120`-seed `6`-study frozen *v0* archive are unpaired descriptive cross-seed references on disjoint seed draws.
- Host timing and RSS reflect one execution machine under `10`-worker concurrency (`nice -n 15`, affecting wall time only, not deterministic trajectories or rewards).
- *b2Percept_zero_cue_leakage*, *b3_constAction_zero_reward*, and *b4_constAction_full_zero_reward* are proved in pure Lean 4 (`axiom-check.txt` above); native binary lowering, OS pipes, and Lean runtime GC remain explicit trust boundaries.
- **Dated provenance note (`2026-12-31`, non-substantive):** Primary inspection of archived off-repo *Harness/SuiteB.lean* (`81d9c99fe5f97e05395b76ac0ec00e9feadc46e0dd7a7a5cf1e6b2328300498d`, lines `72–86`, `94–122`, `566–582`) confirms that Cycle 5 carried the identical `arr.size - 2` off-by-one bound in *fisherYates* (line `86`, while *fisherYatesAux* swaps index `i + 1`, leaving index `arr.size - 1` untouched) later discovered during Cycle 6 review: on **B1** (*sampleDerangedPerm* / *b1Init*, lines `94–122`, call site line `113`), `perms[0][7] = 7` on all `20/20` seeds and all `380/380` regime shifts (`r = 1..19`) exhausted the `10,000`-retry derangement fuel (`cand[7] == prev[7]`) and fell back (line `99`) to deterministic `+1 mod 8` cyclic shifts with exact period `8` (`perms[8..15] = perms[0..7]`, `perms[16..19] = perms[0..3]`); on **B4** (*b4AllLocks* / *b4Init*, lines `566–582`), lock `(7, 6)` at index `55` was dropped by `.extract 0 50` (line `577`) on all `20/20` seeds (`0/20` present) and `order[49] = 49` stayed fixed on all `20/20` seeds (line `581`). Suites B2, B3, Suite A, `V_proto`, `V_leak`, `5/5` `(v2, cslu-or2-or3)` smoke parity, `4/5` smoke-vs-full prefixes (and Part 2's separate *b1Init* smoke-horizon RNG autopsy conclusion, which isolated the horizon-coupled RNG mechanism while running with the same unfixed *fisherYates*), `7/7` off-repo `#print axioms` proofs, and all analytical chance baselines (`E_B1`/`U_B1`, `E_1M`/`U_1M`, `E_V3`/`U_V3`, `const = 0`) remain unaffected (every B1 regime is still a bijection and derangement over uniform `ctx`, and every B4 lock still satisfies `a_1 != a_2` across `50` distinct locks per seed). Cycle 5's immutable archive (`protocol.md`, `seeds.txt`, `raw-manifest.sha256`, `study-manifest.json`, and `lean/AcornTools/Corpus/Studies.lean`), numerical tables, and literal Rule 2 verdict (`FALSIFIED-PARITY-AUDIT`, Final Disposition Rule 5 hard hold) are preserved verbatim without re-running; see [#703](https://github.com/rbeauchamp/acorn/issues/703) and [docs/studies/README.md](../README.md) for the Cycle 7+ unified *fisherYates* (`arr.size - 1`) and pure Lean 4 proof mandate.

---

## Canonical per-seed tables

### Suite A — GridWorld repeated visits

| # | Seed | *v2* rew (*I*) | `uniform-random` rew (*I*) | *v2* steps (us/step, MiB) | `uniform-random` steps (us/step, MiB) |
|---:|---|---:|---:|---:|---:|
| 1 | `9892514202419714230` | 31.0 (0) | 24.0 (0) | 69,735 (3388.0, 72.36) | 88,518 (1212.6, 4.31) |
| 2 | `10904776440328855872` | 25.0 (-1404) | 23.0 (0) | 86,974 (3342.5, 73.92) | 91,015 (1176.7, 4.33) |
| 3 | `4141826007059985689` | 40.0 (0) | 15.0 (0) | 40,837 (3366.9, 72.36) | 115,007 (1175.3, 4.39) |
| 4 | `2447851072397616058` | 33.0 (0) | 29.0 (0) | 61,025 (3348.7, 73.28) | 73,023 (1181.3, 4.33) |
| 5 | `8778974018500086890` | 23.0 (0) | 19.0 (0) | 91,015 (3312.8, 72.22) | 105,823 (1156.3, 4.34) |
| 6 | `2271128706943981038` | 40.0 (0) | 30.0 (0) | 42,561 (3406.2, 72.28) | 70,658 (1232.4, 4.31) |
| 7 | `11013000427901688322` | 22.0 (0) | 8.0 (0) | 97,747 (3324.8, 72.39) | 136,000 (1193.9, 4.36) |
| 8 | `7936217274902896348` | 34.0 (0) | 23.0 (0) | 58,038 (3377.1, 73.34) | 91,176 (1200.4, 4.36) |
| 9 | `11952489345139411911` | 40.0 (0) | 38.0 (0) | 40,504 (3383.8, 74.28) | 46,360 (1183.7, 4.34) |
| 10 | `3492379752116007243` | 31.0 (0) | 8.0 (0) | 67,403 (3395.2, 74.27) | 136,000 (1198.0, 4.33) |
| 11 | `4517774075918041510` | 32.0 (0) | 42.0 (-3402) | 64,646 (3311.7, 75.31) | 39,728 (1137.3, 4.33) |
| 12 | `4652974396489729227` | 22.0 (0) | 14.0 (0) | 94,014 (3282.4, 72.20) | 118,006 (1167.7, 4.36) |
| 13 | `17359136062070042023` | 21.0 (0) | 24.0 (0) | 97,013 (3291.2, 72.89) | 88,177 (1173.7, 4.34) |
| 14 | `14710720671327818296` | 25.0 (-1081) | 24.0 (0) | 86,935 (3318.8, 72.22) | 88,612 (1190.8, 4.38) |
| 15 | `2847727917666397165` | 25.0 (-374) | 24.0 (0) | 89,290 (3325.2, 74.41) | 88,090 (1202.1, 4.33) |
| 16 | `1099274587389144911` | 40.0 (0) | 40.0 (0) | 40,232 (3324.4, 72.34) | 40,289 (1168.1, 4.36) |
| 17 | `5588120664402608893` | 31.0 (0) | 39.0 (0) | 68,463 (3331.6, 74.34) | 43,031 (1172.9, 4.34) |
| 18 | `8816914899112482118` | 37.0 (0) | 42.0 (-3660) | 51,037 (3285.3, 72.34) | 40,194 (1165.9, 4.34) |
| 19 | `12872357887358732306` | 24.0 (0) | 24.0 (0) | 88,016 (3229.2, 72.30) | 88,016 (1100.3, 4.31) |
| 20 | `6982803539771477727` | 26.0 (0) | 23.0 (0) | 82,754 (3228.1, 73.61) | 91,015 (1058.0, 4.36) |

### Suite B1 — Drifting contextual bandit (100,000 steps)

| # | Seed | *v2* rew | `U_B1` | *v2* `τ_half` / `Δ_plast` / `ρ_plast` | us/step (MiB) |
|---:|---|---:|---:|---|---|
| 1 | `9892514202419714230` | 63,216.0 | 16,866.5 | 890 / +0.19648 / 1.60 | 3612.0 (51.94) |
| 2 | `10904776440328855872` | 62,802.0 | 16,866.5 | 700 / +0.29624 / 1.98 | 3638.6 (51.94) |
| 3 | `4141826007059985689` | 68,373.0 | 16,866.5 | 643 / +0.26152 / 1.71 | 3621.9 (53.95) |
| 4 | `2447851072397616058` | 64,081.0 | 16,866.5 | 690 / +0.10836 / 1.26 | 3602.7 (53.41) |
| 5 | `8778974018500086890` | 64,719.0 | 16,866.5 | 654 / +0.22332 / 1.67 | 3641.9 (51.88) |
| 6 | `2271128706943981038` | 61,860.0 | 16,866.5 | 686 / +0.14424 / 1.40 | 3630.9 (54.91) |
| 7 | `11013000427901688322` | 61,950.0 | 16,866.5 | 627 / +0.26648 / 1.96 | 3620.1 (53.94) |
| 8 | `7936217274902896348` | 61,937.0 | 16,866.5 | 761 / +0.29048 / 2.08 | 3593.7 (51.84) |
| 9 | `11952489345139411911` | 61,731.0 | 16,866.5 | 591 / +0.29780 / 2.18 | 3577.7 (51.86) |
| 10 | `3492379752116007243` | 64,276.0 | 16,866.5 | 606 / +0.23464 / 1.68 | 3608.0 (51.81) |
| 11 | `4517774075918041510` | 66,552.0 | 16,866.5 | 591 / +0.17536 / 1.43 | 3607.5 (53.89) |
| 12 | `4652974396489729227` | 64,145.0 | 16,866.5 | 669 / +0.27592 / 1.90 | 3635.4 (53.88) |
| 13 | `17359136062070042023` | 62,740.0 | 16,866.5 | 671 / +0.26576 / 1.89 | 3633.0 (53.88) |
| 14 | `14710720671327818296` | 61,650.0 | 16,866.5 | 725 / +0.30456 / 2.07 | 3605.8 (53.97) |
| 15 | `2847727917666397165` | 67,914.0 | 16,866.5 | 553 / +0.20064 / 1.50 | 3612.3 (50.08) |
| 16 | `1099274587389144911` | 61,735.0 | 16,866.5 | 731 / +0.11200 / 1.32 | 3628.4 (55.50) |
| 17 | `5588120664402608893` | 62,259.0 | 16,866.5 | 590 / +0.15056 / 1.40 | 3605.0 (49.98) |
| 18 | `8816914899112482118` | 71,621.0 | 16,866.5 | 425 / +0.28700 / 1.79 | 3615.2 (53.81) |
| 19 | `12872357887358732306` | 57,389.0 | 16,866.5 | 756 / +0.24684 / 1.92 | 3610.5 (51.86) |
| 20 | `6982803539771477727` | 62,133.0 | 16,866.5 | 750 / +0.22272 / 1.77 | 3585.4 (51.88) |

### Suite B2 — Delayed-cue POMDP (200,000 steps)

| # | Seed | *v2* rew | *v2* `acc_J` (D4/D8/D12) | `ρ_plast` | `τ_half` | checked steps (leaks) |
|---:|---|---:|---|---:|---:|---|
| 1 | `9892514202419714230` | 20,283.14 | 0.9109 (0.925/0.908/0.847) | 1.10 | 356 | 176241 (0) |
| 2 | `10904776440328855872` | 20,336.84 | 0.9163 (0.924/0.917/0.874) | 1.09 | 619 | 176070 (0) |
| 3 | `4141826007059985689` | 20,408.34 | 0.9178 (0.929/0.912/0.876) | 1.12 | 304 | 175935 (0) |
| 4 | `2447851072397616058` | 20,008.26 | 0.9163 (0.927/0.919/0.842) | 1.10 | 609 | 176457 (0) |
| 5 | `8778974018500086890` | 19,705.96 | 0.8929 (0.904/0.909/0.776) | 1.19 | 250 | 176242 (0) |
| 6 | `2271128706943981038` | 19,659.54 | 0.8958 (0.904/0.911/0.801) | 1.07 | 789 | 176078 (0) |
| 7 | `11013000427901688322` | 19,557.38 | 0.8940 (0.894/0.915/0.828) | 1.15 | 599 | 176077 (0) |
| 8 | `7936217274902896348` | 19,657.56 | 0.8942 (0.894/0.916/0.824) | 1.14 | 493 | 175995 (0) |
| 9 | `11952489345139411911` | 20,071.68 | 0.9070 (0.912/0.914/0.858) | 1.11 | 511 | 176076 (0) |
| 10 | `3492379752116007243` | 20,166.26 | 0.9113 (0.914/0.927/0.847) | 1.13 | 483 | 176222 (0) |
| 11 | `4517774075918041510` | 19,685.74 | 0.8893 (0.905/0.880/0.831) | 1.10 | 468 | 176155 (0) |
| 12 | `4652974396489729227` | 19,963.16 | 0.8960 (0.906/0.889/0.864) | 1.21 | 602 | 176142 (0) |
| 13 | `17359136062070042023` | 20,204.88 | 0.9032 (0.920/0.916/0.779) | 1.12 | 452 | 176003 (0) |
| 14 | `14710720671327818296` | 19,411.40 | 0.8829 (0.910/0.911/0.656) | 1.16 | 670 | 176047 (0) |
| 15 | `2847727917666397165` | 20,146.48 | 0.9016 (0.888/0.931/0.885) | 1.00 | 620 | 175987 (0) |
| 16 | `1099274587389144911` | 19,562.24 | 0.8808 (0.867/0.904/0.883) | 1.11 | 763 | 175872 (0) |
| 17 | `5588120664402608893` | 20,086.60 | 0.9070 (0.918/0.903/0.859) | 1.07 | 797 | 176120 (0) |
| 18 | `8816914899112482118` | 19,502.78 | 0.8828 (0.880/0.917/0.786) | 1.28 | 863 | 176022 (0) |
| 19 | `12872357887358732306` | 19,503.66 | 0.8837 (0.883/0.898/0.842) | 1.12 | 501 | 176111 (0) |
| 20 | `6982803539771477727` | 19,970.46 | 0.8977 (0.903/0.898/0.869) | 1.15 | 855 | 176047 (0) |

### Suite B3 — Non-stationary corridor options (500,000 steps)

| # | Seed | *v2* rew | `E_stat` / `U_B3_rand(s)` | `τ_half` / `Δ_plast` / `ρ_plast` | us/step (MiB) |
|---:|---|---:|---|---|---|
| 1 | `9892514202419714230` | 17,965.0 | 239.11 / 643.28 | 4743 / +0.012637 / 1.39 | 4629.7 (53.41) |
| 2 | `10904776440328855872` | 17,853.0 | 232.32 / 636.49 | 4885 / +0.009797 / 1.36 | 4631.3 (51.81) |
| 3 | `4141826007059985689` | 16,490.0 | 236.13 / 640.30 | 6202 / -0.013429 / 0.67 | 4617.5 (51.94) |
| 4 | `2447851072397616058` | 19,133.0 | 231.68 / 635.85 | 5756 / +0.031274 / 2.95 | 4660.8 (53.81) |
| 5 | `8778974018500086890` | 15,746.0 | 232.73 / 636.91 | 6648 / +0.004038 / 1.22 | 4661.0 (52.78) |
| 6 | `2271128706943981038` | 19,366.0 | 238.18 / 642.35 | 2781 / -0.002776 / 0.91 | 4637.5 (51.83) |
| 7 | `11013000427901688322` | 15,376.0 | 231.39 / 635.56 | 5818 / +0.011592 / 1.48 | 4634.4 (49.92) |
| 8 | `7936217274902896348` | 17,739.0 | 235.42 / 639.60 | 4080 / +0.002770 / 1.07 | 4644.3 (52.80) |
| 9 | `11952489345139411911` | 18,149.0 | 236.77 / 640.95 | 3469 / +0.012598 / 1.55 | 4666.7 (53.84) |
| 10 | `3492379752116007243` | 18,786.0 | 236.42 / 640.59 | 5257 / -0.002712 / 0.92 | 4618.2 (54.56) |
| 11 | `4517774075918041510` | 22,065.0 | 239.81 / 643.99 | 2748 / +0.003909 / 1.10 | 4651.2 (55.84) |
| 12 | `4652974396489729227` | 16,870.0 | 237.83 / 642.00 | 4701 / +0.005974 / 1.18 | 4676.2 (51.81) |
| 13 | `17359136062070042023` | 21,454.0 | 239.46 / 643.64 | 3159 / +0.004942 / 1.13 | 4641.5 (51.86) |
| 14 | `14710720671327818296` | 19,295.0 | 234.08 / 638.25 | 4099 / +0.014205 / 1.54 | 4649.8 (53.42) |
| 15 | `2847727917666397165` | 17,648.0 | 234.43 / 638.61 | 4912 / +0.017696 / 2.07 | 4642.6 (49.91) |
| 16 | `1099274587389144911` | 17,221.0 | 235.42 / 639.60 | 7134 / +0.013202 / 1.51 | 4638.8 (53.80) |
| 17 | `5588120664402608893` | 23,030.0 | 240.45 / 644.63 | 2698 / +0.011829 / 1.29 | 4652.4 (51.84) |
| 18 | `8816914899112482118` | 19,265.0 | 234.08 / 638.25 | 2991 / +0.007739 / 1.27 | 4652.3 (53.42) |
| 19 | `12872357887358732306` | 18,015.0 | 235.07 / 639.25 | 2871 / -0.011653 / 0.75 | 4663.8 (53.80) |
| 20 | `6982803539771477727` | 18,580.0 | 233.02 / 637.20 | 2516 / -0.005493 / 0.85 | 4651.6 (52.08) |

### Suite B4 — Revisiting world (1,000,000 steps)

| # | Seed | *v2* full (V3) | `τ_half` / `ρ_plast` | `RSS_100 / RSS_25` | us/step (MiB) |
|---:|---|---:|---|---:|---|
| 1 | `9892514202419714230` | 455,313 (114,308) | 250 / 1.01 | 1.0022 | 2207.9 (56.36) |
| 2 | `10904776440328855872` | 455,637 (114,207) | 250 / 1.01 | 1.0022 | 2219.1 (56.36) |
| 3 | `4141826007059985689` | 456,767 (114,635) | 250 / 1.01 | 1.0020 | 2201.4 (55.41) |
| 4 | `2447851072397616058` | 454,792 (113,710) | 250 / 1.00 | 1.0011 | 2213.8 (55.39) |
| 5 | `8778974018500086890` | 457,663 (114,524) | 250 / 1.00 | 1.0019 | 2212.0 (56.36) |
| 6 | `2271128706943981038` | 455,483 (114,348) | 250 / 1.01 | 1.0019 | 2214.0 (56.47) |
| 7 | `11013000427901688322` | 456,545 (114,752) | 250 / 1.01 | 1.0011 | 2195.3 (58.92) |
| 8 | `7936217274902896348` | 455,529 (113,635) | 250 / 1.00 | 1.0019 | 2210.8 (57.33) |
| 9 | `11952489345139411911` | 458,255 (114,650) | 250 / 1.01 | 1.0020 | 2195.7 (55.48) |
| 10 | `3492379752116007243` | 457,034 (114,616) | 250 / 1.01 | 1.0014 | 2221.9 (56.52) |
| 11 | `4517774075918041510` | 456,683 (114,362) | 250 / 1.00 | 1.0022 | 2207.8 (56.44) |
| 12 | `4652974396489729227` | 457,278 (114,378) | 250 / 1.00 | 1.0019 | 2224.8 (57.38) |
| 13 | `17359136062070042023` | 456,376 (114,863) | 250 / 1.01 | 1.0014 | 2208.8 (57.83) |
| 14 | `14710720671327818296` | 456,685 (114,457) | 250 / 1.01 | 1.0020 | 2219.6 (55.36) |
| 15 | `2847727917666397165` | 458,004 (115,036) | 250 / 1.01 | 1.0023 | 2212.5 (55.38) |
| 16 | `1099274587389144911` | 456,876 (114,348) | 250 / 1.00 | 1.0019 | 2217.9 (57.36) |
| 17 | `5588120664402608893` | 457,435 (114,507) | 250 / 1.00 | 1.0023 | 2207.2 (55.39) |
| 18 | `8816914899112482118` | 457,864 (114,762) | 250 / 1.01 | 1.0020 | 2207.4 (55.42) |
| 19 | `12872357887358732306` | 457,862 (114,474) | 250 / 1.00 | 1.0023 | 2213.7 (55.33) |
| 20 | `6982803539771477727` | 456,804 (114,097) | 250 / 1.00 | 1.0015 | 2215.6 (53.39) |
