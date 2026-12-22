# Band-2 Cycle 4 diagnostic results for post-#662 composed acorn-agent v2.3 (Lean v4.37.1)

## Plain-English overview

Think of checking a freshly rewired rover after engineers separated every sensor dial's direction from the slot it lands in and upgraded the entire compiler toolbox that builds its flight computer. Mathematical proofs already guarantee the rover stays inside every safety fence: legal actions, fixed memory, once-only learning, lossless checkpoints, linear per-step work, and exact agreement with the standalone memory module. Still, proofs alone cannot reveal whether the compiled continual learner actually remembers vanished cues across distraction, keeps adapting swiftly over a million changing steps, or holds its flat five-megabyte memory footprint on twenty brand-new courses it has never seen before.

This fourth diagnostic cycle also practiced disciplined restraint—directly reflecting [Acorn's mission](../../../MISSION.md), radical simplicity, and Rich Sutton's *Big World Hypothesis*, *one continuous experience stream*, *Options and Knowledge* architecture, and *Alberta Plan for Artificial Intelligence Research*. Instead of spending half a day re-running an already-archived legacy baseline or rolling dice to check closed-form coin flips, every provable or exact property was discharged by universal Lean 4 proof, exact probability formulas, and a brief startup compiler-check smoke test, focusing real computer time strictly on the newly compiled agent's irreducibly empirical behavior.

All **120 full pre-registered runs** (100 for the updated assembled agent and 20 for a random-choice comparator on the large grid world) plus **5 paired 1,000-step startup checks** comparing the assembled agent against the standalone memory module—totaling 39,179,055 unbroken steps—finished in **0.96 wall-hours** (**11.32 core-hours**, roughly 92 percent less computer time than the previous cycle and comfortably inside the 25 core-hour and 4 wall-hour ceilings) with zero crashes, zero timeouts, zero messaging violations, zero hallway cue leakage (backed by a universal mathematical proof plus a fail-closed runtime guard), and five-for-five exact startup agreement.

Under the pre-registered eight-rule decision table, the updated agent cleared every core delayed-cue memory, continual-adaptability, million-step flat-memory, and startup-agreement hurdle—empirically re-grounding the current compiled build after its encoder and compiler updates—while honestly confirming that spatial reach transfer in the large grid world and multi-step landmark navigation in shifting corridor rooms remain open research targets. Like every diagnostic study in this directory, these observations carry zero formal acceptance standing and authorize zero direct code or parameter changes inside the repository.

---

## Study identity and evidentiary standing

- **Protocol:** [protocol.md](protocol.md) (`Protocol revision 1`, immutable after pre-registration).
- **Manifest:** [study-manifest.json](study-manifest.json) (`status: "completed"`, `band: "band2_diagnostic"`, `acceptance_standing: "none"`, `owner_run_authorization: "refereed"`).
- **Seed list:** [seeds.txt](seeds.txt) (`20` brand-new SHA-256 seeds strictly disjoint from all `160` prior tracked seeds; `180` unique tracked seeds total).
- **Raw archive manifest:** [raw-manifest.sha256](raw-manifest.sha256) (`396` hashed files; SHA-256 `d0dd4f715a7ae2e2de3ac96d0e356cad54de081a0aaaf113b5bc9248e7c1b57c`).
- **Immutable evaluated commit:** `87ba24f8f5b2437fe67578c3243d2a67a4873a19` (registering commit PR `#671` `f3b75ba0d02ca1ef9938286ec1fa2cb1b1cd705c`, byte-identical `lean/`, `packages/`, `scripts/`).
- **Toolchain:** `leanprover/lean4:v4.37.1`.
- **Per-run integrity audit:** `V_proto = 0`, `V_leak = 0` (checked across `3,522,483` B2 `pos >= 1` emitted percepts; pure Lean 4 universal proof *b2Percept_zero_cue_leakage* checked in `Harness/SuiteB.lean` + `axiom-check.txt`).
- **Smoke parity audit (`5 × 1,000` steps, seed `00`):** **PASSED (5/5 exact)**.
- **Matrix A primary verdict:** **`OR1-MEMORY-AND-PLASTICITY-CLEARED`** (secondary flags: `FALSIFIED-ENCODER, FALSIFIED-MULTI-STEP-CONTROL`).
- **Final disposition:** **Rule 2 (Cycle 4 clearance — v2.3-or1-cslu grounded at 87ba24f8, discharging band2_stale)**.

## Matrix A — Primary candidate subject (post-#662 *v2.3*, `wire-agent --agent v2`)

| Precedence & rule | Verdict / flag | Status | Observed values vs. pre-registered threshold |
|---:|---|---|---|
| 1 | `FALSIFIED-RUNTIME` | **PASSED** | Max median *v2.3* latency `2.14 ms/step <= 50 ms/step`; B4 median `RSS_100 / RSS_25 = 1.0000 <= 2.0` (max `1.0000`); `V_proto = 0`, `M_v2 = 0`, `M_smoke = 0`, `M_rand_A = 0 <= 2` |
| 2 | `FALSIFIED-PARITY-AUDIT` | **PASSED** | `5/5` paired `(v2, cslu)` `1,000`-step seed-`00` smoke parity & prefix match: `EXACT` |
| 3 | `UNEXPECTED-MEMORY-LEAK-AUDIT` | **PASSED** | Universal proof *b2Percept_zero_cue_leakage* valid=`true`; `V_leak = 0` across `3,522,483` B2 `pos >= 1` percepts |
| 4 | `FALSIFIED-OR1-MEMORY` | **PASSED** | B2 med `acc_J = 0.9051` (`>= 0.60`), turn `0.9425`, `acc_J(12) = 0.8905` (`>= 0.55`), `ρ_plast = 1.1201 (20/20)` (`>= 0.70`), `R_cum` mean `19,789.78` vs. `U_rand` `20-0` / `U_const` `20-0`, `acc_J` vs. `U_acc_const` `20-0` |
| 5 | `FALSIFIED-OR4-PLASTICITY` | **PASSED** | B1 mean `68,453.60` vs. `U_B1` `20-0` / `E_B1` `20-0`, `ρ_plast = 1.3111 (20/20)` (`>= 0.70`), `τ_half = 677.5` (`< 3,500`) |
| 6 | `FALSIFIED-CAPACITY-EXPLORATION` | **PASSED** | B4 full mean `443,788.80` vs. `U_1M` `20-0` / `const` `20-0`; V3 mean `111,441.40` vs. `U_V3` `20-0`; `ρ_plast = 1.0104 (20/20)` (`>= 0.70`); `τ_half = 283.0` (`< 3,500`) |
| 7 | `ALL-SUITE-DIAGNOSTIC-CLEARED` | **NOT MET** | Rules (1)–(6) pass AND neither secondary flag triggers |
| 8 | `OR1-MEMORY-AND-PLASTICITY-CLEARED` | **ASSIGNED (PRIMARY)** | Rules (1)–(6) pass WITH secondary flags: `FALSIFIED-ENCODER, FALSIFIED-MULTI-STEP-CONTROL` |
| Sec. 1 | `FALSIFIED-ENCODER` | **TRIGGERED (secondary)** | Suite A reach *I*: vs. `uniform-random` `0/0/20/0` boot CI `[-414.05, +396.85]`; vs. `const=0` `0/1/19/0` boot CI `[-343.50, +0.00]` |
| Sec. 2 | `FALSIFIED-MULTI-STEP-CONTROL` | **TRIGGERED (secondary)** | B3 mean `19.95` vs. `U_B3_rand(s)` `0-20` / `E_stat` `0-20` / `const=0` `20-0`; `τ_half = 25000.0`; `ρ_plast = undefined (no early learning) (0/20)` |

## Compiler-TCB parity smoke check (`5 × 1,000` steps, seed `00`)

| Suite | `action_trace_sha256` (first 1,000 steps) | `v2` vs. `cslu` | vs. full `v2` seed-00 prefix | `abs(R_v2 - R_cslu)` | Suite A CSV | Smoke reward | `us/step` (`v2` / `cslu`) |
|---|---|---|---|---:|---|---:|---|
| A | `f64af4921492b2d2fb02224ef0ea8bbde1db8e33124b8d74ecf75b9704ced0a4` | `MATCH` | `MATCH` | 0.000000 | `EXACT` | 1.00 | 1764.1 / 1174.5 |
| B1 | `ed8afcc18f9f6a305d65604d4f6dad83da90fb54fb44f88a5386f96222d05ec4` | `MATCH` | `MATCH` | 0.000000 | `EXACT` | 181.00 | 1098.9 / 533.6 |
| B2 | `0f3dcb2efcb1c4529537658e78032d9f1d73d22e1b1c2151d834c7caceb729d3` | `MATCH` | `MATCH` | 0.000000 | `EXACT` | 11.48 | 887.0 / 504.0 |
| B3 | `915287c84ef6665377610d67f13567c7980dfe76e77fa760478a46613f17d5ea` | `MATCH` | `MATCH` | 0.000000 | `EXACT` | 0.00 | 876.3 / 389.9 |
| B4 | `8f4756e8affdae50c2077a97a0805c9ce1f498287185a11a86ec519d2e6a95f0` | `MATCH` | `MATCH` | 0.000000 | `EXACT` | 108.00 | 1087.6 / 521.3 |

## Suite-level results

| Suite | Arm | Valid / 20 | Mean cumulative reward | Median | Range [min, max] | Mean r/step | Suite-specific summary |
|---|---|---:|---:|---:|---|---:|---|
| Suite A | *v2* | 20/20 | 29.35 | 28.00 | [18.00, 40.00] | 0.000443 | reach *I* mean -114.50 (med 0.00); collect/craft 21.30; survive 8.00 |
| Suite A | `uniform-random` | 20/20 | 25.25 | 24.00 | [13.00, 40.00] | 0.000344 | reach *I* mean -130.70 (med 0.00) |
| B1 (100k) | *v2* | 20/20 | 68,453.60 | 68,782.00 | [64,822.00, 72,637.00] | 0.684536 | `τ_half` = 677.5; `ρ_plast` = 1.3111 (20/20) |
| B2 (200k) | *v2* | 20/20 | 19,789.78 | 19,904.04 | [18,666.06, 20,752.88] | 0.098949 | med `acc_J` = 0.9051 (turn 0.9425; D=4/8/12: 0.9018/0.9183/0.8905); `τ_half` = 472.0; `ρ_plast` = 1.1201 (20/20) |
| B3 (500k) | *v2* | 20/20 | 19.95 | 20.00 | [9.00, 35.00] | 0.000040 | `τ_half` = 25000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B4 (1M) | *v2* | 20/20 | 443,788.80 | 444,413.50 | [437,815.00, 447,546.00] | 0.443789 | visits r/step [0.44147, 0.44403, 0.44388, 0.44577]; `τ_half` = 283.0; `ρ_plast` = 1.0104 (20/20) |

## Comparisons against exact analytical baselines (`α_seed = 0.0005`, 20-seed union `<= 0.01`)

Exact binomial sign test reports one-sided `P(Bin(20, 1/2) >= W)`. Exact Clopper–Pearson 95% intervals (`[lower(W), upper(W + M)]`, outward-rounded to 3 dp) are exact finite-sample bounds; 10,000-resample percentile bootstrap 95% CIs (domain-separated per metric from `SHA-256("acorn/v2-3-post662-band2-diagnostic/r1/bootstrap/<tag>")`) are descriptive only.

| Metric vs. analytical threshold | W / L / T / M | Exact sign p | Clopper–Pearson 95% CI | Mean (`v2` − thr) | Descriptive bootstrap 95% CI |
|---|---:|---:|---:|---:|---|
| B1 vs. `E_B1 = 16,250.00` | 20 / 0 / 0 / 0 | 0.0000 | [0.831, 1.000] | +52203.60 | [+51288.86, +53141.76] |
| B1 vs. `U_B1 = 16,866.48` | 20 / 0 / 0 / 0 | 0.0000 | [0.831, 1.000] | +51587.12 | [+50663.67, +52517.26] |
| B2 vs. `E_B2_rand = -437.55` | 20 / 0 / 0 / 0 | 0.0000 | [0.831, 1.000] | +20227.33 | [+19943.52, +20506.66] |
| B2 vs. `U_B2_rand = +434.28` | 20 / 0 / 0 / 0 | 0.0000 | [0.831, 1.000] | +19355.50 | [+19071.63, +19630.77] |
| B2 vs. `E_B2_const = -502.48` | 20 / 0 / 0 / 0 | 0.0000 | [0.831, 1.000] | +20292.26 | [+20004.47, +20571.36] |
| B2 vs. `U_B2_const = -342.60` | 20 / 0 / 0 / 0 | 0.0000 | [0.831, 1.000] | +20132.38 | [+19841.00, +20410.14] |
| B2 `acc_J` vs. `0.5000` | 20 / 0 / 0 / 0 | 0.0000 | [0.831, 1.000] | +0.4009 | [+0.3900, +0.4111] |
| B2 `acc_J` vs. `U_acc_const = 0.5238` | 20 / 0 / 0 / 0 | 0.0000 | [0.831, 1.000] | +0.3771 | [+0.3665, +0.3873] |
| B3 vs. per-seed `E_stat[R_500k(s)]` | 0 / 20 / 0 / 0 | 1.0000 | [0.000, 0.169] | -216.08 | [-219.28, -212.71] |
| B3 vs. per-seed `U_B3_rand(s)` | 0 / 20 / 0 / 0 | 1.0000 | [0.000, 0.169] | -620.25 | [-623.52, -616.98] |
| B3 vs. `constant-action = 0.0` | 20 / 0 / 0 / 0 | 0.0000 | [0.831, 1.000] | +19.95 | [+17.30, +22.85] |
| B4 full vs. `E_1M = 13,888.89` | 20 / 0 / 0 / 0 | 0.0000 | [0.831, 1.000] | +429899.91 | [+428748.42, +430950.10] |
| B4 full vs. `U_1M = 15,838.47` | 20 / 0 / 0 / 0 | 0.0000 | [0.831, 1.000] | +427950.33 | [+426839.96, +428996.85] |
| B4 full vs. `constant-action = 0.0` | 20 / 0 / 0 / 0 | 0.0000 | [0.831, 1.000] | +443788.80 | [+442667.98, +444847.67] |
| B4 V3 vs. `E_V3 = 3,472.22` | 20 / 0 / 0 / 0 | 0.0000 | [0.831, 1.000] | +107969.18 | [+107467.97, +108456.84] |
| B4 V3 vs. `U_V3 = 4,447.07` | 20 / 0 / 0 / 0 | 0.0000 | [0.831, 1.000] | +106994.33 | [+106499.83, +107482.08] |
| B4 V3 vs. `constant-action = 0.0` | 20 / 0 / 0 / 0 | 0.0000 | [0.831, 1.000] | +111441.40 | [+110931.73, +111924.83] |

## Descriptive unpaired cross-seed historical references (zero live *v0* runs)

Strictly descriptive unpaired references across disjoint 20-seed draws (`Cycle 3` `42a2c6cc` *v2.3* draw and `120`-seed `6`-study frozen *v0* archive):

| Suite | Cycle 3 *v2.3* (`42a2c6cc`, unpaired) | Cycle 4 *v2.3* (`87ba24f8`, this study) | Frozen *v0* 6-study archive range (120 seeds, unpaired) |
|---|---|---|---|
| Suite A (sec. reward; reach *I*) | 30.85 (`I = 0.00`) | 29.35 (`I = -114.50`) | 28.65–32.00 (med `I = 0.00`) |
| B1 (mean reward; `τ_half`; `ρ_plast`) | 66,434.25 (`722.0`; `1.3037`) | 68,453.60 (`677.5`; `1.3111 (20/20)`) | 18,163.25–18,718.75 (`5,000.0`; `undef`) |
| B2 (mean reward; `acc_J`; turn; D=12) | 19,984.88 (`0.9034`; `0.9449`; `0.9066`) | 19,789.78 (`0.9051`; `0.9425`; `0.8905`) | 7,800.60–8,228.61 (`0.4533–0.4616`; `0.4992–0.5011`; `0.4530–0.4742`) |
| B3 (mean reward) | 16.90 | 19.95 | 30.25–40.10 (max seed `82.00`) |
| B4 (mean reward; `τ_half`; `ρ_plast`) | 445,744.65 (`266.0`; `1.0143`) | 443,788.80 (`283.0`; `1.0104 (20/20)`) | 188,657.75–233,418.35 (`1,415.5–1,878.5`; `0.8388–1.0938`) |

## Host resource observations

Observations on one execution host (`12` concurrent workers): total wall-clock **3470.4 s** (**0.9640 h** <= `4` h budget); cumulative per-run time **40753.5 s** (**11.3204 core-h** <= `25` core-h budget); run window UTC `2026-12-21T22:40:38Z` → `2026-12-21T23:38:29Z`.

| Suite | Arm | Median `us/step` [min, max] | Median `steps/s` | Median peak RSS MiB [min, max] |
|---|---|---|---:|---|
| Suite A | *v2* | 2143.8 [2061.1, 2189.8] | 466.5 | 4.77 [4.75, 4.80] |
| Suite A | `uniform-random` | 846.3 [754.4, 910.2] | 1181.7 | 3.98 [3.97, 4.00] |
| B1 | *v2* | 1049.3 [1038.5, 1069.1] | 953.0 | 4.67 [4.64, 4.72] |
| B2 | *v2* | 816.3 [805.9, 828.3] | 1225.0 | 4.42 [4.41, 4.47] |
| B3 | *v2* | 932.1 [924.0, 946.6] | 1072.9 | 4.48 [4.47, 4.52] |
| B4 | *v2* | 1068.8 [1062.8, 1084.6] | 935.7 | 4.67 [4.64, 4.70] |

**B4 million-step stability checkpoints (across-seed medians):** RSS @ 25/50/75/100% = `4.66 / 4.66 / 4.66 / 4.66 MiB` (`RSS_100 / RSS_25` med = `1.0000`, max = `1.0000`); rate @ 25/50/75/100% = `938.4 / 934.6 / 934.3 / 935.0 steps/s`.

## Provenance, Lean 4 proof digest, and limitations

| Provenance item | SHA-256 / value |
|---|---|
| Evaluated commit | `87ba24f8f5b2437fe67578c3243d2a67a4873a19` |
| Registering commit (`PR #671`) | `f3b75ba0d02ca1ef9938286ec1fa2cb1b1cd705c` |
| Compiled `wire-agent` SHA-256 | `4105d8325572a9e0efa0a98a71684b411bc751c8369a261e84afae9638c32000` |
| Off-repo pure Lean 4 `suite-a-wire-host` SHA-256 | `d1f05006bc45998645b1cc0d300e7ba29e65a18add8ca4f7a97f5229f37d3e50` |
| Off-repo pure Lean 4 `suite-b-wire-host` SHA-256 | `d9aede11840a998e74b14f9321846c54809b11cb15d5e31d8bacd37db2ca5a10` |
| Off-repo pure Lean 4 `off-repo-wire-peer` SHA-256 | `a3e666c0eacebd547a994ba61f8cfaaae8a671405979151de024393dd01e0cc3` |
| Off-repo pure Lean 4 `band2-runner` SHA-256 | `18d27b5a3ee02ade0375269af96cb16df85b17500a7df77fb97aea52aeae7b6e` |
| Off-repo pure Lean 4 `band2-analyzer` SHA-256 | `3f45438ef111f4b5a65e8aa79d1dfddabcef76afed3ce132854d90fd28b0b5b9` |
| *b2Percept_zero_cue_leakage* proof source (`Harness/SuiteB.lean`) | `2df62cd77e8f1ca24db4e3bcbe93d9861240da736527bb8fa132dfe361695548` |
| `#print axioms` verification output (`axiom-check.txt`) | `9a551b24b9b4328cb9908a9b08a65895b3721e1c72b0cc5cfe705a272288a301` |
| `protocol.md` SHA-256 | `890abb56d66527659e04045f1bf976965031b1b7da98355288db5e92fda3637f` |
| Pre-run `study-manifest.json` SHA-256 | `b2eba37016fbca1c92948282ed83b1db40b76b819de326ca3580c67ebf74b4e8` |
| `seeds.txt` SHA-256 | `2a8ee02cd9b58ce3723164bc049c94e4453b1bf75359f6d232092073c567154d` |
| Unedited `identity.txt` SHA-256 | `36d1e51ad7f5994dde47f7ddc339673e05ebf8e9ced48046951a8cce32a66659` |
| Unedited `run-log.json` SHA-256 | `070f02c52c1863b84c4c59e5e45c746ff261891bcddf3cb39d1efcc963110b32` |
| `raw-manifest.sha256` (`396` entries) | `d0dd4f715a7ae2e2de3ac96d0e356cad54de081a0aaaf113b5bc9248e7c1b57c` |

**Verified `#print axioms` output (standard axioms only, zero `sorryAx`, zero custom axioms):**

```
'Harness.SuiteB.b2Percept_zero_cue_leakage' depends on axioms: [propext, Classical.choice, Quot.sound]
'Harness.SuiteB.b2GuardCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Harness.SuiteB.b2GuardCheck_rejects_ch1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Harness.SuiteB.b2GuardCheck_rejects_nonzero_s2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Harness.SuiteB.b2MakeObs_tokens_le_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'Harness.SuiteB.b3_constAction_zero_reward' depends on axioms: [propext, Classical.choice, Quot.sound]
'Harness.SuiteB.b4_constAction_full_zero_reward' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Honest limitations

- `acceptance_standing: "none"`: Band-2 diagnostic observations never accept PRs, modify Band-1 proofs, weaken `policy: forbid`, populate Stage-2 `docs/pareto-frontier.json`, or authorize Class-C parameter retuning.
- Comparisons to Cycle 3 `v2.3` (`42a2c6cc`) and the `120`-seed `6`-study frozen *v0* archive are unpaired descriptive cross-seed references on disjoint seed draws.
- Host timing and RSS reflect one execution machine under `12`-worker concurrency (affecting wall time only, not deterministic trajectories or rewards).
- `b2Percept_zero_cue_leakage`, `b3_constAction_zero_reward`, and `b4_constAction_full_zero_reward` are proved in pure Lean 4 (`#print axioms` above); native binary lowering, OS pipes, and Lean runtime GC remain explicit trust boundaries.
- **Analyzer-only post-run patch (zero raw files edited, `identity.txt` unedited):** The initial `band2-analyzer` (`e0a3cc9a3136db39c16b26add1f02bf77e495525e53be3fef41b3388cb8c8e85` in unedited `identity.txt`) erroneously compared 9-dp `total_reward` (`11.480000168`) against 6-dp `prefix_1000_reward` (`11.480000`) for B2 smoke prefix parity (and printed `-0` instead of `W-L` in the Matrix A summary row for B3). The patched analyzer SHA-256 above compares exact 6-dp `prefix_1000_reward` plus byte-exact first `4,000` bytes of `rewards.f32` (`1,000` IEEE-754 `Float32` rewards) directly over the untouched `raw/` archive.

## Canonical per-seed tables

### Suite A — GridWorld repeated visits

| # | Seed | *v2* rew (*I*) | `uniform-random` rew (*I*) | *v2* steps (us/step, MiB) | `uniform-random` steps (us/step, MiB) |
|---:|---|---:|---:|---:|---:|
| 1 | `2107230959035188752` | 35.0 (0) | 24.0 (0) | 59,030 (2081.8, 4.78) | 88,026 (883.5, 3.98) |
| 2 | `13065209269672006378` | 37.0 (0) | 37.0 (0) | 49,029 (2110.5, 4.78) | 50,203 (900.0, 3.98) |
| 3 | `10942863221425694940` | 39.0 (0) | 39.0 (-1061) | 43,031 (2104.4, 4.78) | 47,221 (910.2, 3.98) |
| 4 | `5313746250245667553` | 18.0 (0) | 23.0 (0) | 106,010 (2121.9, 4.78) | 91,015 (834.5, 3.98) |
| 5 | `4383675439109799643` | 28.0 (0) | 24.0 (0) | 76,475 (2164.2, 4.77) | 88,016 (863.8, 3.98) |
| 6 | `6577781445482674713` | 27.0 (0) | 13.0 (0) | 79,650 (2093.9, 4.75) | 121,545 (807.2, 3.97) |
| 7 | `16785958613231974` | 28.0 (0) | 24.0 (0) | 76,020 (2152.8, 4.77) | 88,670 (829.6, 3.98) |
| 8 | `13229493299319330129` | 26.0 (-2290) | 40.0 (824) | 83,089 (2161.8, 4.77) | 42,604 (839.7, 3.98) |
| 9 | `6056289138069946386` | 25.0 (0) | 24.0 (0) | 86,782 (2182.5, 4.75) | 89,796 (857.5, 3.97) |
| 10 | `12990150260113880080` | 30.0 (0) | 24.0 (0) | 72,774 (2165.4, 4.77) | 88,016 (862.6, 3.98) |
| 11 | `10185828673908541532` | 29.0 (0) | 26.0 (0) | 75,918 (2178.4, 4.77) | 83,290 (867.4, 3.97) |
| 12 | `13501178829191308373` | 24.0 (0) | 21.0 (0) | 88,016 (2183.7, 4.78) | 97,013 (852.9, 3.98) |
| 13 | `12782461311568645560` | 26.0 (0) | 23.0 (0) | 82,018 (2143.5, 4.80) | 91,015 (808.3, 3.98) |
| 14 | `17420889021154171051` | 27.0 (0) | 24.0 (0) | 81,009 (2189.8, 4.75) | 88,022 (866.8, 3.98) |
| 15 | `5229856221702839521` | 35.0 (0) | 24.0 (0) | 60,664 (2153.6, 4.77) | 88,066 (818.7, 3.98) |
| 16 | `9009227824442640002` | 31.0 (0) | 23.0 (0) | 70,249 (2106.2, 4.77) | 92,285 (839.7, 3.98) |
| 17 | `17300950250745613620` | 29.0 (0) | 31.0 (-2377) | 73,021 (2144.1, 4.78) | 70,368 (875.7, 3.98) |
| 18 | `7155939382844859687` | 27.0 (0) | 24.0 (0) | 79,957 (2134.4, 4.78) | 88,016 (835.3, 3.98) |
| 19 | `499916373820921826` | 40.0 (0) | 24.0 (0) | 41,199 (2061.1, 4.75) | 88,016 (767.3, 4.00) |
| 20 | `3636115809060089823` | 26.0 (0) | 13.0 (0) | 82,899 (2112.4, 4.75) | 121,012 (754.4, 3.98) |

### Suite B1 — Drifting contextual bandit (100,000 steps)

| # | Seed | *v2* rew | `U_B1` | *v2* `τ_half` / `Δ_plast` / `ρ_plast` | us/step (MiB) |
|---:|---|---:|---:|---|---|
| 1 | `2107230959035188752` | 67,082.0 | 16,866.5 | 652 / +0.17136 / 1.44 | 1038.5 (4.67) |
| 2 | `13065209269672006378` | 69,302.0 | 16,866.5 | 826 / +0.12492 / 1.27 | 1053.9 (4.66) |
| 3 | `10942863221425694940` | 70,281.0 | 16,866.5 | 538 / +0.13400 / 1.31 | 1046.4 (4.67) |
| 4 | `5313746250245667553` | 72,091.0 | 16,866.5 | 712 / +0.21296 / 1.51 | 1057.0 (4.66) |
| 5 | `4383675439109799643` | 66,492.0 | 16,866.5 | 708 / +0.13120 / 1.31 | 1046.3 (4.72) |
| 6 | `6577781445482674713` | 64,822.0 | 16,866.5 | 643 / +0.10720 / 1.28 | 1046.8 (4.67) |
| 7 | `16785958613231974` | 68,572.0 | 16,866.5 | 707 / +0.10704 / 1.24 | 1049.3 (4.69) |
| 8 | `13229493299319330129` | 66,425.0 | 16,866.5 | 770 / +0.10832 / 1.27 | 1049.9 (4.66) |
| 9 | `6056289138069946386` | 69,782.0 | 16,866.5 | 602 / +0.18368 / 1.46 | 1058.4 (4.67) |
| 10 | `12990150260113880080` | 69,136.0 | 16,866.5 | 726 / +0.08764 / 1.19 | 1069.1 (4.66) |
| 11 | `10185828673908541532` | 68,992.0 | 16,866.5 | 580 / +0.13708 / 1.33 | 1052.2 (4.66) |
| 12 | `13501178829191308373` | 72,637.0 | 16,866.5 | 573 / +0.14456 / 1.31 | 1053.9 (4.66) |
| 13 | `12782461311568645560` | 70,216.0 | 16,866.5 | 532 / +0.09616 / 1.21 | 1049.5 (4.64) |
| 14 | `17420889021154171051` | 70,574.0 | 16,866.5 | 581 / +0.15440 / 1.38 | 1049.4 (4.67) |
| 15 | `5229856221702839521` | 65,608.0 | 16,866.5 | 770 / +0.16052 / 1.38 | 1043.4 (4.66) |
| 16 | `9009227824442640002` | 65,163.0 | 16,866.5 | 718 / +0.08468 / 1.22 | 1039.9 (4.69) |
| 17 | `17300950250745613620` | 69,009.0 | 16,866.5 | 703 / +0.12296 / 1.29 | 1039.9 (4.66) |
| 18 | `7155939382844859687` | 66,910.0 | 16,866.5 | 559 / +0.18620 / 1.56 | 1039.5 (4.67) |
| 19 | `499916373820921826` | 68,554.0 | 16,866.5 | 641 / +0.16408 / 1.44 | 1039.0 (4.67) |
| 20 | `3636115809060089823` | 67,424.0 | 16,866.5 | 776 / +0.19688 / 1.51 | 1051.5 (4.69) |

### Suite B2 — Delayed-cue POMDP (200,000 steps)

| # | Seed | *v2* rew | *v2* `acc_J` (D4/D8/D12) | `ρ_plast` | `τ_half` | checked steps (leaks) |
|---:|---|---:|---|---:|---:|---|
| 1 | `2107230959035188752` | 20,145.58 | 0.9190 (0.916/0.925/0.918) | 1.10 | 411 | 176294 (0) |
| 2 | `13065209269672006378` | 19,644.92 | 0.8947 (0.888/0.906/0.895) | 1.18 | 470 | 175951 (0) |
| 3 | `10942863221425694940` | 20,182.30 | 0.9175 (0.925/0.919/0.873) | 1.12 | 318 | 176118 (0) |
| 4 | `5313746250245667553` | 20,489.78 | 0.9261 (0.926/0.933/0.906) | 1.08 | 568 | 176021 (0) |
| 5 | `4383675439109799643` | 20,479.62 | 0.9240 (0.924/0.922/0.930) | 1.14 | 322 | 176070 (0) |
| 6 | `6577781445482674713` | 18,753.62 | 0.8590 (0.876/0.833/0.851) | 1.19 | 583 | 176195 (0) |
| 7 | `16785958613231974` | 18,781.94 | 0.8603 (0.841/0.890/0.871) | 1.16 | 478 | 176000 (0) |
| 8 | `13229493299319330129` | 19,879.06 | 0.9039 (0.896/0.923/0.887) | 1.07 | 488 | 175942 (0) |
| 9 | `6056289138069946386` | 20,394.04 | 0.9239 (0.926/0.917/0.931) | 1.13 | 250 | 175991 (0) |
| 10 | `12990150260113880080` | 19,229.36 | 0.8757 (0.890/0.865/0.833) | 1.29 | 304 | 176169 (0) |
| 11 | `10185828673908541532` | 18,666.06 | 0.8688 (0.901/0.840/0.793) | 1.04 | 857 | 176187 (0) |
| 12 | `13501178829191308373` | 19,536.76 | 0.8948 (0.901/0.892/0.871) | 1.08 | 749 | 176178 (0) |
| 13 | `12782461311568645560` | 20,496.82 | 0.9263 (0.929/0.929/0.904) | 1.09 | 442 | 175942 (0) |
| 14 | `17420889021154171051` | 19,173.16 | 0.8757 (0.861/0.894/0.894) | 1.23 | 730 | 176007 (0) |
| 15 | `5229856221702839521` | 20,457.92 | 0.9231 (0.919/0.935/0.908) | 1.09 | 438 | 175865 (0) |
| 16 | `9009227824442640002` | 19,929.02 | 0.9063 (0.902/0.927/0.864) | 1.12 | 445 | 176011 (0) |
| 17 | `17300950250745613620` | 19,205.76 | 0.8769 (0.876/0.878/0.877) | 1.28 | 929 | 176107 (0) |
| 18 | `7155939382844859687` | 20,752.88 | 0.9336 (0.929/0.942/0.932) | 1.13 | 250 | 175896 (0) |
| 19 | `499916373820921826` | 20,248.36 | 0.9213 (0.924/0.925/0.895) | 1.11 | 474 | 176065 (0) |
| 20 | `3636115809060089823` | 19,348.58 | 0.8866 (0.892/0.884/0.868) | 1.08 | 924 | 175818 (0) |

### Suite B3 — Non-stationary corridor options (500,000 steps)

| # | Seed | *v2* rew | `E_stat` / `U_B3_rand(s)` | `τ_half` / `Δ_plast` | us/step (MiB) |
|---:|---|---:|---|---|---|
| 1 | `2107230959035188752` | 23.0 | 235.07 / 639.25 | 25000 / -0.000042 | 942.2 (4.47) |
| 2 | `13065209269672006378` | 20.0 | 228.99 / 633.16 | 25000 / +0.000005 | 932.1 (4.48) |
| 3 | `10942863221425694940` | 19.0 | 235.42 / 639.60 | 25000 / +0.000008 | 934.4 (4.48) |
| 4 | `5313746250245667553` | 16.0 | 240.87 / 645.04 | 25000 / -0.000045 | 944.9 (4.47) |
| 5 | `4383675439109799643` | 21.0 | 233.37 / 637.55 | 25000 / -0.000058 | 932.0 (4.47) |
| 6 | `6577781445482674713` | 14.0 | 237.76 / 641.94 | 25000 / -0.000014 | 946.6 (4.50) |
| 7 | `16785958613231974` | 9.0 | 233.37 / 637.55 | 25000 / -0.000043 | 936.8 (4.52) |
| 8 | `13229493299319330129` | 23.0 | 236.06 / 640.24 | 25000 / +0.000022 | 939.9 (4.47) |
| 9 | `6056289138069946386` | 23.0 | 239.81 / 643.99 | 25000 / -0.000043 | 929.5 (4.50) |
| 10 | `12990150260113880080` | 35.0 | 239.17 / 643.35 | 25000 / +0.000027 | 931.6 (4.48) |
| 11 | `10185828673908541532` | 11.0 | 232.73 / 636.91 | 25000 / -0.000037 | 924.0 (4.47) |
| 12 | `13501178829191308373` | 14.0 | 238.75 / 642.93 | 25000 / -0.000011 | 929.2 (4.48) |
| 13 | `12782461311568645560` | 24.0 | 228.99 / 633.16 | 25000 / -0.000032 | 937.3 (4.48) |
| 14 | `17420889021154171051` | 23.0 | 238.82 / 642.99 | 25000 / -0.000029 | 928.0 (4.48) |
| 15 | `5229856221702839521` | 31.0 | 236.42 / 640.59 | 25000 / +0.000102 | 929.7 (4.48) |
| 16 | `9009227824442640002` | 27.0 | 232.38 / 636.56 | 25000 / -0.000050 | 939.2 (4.48) |
| 17 | `17300950250745613620` | 17.0 | 235.42 / 639.60 | 25000 / -0.000032 | 925.7 (4.47) |
| 18 | `7155939382844859687` | 14.0 | 240.16 / 644.34 | 25000 / -0.000024 | 925.9 (4.50) |
| 19 | `499916373820921826` | 15.0 | 241.51 / 645.69 | 25000 / +0.000048 | 944.5 (4.48) |
| 20 | `3636115809060089823` | 20.0 | 235.42 / 639.60 | 25000 / -0.000013 | 929.2 (4.48) |

### Suite B4 — Revisiting world (1,000,000 steps)

| # | Seed | *v2* full (V3) | `τ_half` / `ρ_plast` | `RSS_100 / RSS_25` | us/step (MiB) |
|---:|---|---:|---|---:|---|
| 1 | `2107230959035188752` | 446,198 (113,030) | 268 / 1.04 | 1.0000 | 1067.7 (4.70) |
| 2 | `13065209269672006378` | 445,633 (113,312) | 257 / 1.03 | 1.0000 | 1065.7 (4.67) |
| 3 | `10942863221425694940` | 442,082 (110,515) | 301 / 1.01 | 1.0000 | 1072.7 (4.67) |
| 4 | `5313746250245667553` | 442,189 (111,445) | 270 / 1.02 | 1.0000 | 1070.4 (4.67) |
| 5 | `4383675439109799643` | 440,756 (112,684) | 283 / 1.04 | 1.0000 | 1071.8 (4.67) |
| 6 | `6577781445482674713` | 446,134 (111,254) | 252 / 1.00 | 1.0000 | 1066.2 (4.67) |
| 7 | `16785958613231974` | 437,815 (111,219) | 302 / 1.04 | 1.0000 | 1066.0 (4.69) |
| 8 | `13229493299319330129` | 443,061 (110,465) | 305 / 1.00 | 1.0000 | 1066.6 (4.70) |
| 9 | `6056289138069946386` | 444,812 (111,304) | 298 / 0.99 | 1.0000 | 1071.7 (4.66) |
| 10 | `12990150260113880080` | 445,000 (111,782) | 266 / 1.02 | 1.0000 | 1068.3 (4.66) |
| 11 | `10185828673908541532` | 444,824 (112,223) | 293 / 1.02 | 1.0000 | 1082.8 (4.69) |
| 12 | `13501178829191308373` | 442,770 (109,177) | 274 / 0.99 | 1.0000 | 1070.2 (4.67) |
| 13 | `12782461311568645560` | 442,928 (109,654) | 302 / 0.98 | 1.0000 | 1069.4 (4.64) |
| 14 | `17420889021154171051` | 446,757 (112,093) | 250 / 1.00 | 1.0000 | 1062.8 (4.67) |
| 15 | `5229856221702839521` | 444,015 (111,243) | 300 / 1.01 | 1.0000 | 1067.4 (4.67) |
| 16 | `9009227824442640002` | 445,439 (109,838) | 273 / 0.98 | 1.0000 | 1068.4 (4.70) |
| 17 | `17300950250745613620` | 439,284 (110,774) | 295 / 1.02 | 1.0000 | 1069.1 (4.67) |
| 18 | `7155939382844859687` | 446,146 (112,918) | 283 / 1.03 | 1.0000 | 1064.3 (4.70) |
| 19 | `499916373820921826` | 447,546 (112,700) | 261 / 1.01 | 1.0000 | 1084.6 (4.67) |
| 20 | `3636115809060089823` | 442,387 (111,198) | 296 / 1.01 | 1.0000 | 1074.9 (4.67) |
