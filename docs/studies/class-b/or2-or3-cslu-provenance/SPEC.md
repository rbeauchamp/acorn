# Provenance Closure Addendum: OR-2 (#18) and OR-3 (#15) Frozen Campaign-6 Constants

## Plain-English overview

When engineers build an adaptive continual-learning agent, every cutoff, decay rate, and table size baked into the code raises a fair scientific question: did that number earn its place from mathematics or broad robustness, or was it secretly tuned to flatter one specific test? In keeping with [Acorn's mission](../../../../MISSION.md) and Rich Sutton's *Big World Hypothesis*, *Options and Knowledge* architecture, and *Alberta Plan for Artificial Intelligence Research*, Acorn's parameter-provenance rules demand an honest accounting of every single constant before new learning mechanisms enter formal Lean 4 verification.

This addendum supplements the base Campaign-6 specification without repeating its step equations or state layouts. It closes the provenance accounting for Acorn's selective feature allocator across all mathematical reuses, capacity derivations, and virgin perturbation plateaus, while transparently recording both the newly cleared planning constants and the exact handful of sensitive or un-swept planning constants that must still be resolved before the replay-free planner enters Band-1 Lean 4 formalization.

## Scope and Cross-References

`acceptance_standing: "none"`

- **Base Specification (Unmodified):** All closed state structures, IEEE-754 `Binary32` / `Binary64` step equations, memory/work bounds, ACWP checkpoint layout, and Band-1 Lean 4 proof obligations live in [../or2-or3-cslu/SPEC.md](../or2-or3-cslu/SPEC.md) and are NOT duplicated here.
- **Frozen Campaign-6 Source & Audit Basis:** Frozen Campaign-6 source commit `1c684f87b6c78522b819e52d8be6bbf5cd1490a4` (`27/27` source files and `19/19` freeze-manifest SHA-256s verified), `60` fresh deterministic virgin seeds (`n = 10` × `6` streams from `SHA-256("acorn/phase0-c6-prov/v1/<stream>/seed-<00..09>")`, `0` overlap against `806` prior tracked/Campaign 1–6 seeds and `4,601` distinct prior disk seeds), `920` virgin runs (`20.61 CPU-h`, `max_fp_flags = 0`), archived in [htv-report.md](htv-report.md) (`hard-to-vary` EMPIRICAL `VERIFIED 5/5`) and [raw-manifest.sha256](raw-manifest.sha256) (`920` lines, SHA-256 `05b0b175f45f593f53f69b0798f1ee7d435d89670587397342298c7d08b90c05`).
- **Canonical Zero-File-Drawer Ledgers:** [OR-2 #18 C6 base](https://github.com/rbeauchamp/acorn/issues/18#issuecomment-8116086193), [OR-2 #18 C6-Provenance](https://github.com/rbeauchamp/acorn/issues/18#issuecomment-8125563276), [OR-3 #15 C6 base](https://github.com/rbeauchamp/acorn/issues/15#issuecomment-8116086516), and [OR-3 #15 C6-Provenance](https://github.com/rbeauchamp/acorn/issues/15#issuecomment-8125563592), governed by [ADR-0011](../../../adr/0011-mechanism-backed-autonomy-and-provenance-budget.md) §3 and [ADR-0013](../../../adr/0013-radical-governance-simplification.md), targeting [#464](https://github.com/rbeauchamp/acorn/issues/464).

---

## 1. OR-2 (`#18`) Complete Provenance Closure Table

Every constant, threshold, and table-geometry parameter of the `OR-2` selective feature allocator (*src\_frozen/or2\_alloc.hpp* and its Layer-1 Lean 4 formalization) is accounted for across genuine Class A, `#682` Class B, and this `C6-Provenance` Class-B addendum (`0` unclassified constants remaining; `0` Class-C scalar retunings):

### 1.1 Genuine Class A (Same-Quantity `R2A2Cap` / `Cslu` Reuses & Mathematical Derivations)

| Parameter / primitive | Value / formula | Frozen source / `main` owner | Class-A justification |
|---|---|---|---|
| *or2AlphaInitBias* | `1/16` (`0x3d800000`) | `or2_alloc.hpp:491`; `Acorn.R2A2Cap.defaultAlphaInitBias` | Verbatim same-quantity linear bias NLMS step size (*baseB0* / *baseBs*) |
| *or2EtaLin*, *or2Gamma* | `0.15` (`0x3e19999a`), `0.95` (`0x3f733333`) | `Acorn.R2A2Cap.defaultEtaLin`, `Acorn.R2A2Cap.defaultGamma` | Verbatim sparse linear readout step-size ceiling and RL discount factor |
| *or2MinSlotAge* | `512` | `or2_alloc.hpp:672`; `Acorn.Cslu.defaultProposerPolicy` | Verbatim G&T slot-maturation age (`minSlotAge`) governing non-admitted pair candidate replacement |
| *or2TdClip*, *or2WeightBound*, *or2NormMin* | `256.0`, `512.0`, `2^-126` (`0x00800000`) | `Acorn.Cslu.defaultTdClip`, `Acorn.R2A2Cap.defaultWeightBound`, `Acorn.R2A2Cap.defaultNormMin` | Verbatim SARSA TD clamp, readout weight clamp, and IEEE-754 `Binary32` normal minimum |
| *or2ZVarEps64*, *or2S1Min64*, *or2W2Min64* | `0x3ddb7cdfd9d7bdbb`, `0x3eb0c6f7a0b5ed8d` (`1e-6`), `0x3d719799812dea11` | `Acorn.Cslu.defaultZVarEps64`, `Acorn.Cslu.defaultS1Min64`, `Acorn.Cslu.defaultW2Min64` | Verbatim `AcornPrimitives.CsluProposer` `Binary64` denominator and variance numerical guards |
| `R2A2Cap` sparse readout meta-step constants | `defaultBetaMin`, `defaultLambdaV`, `defaultOneMinusLambdaV`, `defaultMetaStep`, `defaultItoKappa` | `Acorn.R2A2Cap` | Verbatim sparse readout step-size meta-update constants shared identically with `Acorn.R2A2Cap` |
| Bonferroni union-bound threshold | `sqrt(2 ln N)` / `2 ln N` | Closed-form analytic union bound | Zero-free-parameter mathematical Bonferroni correction using `Acorn.Portable.ln` / direct-`Binary64` *lnWide64* |
| *or2MaxPairTests* (unreachable upper cap) | `1,000,000` | `or2_alloc.hpp:601` | Proved unreachable: with `cMax = 512`, `2 * totalPairs <= 2 * 512 * 511 / 2 = 261,632 < 1,000,000` identically |
| *allocSetsFor* breakpoints | `1024` (`a <= 64`), `256` (`65..256`), `64` (`257..1024`), `16` (`1025..4096`) | Derived from `Acorn.Wire.maxWireActions = 4096` and ACWP payload limit | Mathematically derived power-of-2 set-count schedule guaranteeing `allocCapFor(a) * a <= 262,144` so `or2MaxPayloadBytes <= 55,000,000 B < 2^32` (`55 MB` ceiling) while preserving exact `1024 * 4 = 4,096` for `actCount <= 64` |

### 1.2 Class B Cleared in Base Dossier `#682` ([../or2-or3-cslu/SPEC.md](../or2-or3-cslu/SPEC.md) §4.2)

| Parameter | Default | Clearing dossier & virgin plateau summary |
|---|---|---|
| *alpha\_p* (`OR-2`) | `0.50` | Cleared in `#682` (`b9/0..9`, `n = 10`): `{0.25, 0.50, 1.00}` *Mswitch* `[59.6k, 64.9k, 48.5k]` (`10/10`), *Mxor* `[53.0k, 54.3k, 55.1k]` (`10/10`) + virgin *O*\_novel\_c6a (`30/30`) |
| *lambda\_u* (`OR-2`) | `0.002` | Cleared in `#682` (`b9/0..9`, `n = 10`): `{0.001, 0.002, 0.004}` *Mswitch* `[63.8k, 64.9k, 62.7k]` (`10/10`), *Mxor* `[59.2k, 54.3k, 50.4k]` (`10/10`) + virgin *O*\_novel\_c6a (`30/30`) |

### 1.3 Class B Newly Cleared in `C6-Provenance` (This Addendum)

| Parameter / geometry | Default | Sweep range (`n = 10` virgin seeds) | Virgin plateau summary (`0` FP flags) | Verdict |
|---|---|---|---|---|
| *minEvalSeen* (`OR-2` `eval_seen >= 16`; jointly varied `OR-3` Rule-1a `staySeen >= 16` and Rule-2 *fastCtrl* `eval1 >= 16` in *or3\_plan.hpp*, see §2.3) | `16` | `{8, 16, 32}` | *Mswitch* `64.7k`/`64.7k`/`64.7k`; *Mxor* `55.6k`/`55.5k`/`54.9k`; *B3* `17.8k` all; *O*\_novel\_c6a `8,925`/`8,734`/`8,196` (`10/10` all); *Mblind* `last = 0/10`, `ctrl_ever = 0/10` | **PLATEAU PASS** |
| `OR-2` table capacities (`cMax = 512`, `chMapSize = 1024`, `chPredSets = 256`, `pPair = 128`, `pairPredSets = 256`, `kSingMax = 16`, `kPairMax = 4`, `allocSets = 1024`) | `1.0x` | `C1 {0.5x, 1.0x, 2.0x}` | *Mswitch* `64.6k` (`-0.2%`) / `64.7k` / `64.8k` (`+0.1%`); *Mxor* `48.2k` (`-13.2%`) / `55.5k` / `59.2k` (`+6.7%`); `10/10` all; *B2* `0.9030`/`0.9043`/`0.9047` (`0` leaks); *Mblind* `last = 0/10`, `ctrl_ever = 0/10` | **PLATEAU PASS** |
| *allocWays* | `4` | `C3 {2, 4, 8}` | *Mxor* `55.9k` (`+0.7%`) / `55.5k` / `55.5k` (`+0.0%`); *O*\_novel\_c6a `9,445` (`+8.1%`) / `8,734` / `8,878` (`+1.6%`), `10/10` all | **PLATEAU PASS** |

### 1.4 Honest Structural Accounting for Fixed `OR-2` Geometry Not Independently Swept

| Constant | Value | Structural accounting |
|---|---|---|
| `chPredWays = 2`, `pairPredWays = 2` | `2` | Minimal 2-way LRU associativity eliminating direct-mapped hash ping-pong; total per-channel and per-pair predictor cell capacities (`256 × 2 = 512` cells each) were scaled across `[0.5x, 2.0x]` via set-count sweep `C1 {0.5x, 1.0x, 2.0x}` (`PLATEAU PASS`). |
| `sMax = 8` | `8` | Fixed scalar basis ceiling matching `Acorn.Host.gridWireInterface` (`maxScalars = 8`) and covering all active `WireInterface` scalar suites (`<= 8`; Phase-0 suites carry `<= 4` scalars with `2x` headroom), while clamping larger `WireInterface` values (`<= Acorn.Wire.maxWireScalars`) via `min(sMax, maxScalars)` so `basisDim <= 9` keeps `or2MaxPayloadBytes <= 55 MB < 2^32`. |

---

## 2. OR-3 (`#15`) Updated Provenance Table

### 2.1 Genuine Class A (Mathematical Derivations & Same-Quantity `main` Reuses)

Retains all genuine Class-A items from [../or2-or3-cslu/SPEC.md](../or2-or3-cslu/SPEC.md) §4.1 (`Acorn.R2A2Cap.defaultGamma = 0.95`, `Acorn.R2A2Cap.defaultEpsilon = 0.05` strictly in *prevPolicyPi* / action selection, `Acorn.Cslu.defaultS1Min64` / `defaultW2Min64` / `defaultZVarEps64`, Bonferroni `sqrt(2 ln N)` / `2 ln N`, direct-`Binary64` *lnWide64*), plus two verified mathematical constants from frozen *src\_frozen/or3\_plan.hpp*: `edgeVisits >= 2` (minimum `2` samples for empirical variance) and `HALF64 = 0.5` (`Acorn.PortableTrig.half64` in central-difference `(V(+1) - V(-1)) / 2`).

### 2.2 Class B Cleared in Base Dossier `#682` ([../or2-or3-cslu/SPEC.md](../or2-or3-cslu/SPEC.md) §4.2)

| Parameter | Default | Clearing dossier & virgin plateau summary |
|---|---|---|
| *beta\_exp* (`OR-3`) | `1.00` | Cleared in `#682` (`b9/0..9`, `n = 10`): `{0.50, 1.00, 2.00}` *B3* `[15.7k (min 11.1k), 18.9k (min 16.1k), 19.8k (min 14.8k)]` vs. *wide32* `22.0` (`10/10` all) |

### 2.3 Class B Newly Cleared in `C6-Provenance` (This Addendum)

| Parameter / geometry | Default | Sweep range (`n = 10` virgin seeds) | Virgin plateau summary (`0` FP flags) | Verdict |
|---|---|---|---|---|
| *minEvalSeen* (*or3\_plan.hpp* Rule-1a `staySeen >= 16` and Rule-2 *fastCtrl* `eval1 >= 16`, jointly swept with `OR-2` `eval_seen >= 16` in §1.3) | `16` | `{8, 16, 32}` | *B3* `17.8k`/`17.8k`/`17.8k` (`+0.0%`); *O*\_novel\_c6a `8,925` (`+2.2%`) / `8,734` / `8,196` (`-6.2%`, `10/10` all); *Mblind* `last = 0/10`, `ctrl_ever = 0/10` | **PLATEAU PASS** |
| *or3\_lambda\_u* (decoupled & coupled) | `0.002` | `{0.001, 0.002, 0.004}` (both `OR-3`-only & `OR-2 + OR-3`) | Decoupled: *B3* `18.5k` (`+4.0%`) / `17.8k` / `17.9k` (`+0.7%`), *O*\_novel\_c6a `8,734` / `8,734` / `8,881` (`+1.7%`); Coupled: *B3* `17.4k` (`-2.2%`) / `17.8k` / `19.3k` (`+8.2%`), *O*\_novel\_c6a `9,492` (`+8.7%`) / `8,734` / `8,342` (`-4.5%`); `10/10` all; *Mblind* `last = 0/10`, `ctrl_ever = 0/10` (max transient `0.283%` at coupled `0.001`) | **PLATEAU PASS** |
| *or3\_scal\_step\_factor* (`or3_plan.hpp:709`) | `0.50` | `{0.25, 0.50, 1.00}` | *O*\_novel\_c6a `8,203` (`-6.1%`) / `8,734` / `9,166` (`+4.9%`, `10/10`); *B2* `0.9008` / `0.9043` / `0.9139` (`0` leaks); *Mswitch*/*Mxor* `0.0%` (zero-scalar streams) | **PLATEAU PASS** |
| *or3\_det\_thresh* | `0.50` | `{0.25, 0.50, 0.75}` | *B3* `16.0k` (`-10.0%`) / `17.8k` / `18.2k` (`+2.2%`); *O*\_novel\_c6a `9,561` (`+9.5%`) / `8,734` / `10,943` (`+25.3%`, resets `30.1`); `10/10` all; *Mblind* `last = 0/10`, `ctrl_ever = 0/10` | **PLATEAU PASS** |
| *or3\_t\_stale* | `512` | `{256, 512, 1024}` | *B3* `17.9k` (`+0.7%`) / `17.8k` / `18.1k` (`+1.5%`); *O*\_novel\_c6a `8,709` (`-0.3%`) / `8,734` / `8,286` (`-5.1%`); `10/10` all | **PLATEAU PASS** |
| *or3\_evt\_eps* | `0.05` | `{0.025, 0.05, 0.10}` | *B3* `18.6k` (`+4.4%`) / `17.8k` / `16.4k` (`-7.7%`); *O*\_novel\_c6a `8,370` (`-4.2%`) / `8,734` / `9,046` (`+3.6%`), `10/10`; *B2* `0.9054` / `0.9043` / `0.8988` (`-0.6%`, `4/10` vs. *wide32* `0.8959`, `d12 = 0.835`, `0` leaks, non-regressed); *Mblind* `last = 0/10`, `ctrl_ever = 0/10` | **PLATEAU PASS** |
| *or3\_confirmed\_ctrl* | `4` | `{2, 4, 8}` | *B3* `19.0k` (`+6.6%`) / `17.8k` / `18.3k` (`+3.0%`); *O*\_novel\_c6a `8,139` (`-6.8%`) / `8,734` / `9,026` (`+3.3%`), `10/10` all; *Mblind* `last = 0/10`, `ctrl_ever = 0/10` | **PLATEAU PASS** |
| `OR-3` table capacities (`ctrlSets = 64`, `noActSets = 64`, `nSets = 1024`, `inDeg = 16`, `qCap = 1024`, `kPlan = 16`) | `1.0x` | `C2 {0.5x, 1.0x, 2.0x}` | *B3* `18.5k` (`+3.6%`) / `17.8k` / `17.7k` (`-0.6%`); *O*\_novel\_c6a `8,602` (`-1.5%`) / `8,734` / `8,676` (`-0.7%`), `10/10` all; *Mblind* `last = 0/10`, `ctrl_ever = 0/10` (fixed `ctrlWays = 2`, `nWays = 4` scaled in total capacity via C2) | **PLATEAU PASS** |
| *noActWays* | `4` | `C4 {2, 4, 8}` + C5 fast-clock ablation | *O*\_novel\_c6a `8,970` (`+2.7%`, `ctrl = 1.0`) / `8,734` (`ctrl = 1.0`) / `8,734` (`+0.0%`, `ctrl = 1.0`), `10/10` all; *Mblind* `last = 0/10`, `ctrl_ever = 0/10`; retains `2x` associativity margin over `ctrlWays = 2` (`256` vs. `128` cells/ch) established by Campaign 5's `noActWays = 2` fast-clock eviction-race ablation | **PLATEAU PASS** |

### 2.4 Explicitly Remaining Open Before `#15` (`OR-3`) Band-1 Promotion

Five `OR-3` constants remain explicitly open before `#15` enters Band-1 Lean 4 promotion under `ADR-0011` §3:

| Constant | Value | Frozen source site | Current status & required action before `#15` Band-1 promotion |
|---|---|---|---|
| *or3\_eta\_lin* | `0.15` | `or3_plan.hpp:726,759` | **Flagged `SENSITIVE / BRITTLE` at `c/2 = 0.075`:** drops `-21.7%` on *B3* (`13,952.7` vs. `17,808.3`, resets `32.3 -> 23.6`) and `-20.1%` on *O*\_novel\_c6a (`6,976.3` vs. `8,734.0`) because dual-role reuse expands post-reset confirmation from `4` hits (`5` obs) to `8` hits (`9` obs) (though still dominating *wide32* `10/10` at `738×` / `2.43×`, with `2c = 0.30` flat at `-0.1%` / `+5.6%`). Decouple EMA decay from post-miss reset floor, derive ex-ante, or revise and re-sweep on fresh virgin seeds before `#15` promotion. |
| *FOUR64* | `4.0` | `or3_plan.hpp:343` (*rewardReliability* `1 / (1 + 4 * edgeRVar)`) | Un-swept cross-role constant caught in primary-source audit; derive ex-ante, eliminate, or clear via virgin `[c/2, 2c]` sweep before `#15` promotion. |
| *ITO\_KAPPA* (Rule-2 hysteresis hold) | `0.50` | `or3_plan.hpp:585` (*fastCtrl* `halfTau64 = 0.50 * tauCh64`) | Un-swept cross-role constant (distinct from `R2A2Cap` Itô drift); derive ex-ante, eliminate, or clear via virgin `[c/2, 2c]` sweep before `#15` promotion. |
| *alpha\_p* (`OR-3` edge reward EMA) | `0.50` | `or3_plan.hpp:681` (*edgeR0* / *edgeRs*) | Previously swept only in `OR-2` (*Mswitch*/*Mxor*); un-swept in `OR-3` on *B3* / *O*\_novel\_c6a; derive ex-ante or clear via virgin `[c/2, 2c]` sweep before `#15` promotion. |
| *ALPHA\_INIT\_BIAS* (`OR-3` reward-variance EMA) | `1/16` (`0.0625`) | `or3_plan.hpp:682` (*edgeRVar* / *nodeRVar*) | Un-swept cross-role constant (distinct from `R2A2Cap` bias step size); derive ex-ante or clear via virgin `[c/2, 2c]` sweep before `#15` promotion. |

---

## 3. Summary Disposition for Downstream Band-1 PRs

- **`OR-2` (`#18` / `#464`):** Provenance closure is complete across Class A (§1.1), `#682` Class B (§1.2), `C6-Provenance` Class B (§1.3), and fixed-geometry structural accounting (§1.4) with `0` unclassified constants and `0` Class-C retunings (subject to independent fresh-session Referee Lens 2 audit on any Lean PR).
- **`OR-3` (`#15` / `#464`):** `9` newly swept `OR-3` parameter/capacity families (including *minEvalSeen* `= 16` jointly swept across `OR-2` and `OR-3`) cleared `PLATEAU PASS` (§2.3), while `or3_eta_lin = 0.15` (`SENSITIVE / BRITTLE` at `c/2 = 0.075`) and the `4` un-swept *or3\_plan.hpp* cross-role constants (§2.4) remain open prior to `#15` Band-1 promotion alongside Campaign 6's open `Suite A` / *O*\_novel\_c6b frontier ([../or2-or3-cslu/htv-report.md](../or2-or3-cslu/htv-report.md)).
