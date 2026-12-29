```yaml
STATUS: VERIFIED
MODE: EMPIRICAL
EXECUTED: true
TOOLING: clang++ C++20 (-O3 -Wall -Wextra -Werror -fno-fast-math -ffp-contract=off), Lean wire-agent lockstep harness, Python 3 stdlib analysis
OBLIGATIONS_DISCHARGED: 5/5
REPAIR_ROUNDS_USED: 0/3
```

## Framework
`acceptance_standing: "none"`

When a continual-learning planner discovers controllable state channels online inside a fixed 4,096-node graph, high-distractor worlds with hundreds of action-coupled noisy gauges overwhelm the graph key, trigger continuous node evictions, and collapse planning below uniform chance. Guided by [Acorn's mission](../../../../MISSION.md) and Rich Sutton's *Big World Hypothesis*, *Options and Knowledge* (OaK) architecture, and *Alberta Plan for Artificial Intelligence Research*, mathematical Lean 4 proofs remain the sole formal acceptance gate inside Acorn while off-repository Class-B provenance dossiers test every new causal-mechanism structural default on brand-new virgin seeds before code promotion. This dossier archives the pre-registered `446`-run (`421` pre-registered + `25` diagnostic) off-repository Phase-0 audit (`acorn/phase0-stage1b-autfactor/r1`; canonical zero-file-drawer ledgers at [OR-3 #15](https://github.com/rbeauchamp/acorn/issues/15#issuecomment-8195425403) and [OR-2 #18 cross-log](https://github.com/rbeauchamp/acorn/issues/18#issuecomment-8195426061)) and primary-source prior-art review (*SA-34*–*SA-43*, `10/10` `Read-Verified`) for **Stage-1B *AutFactor***—paired with [SPEC.md](SPEC.md) and [raw-manifest.sha256](raw-manifest.sha256) (`460` SHA-256 entries, digest `f6814fc9157e3bfb735157bacda3ea1986f1cb8d1c46c6a3f8eec69bf8b7a13a`)—clearing the single Class-B structural constant `Acorn.Or3.autEmaShift = 9` (`α = 1/512`, `0` Class-C retunings, `0` Stage-2 code).

- **Scoped Claim & Verbatim Outcome:** Scoped strictly to Stage-1B *AutFactor* (*O1* overflow-triggered noisy-distractor filter in `AcornPrimitives.Or3Core`, `AcornPrimitives.Or3Discover`, `AcornPrimitives.Or3Plan`, `AcornPrimitives.Or3Codec`, and `AcornPrimitives.CsluOr2Or3Step`):
  1. **Unmodified baseline lockstep parity (Check 0, PASS):** Unmodified off-repository C++ `v2.4-or2-or3` (*enable\_stage1b = false*) vs. unmodified detached `90d35159` compiled Lean *wire-agent* `--agent v2` across `6/6` suites (*B1*, *B2*, *B3*, *B4*, *Mblind*, *O\_novel\_s1b*) × `2,000` steps = `12,000/12,000` steps with `0` action diffs, bit-exact *fnv64*, `lean_exit = 0`, `0` FP flags (zero execution of this PR's Lean binary).
  2. **Virgin high-distractor control (Check i, PASS):** On brand-new `448`-channel *O\_novel\_s1b* (`N = 20`, `100k` steps, `8` regimes), Stage-1B *AutFactor* scores **`5,115.85`** vs. **`37.15`** unmodified `v2.4-or2-or3` (**`137.71×`** baseline, **`68.13×`** analytical chance `75.09`, **`20/20` wins**, exact one-sided sign `p = 9.54e-07`, two-sided `1.91e-06`, 95% paired CI `[+4,240.25, +5,838.75]`), isolating the exact `3/3` controllable factors (`0/445` distractors leaked, `1.0` eviction, `0` post-overflow evictions). `PolyObsRelabel` scores `4,859.05` (diff `+256.80`, 95% CI `[-702.70, +1,175.25]` spans `0`); *scalar-flip* scores `5,064.20` (`10/10` diverged); disabling *qRev* (`--no-qrev`, *SA-37* Bellemare et al. 2012 change-only ablation, `N = 10`) admits `60` noisy distractors (`63` channels, `71,619.5` evictions) and collapses to `37.10`.
  3. **Pure-distractor guard & compact non-regression (Checks ii–iii, PASS):** *Mblind* (`N = 20`): `0/20` false admissions normal AND `0/20` under adversarial `--force-overflow` (`20/20` bit-exact *fnv64*). *B1*–*B4* (`N = 10 × 4`, `18M` paired steps): `40/40` bit-exact *fnv64*, `0.0` reward diff, `0` evictions, `everOverflowed = false`, `0` *B2* leaks, `0` FP flags.
  4. **Pure-`Binary64` *shadow64* audit (Check iv, FAIL gap / PASS `0` FP — Honest Causal Autopsy):** `0/446` FP flags; *Mblind* (`0.2014%`), *B1* (`1.9237%`), *B2* (`0.3371%`), and *B4* (`0.1960%`) pass `<= 2.0%`, while unmodified *B3* (`6.8213%` `N = 10`, `12.6470%` `N = 5`, `everOverflowed = false`) and *O\_novel\_s1b* (`20.0312%` `N = 20`, `26.0354%` `N = 10`) fail `<= 2.0%`. Four controlled autopsy experiments prove `0` bits of Stage-1B drift and `0` harness bugs: distractor-free unmodified *clean3\_v24\_base* (Stage-1B OFF, `0` evictions) shows `16.01%` gap, inherited strictly from unmodified `OR-3` `or3TieWindow = 1e-6` + *needExp* bistability; pure `Binary64` Stage-1B (`4,262.10`) still beats baseline `114.7×` (`20/20` wins).
  5. **`[c/2, 2c]` sensitivity plateau (Check v, PASS):** Class-B `Acorn.Or3.autEmaShift ∈ {10, 9, 8}` (`α ∈ {1/1024, 1/512, 1/256}`), Class-A `Acorn.Or3.or3MinEvalSeen ∈ {8, 16, 32}`, and *enable\_hyst = false* all score `5,060.70` (`136.41×` baseline `37.10`, `10/10` wins, `0/10` *Mblind* FP normal & forced-overflow, `0` FP flags).

## Execution Evidence
All checks executed inside the quarantined off-repository *acorn-phase0-stage1b-autfactor* sandbox against read-only detached `rbeauchamp/acorn@90d351597bd7e96df49d14b6cfb8f0c27c288967` (`0` remotes, `0` Band-3 worlds, `2,136.7 s` wall under `nice -n 15`, `0/446` FP exception flags, `460/460` SHA-256 entries verified in [raw-manifest.sha256](raw-manifest.sha256)):

```text
protocol_id=acorn/phase0-stage1b-autfactor/r1 | protocol-phase0.md sha256=03e3fdbc2d6b5f05fbf17e4b358ae6be412a29bf91db6e01e05f75845a9cbd12
seeds.json: 82 fresh virgin seeds (0 overlap vs 200 tracked seeds & 23,733 off-repo tokens across 16,311 files / 14 dirs) | sha256=ebd2ec6e6a833623b3aa543643e313b8b7aad57d9a16f10ed67d33db15887da6
stage1b-phase0.json: 446 runs (421 pre-registered + 25 diagnostic), max_fp_flags=0 | sha256=56408311f9276053fd2406f6b438a7036595705cddf85052fe451ce739f09532
raw-manifest.sha256: 460/460 OK | sha256=f6814fc9157e3bfb735157bacda3ea1986f1cb8d1c46c6a3f8eec69bf8b7a13a

Check (0) Unmodified C++ v2.4-or2-or3 (enable_stage1b=false) vs detached 90d35159 wire-agent --agent v2 (6 suites x 2,000 steps, seed parity_lock/00):
  12,000/12,000 steps, 0 action diffs, 6/6 bit-exact fnv64, lean_exit=0, fp_flags=0 -> PASS
Check (i) Virgin O_novel_s1b (448 ch, 100k steps, N=20, analytical chance=75.091814):
  unmodified v2.4-or2-or3:  37.15 (ctrl=243.00, evict=71,678.0, fp=0)
  SA-37 --no-qrev (N=10):   37.10 (ctrl=63.00,  evict=71,619.5, fp=0)
  Stage-1B AutFactor:     5,115.85 (137.71x base, 68.13x chance, 20/20 wins, one-sided sign p=9.54e-07 [two-sided 1.91e-06], CI [+4,240.25, +5,838.75], ctrl=3.00, autMax=3.00, evict=1.0, 0 post-ovf, fp=0)
  PolyObsRelabel:         4,859.05 (diff +256.80, 95% CI [-702.70, +1,175.25], ctrl=3.00, fp=0)
  scalar-flip (N=10):     5,064.20 (10/10 diverged, ctrl=3.00, fp=0) -> PASS
Check (ii) Mblind (N=20, 100k steps):
  normal: 0/20 FP, 20/20 bit-exact fnv64, rew_rate=0.249931 | --force-overflow: 0/20 FP, 20/20 bit-exact fnv64 -> PASS
Check (iii) B1-B4 (N=10 x 4, 18M paired steps):
  40/40 bit-exact fnv64, 0.0 reward diff, 0 evictions, everOverflowed=false, 0 B2 leaks, fp=0 -> PASS
Check (iv) shadow64 <= 2.0% + 0 FP (0/446 FP flags):
  Mblind 0.2014% PASS | B1 1.9237% PASS | B2 0.3371% PASS | B4 0.1960% PASS
  B3 (unmodified, everOverflowed=false): 6.8213% (N=10; 12.6470% N=5) FAIL
  O_novel_s1b (Stage-1B): 20.0312% (N=20: f32 5,115.85 vs f64 4,262.10 [114.7x base, 20/20 wins]; 26.0354% N=10) FAIL
  Autopsy: clean3_v24_base (0 distractors, Stage-1B OFF) = 16.01% gap; m24->m28->m36->m53 = 5,060.7->4,366.6->4,057.9->4,015.3; 0 bits Stage-1B drift
Check (v) [c/2, 2c] plateau (N=10, O_novel_s1b & Mblind normal/forced-ovf):
  shift in {10, 9, 8}, minEval in {8, 16, 32}, enable_hyst=false: all 5,060.70 (136.41x base, 10/10 wins, 0/10 Mblind FP both modes, fp=0) -> PASS
```

## Code Premise Checks
1. **Strict Stage-1B isolation (`0` Stage-2 code):** Verified zero Stage-2 structures (*coSlots*, *FactorGraph*, *LRTA\**, *runBaezaYates1D*, *tr2Pred*, *SCHEMA\_SLOTS*, *M\_FACTORS*) in both the off-repository C++ reference and Lean 4 `AcornPrimitives.Or3Core`, `AcornPrimitives.Or3Discover`, `AcornPrimitives.Or3Plan`, `AcornPrimitives.Or3Codec`, and `AcornPrimitives.CsluOr2Or3Step`, and verified zero edits to pre-existing `Acorn.Or3.or3TieWindow = 1e-6`.
2. **Exact integer & `Binary64` arithmetic:** `Acorn.Or3.updateAutEma` uses pure integer division/shift bounded `≤ 32768` (`Acorn.Or3.updateAutEma_le_one`), and `Acorn.Or3.passesHoeffdingHalf` executes zero `Binary32` operations (`diff^2 * nEff < 2^40 < 2^53`, proved exact in `AcornVerif.Or3Contracts.passesHoeffdingHalf_exact_binary64`).
3. **Distribution-free distractor bound:** Proved universally over reals in `AcornVerif.Or3Contracts.qRev_iid_distractor_le_quarter` (`p * ∑_y q_y^2 (1 - q_y) ≤ p / 4 ≤ 1 / 4 < 1 / 2`).
4. **Universal Stage-0 non-regression & non-interference:** Proved universally in `Acorn.Or3.rebuildCtrlChans_stage0_exact_nonregression` (for any `Or3DiscoverState` with `everOverflowed = false`, `Acorn.Or3.rebuildCtrlChansCosted` matches the pre-Stage-1B `v2.4-or2-or3` reference `Acorn.Or3.rebuildCtrlChansV24` bit-for-bit on `ctrl`, `ctrlChans`, `activeSetHash`, and *hashChanged*, while preserving `everOverflowed = false` and all core discovery arrays) and `Acorn.Or3.stage0_exact_nonregression` (for any two `Or3State` values with `everOverflowed = false`, `Acorn.Or3.Or3DiscCoreEq`, and equal `nodes`/`edges`/`fifo` with arbitrary *aut* arrays, `Acorn.Or3.or3PrePlanCosted` yields identical `qVals`, `planActive`, `curNode`, `nodes`, `edges`, `fifo`, `Or3DiscCoreEq`, and `everOverflowed`, and preserves `everOverflowed = false` whenever both post-step `p1.state.nodes.diagNodeEvictions = 0` and every post-update `Acorn.Or3.findOrAllocNodeCosted` allocation has `diagNodeEvictions = 0`).
5. **Fresh seed disjointness & zero-UNREAD prior art:** Verified `0` overlap across all `82` fresh virgin seeds against `200` tracked seeds and `23,733` off-repo tokens, and verified `10/10` primary open-access PDFs for *SA-34*–*SA-43* (`0` paywalls or anti-bot gates bypassed).

## Minimality
Only **`1` new Class-B constant** (`Acorn.Or3.autEmaShift = 9`, `α = 1/512`, within the `<= 2` `ADR-0011` per-PR budget) and **`0` Class-C constants** enter Layer 1; all other thresholds reuse `Acorn.Or2.cMax`, `Acorn.Or3.or3MinEvalSeen`, *tauSq64*, and the exact algebraic majority `1/2`.

## Local Rigidity
Across `[c/2, 2c]` (`autEmaShift ∈ {10, 9, 8}`), Class-A `or3MinEvalSeen ∈ {8, 16, 32}`, and the *enable\_hyst = false* ablation (`N = 10` virgin *O\_novel\_s1b* + `N = 10` *Mblind* normal and `--force-overflow`), every single arm achieves identical `5,060.70` (`136.41×` baseline `37.10`, `10/10` wins, `autMax = 3`, `0/10` *Mblind* false admissions in both modes, `0` FP flags), because by first eviction (`t = 764–4,722`) true controllable factors have `~95+` deterministic trials (`pChg ≈ 1.0`, `qRev ≈ 1.0`) while action-coupled noisy distractors remain `qRev ≤ 0.14 << 0.50`.

## Novel Reach
- **Brand-new `448`-channel continual-control stream (*O\_novel\_s1b*):** Combines `3` clean controllable factors (`Z_6 × Z_2^2 × Z_5`), `180` skewed action-coupled distractors, `60` high-flip (`p = 0.85`) *qRev*-stress distractors, `100` latent-Markov drifting distractors, `85` churning distractors, `20` coprime clocks, and `4` continuous polarity/drift scalars across `8` regimes (`100k` steps). Stage-1B isolates all `3/3` factors on `20/20` seeds, survives `PolyObsRelabel` and *scalar-flip*, and outperforms both unmodified `v2.4-or2-or3` (`137.71×`) and the *SA-37* `--no-qrev` change-only ablation (`136.41×`).
- **Narrow compositional prior-art boundary (*SA-34*–*SA-43*):** Primary-source audit (`10/10` `Read-Verified`) discloses standalone `Prior-Art Adaptation` for binary-change contingency (*SA-37* Bellemare et al. AAAI 2012, which lacks *qRev*, propensity-tilted Ville `evtL`, and Bonferroni Hoeffding) and Hoeffding+union bounds (*SA-40* Strehl et al. AAAI 2007; *SA-41* Chakraborty & Stone ICML 2011), conceptual lineage (*SA-35* Bengio et al. 2017; *SA-36* Thomas et al. 2018; *SA-39* Degris et al. ICML 2006), competing methods (*SA-34* Dietterich et al. ICML 2018; *SA-38* Choi et al. ICLR 2019; *SA-43* Islam et al. ICML 2023), and orthogonal navigation (*SA-42* Blum et al. STOC 1991/SICOMP 1997). Stage-1B enters strictly as a non-PAR candidate (zero Stage-1 discovery credit).

## Trusted Computing Base
- **Hardware & Toolchain:** Apple M5 Max (arm64 macOS), `clang++` C++20 (`-O3 -Wall -Wextra -Werror -fno-fast-math -ffp-contract=off`), Lean 4 `v4.37.1` *wire-agent* lockstep verification (`12,000/12,000` steps exact), Python 3 stdlib orchestration/bootstrap, and hardware FP exception traps (`FE_INVALID | FE_DIVBYZERO | FE_OVERFLOW | FE_UNDERFLOW == 0` on `446/446` runs).
- **Cryptographic Custody:** `460/460` SHA-256 entries in [raw-manifest.sha256](raw-manifest.sha256) (`f6814fc9157e3bfb735157bacda3ea1986f1cb8d1c46c6a3f8eec69bf8b7a13a`).
- **Unverified / Assumed Layers:** Off-repository C++ benchmarks carry `acceptance_standing: "none"`; formal correctness rests strictly on Band-1 Lean 4 proofs and Regula replay inside `rbeauchamp/acorn`.

## Global Limits
1. **Inherited Pre-Existing `OR-3` *shadow64* Bistability (Check iv):** Unmodified `OR-3`'s `or3TieWindow = 1e-6` + *needExp* (`vPlanMax ≤ 0.05`) exploration-shutoff trap produces `6.82%` (*B3*) and `16.01%` (*clean3\_v24\_base*) `Binary32`-vs.-`Binary64` divergence on shifting-goal multi-step worlds even with `0` distractors and Stage-1B disabled. Stage-1B contributes `0` bits of drift and still wins `114.7×` (`20/20`) in pure `Binary64`, leaving the pre-existing `OR-3` bistability explicitly open for separate follow-up.
2. **Scoped to 1st-Order Deterministic Controllable Channels (`qRev > 1/2`):** Stage-1B *AutFactor* specifically rejects noisy/stochastic action-coupled distractors (`E[qRev] ≤ 1/4`) and keeps 1st-order deterministic controllable channels; 2nd-order history-dependent factors (*tr2Pred*), spatial boundary co-clustering, and large-grid spatial reach (`Suite A`) remain explicitly open outside Stage-1B.
3. **Zero Stage-2 Empirical Standing:** No Band-3 blind worlds were touched; Stage-2 empirical capability of `v2.4-or2-or3` with Stage-1B *AutFactor* remains `UNKNOWN — awaiting Stage-2`.

## Falsification Protocol
- **(a) Executed Active Falsification Probes:**
  1. **Adversarial Forced-Overflow *Mblind* Probe (`--force-overflow`, `N = 20`, `100k` steps):** Forced `everOverflowed = true` from step `0` on pure-distractor *Mblind* to attack Hoeffding false-admission safety; falsified false admission (`0/20` admissions, `20/20` bit-exact *fnv64*, `0` FP flags).
  2. ***SA-37* Change-Only Ablation (`--no-qrev`, `N = 10` *O\_novel\_s1b*):** Disabled *qRev* while keeping *pChg* Hoeffding active to test whether binary-change contingency alone suffices; falsified sufficiency (`37.10` reward, `63` channels, `71,619.5` evictions).
  3. **Representation & Scalar Invariance Probes (`PolyObsRelabel` `N = 20`, *scalar-flip* `N = 10`):** Verified relabeling invariance (CI `[-702.70, +1,175.25]` spans `0`) and active continuous scalar coupling (`10/10` diverged, `5,064.20`).
  4. **Four-Experiment *shadow64* Causal Autopsy:** Verified bit-exact *ACORN\_PURE\_B64* identity under *float* narrowing, distractor-free *clean3\_v24\_base* (`16.01%`), `m24 -> m28 -> m36 -> m53` mantissa convergence, and rounding-mode sweep (`m24_rtz = 4,077.4` within `+1.5%` of *B64*).
- **(b) Open External Falsifiers:**
  1. Downstream Band-2 / sealed Band-3 evaluations in `rbeauchamp/acorn` test whether Stage-1B *AutFactor* generalizes to unseen multi-factor worlds with higher-order or non-stationary controllable transitions without regressing compact or blind worlds.

## Iteration Log
- **Round 0 (Pre-registration -> Lockstep Parity -> `446`-Run Phase-0 Matrix -> *shadow64* Causal Autopsy -> `SA-34`–`SA-43` Primary-Source Verification):** Froze *protocol-phase0.md* and `82` fresh disjoint seeds (`0` overlap), verified `12,000/12,000` Lean *wire-agent* lockstep parity, cleared Checks `(0)`, `(i)`, `(ii)`, `(iii)`, and `(v)` with `0/446` FP flags, diagnosed Check `(iv)`'s pre-existing `OR-3` *TIE\_WINDOW* + *needExp* bistability (`0` bits Stage-1B drift), and completed `10/10` `Read-Verified` primary-source prior-art audit (*SA-34*–*SA-43*).
