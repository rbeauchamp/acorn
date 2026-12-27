# Lean-4-Formalizable Specification: CsluOr2Or3Agent Family A-v5+ (OR-2 #18 and Hardened OR-3 #15 Core)

## Plain-English overview

A continual-learning agent in a vast, shifting world receives thousands of sensor inputs on every step. Most inputs carry meaningless background chatter or tick like passive wall clocks that the agent cannot influence, while only a handful—or a subtle combination of two inputs—actually predict reward or respond to the agent's actions. Because the agent must learn continuously from one unbroken experience stream without saving a replay library of old snapshots, it stacks two working capabilities cleanly atop its existing short-term memory core: a selective feature allocator that discovers helpful individual inputs and pairs while discarding dead weight, and a lightweight, replay-free transition planner that maps only the genuinely controllable parts of its world and quickly resets when transition rules are rewired.

This specification records the exact mathematical blueprint of that combined feature-allocation and replay-free planning core for [Acorn's mission](../../../../MISSION.md), guided by Rich Sutton's Options and Knowledge architecture and the Alberta Plan for Artificial Intelligence Research. It captures the frozen mechanism cleared across six isolated off-repository Phase-0 exploratory campaigns so that upcoming Band-1 Lean 4 formalizations can prove memory bounds, finite-word safety, once-only learning, and linear per-step work before any code ever enters Acorn's executing agent. Equally importantly, it draws an honest boundary around what is not yet solved: large zero-reward spatial navigation without hand-crafted coordinate shortcuts and high-dimensional noisy controllable distractors remain separate open research frontiers outside this specification's scope.

## Provenance and Promotion Scope

`acceptance_standing: "none"`

- **Campaign 6 Provenance:** Campaign commit `bacd0a2a75b6f7f856e4cd86fc988fcfb9b440ef`, frozen source commit `1c684f87b6c78522b819e52d8be6bbf5cd1490a4`, freeze manifest `dce4387883bac383afc04ae10a680c1f51db7ad1` (`37` frozen sources, protocols, verifier, and binaries under Case B), pinned read-only `rbeauchamp/acorn` commit `f5cc59e7e6a4b27a976edbd393c4755a00748770`.
- **Companion Class-B Dossier Artifacts:** [htv-report.md](htv-report.md) (`hard-to-vary` EMPIRICAL `VERIFIED 5/5` scoped to `OR-2 + OR-3` Core), [raw-manifest.sha256](raw-manifest.sha256) (`2,175` SHA-256 entries, digest `eb1bf37c0ff109f81464825f6a3b2988453dabfbace2a7dd5c68e63a38d3055c`), governed by [ADR-0011](../../../adr/0011-mechanism-backed-autonomy-and-provenance-budget.md) §3 and [ADR-0013](../../../adr/0013-radical-governance-simplification.md).
- **Canonical Zero-File-Drawer Ledgers:** Logged verbatim across Campaigns 1–6 on [#18](https://github.com/rbeauchamp/acorn/issues/18) ([C1](https://github.com/rbeauchamp/acorn/issues/18#issuecomment-7718277062), [C2](https://github.com/rbeauchamp/acorn/issues/18#issuecomment-7745449966), [C3](https://github.com/rbeauchamp/acorn/issues/18#issuecomment-8079668265), [C4](https://github.com/rbeauchamp/acorn/issues/18#issuecomment-8103970583), [C5](https://github.com/rbeauchamp/acorn/issues/18#issuecomment-8109683165), [C6](https://github.com/rbeauchamp/acorn/issues/18#issuecomment-8116086193)) and [#15](https://github.com/rbeauchamp/acorn/issues/15) ([C2](https://github.com/rbeauchamp/acorn/issues/15#issuecomment-7745450538), [C3](https://github.com/rbeauchamp/acorn/issues/15#issuecomment-8079668624), [C4](https://github.com/rbeauchamp/acorn/issues/15#issuecomment-8103970944), [C5](https://github.com/rbeauchamp/acorn/issues/15#issuecomment-8109683754), [C6](https://github.com/rbeauchamp/acorn/issues/15#issuecomment-8116086516)), targeting Band-1 integration under [#464](https://github.com/rbeauchamp/acorn/issues/464).
- **Scope:** Exact closed state structures, IEEE-754 `Binary32`/`Binary64` step equations (`FE_INVALID | FE_DIVBYZERO | FE_OVERFLOW | FE_UNDERFLOW == 0`), Campaign 6's two pure Class-A refinements—(1) consistent `Binary64` `sLin = linScores64[j] / maxLin` + centered *gtTieBucketHalf* in *src/cslu.hpp* (`+24/-4` LOC) closing *B1* *shadow64* to `0/170` lockstep violations, and (2) confirmed-edge `edgeHasNext == 2` / `0.15` (*ETA\_LIN*) reset-on-miss + `512` (*T\_STALE*) compact-graph transition-shift reset in *src/or3_plan.hpp* (`+46/-6` LOC)—the `ADR-0011` §3 provenance table (`3 <= 4` Class-B, `0` Class-C), fixed memory/work bounds, checkpoint serialization layout, and Band-1 Lean 4 proof obligations matching frozen Campaign 6 *src/{portable,cslu,or2\_alloc,or3\_plan}.hpp* verbatim.

**Promotion Readiness Split (Honest Campaign-6 Boundary):**
- **CLEARED & READY for Band-1 Lean 4 Formalization (`core_or2_or3_clearance = CLEARED`, [htv-report.md](htv-report.md) `VERIFIED 5/5` scoped to `OR-2 + OR-3` Core):** Base `0`-flag `Acorn.Cslu` + Target-1 Class-A `Binary64` *sLin*/*gtTieBucketHalf* (§2.1, **`0/170` *shadow64* violations `> 1e-3`**, **`9/9` `agg_rel_gap <= 2.0%`**) + `OR-2` decaying multi-field & pairwise prequential utility allocator (§2.2, *Mxor* `n = 30` `30/30`, *Mblind* `n = 30` `0/30` false admissions) + hardened `OR-3` Family `A-v5+` passive-clock e-detector & transition-shift-hardened replay-free planner (§2.3, `30/30` virgin *O*\_novel\_c6a `ctrl = 1` & `resets = 20` crushing *wide4096* `8.3k` vs. `5.2k`, `30/30` *B3* `18.3k = 76.7×` uniform).
- **OPEN FRONTIER (Separate Track — `overall_verdict = PARTIAL`):** Domain-free `Suite A` `1024×1024` spatial reach without banned *option.hpp* fold priors (`0/10 >= 1,200`, `C6-OAK-v19` `100%` pruned under Case B) and high-dim factored non-GridWorld *O*\_novel\_c6b (`"not_run_case_b_pruned"`).

---

## 1. Architectural Invariants (By Construction)

1. **`OnceOnlyNoReplay`:** Every incoming `StepPercept` is consumed once to update fixed-size parametric/graph state and immediately discarded. Zero replay buffers, zero stored episode lists, zero frozen target snapshots, zero attempt/regime reset signals.
2. **Non-Replacement of `Acorn.Cslu`:** Post-`#662` `Acorn.Cslu` (`tokenBuckets = 32`, `scalarBuckets = 16`, `obsDim = 64`, `bankSize = 64` Pool 0/1, `memUnits = 16` RTRL selective-latch recurrence, `Acorn.R2A2Cap` readout) remains the continuous learning core. Continuous scalars *o.scal* and *o.mask* remain live in BOTH `Acorn.Cslu` AND `OR-2`/`OR-3` sparse readout and planner value equations (verified on `n = 30` virgin *O*\_novel\_c6a via *or3\_noscal* and active per-4-step *scalar\_flip* probe: `30/30` wins).
3. **Zero Structural Shortcuts:** Zero `alphabet.size() <= A` cardinality cutoffs; zero *option.hpp* / `(sign, |mag|)` coordinate-fold heuristics; zero channel-ID hardcoding; zero dead `Suite A` experimental code (*src/or3_oak_opt.hpp*, *src/dev_factored_runner.cpp*, *src/dev_novel_factored.hpp* deleted via `git rm` before freeze); `100%` invariant to random 64-bit per-field bijective token relabeling `(ch, val) -> (ch, mix64(val ^ mix64(ch ^ salt)))` (verified on `Suite A`, `n = 30` *B3*, and `n = 30` *O*\_novel\_c6a).
4. **Zero Hardware FP Exceptions (*FpMode::ZeroFlags*):** Compiled with `-O3 -fno-fast-math -ffp-contract=off` (`#pragma STDC FP_CONTRACT OFF`, `#pragma clang fp contract(off)`) and unmasked hardware overflow and divide-by-zero traps (*FE\_OVERFLOW* / *FE\_DIVBYZERO*):
   - **Caller domain guards + *fp\_barrier* (*src/portable.hpp* lines 32, 264–265, 351–363):** *b32\_div* and *b64\_div* rely on explicit non-zero caller guards paired with *fp\_barrier* (`asm volatile("" : "+w"(v))`) so `-O3` cannot speculate hardware division (*fdiv*) past a zero guard while unguarded bugs still trap hardware exceptions.
   - **Class-A subnormal floor (`Acorn.R2A2Cap.defaultNormMin` = `2^-126` = `0x00800000`, *src/portable.hpp* lines 211–229, 281–335):** *FpMode::ZeroFlags* flushes subnormal `Binary32` inputs/outputs (*flush\_sub32*) and applies the same `2^-126` floor in pure-`Binary64` shadow builds (`sizeof(B32) == 8`), yielding `max_fp_flags == 0` across all `1,620` confirmatory tasks while preserving exact `0`-mismatch wire parity on `b0/1` (`105k` Stage-0 + `100k` post-prune lock against Lean `f5cc59e7`).
   - **Zero-libm *portable::lnWide64* (*src/portable.hpp* line 623):** Verbatim pre-narrow IEEE-754 `Binary64` body of `Acorn.Portable.ln` (`AcornContracts.Portable`) returning `Binary64` directly (`0` libm calls, `0` FP flags).

---

## 2. Closed Fixed-Size State Structures

All sizes are compile-time constants strictly independent of stream length `T` (bounded by `(actCount, scalCount)` with `scalCount = min(S_MAX, max_scalars)`, `S_MAX = 8`, `basisDim = 1 + scalCount`):

### 2.1 Base Layer — *CsluAgent* + Campaign-6 Class-A `Binary64` *sLin* & Centered *gtTieBucketHalf* (*src/cslu.hpp*)
Exact post-`#662` port of `AcornPrimitives.CsluCore` / `AcornPrimitives.CsluProposer` / `AcornPrimitives.CsluRec` / `AcornPrimitives.CsluStep`, hardened in Campaign 6 (*src/cslu.hpp* lines 112–116, 369, 1044–1104, 1386–1387, `+24/-4` LOC, `0` new constants):
- **Bit-decoupled hash encoder (`AcornPrimitives.R2A2CapCore`):**
  ```text
  h = mix64(ch XOR mix64(val + 0x517cc1b727220a95))
  bucket = h mod 32
  contribution64 = (((h >>> 32) & 1) <<< 63) | 0x3fe0000000000000 | (((h >>> 33) & 0xff) <<< 44)
  ```
- `obsDim = 64` (`[0..31]` token buckets, `[32..47]` scalar values, `[48..63]` scalar masks) finalized via `Acorn.R2A2Cap.narrowTanh64`; `bankSize = 64` (Pool 0 `0..31`, Pool 1 `32..63`), `memUnits = 16` RTRL, `Acorn.R2A2Cap` readout.
- **Target-1 Pure Class-A `AcornPrimitives.CsluProposer` Normalization & Centered Tie-Bucketing (`proposerTieMode = 2`):**
  - Stores un-narrowed `Binary64` linear scores `linScores64[j]` (*src/cslu.hpp* lines 1044, 1051) and computes `sLin = b64_div(linScores64[j], maxLin)` (*src/cslu.hpp* line 1104) in `computeMaxLinCosted` / `proposerRefreshScoresCosted`, guaranteeing `max_j sLin == 1.0` whenever `max_j linScores64[j] >= defaultMaxLinFloor64` (`0.01`) identically across `Binary32` and pure-`Binary64` shadow builds (eliminating the `Binary32`-narrowing `1 - 2^-24` cliff at `x = 1.0` that triggered *B1* `b9/2`).
  - Quantizes tie buckets via centered `gtTieBucketHalf(x, BANK_TIE_SCALE64) = floor(x * 200.0 + 0.5)` (*src/cslu.hpp* lines 369, 1073–1075, 1386–1387, reusing verbatim Class-A `Acorn.PortableTrig.half64` = `0.5` and `Acorn.Cslu.defaultBankTieScale64` = `200.0`), shifting bucket boundaries half a bin (`0.0025`) away from integer multiples of `1/200` (`0.0`, `0.5`, `1.0`) with strict quantized comparison `qOld < qNew` in frozen Campaign 6 (`qK < bestQKey` in forward slot scan at line 1387); downstream Band-1 Lean 4 formalization (§6 item 1) may add explicit deterministic channel-index tie-breaking (`cIdx < curIdx`) while documenting any parity delta.
  - `mode = 0` leaves narrowed linear scores and `Acorn.Cslu.insertTopKCosted` untouched, preserving exact `0`-mismatch wire lock against compiled Lean `f5cc59e7`.

### 2.2 `OR-2` Layer — *CsluOr2Agent* (*src/or2_alloc.hpp*, Unmodified From Wave 1)
- **Action + Scalar Baseline:** *baseE0* (EMA squared error for scale-invariant gain normalization), `baseB0[actCount]`, and `baseBs[actCount * scalCount]`.
- **Channel Directory (`C_MAX = 512`, `CH_MAP_SIZE = 1024` open-addressed *chMap*):** Per tracked opaque channel slot `s ∈ [0, C_MAX)` in `chans[C_MAX]`: `(ch_id, gen, last_seen, eval_seen, m, s2, s1, w2, z, valid, admitted)` with LRU eviction of non-admitted channels on capacity full.
- **Per-Channel 2-Way Prequential Predictor (`CH_PRED_SETS = 256`, `CH_PRED_WAYS = 2` = `512` cells/ch)** and **Sparse Pair Generate-and-Test Bank (`P_PAIR = 128`, `PAIR_PRED_SETS = 256 × 2`)** with deterministic `O(log nChans)` coprime golden-ratio stride cycling (*assignNextPair*) replacing non-admitted mature slots at `age >= 512` (`Acorn.Cslu.defaultProposerPolicy` `minSlotAge`).
- **Admitted Active Set & Readout:** *admittedChans* (`<= K_SING_MAX = 16`) + *admittedPairs* (`<= K_PAIR_MAX = 4`) feeding bounded 4-way sparse `Acorn.R2A2Cap` readout (`ALLOC_SETS = 1024`, `ALLOC_WAYS = 4`, `ALLOC_CAP = 4,096`) over `[ALLOC_CAP][actCount][basisDim]`.

### 2.3 Hardened `OR-3` Layer — *CsluOr2Or3Agent* Family `A-v5+` (*src/or3_plan.hpp*)
- **Controllable-State Channel Discovery (`C_MAX = 512`, `CTRL_SETS = 64 × 2`, `NOACT_SETS = 64`, `NOACT_WAYS = 4`):**
  - **Rule 1a (Temporal Self-Persistence):** `stayHat = stayM / stayS1` (`staySeen >= 16`), entry `stayHat > 0.50` (*ITO\_KAPPA*), exit `stayHat <= 0.05` (*EPSILON*).
  - **Rule 1b (Exponentially Discounted Propensity-Tilted Bayes Action-Agency E-Detector, *src/or3_plan.hpp* lines 94, 107, 505–527, 603–604):**
    - Records exact known `ε`-greedy policy propensity `prevPolicyPi[a]` matching `Acorn.Cslu` action selection. Strictly on change events (`vCur != vPrev`, `C_t = 1`), if `prevPolicyPi[pa] > S1_MIN64`:
      ```text
      w_a         = (evtO[s, a] + EPSILON) / (evtE[s, a] + EPSILON)           // 0.05 prior
      q_tilt(a)   = (w_a * prevPolicyPi[a]) / sum_b (w_b * prevPolicyPi[b])
      g_evt       = portable::lnWide64(q_tilt(pa)) - portable::lnWide64(prevPolicyPi[pa])
      evtL       <- (1 - lambda_u) * evtL + g_evt                             // OR-2 lambda_u = 0.002
      evtO[s, a] <- (1 - lambda_u) * evtO[s, a] + I[a == pa]
      evtE[s, a] <- (1 - lambda_u) * evtE[s, a] + prevPolicyPi[a]
      ```
    - In the exact real-valued mathematical model (exact real arithmetic and exact real natural logarithm) under action-blind null hypothesis *H\_0* (`X_{t+1} ⊥ A_t | H_t`), `sum_a prevPolicyPi[a] = 1` over legal actions (`nLegal > 0`), `sum_a q_tilt(a) = 1`, `E[exp(g_evt) | H_0, H_t, C_t = 1] = 1`, and `E[g_evt] = -KL(pi_t || q_tilt) <= 0`; the executing `Binary64` implementation using polynomial *lnWide64* carries a Band-1 finite-word rounding-error correspondence obligation against this exact real-valued model (§6 item 2). Enters *actEvtCtrl* at `evtL > tauSq64 = 2 * ln(2 * max(2, nChans))`, exits at `evtL <= 0 || !persistent`. Rejects ALL slow, medium, and phase-locked (`4 | P`) passive clocks (`30/30` *O*\_novel\_c6a `ctrl = 1 [1, 1]`).
  - **Rule 2 (Detector-1 Fast Markov Transitions with 4-Way LRU *noAct*, *src/or3_plan.hpp* lines 59, 536–545):** `NOACT_WAYS = 4` (`256` cells/ch > 2-way *tr* `128` cells/ch) eliminates associativity collisions on fast deterministic passive clocks (`P = 1`).
  - **Channel Inclusion:** `inState = (persistent && actEvtCtrl) || fastCtrl`. Order-independent XOR-folded state key (*computeStateKey*) + composite action-controllability gate (`confirmedCtrlEvents >= 4`).
- **Generation-Guarded Bounded Sparse State Graph (`N_SETS = 1024`, `N_WAYS = 4`, `N_STATES = 4,096`, `IN_DEG = 16`, `Q_CAP = 1024`, `K_PLAN = 16`) + Campaign-6 Class-A Transition-Shift Hardening (*src/or3_plan.hpp* lines 122–123, 324–339, 723–759):**
  - **Confirmed-Edge State (`edgeHasNext[ei] ∈ {0, 1, 2}`):** `0 = unseen`, `1 = seen once (unconfirmed)`, `2 = confirmed` (matched `edgeNext[ei] == curNode` at least once).
  - **Elimination of Stochastic Teleport Phantom Cycles (*src/or3_plan.hpp* lines 747–759):** When an edge misses and `edgeDetProb[ei]` decays below `0.50` (*ITO\_KAPPA*) under `ETA_LIN = 0.15` (`om = 0.85`), replacing `edgeNext[ei] = curNode` resets `edgeHasNext[ei] = 1` and `edgeDetProb[ei] = 0.15` (instead of `1.0`). Stochastic reset/teleport edges remain below `0.50` (`hasValidNext = false` in *backupEdge*) instead of looping back to `1.0` and fabricating phantom discounted Bellman cycles, while shifted deterministic edges re-earn `>= 0.50` cleanly in `4` consistent hits (`0.15 -> 0.2775 -> 0.3859 -> 0.4780 -> 0.5563`, keeping `>= 0.022` margin away from `0.50` across `Binary32`/`Binary64`).
  - **Compact-Graph Action-Permutation Regime-Shift Reset (*src/or3_plan.hpp* lines 728–739):** Tracks EMA *graphDetHit* (`0.15`, initialized to `1.0`) strictly over confirmed deterministic edges (`wasDetEdge = (edgeHasNext[ei] == 2) && !edgeDetProb[ei].less(0.50)`). When `diagNodeEvictions == 0 && graphDetSeen >= 512 && graphDetHit < 0.50`—a compact deterministic graph suffers a global transition-law shift—*updatePlanner* calls *resetGraph* (`O(1)` generation bump wiping stale `Q`/*inEdges* and immediately re-enabling *needExp*) and returns `true` so the step re-allocates *curNode* in the fresh generation. (On *O*\_novel\_c6a, fires cleanly on all `19` `5k`-step action-permutation switches -> `graph_resets = 20 [20, 20]` across `30/30` seeds.)
  - Retains `K_PLAN = 16` FIFO inverse-pointer symmetric-scalar Bellman backups, per-node `nodeRVar > 0.05` non-Markov readout gate preserving *B2* RTRL, and scale-normalized `V_plan > 0.05` frontier exploration.

---

## 3. Exact Step Equations (`Binary32` & Independent Pure-`Binary64` Shadow)

At step `t` with percept `sp = (reward_bits, tokens, scalar_bits, scalar_mask, action_mask)`:

1. **Reward Scaling & `Acorn.Cslu` + `OR-2` Forward Pass:** Scale reward via `Acorn.R2A2Cap.maxEmaUpdate` / `Acorn.R2A2Cap.maxEmaNorm` -> *rewNorm*; run `Acorn.Cslu` (`proposerTieMode = 2`: `Binary64` *sLin* in `proposerRefreshScoresCosted` + centered *gtTieBucketHalf* in `Acorn.Cslu.insertTopKCosted`), then add `OR-2` sparse readout *wAlloc* over *curFeats* (admitted single/pair features × `[1, curScal]`) to form `qMf[a]`.
2. **`OR-2` Prequential Utility Update (*updateUtility*):** Scale-normalized action+scalar NLMS baseline (`Acorn.R2A2Cap.defaultAlphaInitBias` = `1/16`), single-channel (`C_MAX = 512`) and generate-and-test pair (`P_PAIR = 128`) decaying EMA `z`-statistics gated by *bonferroniThreshold* (`eval_seen >= 16`).
3. **`OR-3` Controllable-State Discovery & Graph Update (*updateStateChannels*, *updatePlanner*):**
   - Update Rule 1a (*stayM*/*stayS1*), Rule 1b (*evtL*, *evtO*, *evtE* on changed steps using *prevPolicyPi*), and Rule 2 (*noAct* 4-way LRU vs. *tr* 2-way LRU *z1*). Rebuild *ctrlChans* and call *resetGraph* iff *activeSetHash* changes.
   - Update *edgeRVar*, *nodeRVar*, *edgeR0* (`alpha_p = 0.50`), orthogonal *edgeRs* (`0.5 * alpha_p / sNorm64`), confirmed-edge *graphDetHit* (triggering *resetGraph* + *curNode* re-allocation on compact-graph shift), *edgeDetProb* (`0.15`, resetting to `0.15` on miss `< 0.50`), and `K_PLAN = 16` FIFO inverse-pointer Bellman + frontier-novelty backups (*backupEdge*).
4. **Exact Policy Propensity Recording, Action Selection & Joint Learning:**
   - Combine `qValsBuf[a] = qMf[a] + qPlan[a] + qExp[a]` (`qPlan = 0` when `nodeRVar[curNode] > 0.05`, `qExp = 0` when `vPlanMax > 0.05`).
   - Record exact `prevPolicyPi[a]`, select legal action, and perform the joint SARSA TD update strictly on clean `qMf[action]` updating unmodified `Acorn.Cslu` + *wAlloc* (`Acorn.R2A2Cap.defaultEtaLin` = `0.15`) + *updateUtility*(*rewNorm*).

---

## 4. Complete `ADR-0011` §3 Parameter Provenance Table

| Parameter | Value | Class | Provenance / Derivation | Campaign-6 Virgin `[c/2, 2c]` Plateau (`b9/0..9`, `n = 10`) |
|---|---|---|---|---|
| *alpha\_p* | `0.50` | **Class B (`OR-2` 1/2)** | Conditional prequential forecast EMA step size (*src/or2_alloc.hpp*) | *Mswitch*: `[59.6k, 64.9k, 48.5k]` (`10/10`); *Mxor*: `[53.0k, 54.3k, 55.1k]` (`10/10`) |
| *lambda\_u* | `0.002` | **Class B (`OR-2` 2/2)** | Exponential forgetting rate for decaying prequential utility & *evtL*/*evtO*/*evtE* | *Mswitch*: `[63.8k, 64.9k, 62.7k]` (`10/10`); *Mxor*: `[59.2k, 54.3k, 50.4k]` (`10/10`) |
| *beta\_exp* | `1.00` | **Class B (`OR-3` 1/2)** | Scale-normalized multi-step frontier exploration weight (*src/or3_plan.hpp*) | *B3*: `[15.7k (min 11.1k), 18.9k (min 16.1k), 19.8k (min 14.8k)]` vs. *wide32* `22.0` (`10/10` all) |
| `Acorn.Cslu.defaultBankTieScale64`, `Acorn.PortableTrig.half64` | `200.0`, `0.5` | **Class A** | Verbatim reuse of `AcornPrimitives.CsluCore` tie scale & `AcornContracts.PortableTrig` half-bin centering (*src/cslu.hpp* lines 369, 1104) | N/A (Class A) |
| `defaultGamma`, `defaultEpsilon`, `defaultEtaLin`, `defaultAlphaInitBias`, `defaultItoKappa`, `minSlotAge`, `actSeen < 16` | `0.95`, `0.05`, `0.15`, `1/16`, `0.50`, `512`, `16` | **Class A** *(see note below)* | Verbatim numerical constants from `main` `AcornPrimitives.R2A2CapCore` / `AcornPrimitives.CsluCore` / `AcornPrimitives.CsluProposer` (`f5cc59e7`); in Phase-0 `OR-3`, `0.05`, `0.15`, `0.50`, and `512` also parameterize transition-shift and gate thresholds | N/A (Class A; cross-role `OR-3` reuses flagged below for Band-1 Lens 2 audit) |
| *bonferroniThreshold* (`sqrt(2 ln N)`, `2 ln N`), *lnWide64*, `defaultNormMin`, `defaultTieWindow`, `defaultTdClip`, `defaultWeightBound`, `NOACT_WAYS = 4` | `sqrt(2 ln N)`, `2 ln N`, `2^-126`, `1e-6`, `256`, `512`, `4` | **Class A / Arch** | Closed-form Bonferroni threshold, verbatim `Acorn.Portable.ln` / `Acorn.R2A2Cap` / `Acorn.Cslu` primitives, and fixed cache associativity | N/A (Class A / fixed cache ways) |
| **Class-C / `alphabet.size() <= A` / *option.hpp*** | **`0` / `0` / `0`** | — | Strictly absent & audited across all `37` frozen Campaign 6 files | — |

**Summary & Band-1 Lens 2 Audit Note:** `3 <= 4` Class-B constants total (`2 <= 2` `OR-2`, `1 <= 2` `OR-3`, **`0` new Class-B constants added in Campaign 6**), `0` Class-C. This dossier PR touches zero runtime/learner/agent code (`packages/` or `lean/`). When downstream Band-1 Lean 4 PRs (`#18`, `#15`, `#464`) introduce these mechanisms into executing Lean modules, every constant—including fixed architectural capacities (`C_MAX = 512`, `P_PAIR = 128`, `ALLOC_CAP = 4,096`, `N_STATES = 4,096`, `K_PLAN = 16`, `NOACT_WAYS = 4`) and any cross-role reuse of `main` numerical values (`0.05`, `0.15`, `0.50`, `512`) inside `OR-3` transition/gate rules—remains subject to independent fresh-session Referee Lens 2 provenance verification ([docs/referee-prompt.md](../../../referee-prompt.md)).

---

## 5. Exact Memory, Work Bounds & Checkpoint Layout

- **Fixed Memory Footprint (compile-time constant independent of `T`):** *CsluAgent* (`~64 KiB`) + *CsluOr2Agent* (`~9.6–20.6 MiB`) + *CsluOr2Or3Agent* (`~6.0–12.0 MiB`; *graphDetHit*, *graphDetSeen*, and *diagNodeEvictions* add `+24` bytes total, reusing existing unsigned 8-bit *edgeHasNext*). Measured worst **`RSS_100 / RSS_25 = 1.009332`** across all `1,620` confirmatory tasks.
- **Per-Step Time Complexity:** `O(len(obs.tokens) * (actCount + NOACT_WAYS) + K_active * actCount * basisDim + P_PAIR + K_PLAN * IN_DEG * actCount * scalCount)` (plus rare `O(N_STATES)` *resetGraph*). Measured worst median latency across all `1,620` confirmatory tasks: **`0.14425 ms/step`** (`346×` faster than the `50.0 ms/step` cap and `69×` faster than Acorn's `10.0 ms/step` real-time target).
- **ACWP Checkpoint Layout:** Flat deterministic binary serialization matching `AcornPrimitives.CsluCodec` order with fixed byte length independent of `T`, appending `(evtO, evtE, evtGen, prevPolicyPi, ctrl.evalEvt, ctrl.evtL, ctrl.actEvtCtrl, graphDetHit, graphDetSeen, diagNodeEvictions)` and the `4`-way `na{Tag,Gen,Pred,Lru}` tables in exact IEEE-754 `Binary32.bits` / `Binary64.bits` encoding.

---

## 6. Band-1 Lean 4 Proof Obligations (For Promotion Into `rbeauchamp/acorn`)

1. **`AcornPrimitives.CsluProposer` (`proposerRefreshScoresCosted`, `computeMaxLinCosted`, and `Acorn.Cslu.insertTopKCosted`) Consistent `Binary64` *sLin* & Centered *gtTieBucketHalf* + `OR-2` ([#18](https://github.com/rbeauchamp/acorn/issues/18) — CLEARED, READY NOW):**
   - Prove centered *gtTieBucketHalf* (with optional deterministic channel-index tie-breaking `cIdx < curIdx` for Band-1 displacement-order stability) yields a total preorder on `Binary32` (and strict total order on `(Binary32, Nat)` pairs with distinct `Nat` channel indices (or on projected `(Int, Nat)` keys) with index tie-breaking), and that in `computeMaxLinCosted` / `proposerRefreshScoresCosted` (floor `defaultMaxLinFloor64` = `0.01`), for finite nonnegative *linScores64* whenever `defaultMaxLinFloor64 <= linScores64[j]` (zero flags) at `j = argmax_j linScores64[j]`, `sLin[j] = linScores64[j] / maxLin == 1.0` (`max_j sLin == 1.0`, finite, zero flags).
   - Prove `OnceOnlyNoReplay`, `PolyWorkAgent`, compile-time array bounds (`C_MAX = 512`, `P_PAIR = 128`, `ALLOC_CAP = 4,096`), non-zero division guards, `flags == 0`, and 64-bit per-field bijective relabeling invariance.
2. **Hardened `OR-3` Family `A-v5+` E-Detector & Transition-Shift Core ([#15](https://github.com/rbeauchamp/acorn/issues/15) — CLEARED, READY NOW):**
   - Prove the `Binary64` pre-narrow natural logarithm (*lnWide64*) domain guard (finite `Binary64` `x` satisfying `S1_MIN64 < x`, such as `(S1_MIN64, 1.0]` for probabilities) implies finite `Binary64` output with `0` FP exceptions matching `Acorn.Portable.ln`'s pre-narrow body.
   - Prove in the exact real-valued mathematical model (exact real arithmetic and exact real natural logarithm) that `sum_a prevPolicyPi[a] = 1` over legal actions (`nLegal > 0`), `sum_a q_tilt(a) = 1`, and hence under action-blind *H\_0*, `E[exp(g_evt) | H_0, H_t, C_t = 1] = 1` and `E[g_evt] = -KL(pi_t || q_tilt) <= 0`, paired with a finite-word `Binary64` and polynomial *lnWide64* rounding-error correspondence obligation bounding the deviation of the executing `Binary64` implementation from the exact real-valued model.
   - Prove `edgeHasNext[ei] ∈ {0, 1, 2}` state-transition monotonicity (`edgeHasNext == 2` only after an observed match, resetting to `1` with `edgeDetProb = 0.15` on decay `< 0.50`), *resetGraph* restores all generation invariants (`nodeGen < graphGen`, `graphDetHit = 1.0`, `graphDetSeen = 0`), `OnceOnlyNoReplay`, `PolyWorkAgent`, `flags == 0`, and 64-bit relabeling invariance.
3. **Separate Open Research Track:** Domain-free `Suite A` spatial reach / high-dim factored option discovery (*O*\_novel\_c6b) remains outside the cleared `#18`/`#15` core scope and requires a fresh `ADR-0011` §3-compliant mechanism with active out-of-family validation.
