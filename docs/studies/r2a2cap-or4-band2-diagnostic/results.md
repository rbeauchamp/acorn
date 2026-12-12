# Band-2 comparative diagnostic results for self-scaling R2-A2-Cap and acorn-agent v2

## Plain-English overview

Return to that same quiet desert proving ground with the same two experimental rovers after a major surgical repair to the newer controller—still far outside the sealed competition arenas, and still asking the practical question that mathematical proofs alone cannot settle: when rewards flip without warning, distractions swirl through a hallway, and fifty worlds cycle past across a million unbroken steps, does the repaired learning controller now stay quick on its feet? That two-part balance sits at the center of [Acorn's mission](../../../MISSION.md) and Rich Sutton's *Big World Hypothesis*, *one continuous experience stream*, *Options and Knowledge* architecture, and *Alberta Plan for Artificial Intelligence Research*. Formal proofs establish that an agent is **built right**; pre-registered diagnostic tracks outside the repository check early whether its learning rules make it the **right agent** before anyone spends months wiring subsystems together or writing million-step formal proofs around a flawed mechanism.

All **500 pre-registered runs**—five learners across five continual-learning courses on twenty brand-new, never-before-used seeds, totaling nearly 190 million unbroken steps—completed cleanly with zero crashes, zero timeouts, and zero protocol errors. Adding automatic self-scaling and shielding quiet connections from unwarranted step-size decay cost barely a tenth of a megabyte of memory: the repaired continual learner still ran swiftly inside a flat four-megabyte memory envelope across a full million steps with zero memory growth. Across the five courses, the diagnostic delivered a decisive, clear-cut outcome:

1. **The repaired continual learner cleared the primary adaptability gate across all twenty seeds and lifted the hard integration hold:** On the shorter hundred-thousand-step changing-choice course where the earlier version had stalled and lost fifteen of twenty seeds, the repaired self-scaling learner jumped nearly threefold, sweeping every rival twenty to zero—earning more than two and a half times the reward of the second-generation prototype while actually speeding up and growing more adaptable over the course of the run rather than slowing down. It also raised its margin on hallway traversal and the million-step fifty-world revisiting course, sweeping every rival twenty to zero across all twenty seeds while earning nearly five times the reward of the second-generation prototype and almost double the frozen original baseline.

2. **Expected structural limits stayed honest and unchanged—short-term memory, spatial perception, and multi-step planning remain essential:** Because the repaired continual learner has no recurrent memory, it again fell back to exact fifty-fifty guessing whenever a hallway clue disappeared several steps before a turn—confirming zero data leakage and confirming that genuine short-term memory is still needed beside it. Likewise, neither active prototype nor the frozen original baseline reliably solved repeated spatial reach goals in the large grid world (recording only a handful of stray accidental hits across hundreds of attempts), and every learning agent still fared far worse than random moves in the shifting two-hallway landmark rooms—where the repaired learner actually scored slightly fewer accidental completions than before, showing plainly that fast step-size adaptation cannot substitute for options or planning.

3. **The unchanged second-generation prototype replicated its prior baseline profile cleanly on the fresh seeds:** Across all twenty brand-new seeds, the second-generation prototype again missed its early-learning floor on eighteen of twenty changing-choice seeds, guessed at random after vanished hallway clues despite its spread of memory decay rates, stumbled badly in the shifting landmark rooms, and lost adaptability across the million-step revisiting course—leaving every one of its five learning gates open and keeping independent short-term memory research active.

Under the pre-registered rules, clearing the primary adaptability gate while sweeping the second-generation prototype on the changing-choice course directly grounds integrating the repaired continual learner into the full agent architecture, while keeping short-term memory research open in parallel. True to Acorn's discipline, however, these diagnostic numbers carry zero formal acceptance standing and trigger zero immediate code edits: first comes a pre-bundled, tightly capped causal autopsy strictly outside the repository on separate fresh seeds to isolate which specific parts of the repair drove the gains—without promoting any swept or tuned settings back into the codebase—before any formally proved integration begins.

---

**Study identity and evidentiary standing:**

- **Protocol:** [protocol.md](protocol.md) (`Protocol revision 1`, immutable after pre-registration).
- **Manifest:** [study-manifest.json](study-manifest.json) (`status: "completed"`, `band: "band2_diagnostic"`, `acceptance_standing: "none"`, `owner_run_authorization: "delegated_overnight_2026-12-11"` via [issue #19 delegated overnight authorization](https://github.com/rbeauchamp/acorn/issues/19#issuecomment-7647315805)).
- **Seed list:** [seeds.txt](seeds.txt) (`20` brand-new deterministic SHA-256-derived seeds strictly disjoint from all `80` seeds across the four prior studies; zero redraws, zero exclusions).
- **Raw archive manifest:** [raw-manifest.sha256](raw-manifest.sha256) (`2,002` unedited raw observation files; SHA-256 `87a50a8c7b39ed34c316e4611c755166a720e3bfdeba1d565d4e24f0b1a37da1`).
- **Immutable evaluated commit:** `692dd2aa4084062199c637b54edb64b71843e839` (landing PR [#601](https://github.com/rbeauchamp/acorn/pull/601); verified byte-identical `lean/`, `packages/`, and `scripts/` to registering commit `3dfb86fda86938b5c0fd92603d04f5b5d9dad570`, PR [#602](https://github.com/rbeauchamp/acorn/pull/602)).
- **Matrix A (*r2a2cap*, OR-4) primary verdict:** **`OR4-PLASTICITY-CLEARED`** (Rules 1–5 all **PASSED**; secondary flags: `EXPECTED-MEMORY-ABSENT`, `FALSIFIED-ENCODER`, `FALSIFIED-MULTI-STEP-CONTROL`).
- **Matrix B (post-#566 *v2*) primary verdict:** **`FALSIFIED-PLASTICITY`** (triggered verdicts in causal order: `FALSIFIED-PLASTICITY`, `FALSIFIED-MEMORY`, `FALSIFIED-ENCODER`, `FALSIFIED-OPTIONS-PLANNING`, `FALSIFIED-CAPACITY-EXPLORATION`; runtime/RSS check: **PASSED**).
- **Joint comparative disposition:** **`Rule 2 (Direct integration grounding, autopsy-gated)`**; **`OR-1 (#17) remains unparked for off-repo Phase-0 exploration`**.

## Pre-registered triage verdicts and joint disposition

### Matrix A — Primary candidate subject (*r2a2cap*, OR-4)

Matrix A evaluates seven strictly total, mutually exclusive rules top-to-bottom (`(1) FALSIFIED-RUNTIME` → `(2) UNEXPECTED-MEMORY-LEAK-AUDIT` → `(3) FALSIFIED-OR4-PLASTICITY` → `(4) FALSIFIED-FEEDFORWARD-CORRIDOR` → `(5) FALSIFIED-CAPACITY-EXPLORATION` → `(6) ALL-SUITE-DIAGNOSTIC-CLEARED` → `(7) OR4-PLASTICITY-CLEARED`), while recording every triggered predicate and secondary diagnostic/structural-control flag verbatim.

| Precedence & rule (*r2a2cap*) | Verdict / flag | Status | Observed values vs. pre-registered threshold | Implicated *r2a2cap* subsystem | Triage disposition |
|---:|---|---|---|---|---|
| 1 | `FALSIFIED-RUNTIME` | **PASSED** | Max median latency `1.24 ms/step <= 50 ms/step` (range `0.19`–`1.24 ms/step`); B4 median `RSS_100 / RSS_25 = 1.0000 <= 2.0` (`4.17 MiB` flat across all 20 seeds, max ratio `1.0000`); `M_r2a2cap = 0`, all `M_c = 0` | `AcornPrimitives.R2A2Cap` runtime & wire transport | Self-scaling arrays preserved flat `~4.1`–`4.4 MiB` RSS and fast step throughput |
| 2 | `UNEXPECTED-MEMORY-LEAK-AUDIT` | **PASSED** | B2 median `acc_J = 0.4786 < 0.60` (turn-only `0.5010`, flat across `D = 4/8/12`: `0.4698` / `0.4863` / `0.4874`) | Wire driver / B2 stream generator | Zero cue leakage; structurally feedforward control confirmed |
| 3 | `FALSIFIED-OR4-PLASTICITY` | **PASSED** | **All five B1 clauses passed decisively:** mean B1 *R*_cum `64,957.30` (`0.6496`/step) swept `uniform-random` (`20–0`, `+48,708.75`), `constant-action` (`20–0`, `+48,716.50`), frozen *v0* (`20–0`, `+46,409.50`), and post-#566 *v2* (**`20–0`**, `+40,749.90`, 95% CI `[+39,654.69, +41,878.84]`, `L_v2 = 0 < 15`); `ρ_plast = 1.5828 >= 0.70` (`20/20` defined); `τ_half = 664.5 < 3,500` | Self-scaling `AcornPrimitives.R2A2Cap` (PR [#601](https://github.com/rbeauchamp/acorn/pull/601)) | Reversed prior `5–15` B1 loss into `20–0` sweep (`2.68×` *v2*); hard hold lifted |
| 4 | `FALSIFIED-FEEDFORWARD-CORRIDOR` | **PASSED** | B2 *R*_cum `10,564.63` cleared `uniform-random` (`20–0`, `+11,002.82`), `constant-action` (`20–0`, `+11,065.26`), *v0* (`20–0`, `+2,535.54`), and post-#566 *v2* (`20–0`, `+5,867.42`); `τ_half = 250.0`, `ρ_plast = 1.1236` (`20/20`) | 1-step SARSA corridor traversal under distractors | Dominant corridor-progress learner (`10,564.63`, `2.25×` *v2*, `1.32×` *v0*, near memoryless ceiling) |
| 5 | `FALSIFIED-CAPACITY-EXPLORATION` | **PASSED** | B4 full-stream *R*_cum `434,914.50` (`0.4349`/step) swept `uniform-random` (`20–0`, `+421,079.55`), `constant-action` (`20–0`), *v0* (`20–0`, `+208,718.25`), and *v2* (`20–0`, `+343,460.40`); Visit 3 beat `uniform-random` (`20–0`, `+104,606.90`); `ρ_plast = 0.9910 >= 0.70` (`20/20`); `τ_half = 331.5 < 3,500` | Sparse bank + self-scaling capped step sizes + G&T over `50`-regime revisits | Dominant million-step learner (`4.76×` *v2*, `1.92×` *v0*, `τ_half = 331.5`, flat Visits 0–3 near ceiling) |
| 6 | `ALL-SUITE-DIAGNOSTIC-CLEARED` | **NOT MET** | Rules (1)–(5) passed, but secondary flags `FALSIFIED-ENCODER` (Suite A) and `FALSIFIED-MULTI-STEP-CONTROL` (B3) both triggered | High-token hashed encoder (Suite A) & zero options/planning (B3) | Partitioned cleanly into Rule 7 (`OR4-PLASTICITY-CLEARED`) |
| 7 | `OR4-PLASTICITY-CLEARED` | **ASSIGNED (PRIMARY)** | Rules (1)–(5) all **PASSED** and secondary flags `FALSIFIED-ENCODER` and `FALSIFIED-MULTI-STEP-CONTROL` triggered (with `EXPECTED-MEMORY-ABSENT` recorded) | Core OR-4 continual plasticity, B2 corridor progress, and B4 million-step retention | Directly grounds `#19` → `#464` integration under **Joint Rule 2** (subject to pre-bundled `hard-to-vary` causal autopsy) |
| Sec. 1 | `EXPECTED-MEMORY-ABSENT` | **RECORDED (structural control)** | Rules (1)–(2) passed and B2 median `acc_J = 0.4786 < 0.60` (descriptive `acc_J(12) = 0.4874`) | Explicit feedforward boundary (zero recurrent RTU state) | Confirms empirically that **OR-1** ([#17](https://github.com/rbeauchamp/acorn/issues/17)) recurrent latching remains mandatory beside `R2A2Cap` |
| Sec. 2 | `FALSIFIED-ENCODER` | **TRIGGERED (secondary)** | Suite A primary reach *I*: `W = 0 < 15` vs. `uniform-random` (`0/2/18`), `constant-action` (`0/0/20`), *v0* (`0/0/20`), and *v2* (`0/1/19`); only `2` early accidental reach hits across `160` attempts (`mean reach_I = -263.55`). Secondary total reward rose to `31.15` (`19–0–1` vs. *v2* `20.10`, `16–2–2` vs. random `23.85`, `13–4–3` vs. *v0* `29.15`) but carries no verdict weight | Fixed `32`-bucket hashed token projection (`encodeObsCosted`) | High-token spatial representation remains open under **OR-2** ([#18](https://github.com/rbeauchamp/acorn/issues/18)) |
| Sec. 3 | `FALSIFIED-MULTI-STEP-CONTROL` | **TRIGGERED (secondary)** | B3: `10.00` lost **`0–20`** to `uniform-random` (`237.80`, `W = 0 < 15`), **`2–18`** to *v0* (`30.25`, `L_v0 = 18 >= 15`), and **`1–17–2`** to *v2* (`19.30`); `τ_half = 25,000.0 >= 17,500`; `ρ_plast = undefined` (`0/20`) | Explicit structural boundary (zero options / planning + 1-step SARSA) | Multi-step landmark navigation remains open under **OR-2** ([#18](https://github.com/rbeauchamp/acorn/issues/18)) and **OR-3** ([#15](https://github.com/rbeauchamp/acorn/issues/15)) |

### Matrix B — Co-primary subject (post-#566 *v2*, exact comparability to baseline study)

Matrix B applies the exact six-predicate causal-order matrix of [v2-baseline-diagnostic](../v2-baseline-diagnostic/protocol.md#falsification-to-or-triage-decision-matrix) and [r2a2cap-v2-band2-diagnostic](../r2a2cap-v2-band2-diagnostic/protocol.md#matrix-b--co-primary-subject-post-566-v2-exact-comparability-to-baseline-study) with zero goalpost movement. Because `packages/acorn-agent-v2/` had zero executing code changes since `8150a532`, Matrix B also serves as an apples-to-apples fresh-seed control replication.

| Causal order | Verdict row | Status | Observed trigger values vs. pre-registered threshold | Control replication check |
|---:|---|---|---|---|
| 1 | `FALSIFIED-RUNTIME` | **PASSED** | Max *v2* median latency `1.63 ms/step <= 50 ms/step` (`0.39`–`1.63 ms/step`); B4 median `RSS_100 / RSS_25 = 1.0000 <= 2.0` (`4.09 MiB` flat); `M_v2 = 0`, all `M_c = 0` | Replicated flat `~4.1 MiB` RSS and fast step throughput cleanly |
| 2 | `FALSIFIED-PLASTICITY` | **TRIGGERED (PRIMARY)** | B1: `ρ_plast = undefined` (`2/20` seeds reached `δ_B1 = 0.05`; mean early excess `+0.04092`, late `+0.09412`). Cleared experience-free baselines (`20–0`, mean `24,207.40`) and `τ_half = 724.0 < 3,500`, yet trailed self-scaling *r2a2cap* `0–20` by `−40,749.90` | Replicated prior B1 profile (`24,207` vs. `23,774`, `τ_half = 724` vs. `747`, `2/20` vs. `3/20` defined) |
| 3 | `FALSIFIED-MEMORY` | **TRIGGERED (secondary)** | B2: median `acc_J = 0.4509 < 0.60`; median `acc_J(12) = 0.4383 < 0.55` (`D = 4/8/12`: `0.4592` / `0.4485` / `0.4383`); turn-only accuracy `0.5005` (exact chance). Cleared baselines on corridor reward (`20–0`, `4,697.21`), `ρ_plast = 1.0030` (`18/20`), yet lost `0–20` to *v0* and `0–20` to *r2a2cap* | Replicated exact chance delayed-cue memory (`turn_acc = 0.5005` vs. `0.4995`), keeping **OR-1** (`#17`) unparked |
| 4 | `FALSIFIED-ENCODER` | **TRIGGERED (secondary)** | Suite A: `1` accidental late reach hit (`row #4`, `reach_I = +2,999`, `W = 1 < 15` vs. *v0* and `constant-action`, `0/1/19` vs. `uniform-random`); secondary total reward `20.10` vs. random `23.85` (`4/12/4`) and *v0* `29.15` (`2/17/1`) | Replicated unchanged `16`-bucket hashed encoder failure |
| 5 | `FALSIFIED-OPTIONS-PLANNING` | **TRIGGERED (secondary)** | B3: `19.30` lost **`0–20`** to `uniform-random` (`237.80`, `W = 0 < 15`) and `7–13` to *v0* (`30.25`); `τ_half = 25,000.0 >= 17,500`; `ρ_plast = undefined` (`0/20`) | Replicated B3 multi-step control failure (`19.30` vs. `16.70`, `~12×` worse than random) |
| 6 | `FALSIFIED-CAPACITY-EXPLORATION` | **TRIGGERED (secondary)** | B4: `τ_half = 3,805.0 >= 3,500`; `ρ_plast = 0.6182 < 0.70` (`20/20`, decaying `0.1108 → 0.0961 → 0.0877 → 0.0712`, `Δ_plast = -0.03962`). Cleared `uniform-random` (`20–0` full, `19–1` Visit 3) and `constant-action` (`20–0`), yet lost **`0–20`** to *v0* and **`0–20`** to *r2a2cap* | Replicated decaying B4 profile (`91,454` vs. `95,630`, `τ_half = 3,805` vs. `3,735`, trailing *r2a2cap* by `4.76×`) |

### Joint comparative disposition

- **Integration disposition:** **`Rule 2 (Direct integration grounding, autopsy-gated)`** — Post-PR [#601](https://github.com/rbeauchamp/acorn/pull/601) self-scaling *r2a2cap* passed all five Matrix A primary rules (`OR4-PLASTICITY-CLEARED`) **AND** decisively beat post-#566 *v2* on B1 cumulative reward (**`W = 20, L = 0, T = 0`**, exact Clopper–Pearson 95% CI `[0.831, 1.000]`, mean diff `+40,749.90`, descriptive bootstrap 95% CI `[+39,654.69, +41,878.84]`, median `Δτ_half = -78.0` steps), lifting the Joint Rule 5 hard hold from [r2a2cap-v2-band2-diagnostic/results.md](../r2a2cap-v2-band2-diagnostic/results.md). Per [protocol.md](protocol.md#mandatory-post-run-causal-autopsy-hard-to-vary-empirical-mode-and-adr-0009-decision-2-pre-bundled-scope) and [ADR-0009](../../adr/0009-band-2-autopsy-and-read-only-phase-0-comparators.md) Decision 2, `#19` → `#464` integration authoring stays gated on executing the single pre-bundled `hard-to-vary` (*EMPIRICAL* mode) causal autopsy strictly outside `acorn/` (`<= 120` runs, `<= 2` batches, `<= 4` CPU-hours, fresh SHA-256 seeds disjoint from all `100` tracked study seeds, pre-execution manifest registration and verbatim logging on [#19](https://github.com/rbeauchamp/acorn/issues/19), and governed by ADR-0009 Decision 3's Hard No-Parameter-Promotion Rule as refined into [ADR-0011](../../adr/0011-mechanism-backed-autonomy-and-provenance-budget.md)'s Three-Class Parameter Provenance Taxonomy).
- **OR-1 sequencing disposition:** **`OR-1 (#17) remains unparked for off-repo Phase-0 exploration`** — Matrix A Rules 1–2 and Matrix B `FALSIFIED-RUNTIME` all cleared cleanly, while post-#566 *v2* again tripped `FALSIFIED-MEMORY` on B2 (`acc_J = 0.4509 < 0.60`, `acc_J(12) = 0.4383 < 0.55`, `turn_acc = 0.5005`) and feedforward *r2a2cap* recorded `EXPECTED-MEMORY-ABSENT` (`acc_J = 0.4786`, `turn_acc = 0.5010`). Because neither active prototype possesses working delayed-cue recurrent memory, **OR-1** ([#17](https://github.com/rbeauchamp/acorn/issues/17)) remains unparked for off-repo Phase-0 exploration alongside post-autopsy `#19` → `#464` integration.

### What this study establishes and what it does not establish

- **What it establishes (comparative diagnostic clearance of OR-4 plasticity and control replication):** At immutable commit `692dd2aa4084062199c637b54edb64b71843e839`, post-PR [#601](https://github.com/rbeauchamp/acorn/pull/601) `Acorn.R2A2Cap.r2a2CapWireFactory` executes stably across `10^5`–`10^6` unbroken wire steps inside a flat `4.08`–`4.38 MiB` RSS envelope (`RSS_100 / RSS_25 = 1.0000` on all 20 B4 seeds, `0.19`–`1.24 ms/step`) with zero crashes or protocol violations. Across all `20` fresh seeds, it decisively sweeps **every** comparator `20–0` on B1 (`64,957.30` vs. `24,207.40` *v2* and `18,547.80` *v0*; `τ_half = 664.5`, `ρ_plast = 1.5828` on `20/20` seeds), B2 (`10,564.63` vs. `8,029.09` *v0* and `4,697.21` *v2*; `ρ_plast = 1.1236`), and B4 (`434,914.50` vs. `226,196.25` *v0* and `91,454.10` *v2*; `τ_half = 331.5`, `ρ_plast = 0.9910` across flat Visits 0–3 `[0.4380, 0.4344, 0.4349, 0.4323]`), clearing `OR4-PLASTICITY-CLEARED` and satisfying Joint Rule 2 (`Direct integration grounding, autopsy-gated`). Simultaneously, unchanged post-#566 *v2* and frozen *v0* closely replicated their prior baseline profiles on the fresh `20`-seed draw, while feedforward *r2a2cap* cleanly retained its expected structural boundaries (`EXPECTED-MEMORY-ABSENT` on B2, `FALSIFIED-ENCODER` on Suite A reach *I*, and `FALSIFIED-MULTI-STEP-CONTROL` on B3 with `10.00` vs. `237.80` random).
- **What it does not establish:** This study carries `acceptance_standing: "none"`. It does not alter any Band-1 formal proof, does not weaken `policy: forbid` for tests-as-evidence in `.no-mistakes.yaml`, does not change [prior-art review](../../prior-art-review.md#current-default-qualification), and does not touch `docs/pareto-frontier.json` Stage-2 cells (all Band-3 Stage-2 cells remain `UNKNOWN`). Because PR [#601](https://github.com/rbeauchamp/acorn/pull/601) bundled active-only H1f overshoot guarding together with unified Max-EMA + Itô `0.5` + active-gated RewNorm + per-unit SpNorm self-scaling, this study alone does not separate their individual causal contributions—that isolation belongs to the mandatory pre-bundled `hard-to-vary` (*EMPIRICAL* mode) single-mechanism causal autopsy under [ADR-0009](../../adr/0009-band-2-autopsy-and-read-only-phase-0-comparators.md) Decision 2 before opening `#19` → `#464` integration code, and under Decision 3 (as refined into [ADR-0011](../../adr/0011-mechanism-backed-autonomy-and-provenance-budget.md)'s Three-Class Parameter Provenance Taxonomy) no swept or retuned hyperparameter, schedule, or width constant from an off-repo autopsy sweep (Class C) may be promoted into `acorn/` without explicit owner confirmation. Because Suite A saw only `7` stray reach-goal achievements across `800` total reach attempts across all five comparators (`2` *r2a2cap*, `1` *v2*, `1` *v0*, `3` `uniform-random`, `0` `constant-action`), Suite A does not establish spatial reach transfer.

## Suite-level results

### Arm-level performance across all five suites

Every arm completed `20` of `20` pre-registered seeds (`M = 0`, `0` derived-check violations, `189,324,700` total unbroken wire steps). Suite A steps vary per seed because achieved goals end attempts early (maximum `136,000` steps); Suite B horizons are exact (`100,000`, `200,000`, `500,000`, and `1,000,000` steps).

| Suite | Comparator | Valid / 20 | Mean cumulative reward | Median cumulative reward | Range [min, max] | Mean reward/step | Suite-specific diagnostic summary |
|---|---|---:|---:|---:|---|---:|---|
| Suite A (GridWorld) | *r2a2cap* | 20/20 (M=0) | 31.15 | 30.50 | [18.00, 41.00] | 0.000547 | reach *I* = -263.55 (med 0.00); reach = 0.10, collect/craft = 23.05, survive = 8.00; mean steps = 67,755.5 |
| Suite A (GridWorld) | *v2* | 20/20 (M=0) | 20.10 | 20.50 | [8.00, 40.00] | 0.000271 | reach *I* = 149.95 (med 0.00); reach = 0.05, collect/craft = 12.05, survive = 8.00; mean steps = 99,833.6 |
| Suite A (GridWorld) | *v0* | 20/20 (M=0) | 29.15 | 28.50 | [19.00, 40.00] | 0.000455 | reach *I* = -142.15 (med 0.00); reach = 0.05, collect/craft = 21.10, survive = 8.00; mean steps = 73,620.1 |
| Suite A (GridWorld) | `uniform-random` | 20/20 (M=0) | 23.85 | 24.00 | [9.00, 40.00] | 0.000317 | reach *I* = 255.40 (med 0.00); reach = 0.15, collect/craft = 15.70, survive = 8.00; mean steps = 89,025.9 |
| Suite A (GridWorld) | `constant-action` | 20/20 (M=0) | 8.00 | 8.00 | [8.00, 8.00] | 0.000059 | reach *I* = 0.00 (med 0.00); reach = 0.00, collect/craft = 0.00, survive = 8.00; mean steps = 136,000.0 |
| B1 (Bandit, 100k) | *r2a2cap* | 20/20 (M=0) | 64,957.30 | 64,775.00 | [61,365.00, 69,422.00] | 0.649573 | early excess +0.33231, late +0.52838; `τ_half` = 664.5; `ρ_plast` = 1.5828 (20/20) |
| B1 (Bandit, 100k) | *v2* | 20/20 (M=0) | 24,207.40 | 24,046.50 | [22,875.00, 26,058.00] | 0.242074 | early excess +0.04092, late +0.09412; `τ_half` = 724.0; `ρ_plast` = undefined (no early learning) (2/20) |
| B1 (Bandit, 100k) | *v0* | 20/20 (M=0) | 18,547.80 | 18,354.00 | [17,519.00, 20,256.00] | 0.185478 | early excess +0.00881, late +0.03157; `τ_half` = 5,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B1 (Bandit, 100k) | `uniform-random` | 20/20 (M=0) | 16,248.55 | 16,238.00 | [16,064.00, 16,375.00] | 0.162486 | early excess +0.00000, late +0.00000; `τ_half` = 5,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B1 (Bandit, 100k) | `constant-action` | 20/20 (M=0) | 16,240.80 | 16,217.50 | [15,997.00, 16,595.00] | 0.162408 | early excess -0.00055, late +0.00044; `τ_half` = 5,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B2 (Delayed-Cue, 200k) | *r2a2cap* | 20/20 (M=0) | 10,564.63 | 10,600.33 | [10,252.00, 10,796.70] | 0.052823 | med acc_J = 0.4786 (turn 0.5010; D=4/8/12: 0.4698/0.4863/0.4874); `τ_half` = 250.0; `ρ_plast` = 1.1236 (20/20) |
| B2 (Delayed-Cue, 200k) | *v2* | 20/20 (M=0) | 4,697.21 | 4,867.34 | [1,617.48, 6,486.56] | 0.023486 | med acc_J = 0.4509 (turn 0.5005; D=4/8/12: 0.4592/0.4485/0.4383); `τ_half` = 250.0; `ρ_plast` = 1.0030 (18/20) |
| B2 (Delayed-Cue, 200k) | *v0* | 20/20 (M=0) | 8,029.09 | 8,124.77 | [7,170.94, 9,041.18] | 0.040145 | med acc_J = 0.4533 (turn 0.5005; D=4/8/12: 0.4507/0.4563/0.4630); `τ_half` = 250.0; `ρ_plast` = 1.2244 (20/20) |
| B2 (Delayed-Cue, 200k) | `uniform-random` | 20/20 (M=0) | -438.19 | -431.23 | [-488.82, -370.98] | -0.002191 | med acc_J = 0.2504 (turn 0.4990; D=4/8/12: 0.2480/0.2500/0.2538); `τ_half` = 50,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B2 (Delayed-Cue, 200k) | `constant-action` | 20/20 (M=0) | -500.63 | -496.48 | [-553.48, -412.48] | -0.002503 | med acc_J = 0.5009 (turn 0.5009; D=4/8/12: 0.4972/0.5051/0.5007); `τ_half` = 50,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B3 (Corridor, 500k) | *r2a2cap* | 20/20 (M=0) | 10.00 | 10.00 | [4.00, 18.00] | 0.000020 | early excess -0.00045, late -0.00046; `τ_half` = 25,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B3 (Corridor, 500k) | *v2* | 20/20 (M=0) | 19.30 | 18.00 | [5.00, 41.00] | 0.000039 | early excess -0.00044, late -0.00043; `τ_half` = 25,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B3 (Corridor, 500k) | *v0* | 20/20 (M=0) | 30.25 | 30.50 | [9.00, 59.00] | 0.000060 | early excess -0.00039, late -0.00041; `τ_half` = 25,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B3 (Corridor, 500k) | `uniform-random` | 20/20 (M=0) | 237.80 | 238.00 | [217.00, 260.00] | 0.000476 | early excess +0.00000, late +0.00000; `τ_half` = 25,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B3 (Corridor, 500k) | `constant-action` | 20/20 (M=0) | 0.00 | 0.00 | [0.00, 0.00] | 0.000000 | early excess -0.00048, late -0.00047; `τ_half` = 25,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B4 (Revisiting, 1M) | *r2a2cap* | 20/20 (M=0) | 434,914.50 | 435,096.50 | [421,437.00, 446,611.00] | 0.434914 | visits r/step [0.43801, 0.43442, 0.43492, 0.43230]; `τ_half` = 331.5; `ρ_plast` = 0.9910 (20/20) |
| B4 (Revisiting, 1M) | *v2* | 20/20 (M=0) | 91,454.10 | 88,913.50 | [52,384.00, 122,310.00] | 0.091454 | visits r/step [0.11079, 0.09608, 0.08770, 0.07124]; `τ_half` = 3,805.0; `ρ_plast` = 0.6182 (20/20) |
| B4 (Revisiting, 1M) | *v0* | 20/20 (M=0) | 226,196.25 | 231,599.50 | [122,663.00, 286,632.00] | 0.226196 | visits r/step [0.22623, 0.22103, 0.22281, 0.23472]; `τ_half` = 1,482.5; `ρ_plast` = 1.0938 (20/20) |
| B4 (Revisiting, 1M) | `uniform-random` | 20/20 (M=0) | 13,834.95 | 13,850.50 | [13,591.00, 14,031.00] | 0.013835 | visits r/step [0.01381, 0.01385, 0.01381, 0.01388]; `τ_half` = 5,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B4 (Revisiting, 1M) | `constant-action` | 20/20 (M=0) | 0.00 | 0.00 | [0.00, 0.00] | 0.000000 | visits r/step [0.00000, 0.00000, 0.00000, 0.00000]; `τ_half` = 5,000.0; `ρ_plast` = undefined (no early learning) (0/20) |

### Paired comparisons — primary candidate (*r2a2cap* minus comparator, 20 paired seeds)

Win counts (*W*), losses (*L*), ties (*T*), and missing pairs (*M*) are exact across the 20 paired seeds. Exact Clopper–Pearson 95% intervals (`[lower(W), upper(W+M)]`, rounded conservatively outward to 3 decimal places per [protocol.md](protocol.md#pre-registered-metrics-and-statistical-uncertainty)) give finite-sample uncertainty on the population win fraction. Mean paired differences and `τ_half` median differences carry descriptive 10,000-resample percentile bootstrap 95% CIs (`SHA-256("acorn/r2a2cap-or4-band2-diagnostic/r1/bootstrap")`, never exact bounds).

| Suite & metric | Comparator | W / L / T / M | Exact Clopper–Pearson 95% CI | Mean diff *D* (*r2a2cap* − comp) | Descriptive bootstrap 95% CI | Median `Δτ_half` [95% CI] |
|---|---|---|---:|---:|---|---|
| Suite A: reach *I* (primary) | *v2* | 0 / 1 / 19 / 0 | [0.000, 0.169] | -413.50 | [-863.35, +0.00] | — |
| Suite A: reach *I* (primary) | *v0* | 0 / 0 / 20 / 0 | [0.000, 0.169] | -121.40 | [-532.45, +297.35] | — |
| Suite A: reach *I* (primary) | `uniform-random` | 0 / 2 / 18 / 0 | [0.000, 0.169] | -518.95 | [-1,013.55, -110.10] | — |
| Suite A: reach *I* (primary) | `constant-action` | 0 / 0 / 20 / 0 | [0.000, 0.169] | -263.55 | [-661.55, +0.00] | — |
| Suite A: total reward (secondary) | *v2* | 19 / 0 / 1 / 0 | [0.751, 0.999] | +11.05 | [+8.00, +14.25] | — |
| Suite A: total reward (secondary) | *v0* | 13 / 4 / 3 / 0 | [0.407, 0.847] | +2.00 | [-0.40, +4.15] | — |
| Suite A: total reward (secondary) | `uniform-random` | 16 / 2 / 2 / 0 | [0.563, 0.943] | +7.30 | [+4.25, +10.25] | — |
| Suite A: total reward (secondary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +23.15 | [+20.20, +26.10] | — |
| B1: total reward (primary) | *v2* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +40,749.90 | [+39,654.69, +41,878.84] | -78.0 [-266.5, +22.0] |
| B1: total reward (primary) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +46,409.50 | [+45,471.61, +47,398.14] | -4,313.5 [-4,370.5, -4,258.0] |
| B1: total reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +48,708.75 | [+47,754.24, +49,681.42] | -4,335.5 [-4,384.5, -4,312.5] |
| B1: total reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +48,716.50 | [+47,726.47, +49,736.07] | -4,335.5 [-4,384.5, -4,312.5] |
| B2: total reward (primary) | *v2* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +5,867.42 | [+5,339.13, +6,449.09] | +0.0 [+0.0, +0.0] |
| B2: total reward (primary) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +2,535.54 | [+2,263.80, +2,806.06] | +0.0 [+0.0, +0.0] |
| B2: total reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +11,002.82 | [+10,920.75, +11,080.89] | -49,750.0 [-49,750.0, -49,750.0] |
| B2: total reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +11,065.26 | [+10,987.05, +11,141.51] | -49,750.0 [-49,750.0, -49,750.0] |
| B3: total reward (primary) | *v2* | 1 / 17 / 2 / 0 | [0.001, 0.249] | -9.30 | [-13.35, -5.55] | +0.0 [+0.0, +0.0] |
| B3: total reward (primary) | *v0* | 2 / 18 / 0 / 0 | [0.012, 0.317] | -20.25 | [-26.65, -13.85] | +0.0 [+0.0, +0.0] |
| B3: total reward (primary) | `uniform-random` | 0 / 20 / 0 / 0 | [0.000, 0.169] | -227.80 | [-233.35, -222.25] | +0.0 [+0.0, +0.0] |
| B3: total reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +10.00 | [+8.60, +11.50] | +0.0 [+0.0, +0.0] |
| B4: full-stream reward (primary) | *v2* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +343,460.40 | [+335,268.53, +352,320.32] | -3,493.5 [-4,607.5, -3,067.5] |
| B4: full-stream reward (primary) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +208,718.25 | [+193,034.16, +226,078.71] | -1,143.5 [-1,325.5, -920.0] |
| B4: full-stream reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +421,079.55 | [+418,732.89, +423,306.74] | -4,668.5 [-4,676.5, -4,645.0] |
| B4: full-stream reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +434,914.50 | [+432,514.46, +437,144.29] | -4,668.5 [-4,676.5, -4,645.0] |
| B4: Visit 3 reward (primary gate) | *v2* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +90,265.40 | [+87,427.88, +93,105.87] | — |
| B4: Visit 3 reward (primary gate) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +49,396.00 | [+40,605.51, +59,105.04] | — |
| B4: Visit 3 reward (primary gate) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +104,606.90 | [+103,697.42, +105,478.97] | — |
| B4: Visit 3 reward (primary gate) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +108,075.80 | [+107,173.33, +108,932.20] | — |

### Paired comparisons — co-primary post-#566 *v2* (*v2* minus comparator, 20 paired seeds)

Win counts (*W*), losses (*L*), ties (*T*), and missing pairs (*M*) are exact across the 20 paired seeds. Exact Clopper–Pearson 95% intervals (`[lower(W), upper(W+M)]`, rounded conservatively outward to 3 decimal places per [protocol.md](protocol.md#pre-registered-metrics-and-statistical-uncertainty)) give finite-sample uncertainty on the population win fraction. Mean paired differences and `τ_half` median differences carry descriptive 10,000-resample percentile bootstrap 95% CIs (`SHA-256("acorn/r2a2cap-or4-band2-diagnostic/r1/bootstrap")`, never exact bounds).

| Suite & metric | Comparator | W / L / T / M | Exact Clopper–Pearson 95% CI | Mean diff *D* (*v2* − comp) | Descriptive bootstrap 95% CI | Median `Δτ_half` [95% CI] |
|---|---|---|---:|---:|---|---|
| Suite A: reach *I* (primary) | *v0* | 1 / 0 / 19 / 0 | [0.001, 0.249] | +292.10 | [+0.00, +734.15] | — |
| Suite A: reach *I* (primary) | `uniform-random` | 0 / 1 / 19 / 0 | [0.000, 0.169] | -105.45 | [-435.90, +119.55] | — |
| Suite A: reach *I* (primary) | `constant-action` | 1 / 0 / 19 / 0 | [0.001, 0.249] | +149.95 | [+0.00, +449.85] | — |
| Suite A: total reward (secondary) | *v0* | 2 / 17 / 1 / 0 | [0.012, 0.317] | -9.05 | [-12.40, -5.75] | — |
| Suite A: total reward (secondary) | `uniform-random` | 4 / 12 / 4 / 0 | [0.057, 0.437] | -3.75 | [-7.25, +0.00] | — |
| Suite A: total reward (secondary) | `constant-action` | 17 / 0 / 3 / 0 | [0.621, 0.968] | +12.10 | [+8.10, +16.45] | — |
| B1: total reward (primary) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +5,659.60 | [+5,223.69, +6,071.31] | -4,163.0 [-4,315.0, -3,792.5] |
| B1: total reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +7,958.85 | [+7,581.39, +8,356.75] | -4,276.0 [-4,356.5, -4,120.5] |
| B1: total reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +7,966.60 | [+7,586.45, +8,360.30] | -4,276.0 [-4,356.5, -4,120.5] |
| B2: total reward (primary) | *v0* | 0 / 20 / 0 / 0 | [0.000, 0.169] | -3,331.88 | [-3,933.59, -2,761.78] | +0.0 [+0.0, +0.0] |
| B2: total reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +5,135.40 | [+4,561.92, +5,663.83] | -49,750.0 [-49,750.0, -49,750.0] |
| B2: total reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +5,197.84 | [+4,617.79, +5,731.53] | -49,750.0 [-49,750.0, -49,750.0] |
| B3: total reward (primary) | *v0* | 7 / 13 / 0 / 0 | [0.153, 0.593] | -10.95 | [-18.10, -3.10] | +0.0 [+0.0, +0.0] |
| B3: total reward (primary) | `uniform-random` | 0 / 20 / 0 / 0 | [0.000, 0.169] | -218.50 | [-224.90, -211.70] | +0.0 [+0.0, +0.0] |
| B3: total reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +19.30 | [+15.30, +23.60] | +0.0 [+0.0, +0.0] |
| B4: full-stream reward (primary) | *v0* | 0 / 20 / 0 / 0 | [0.000, 0.169] | -134,742.15 | [-152,873.88, -114,877.90] | +2,365.5 [+1,713.0, +2,993.5] |
| B4: full-stream reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +77,619.15 | [+69,323.09, +86,011.44] | -1,195.0 [-1,573.0, +0.0] |
| B4: full-stream reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +91,454.10 | [+82,959.36, +99,970.81] | -1,195.0 [-1,573.0, +0.0] |
| B4: Visit 3 reward (primary gate) | *v0* | 1 / 19 / 0 / 0 | [0.001, 0.249] | -40,869.40 | [-49,709.89, -31,469.56] | — |
| B4: Visit 3 reward (primary gate) | `uniform-random` | 19 / 1 / 0 / 0 | [0.751, 0.999] | +14,341.50 | [+11,472.34, +17,129.99] | — |
| B4: Visit 3 reward (primary gate) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +17,810.40 | [+14,889.46, +20,543.73] | — |

### Suite B plasticity, recovery half-life, delayed-cue memory, and revisiting dynamics

Per [protocol.md](protocol.md#pre-registered-metrics-and-statistical-uncertainty), *E*_early and *E*_late measure mean per-step reward excess over paired `uniform-random` in the first and last 25% of regimes (`Δ_plast = E_late − E_early`; `ρ_plast = E_late / E_early` when `E_early >= δ_stream`, else undefined and ordered strictly below finite values in the study-level across-seed median). Censored `τ_half` equals the full regime block length (`5,000` on B1/B4, `50,000` on B2, `25,000` on B3).

| Suite (`δ_stream`, block) | Arm | Mean early excess | Mean late excess | Mean `Δ_plast` [boot 95% CI] | Study med `ρ_plast` (defined/20) | Study med `τ_half` (steps) |
|---|---|---:|---:|---|---|---:|
| B1 (`0.05`, 5k) | *r2a2cap* | +0.33231 | +0.52838 | +0.19607 [+0.17296, +0.22105] | 1.5828 (20/20) | 664.5 |
| B1 (`0.05`, 5k) | *v2* | +0.04092 | +0.09412 | +0.05321 [+0.04667, +0.06005] | undefined (no early learning) (2/20) | 724.0 |
| B1 (`0.05`, 5k) | *v0* | +0.00881 | +0.03157 | +0.02275 [+0.01674, +0.02908] | undefined (no early learning) (0/20) | 5,000.0 |
| B1 (`0.05`, 5k) | `uniform-random` | +0.00000 | +0.00000 | +0.00000 [+0.00000, +0.00000] | undefined (no early learning) (0/20) | 5,000.0 |
| B1 (`0.05`, 5k) | `constant-action` | -0.00055 | +0.00044 | +0.00099 [-0.00120, +0.00327] | undefined (no early learning) (0/20) | 5,000.0 |
| B2 (`0.015`, 50k) | *r2a2cap* | +0.05030 | +0.05652 | +0.00622 [+0.00514, +0.00727] | 1.1236 (20/20) | 250.0 |
| B2 (`0.015`, 50k) | *v2* | +0.02560 | +0.02618 | +0.00059 [-0.00071, +0.00180] | 1.0030 (18/20) | 250.0 |
| B2 (`0.015`, 50k) | *v0* | +0.03651 | +0.04383 | +0.00732 [+0.00350, +0.01106] | 1.2244 (20/20) | 250.0 |
| B2 (`0.015`, 50k) | `uniform-random` | +0.00000 | +0.00000 | +0.00000 [+0.00000, +0.00000] | undefined (no early learning) (0/20) | 50,000.0 |
| B2 (`0.015`, 50k) | `constant-action` | -0.00032 | -0.00035 | -0.00004 [-0.00046, +0.00035] | undefined (no early learning) (0/20) | 50,000.0 |
| B3 (`0.005`, 25k) | *r2a2cap* | -0.00045 | -0.00046 | -0.00001 [-0.00004, +0.00002] | undefined (no early learning) (0/20) | 25,000.0 |
| B3 (`0.005`, 25k) | *v2* | -0.00044 | -0.00043 | +0.00001 [-0.00002, +0.00004] | undefined (no early learning) (0/20) | 25,000.0 |
| B3 (`0.005`, 25k) | *v0* | -0.00039 | -0.00041 | -0.00002 [-0.00005, +0.00002] | undefined (no early learning) (0/20) | 25,000.0 |
| B3 (`0.005`, 25k) | `uniform-random` | +0.00000 | +0.00000 | +0.00000 [+0.00000, +0.00000] | undefined (no early learning) (0/20) | 25,000.0 |
| B3 (`0.005`, 25k) | `constant-action` | -0.00048 | -0.00047 | +0.00001 [-0.00002, +0.00004] | undefined (no early learning) (0/20) | 25,000.0 |
| B4 (`0.05`, 5k) | *r2a2cap* | +0.42420 | +0.41843 | -0.00577 [-0.00976, -0.00206] | 0.9910 (20/20) | 331.5 |
| B4 (`0.05`, 5k) | *v2* | +0.09698 | +0.05737 | -0.03962 [-0.05178, -0.02850] | 0.6182 (20/20) | 3,805.0 |
| B4 (`0.05`, 5k) | *v0* | +0.21242 | +0.22084 | +0.00842 [-0.02799, +0.04225] | 1.0938 (20/20) | 1,482.5 |
| B4 (`0.05`, 5k) | `uniform-random` | +0.00000 | +0.00000 | +0.00000 [+0.00000, +0.00000] | undefined (no early learning) (0/20) | 5,000.0 |
| B4 (`0.05`, 5k) | `constant-action` | -0.01381 | -0.01388 | -0.00007 [-0.00017, +0.00004] | undefined (no early learning) (0/20) | 5,000.0 |

**B2 delayed-cue T-junction accuracy by distractor gap (across-seed medians and means):**

| Comparator | Median overall acc_J (mean) | Median turn-only accuracy (mean) | Gap D = 4 med (mean) | Gap D = 8 med (mean) | Gap D = 12 med (mean) |
|---|---:|---:|---:|---:|---:|
| *r2a2cap* | 0.4786 (0.4764) | 0.5010 (0.5006) | 0.4698 (0.4689) | 0.4863 (0.4851) | 0.4874 (0.4872) |
| *v2* | 0.4509 (0.4383) | 0.5005 (0.5011) | 0.4592 (0.4490) | 0.4485 (0.4266) | 0.4383 (0.4285) |
| *v0* | 0.4533 (0.4535) | 0.5005 (0.5002) | 0.4507 (0.4505) | 0.4563 (0.4545) | 0.4630 (0.4634) |
| `uniform-random` | 0.2504 (0.2499) | 0.4990 (0.4998) | 0.2480 (0.2494) | 0.2500 (0.2500) | 0.2538 (0.2523) |
| `constant-action` | 0.5009 (0.5003) | 0.5009 (0.5003) | 0.4972 (0.4984) | 0.5051 (0.5044) | 0.5007 (0.4981) |

*Diagnostic note on B2:* Self-scaling feedforward *r2a2cap* behaves strictly within its zero-recurrence structural boundary—it advances down distractor corridors with near-ceiling efficiency (`R_cum = 10,564.63`, `0.05282`/step against the `~0.059` memoryless ceiling, sweeping *v0* `20–0` and *v2* `20–0`) and selects left/right turns at `~96%` of T-junctions (`acc_J = 0.4786`) with exact chance turn-only accuracy (`turn_acc = 0.5010`, flat across `D = 4, 8, 12`), cleanly confirming `EXPECTED-MEMORY-ABSENT` and zero cue leakage. Unchanged post-#566 *v2* replicated exact chance turn accuracy (`0.5005` median / `0.5011` mean across all gaps `D = 4, 8, 12`), confirming again that **OR-1** ([#17](https://github.com/rbeauchamp/acorn/issues/17)) remains required for delayed-cue memory.

**B4 revisiting-world per-visit mean reward/step and excess over `uniform-random` (cycles 0–3, 50 regimes × 5,000 steps per cycle):**

| Comparator | Visit 0 r/step (excess) | Visit 1 r/step (excess) | Visit 2 r/step (excess) | Visit 3 r/step (excess) |
|---|---:|---:|---:|---:|
| *r2a2cap* | 0.43801 (+0.42420) | 0.43442 (+0.42058) | 0.43492 (+0.42112) | 0.43230 (+0.41843) |
| *v2* | 0.11079 (+0.09698) | 0.09608 (+0.08224) | 0.08770 (+0.07389) | 0.07124 (+0.05737) |
| *v0* | 0.22623 (+0.21242) | 0.22103 (+0.20718) | 0.22281 (+0.20900) | 0.23472 (+0.22084) |
| `uniform-random` | 0.01381 (+0.00000) | 0.01385 (+0.00000) | 0.01381 (+0.00000) | 0.01388 (+0.00000) |
| `constant-action` | 0.00000 (-0.01381) | 0.00000 (-0.01385) | 0.00000 (-0.01381) | 0.00000 (-0.01388) |

### Descriptive cross-seed reference: post-PR #601 self-scaling *r2a2cap* vs. pre-PR #601 *r2a2cap* (and control replication)

Per [protocol.md](protocol.md#pre-registered-metrics-and-statistical-uncertainty), the table below is strictly a **descriptive cross-seed reference** comparing post-PR [#601](https://github.com/rbeauchamp/acorn/pull/601) self-scaling *r2a2cap* (`692dd2aa`, this study's 20 fresh seeds) against pre-PR [#601](https://github.com/rbeauchamp/acorn/pull/601) *r2a2cap* (`8150a532`, [r2a2cap-v2-band2-diagnostic/results.md](../r2a2cap-v2-band2-diagnostic/results.md)'s disjoint 20 seeds), alongside unchanged post-#566 *v2* and frozen *v0* across both disjoint seed draws as cross-study control replication checks.

| Suite | Pre-#601 *r2a2cap* (`8150a532`) | Post-#601 *r2a2cap* (`692dd2aa`) | Descriptive shift (*r2a2cap*) | Post-#566 *v2* prior → this draw | Frozen *v0* prior → this draw |
|---|---:|---:|---|---:|---:|
| Suite A (secondary total reward; reach *I*) | 22.25 (`I = 0`) | 31.15 (`I = -263.6`) | +8.90 secondary (reach still falsified) | 21.05 → 20.10 | 28.65 → 29.15 |
| B1 (mean reward; `τ_half`; `ρ_plast`) | 23,138.55 (`1,192.0`; `1.0565` `18/20`) | 64,957.30 (`664.5`; `1.5828` `20/20`) | +41,818.75 (`2.81×`, `τ_half −527.5`) | 23,773.50 → 24,207.40 | 18,708.35 → 18,547.80 |
| B2 (mean reward; *acc_J*; *turn_acc*) | 9,419.39 (`0.4798`; `0.4982`) | 10,564.63 (`0.4786`; `0.5010`) | +1,145.24 (`+12.2%`, still feedforward) | 5,148.70 → 4,697.21 | 8,050.63 → 8,029.09 |
| B3 (mean reward; vs. random) | 18.70 (`0–20` vs. `236.15`) | 10.00 (`0–20` vs. `237.80`) | -8.70 (still option-free failure) | 16.70 → 19.30 | 39.55 → 30.25 |
| B4 (mean reward; `τ_half`; `ρ_plast`) | 418,319.85 (`406.5`; `1.0789` `20/20`) | 434,914.50 (`331.5`; `0.9910` `20/20`) | +16,594.65 (`+4.0%`, `τ_half −75.0`, V0 `0.394 → 0.438`) | 95,629.90 → 91,454.10 | 212,650.65 → 226,196.25 |

## Host resource observations

The figures below are **observations of one execution host** (`Apple M5 Max`, `18` CPU cores, `128 GiB` RAM, `macOS 27.2.1 (26B131)`, `16` concurrent worker processes) captured per child process via `/usr/bin/time -l` and host wall-clock timing; they are not formal performance bounds. Across all `500` runs (`189,324,700` unbroken wire steps), total host wall-clock elapsed time was **28,171.0 s** (~7.83 hours; cumulative per-run elapsed time `450,729.9 s` = `125.20` core-hours: *v0* `411,165.6 s`, *v2* `22,641.8 s`, *r2a2cap* `9,835.8 s`, `constant-action` `3,928.6 s`, `uniform-random` `3,158.1 s`), with maximum single-run elapsed time `12,396.7 s` (*v0* on B4, well inside the `28,800 s` hard deadline), `611.6 s` (*v2* on B4), and `270.8 s` (*r2a2cap* on B4). Compared with frozen *v0* over the identical wire interface, self-scaling *r2a2cap* ran **20.5×–53.4× faster** and used **35.5×–54.1× less memory** (`4.08`–`4.38 MiB` peak RSS; `806.0`–`5,238.6 steps/s`), adding only `~0.01`–`0.10 MiB` peak RSS over pre-PR [#601](https://github.com/rbeauchamp/acorn/pull/601) *r2a2cap*.

| Suite | Comparator | Median us/step [min, max] | Median steps/s | Median peak RSS, MiB [min, max] |
|---|---|---|---:|---|
| Suite A (GridWorld) | *r2a2cap* | 1,240.7 [1,180.7, 1,332.7] | 806.0 | 4.38 [4.34, 4.41] |
| Suite A (GridWorld) | *v2* | 1,626.3 [1,563.4, 1,668.0] | 614.9 | 4.41 [4.36, 4.42] |
| Suite A (GridWorld) | *v0* | 25,382.1 [22,851.4, 26,608.8] | 39.4 | 236.64 [232.06, 245.02] |
| Suite A (GridWorld) | `uniform-random` | 914.6 [854.5, 949.9] | 1,093.4 | 1.84 [1.84, 1.84] |
| Suite A (GridWorld) | `constant-action` | 917.1 [883.6, 968.8] | 1,090.4 | 1.84 [1.84, 1.84] |
| B1 (Bandit, 100k) | *r2a2cap* | 213.7 [206.0, 243.9] | 4,680.5 | 4.18 [4.16, 4.22] |
| B1 (Bandit, 100k) | *v2* | 542.0 [537.2, 548.6] | 1,845.1 | 4.09 [4.08, 4.14] |
| B1 (Bandit, 100k) | *v0* | 10,477.4 [9,111.8, 10,817.1] | 95.4 | 203.58 [173.77, 208.02] |
| B1 (Bandit, 100k) | `uniform-random` | 39.5 [26.1, 44.3] | 25,288.0 | 1.84 [1.83, 1.84] |
| B1 (Bandit, 100k) | `constant-action` | 44.0 [43.2, 44.6] | 22,727.8 | 1.84 [1.83, 1.84] |
| B2 (Delayed-Cue, 200k) | *r2a2cap* | 190.9 [184.7, 210.4] | 5,238.6 | 4.08 [4.06, 4.12] |
| B2 (Delayed-Cue, 200k) | *v2* | 391.0 [389.1, 395.2] | 2,557.7 | 4.05 [4.02, 4.08] |
| B2 (Delayed-Cue, 200k) | *v0* | 10,192.5 [9,049.8, 10,562.2] | 98.1 | 144.80 [142.80, 151.11] |
| B2 (Delayed-Cue, 200k) | `uniform-random` | 43.9 [43.8, 44.3] | 22,776.9 | 1.84 [1.84, 1.84] |
| B2 (Delayed-Cue, 200k) | `constant-action` | 43.8 [43.3, 44.3] | 22,839.5 | 1.84 [1.84, 1.84] |
| B3 (Corridor, 500k) | *r2a2cap* | 203.2 [195.2, 213.8] | 4,922.3 | 4.09 [4.06, 4.11] |
| B3 (Corridor, 500k) | *v2* | 482.1 [474.0, 495.4] | 2,074.3 | 4.06 [4.05, 4.11] |
| B3 (Corridor, 500k) | *v0* | 8,425.7 [7,357.5, 8,865.6] | 118.7 | 171.07 [168.06, 177.69] |
| B3 (Corridor, 500k) | `uniform-random` | 43.9 [43.7, 44.3] | 22,763.7 | 1.84 [1.84, 1.84] |
| B3 (Corridor, 500k) | `constant-action` | 39.7 [16.0, 44.2] | 25,193.4 | 1.84 [1.84, 1.84] |
| B4 (Revisiting, 1M) | *r2a2cap* | 237.8 [223.1, 270.8] | 4,206.0 | 4.19 [4.17, 4.22] |
| B4 (Revisiting, 1M) | *v2* | 589.8 [574.1, 611.6] | 1,695.4 | 4.11 [4.08, 4.12] |
| B4 (Revisiting, 1M) | *v0* | 11,570.4 [10,431.3, 12,396.7] | 86.4 | 202.82 [199.59, 208.23] |
| B4 (Revisiting, 1M) | `uniform-random` | 42.1 [26.2, 46.0] | 23,728.2 | 1.84 [1.83, 1.84] |
| B4 (Revisiting, 1M) | `constant-action` | 40.6 [18.6, 46.4] | 24,635.7 | 1.84 [1.84, 1.84] |

**B4 million-step stability checkpoints (25% / 50% / 75% / 100% of `1,000,000` unbroken steps, across-seed medians):**

| Comparator | RSS @ 25% (MiB) | RSS @ 50% (MiB) | RSS @ 75% (MiB) | RSS @ 100% (MiB) | Median `RSS_100 / RSS_25` | Step rate @ 25/50/75/100% (steps/s) |
|---|---:|---:|---:|---:|---:|---|
| *r2a2cap* | 4.17 | 4.17 | 4.17 | 4.17 | 1.0000 | 4,323.5 / 4,250.4 / 4,329.5 / 4,379.7 |
| *v2* | 4.09 | 4.09 | 4.09 | 4.09 | 1.0000 | 1,711.8 / 1,706.0 / 1,680.0 / 1,683.5 |
| *v0* | 202.20 | 202.40 | 202.76 | 202.80 | 1.0001 | 85.3 / 85.6 / 88.0 / 87.0 |
| `uniform-random` | 1.83 | 1.83 | 1.83 | 1.83 | 1.0000 | 22,097.5 / 21,738.2 / 22,989.2 / 28,917.9 |
| `constant-action` | 1.83 | 1.83 | 1.83 | 1.83 | 1.0000 | 32,469.6 / 26,497.6 / 21,401.5 / 21,697.9 |

## Authorization, execution provenance, and integrity

Execution proceeded under delegated overnight authorization recorded on tracking issue [#19](https://github.com/rbeauchamp/acorn/issues/19#issuecomment-7647315805) (`owner_run_authorization: "delegated_overnight_2026-12-11"`) for `Protocol revision 1` on immutable commit `692dd2aa4084062199c637b54edb64b71843e839` (PR [#601](https://github.com/rbeauchamp/acorn/pull/601)). Protocol revision 1 was registered on `main` via PR [#602](https://github.com/rbeauchamp/acorn/pull/602) at commit `3dfb86fda86938b5c0fd92603d04f5b5d9dad570` (both commits passed full CI `./scripts/gate.sh` on merge). Before the first authorized run, all protocol preconditions passed on a clean, full-history disposable clone of `3dfb86fda86938b5c0fd92603d04f5b5d9dad570` strictly outside `acorn/`: `git status --porcelain` was empty, `git rev-parse --is-shallow-repository` returned `false`, `git diff --quiet 692dd2aa4084062199c637b54edb64b71843e839 HEAD -- lean packages scripts` exited `0`, `./scripts/gate.sh` passed completely (`268 s`, exit `0`), and `wire-agent` built cleanly via `./scripts/lean.sh build wire-agent` (`227` Lake jobs, exit `0`) before pinning the compiled binary outside the repository.

| Provenance item | Recorded value |
|---|---|
| Authorization record | `delegated_overnight_2026-12-11` ([rbeauchamp/acorn#19 comment](https://github.com/rbeauchamp/acorn/issues/19#issuecomment-7647315805)) |
| Evaluated commit (`PR #601`) | `692dd2aa4084062199c637b54edb64b71843e839` |
| Registering commit (`PR #602`) | `3dfb86fda86938b5c0fd92603d04f5b5d9dad570` |
| Lean toolchain (`lean/lean-toolchain`) | `leanprover/lean4:v4.36.0` |
| Execution host | `Apple M5 Max`, `18` cores, `128 GiB` RAM (`137438953472` bytes), `macOS 27.2.1 (26B131)` |
| Run window (UTC, `identity.txt` → `run-log.json`) | `2026-12-12T07:41:47Z` → `2026-12-12T15:31:31Z` |
| Compiled `wire-agent` SHA-256 | `d46070862836d90b03b1a205df95a3ba42e25d56f9e0dc73ed3076a5e1872e7d` |
| Off-repo `suite-a-wire-host` SHA-256 | `088658368308eb134b0e9ed4a0b66a5e0fe036fdba04b2afe5bb9c79de5587ec` |
| Off-repo `suite-b-wire-host` SHA-256 | `4a1d2f12a74f80fc9ba033722157110b3a4084a2e5e03c5ad19bfc28e3c05212` |
| Off-repo `off-repo-wire-peer` SHA-256 | `58abbea375c7b7b651531a8201e1f8e3de79f722cc40c8228d39ff1711abf11a` |
| Off-repo `run_study.py` SHA-256 | `64f4f1e0f5b0c62a92395d4aab891ecd048993a0e854529ea0d29af639a682f1` |
| Off-repo `analyze.py` SHA-256 | `12bc0aed420937931ebfc9ca3ac9f1da8345cb874c8a64237af6f5ca2ca03db5` |
| `docs/studies/r2a2cap-or4-band2-diagnostic/protocol.md` SHA-256 | `64d0d4e42a9bc7f189ee34049f4aba96281aca98427e486c9ab250097e50070b` |
| Pre-run `study-manifest.json` SHA-256 | `6cd2cd93b3102b868e0359978b9a0af0d0cafe429ecbfa9d28e3eb5aad6bc2f8` |
| `docs/studies/r2a2cap-or4-band2-diagnostic/seeds.txt` SHA-256 | `52c91fbc7f260ed8f5ee3352c25b6ff0ccdbc22f1b5ae53f85f51913dbfc0241` |
| Unedited `identity.txt` SHA-256 | `1742590002a2a24bb57152bc107a76471c968547aec9e202160de1052459254f` |
| Deterministically assembled `run-log.json` SHA-256 | `39120c9e6a21529dd5a3e4b360aea395e57fcaeef8bde3b119dcd2c68d13c396` |
| Deterministic `analysis-r1.json` SHA-256 | `f26b5a5ce30807947016154b02c1afd5f79c4bf035a21b18ba71b41a3e00431c` |
| Committed [raw-manifest.sha256](raw-manifest.sha256) SHA-256 (`2,002` raw files) | `87a50a8c7b39ed34c316e4611c755166a720e3bfdeba1d565d4e24f0b1a37da1` |

*(A content hash is a mutation detector, not formal correctness evidence; [study-manifest.json](study-manifest.json) was updated solely after analysis completed to record `status: "completed"`, `owner_run_authorization: "delegated_overnight_2026-12-11"`, results/raw-manifest references, and the Matrix A / Matrix B / joint dispositions while leaving all pre-registration contract fields—including `"post_run_causal_autopsy"` ADR-0009 Decision 2 keys, `acceptance_standing: "none"`, `protocol.md`, `seeds.txt`, and `docs/pareto-frontier.json`—byte-identical.)*

### Prior access and deviations

- **Prior access:** Zero Acorn agents (*r2a2cap*, *v2*, or *v0*) and zero seeds from [seeds.txt](seeds.txt) were executed prior to PR [#602](https://github.com/rbeauchamp/acorn/pull/602) merge and delegated overnight authorization. Pre-run off-repo driver self-checks verified a freshly emitted `216`-byte Lean-to-C99 `Acorn.Wire` v1.0 codec fixture ("LEAN_C99_WIRE_FIXTURE_BYTE_EXACT_MATCH"), analyzer math and seed-derivation checks (`--check-math`), grandchild RSS checkpoint probing, and synthetic seed `12345` (verified outside [seeds.txt](seeds.txt)) paired exclusively with experience-free external peers (`uniform-random` and `constant-action`).
- **Deviations:** **Zero trajectory, seed, comparator, or derived-check deviations.** Every one of the `500` runs exited with status `0`, reached no per-run deadline, experienced zero interrupted child processes and zero reruns, emitted zero `WireError` / `protocolError` closes, and passed every fail-closed [derived integrity check](protocol.md#stopping-rule-exclusions-failed-runs-and-derived-checks) (`HandshakeAck` protocol version `1.0`, expected `agentId` and `buildId`, strictly sequential `stepIndex`, legal actions within `available`, exact `SessionClose` normal reason and realized step counts, and Suite A survive goals `0` and `11` completing at `200` and `800` steps in every cycle of every seed and arm). One benign host-orchestration event occurred at `2026-12-12T13:30:41Z`: a host agent-server restart disconnected the runner's controlling PTY at `44/500` runs, raising `EIO` on the orchestrator's stdout progress print while Python's *ThreadPoolExecutor.shutdown(wait=True)* continued draining all remaining `456` already-queued jobs uninterrupted to `500/500` completion; `run-log.json` was then assembled deterministically from the `500` unedited per-run `meta.json` records without modifying `run_study.py` or any raw run output. Runs executed with `16` concurrent worker processes strictly outside `acorn/`; concurrency alters wall time only and changes no deterministic trajectory or reward. The full raw observation archive (`2,002` files, indexed by [raw-manifest.sha256](raw-manifest.sha256)) stays outside Git per [protocol.md](protocol.md#execution-preconditions-and-recordkeeping-strict-zero-run-lock--awaiting-owner-authorization).

## Canonical per-seed summary tables

All 20 seeds appear in the exact order of [seeds.txt](seeds.txt), generated programmatically from unedited per-seed wire telemetry summaries. On every suite, `M_r2a2cap = 0`, `M_v2 = 0`, and all `M_c = 0`.

### Suite A — GridWorld repeated visits (per seed)

Only `7` stray reach-goal achievements occurred across all `800` reach attempts across the five comparators (row `#3`, seed `3166674986937310332` *v0*: `reach_I = -2,843` (`1` reach hit); row `#4`, seed `4967433373709344436` *v2*: `reach_I = +2,999` (`1` reach hit); row `#4`, seed `4967433373709344436` `uniform-random`: `reach_I = +2,202` (`1` reach hit); row `#5`, seed `5613624117571278490` *r2a2cap*: `reach_I = -2,582` (`1` reach hit); row `#16`, seed `5981844384298934039` *r2a2cap*: `reach_I = -2,689` (`1` reach hit); row `#18`, seed `3390830282667591456` `uniform-random`: `reach_I = +2,906` (`2` reach hits)); all other seeds and arms recorded `reach_I = 0`. Columns show secondary cumulative reward across the 52-attempt campaign plus *r2a2cap* and *v2* host resources.

| # | Seed | *r2a2cap* rew (*I*) | *v2* rew (*I*) | *v0* rew (*I*) | `uniform-random` rew (*I*) | `constant-action` rew | *r2a2cap* steps (us/step, MiB) | *v2* steps (us/step, MiB) |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | `658904750703023832` | 21.0 (0) | 8.0 (0) | 23.0 (0) | 9.0 (0) | 8.0 | 99,245 (1,180.7, 4.38) | 136,000 (1,583.4, 4.41) |
| 2 | `9210583873074081336` | 31.0 (0) | 21.0 (0) | 22.0 (0) | 24.0 (0) | 8.0 | 68,636 (1,209.3, 4.36) | 97,904 (1,595.1, 4.42) |
| 3 | `3166674986937310332` | 27.0 (0) | 8.0 (0) | 29.0 (-2843) | 22.0 (0) | 8.0 | 79,019 (1,201.3, 4.38) | 136,000 (1,616.0, 4.41) |
| 4 | `4967433373709344436` | 23.0 (0) | 9.0 (2999) | 19.0 (0) | 9.0 (2202) | 8.0 | 91,015 (1,204.8, 4.39) | 133,001 (1,594.0, 4.42) |
| 5 | `5613624117571278490` | 26.0 (-2582) | 21.0 (0) | 24.0 (0) | 28.0 (0) | 8.0 | 82,435 (1,241.3, 4.38) | 97,013 (1,635.4, 4.42) |
| 6 | `13018333229695623401` | 18.0 (0) | 15.0 (0) | 30.0 (0) | 24.0 (0) | 8.0 | 108,159 (1,262.4, 4.36) | 115,007 (1,626.4, 4.39) |
| 7 | `2812189255923089127` | 31.0 (0) | 8.0 (0) | 21.0 (0) | 16.0 (0) | 8.0 | 67,778 (1,227.0, 4.39) | 136,000 (1,632.7, 4.39) |
| 8 | `11100201461732624981` | 29.0 (0) | 24.0 (0) | 27.0 (0) | 24.0 (0) | 8.0 | 74,306 (1,240.1, 4.41) | 88,016 (1,646.1, 4.41) |
| 9 | `9395000189439947709` | 38.0 (0) | 13.0 (0) | 38.0 (0) | 24.0 (0) | 8.0 | 46,030 (1,234.8, 4.39) | 121,005 (1,642.3, 4.41) |
| 10 | `17643112942122486911` | 38.0 (0) | 24.0 (0) | 33.0 (0) | 23.0 (0) | 8.0 | 47,539 (1,205.9, 4.38) | 88,016 (1,626.1, 4.41) |
| 11 | `3392600141852095937` | 40.0 (0) | 24.0 (0) | 38.0 (0) | 24.0 (0) | 8.0 | 41,177 (1,231.9, 4.36) | 88,098 (1,658.4, 4.38) |
| 12 | `159184870085832283` | 31.0 (0) | 24.0 (0) | 38.0 (0) | 28.0 (0) | 8.0 | 72,166 (1,304.7, 4.39) | 88,094 (1,668.0, 4.42) |
| 13 | `1731901286662594363` | 28.0 (0) | 16.0 (0) | 25.0 (0) | 23.0 (0) | 8.0 | 79,203 (1,269.7, 4.41) | 112,008 (1,617.5, 4.38) |
| 14 | `8105924962465577374` | 40.0 (0) | 40.0 (0) | 40.0 (0) | 39.0 (0) | 8.0 | 40,032 (1,251.0, 4.36) | 40,104 (1,657.0, 4.41) |
| 15 | `17969560627892931871` | 28.0 (0) | 16.0 (0) | 23.0 (0) | 24.0 (0) | 8.0 | 77,387 (1,275.0, 4.34) | 112,008 (1,591.9, 4.36) |
| 16 | `5981844384298934039` | 41.0 (-2689) | 39.0 (0) | 38.0 (0) | 23.0 (0) | 8.0 | 38,021 (1,255.7, 4.39) | 44,178 (1,662.5, 4.41) |
| 17 | `571642387415739586` | 40.0 (0) | 20.0 (0) | 32.0 (0) | 40.0 (0) | 8.0 | 40,032 (1,215.7, 4.39) | 100,012 (1,577.9, 4.41) |
| 18 | `3390830282667591456` | 25.0 (0) | 12.0 (0) | 25.0 (0) | 25.0 (2906) | 8.0 | 85,753 (1,291.9, 4.38) | 124,004 (1,581.6, 4.39) |
| 19 | `15850960153381493954` | 38.0 (0) | 36.0 (0) | 30.0 (0) | 24.0 (0) | 8.0 | 47,155 (1,332.7, 4.38) | 52,028 (1,643.9, 4.39) |
| 20 | `7195036223704620733` | 30.0 (0) | 24.0 (0) | 28.0 (0) | 24.0 (0) | 8.0 | 70,022 (1,268.2, 4.39) | 88,175 (1,563.4, 4.39) |

### Suite B1 — Drifting contextual bandit, 100,000 steps (per seed)

| # | Seed | *r2a2cap* rew | *v2* rew | *v0* rew | `uniform-random` rew | `constant-action` rew | *r2a2cap* `τ_half` / `Δ_plast` / `ρ_plast` | *v2* `τ_half` / `Δ_plast` / `ρ_plast` |
|---:|---|---:|---:|---:|---:|---:|---|---|
| 1 | `658904750703023832` | 63,061.0 | 23,613.0 | 18,561.0 | 16,091.0 | 16,373.0 | 705 / +0.15672 / 1.47 | 627 / +0.04584 / undef |
| 2 | `9210583873074081336` | 65,544.0 | 23,590.0 | 18,130.0 | 16,201.0 | 16,204.0 | 622 / +0.16244 / 1.47 | 628 / +0.04452 / undef |
| 3 | `3166674986937310332` | 69,422.0 | 24,091.0 | 18,607.0 | 16,197.0 | 16,228.0 | 532 / +0.23736 / 1.64 | 821 / +0.03472 / undef |
| 4 | `4967433373709344436` | 65,738.0 | 22,953.0 | 18,535.0 | 16,150.0 | 16,341.0 | 637 / +0.28648 / 1.89 | 1,251 / +0.05356 / undef |
| 5 | `5613624117571278490` | 61,365.0 | 25,570.0 | 18,630.0 | 16,233.0 | 16,245.0 | 752 / +0.12032 / 1.35 | 1,164 / +0.06092 / undef |
| 6 | `13018333229695623401` | 63,353.0 | 22,875.0 | 17,683.0 | 16,250.0 | 16,135.0 | 716 / +0.20796 / 1.77 | 595 / +0.02264 / undef |
| 7 | `2812189255923089127` | 64,612.0 | 25,204.0 | 17,928.0 | 16,347.0 | 16,304.0 | 694 / +0.15136 / 1.43 | 666 / +0.04792 / undef |
| 8 | `11100201461732624981` | 65,626.0 | 23,110.0 | 18,280.0 | 16,229.0 | 16,265.0 | 670 / +0.20392 / 1.59 | 746 / +0.05844 / undef |
| 9 | `9395000189439947709` | 66,001.0 | 26,058.0 | 19,826.0 | 16,195.0 | 16,122.0 | 660 / +0.25128 / 1.77 | 636 / +0.07336 / undef |
| 10 | `17643112942122486911` | 61,476.0 | 24,354.0 | 17,519.0 | 16,064.0 | 16,281.0 | 679 / +0.11348 / 1.38 | 590 / +0.03300 / undef |
| 11 | `3392600141852095937` | 63,517.0 | 24,164.0 | 17,865.0 | 16,307.0 | 16,168.0 | 794 / +0.11948 / 1.32 | 709 / +0.04652 / undef |
| 12 | `159184870085832283` | 67,618.0 | 25,077.0 | 18,248.0 | 16,315.0 | 16,325.0 | 598 / +0.23496 / 1.64 | 704 / +0.06572 / 2.15 |
| 13 | `1731901286662594363` | 68,352.0 | 23,991.0 | 18,315.0 | 16,349.0 | 15,997.0 | 534 / +0.28084 / 1.88 | 1,093 / +0.06316 / undef |
| 14 | `8105924962465577374` | 63,485.0 | 25,496.0 | 19,369.0 | 16,227.0 | 16,595.0 | 732 / +0.19552 / 1.59 | 1,319 / +0.06692 / undef |
| 15 | `17969560627892931871` | 62,867.0 | 24,712.0 | 19,321.0 | 16,341.0 | 16,395.0 | 681 / +0.19268 / 1.65 | 739 / +0.04164 / 1.78 |
| 16 | `5981844384298934039` | 63,583.0 | 23,239.0 | 19,199.0 | 16,317.0 | 16,158.0 | 598 / +0.17752 / 1.58 | 1,018 / +0.03836 / undef |
| 17 | `571642387415739586` | 63,167.0 | 24,002.0 | 18,013.0 | 16,243.0 | 16,207.0 | 571 / +0.30396 / 2.04 | 651 / +0.09124 / undef |
| 18 | `3390830282667591456` | 68,130.0 | 23,696.0 | 20,256.0 | 16,375.0 | 16,196.0 | 644 / +0.18876 / 1.52 | 624 / +0.05460 / undef |
| 19 | `15850960153381493954` | 64,938.0 | 24,724.0 | 18,393.0 | 16,172.0 | 16,114.0 | 669 / +0.18292 / 1.55 | 906 / +0.05668 / undef |
| 20 | `7195036223704620733` | 67,291.0 | 23,629.0 | 18,278.0 | 16,368.0 | 16,163.0 | 609 / +0.15348 / 1.43 | 853 / +0.06440 / undef |

### Suite B2 — Delayed-cue partial-observability stream, 200,000 steps (per seed)

| # | Seed | *r2a2cap* rew | *v2* rew | *v0* rew | `uniform-random` rew | `constant-action` rew | *r2a2cap* acc_J (D4/D8/D12) | *v2* acc_J (D4/D8/D12) | *v2* `ρ_plast` |
|---:|---|---:|---:|---:|---:|---:|---|---|---|
| 1 | `658904750703023832` | 10,710.66 | 3,472.50 | 7,398.70 | -476.82 | -542.48 | 0.4828 (0.480/0.492/0.470) | 0.4314 (0.437/0.423/0.423) | 0.92 |
| 2 | `9210583873074081336` | 10,749.96 | 5,599.88 | 7,270.26 | -428.68 | -481.48 | 0.4845 (0.476/0.493/0.500) | 0.4699 (0.469/0.470/0.475) | 1.01 |
| 3 | `3166674986937310332` | 10,607.14 | 3,985.90 | 8,339.14 | -426.40 | -453.48 | 0.4789 (0.469/0.492/0.490) | 0.4548 (0.455/0.455/0.452) | 1.25 |
| 4 | `4967433373709344436` | 10,599.16 | 5,867.34 | 9,041.18 | -409.56 | -490.48 | 0.4758 (0.469/0.476/0.509) | 0.4664 (0.459/0.477/0.466) | 0.92 |
| 5 | `5613624117571278490` | 10,669.84 | 5,908.98 | 8,190.18 | -433.52 | -519.48 | 0.4784 (0.473/0.486/0.485) | 0.4693 (0.467/0.473/0.470) | 1.08 |
| 6 | `13018333229695623401` | 10,261.62 | 2,225.68 | 8,505.40 | -467.10 | -496.48 | 0.4668 (0.459/0.478/0.472) | 0.3104 (0.458/0.101/0.386) | undef |
| 7 | `2812189255923089127` | 10,513.72 | 4,487.38 | 8,195.76 | -393.48 | -537.48 | 0.4757 (0.470/0.482/0.487) | 0.4496 (0.473/0.427/0.393) | 1.16 |
| 8 | `11100201461732624981` | 10,796.70 | 4,057.78 | 7,772.40 | -418.06 | -481.48 | 0.4851 (0.487/0.479/0.492) | 0.4272 (0.413/0.450/0.424) | 1.11 |
| 9 | `9395000189439947709` | 10,305.18 | 6,486.56 | 8,464.82 | -370.98 | -511.48 | 0.4692 (0.456/0.488/0.478) | 0.4524 (0.466/0.425/0.461) | 0.99 |
| 10 | `17643112942122486911` | 10,306.60 | 5,536.12 | 7,936.44 | -415.04 | -484.48 | 0.4679 (0.455/0.482/0.489) | 0.4522 (0.458/0.461/0.390) | 0.90 |
| 11 | `3392600141852095937` | 10,494.98 | 4,562.80 | 7,281.78 | -437.46 | -412.48 | 0.4712 (0.460/0.487/0.477) | 0.4342 (0.459/0.386/0.437) | 1.02 |
| 12 | `159184870085832283` | 10,569.12 | 3,941.34 | 7,170.94 | -488.82 | -466.48 | 0.4790 (0.472/0.487/0.487) | 0.4311 (0.450/0.428/0.324) | 1.11 |
| 13 | `1731901286662594363` | 10,703.38 | 5,034.72 | 8,445.46 | -468.68 | -475.48 | 0.4792 (0.470/0.490/0.491) | 0.4608 (0.462/0.466/0.439) | 0.92 |
| 14 | `8105924962465577374` | 10,317.04 | 4,766.70 | 8,703.82 | -465.68 | -553.48 | 0.4672 (0.461/0.473/0.478) | 0.4704 (0.470/0.469/0.474) | 1.11 |
| 15 | `17969560627892931871` | 10,594.52 | 6,398.56 | 7,310.58 | -483.50 | -518.48 | 0.4803 (0.472/0.490/0.492) | 0.4594 (0.467/0.446/0.462) | 1.03 |
| 16 | `5981844384298934039` | 10,787.08 | 6,068.22 | 8,059.36 | -440.34 | -514.48 | 0.4849 (0.481/0.494/0.480) | 0.4436 (0.462/0.415/0.440) | 0.88 |
| 17 | `571642387415739586` | 10,601.50 | 4,967.98 | 8,513.96 | -422.52 | -546.48 | 0.4745 (0.462/0.485/0.504) | 0.4226 (0.442/0.404/0.383) | 0.97 |
| 18 | `3390830282667591456` | 10,784.98 | 5,037.10 | 7,822.10 | -428.94 | -492.48 | 0.4843 (0.480/0.487/0.496) | 0.4595 (0.460/0.459/0.459) | 0.85 |
| 19 | `15850960153381493954` | 10,667.40 | 1,617.48 | 7,811.94 | -420.76 | -537.48 | 0.4808 (0.479/0.485/0.480) | 0.3641 (0.312/0.450/0.422) | undef |
| 20 | `7195036223704620733` | 10,252.00 | 3,921.22 | 8,347.62 | -467.48 | -496.48 | 0.4608 (0.447/0.475/0.486) | 0.4369 (0.439/0.447/0.392) | 1.19 |

### Suite B3 — Non-stationary corridor options, 500,000 steps (per seed)

| # | Seed | *r2a2cap* rew | *v2* rew | *v0* rew | `uniform-random` rew | `constant-action` rew | *r2a2cap* `τ_half` / `Δ_plast` | *v2* `τ_half` / `Δ_plast` |
|---:|---|---:|---:|---:|---:|---:|---|---|
| 1 | `658904750703023832` | 7.0 | 7.0 | 25.0 | 235.0 | 0.0 | 25,000 / -0.000016 | 25,000 / -0.000016 |
| 2 | `9210583873074081336` | 7.0 | 7.0 | 11.0 | 219.0 | 0.0 | 25,000 / -0.000040 | 25,000 / -0.000040 |
| 3 | `3166674986937310332` | 11.0 | 24.0 | 59.0 | 246.0 | 0.0 | 25,000 / -0.000040 | 25,000 / +0.000016 |
| 4 | `4967433373709344436` | 9.0 | 10.0 | 43.0 | 260.0 | 0.0 | 25,000 / +0.000040 | 25,000 / +0.000032 |
| 5 | `5613624117571278490` | 14.0 | 5.0 | 32.0 | 217.0 | 0.0 | 25,000 / -0.000144 | 25,000 / -0.000064 |
| 6 | `13018333229695623401` | 4.0 | 13.0 | 36.0 | 250.0 | 0.0 | 25,000 / +0.000008 | 25,000 / +0.000040 |
| 7 | `2812189255923089127` | 8.0 | 28.0 | 43.0 | 236.0 | 0.0 | 25,000 / +0.000056 | 25,000 / +0.000016 |
| 8 | `11100201461732624981` | 8.0 | 41.0 | 28.0 | 223.0 | 0.0 | 25,000 / +0.000104 | 25,000 / +0.000136 |
| 9 | `9395000189439947709` | 13.0 | 21.0 | 20.0 | 254.0 | 0.0 | 25,000 / -0.000016 | 25,000 / -0.000008 |
| 10 | `17643112942122486911` | 12.0 | 23.0 | 50.0 | 242.0 | 0.0 | 25,000 / -0.000040 | 25,000 / +0.000096 |
| 11 | `3392600141852095937` | 10.0 | 16.0 | 14.0 | 256.0 | 0.0 | 25,000 / +0.000032 | 25,000 / +0.000072 |
| 12 | `159184870085832283` | 10.0 | 21.0 | 44.0 | 239.0 | 0.0 | 25,000 / +0.000064 | 25,000 / +0.000032 |
| 13 | `1731901286662594363` | 18.0 | 39.0 | 11.0 | 254.0 | 0.0 | 25,000 / -0.000056 | 25,000 / -0.000088 |
| 14 | `8105924962465577374` | 12.0 | 17.0 | 32.0 | 230.0 | 0.0 | 25,000 / -0.000088 | 25,000 / -0.000080 |
| 15 | `17969560627892931871` | 15.0 | 23.0 | 49.0 | 243.0 | 0.0 | 25,000 / +0.000112 | 25,000 / +0.000104 |
| 16 | `5981844384298934039` | 5.0 | 13.0 | 29.0 | 237.0 | 0.0 | 25,000 / -0.000000 | 25,000 / -0.000008 |
| 17 | `571642387415739586` | 11.0 | 17.0 | 9.0 | 221.0 | 0.0 | 25,000 / -0.000136 | 25,000 / -0.000120 |
| 18 | `3390830282667591456` | 10.0 | 19.0 | 18.0 | 241.0 | 0.0 | 25,000 / +0.000008 | 25,000 / +0.000064 |
| 19 | `15850960153381493954` | 8.0 | 14.0 | 35.0 | 229.0 | 0.0 | 25,000 / +0.000000 | 25,000 / +0.000016 |
| 20 | `7195036223704620733` | 8.0 | 28.0 | 17.0 | 224.0 | 0.0 | 25,000 / +0.000008 | 25,000 / +0.000000 |

### Suite B4 — Capacity-limited revisiting world, 1,000,000 steps (per seed)

| # | Seed | *r2a2cap* full (V3) | *v2* full (V3) | *v0* full (V3) | `uniform-random` full (V3) | `constant-action` | *r2a2cap* `τ_half` / `ρ_plast` | *v2* `τ_half` / `ρ_plast` |
|---:|---|---:|---:|---:|---:|---:|---|---|
| 1 | `658904750703023832` | 436,860 (109,256) | 93,656 (21,447) | 240,283 (66,404) | 13,981 (3,550) | 0 | 344 / 0.98 | 3,706 / 0.68 |
| 2 | `9210583873074081336` | 433,410 (108,400) | 100,031 (11,670) | 122,663 (15,701) | 13,851 (3,498) | 0 | 326 / 1.00 | 5,000 / 0.32 |
| 3 | `3166674986937310332` | 435,632 (108,467) | 120,693 (19,795) | 169,283 (67,853) | 14,007 (3,512) | 0 | 327 / 1.00 | 3,054 / 0.43 |
| 4 | `4967433373709344436` | 437,552 (107,507) | 119,976 (26,186) | 252,402 (56,869) | 13,790 (3,431) | 0 | 315 / 0.98 | 2,664 / 0.86 |
| 5 | `5613624117571278490` | 438,446 (106,960) | 73,948 (10,685) | 262,261 (78,234) | 13,666 (3,420) | 0 | 331 / 0.97 | 5,000 / 0.39 |
| 6 | `13018333229695623401` | 430,713 (107,670) | 78,664 (13,196) | 197,207 (21,093) | 13,868 (3,488) | 0 | 395 / 1.00 | 3,961 / 0.47 |
| 7 | `2812189255923089127` | 437,894 (106,965) | 61,156 (11,591) | 200,325 (64,608) | 13,850 (3,493) | 0 | 344 / 0.97 | 5,000 / 0.49 |
| 8 | `11100201461732624981` | 431,879 (108,655) | 71,962 (17,116) | 232,290 (71,213) | 13,950 (3,417) | 0 | 351 / 1.01 | 4,167 / 0.98 |
| 9 | `9395000189439947709` | 446,611 (111,891) | 112,953 (25,156) | 260,380 (60,575) | 13,746 (3,388) | 0 | 261 / 0.99 | 3,682 / 0.91 |
| 10 | `17643112942122486911` | 434,037 (107,054) | 86,308 (17,623) | 264,949 (81,782) | 13,874 (3,455) | 0 | 360 / 0.97 | 3,310 / 0.68 |
| 11 | `3392600141852095937` | 434,657 (109,914) | 88,927 (19,949) | 181,105 (39,924) | 13,692 (3,393) | 0 | 303 / 1.01 | 3,904 / 0.65 |
| 12 | `159184870085832283` | 421,437 (104,245) | 80,003 (14,189) | 235,639 (77,809) | 13,777 (3,454) | 0 | 441 / 0.95 | 5,000 / 0.48 |
| 13 | `1731901286662594363` | 434,601 (108,834) | 82,739 (17,987) | 286,632 (88,946) | 13,591 (3,454) | 0 | 359 / 1.01 | 3,544 / 0.59 |
| 14 | `8105924962465577374` | 431,061 (103,525) | 119,206 (27,207) | 215,562 (56,680) | 14,031 (3,533) | 0 | 364 / 0.93 | 2,733 / 0.88 |
| 15 | `17969560627892931871` | 438,953 (110,423) | 122,310 (29,131) | 276,487 (70,488) | 13,693 (3,442) | 0 | 303 / 1.00 | 2,864 / 0.85 |
| 16 | `5981844384298934039` | 426,050 (108,096) | 88,900 (22,194) | 226,663 (50,478) | 13,786 (3,487) | 0 | 364 / 0.99 | 3,611 / 0.88 |
| 17 | `571642387415739586` | 433,529 (105,360) | 92,490 (12,818) | 240,971 (58,595) | 13,903 (3,550) | 0 | 332 / 0.97 | 5,000 / 0.30 |
| 18 | `3390830282667591456` | 438,897 (111,306) | 98,321 (15,526) | 198,902 (14,929) | 13,836 (3,499) | 0 | 329 / 1.01 | 3,173 / 0.43 |
| 19 | `15850960153381493954` | 440,535 (108,653) | 52,384 (2,222) | 230,909 (62,802) | 13,928 (3,420) | 0 | 314 / 0.97 | 5,000 / -0.06 |
| 20 | `7195036223704620733` | 435,536 (108,335) | 84,455 (20,520) | 229,012 (68,613) | 13,879 (3,494) | 0 | 321 / 0.99 | 5,000 / 0.75 |
