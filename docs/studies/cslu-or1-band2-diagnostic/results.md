# Band-2 comparative diagnostic results for standalone CSLU (OR-1 selective latching recurrence)

## Plain-English overview

Mathematical proofs already showed that Acorn's standalone selective-latching recurrent learner respects every safety, bounded-memory, once-only learning, checkpoint round-trip, and linear per-step work guarantee directly in the executing code. What proofs alone could not establish was whether the compiled recurrent learner actually remembers a vanished hallway cue across a dozen distracting steps in a changing world, whether it beats Acorn's upgraded memoryless whole agent head to head on those delayed-cue decisions while that memoryless baseline confirms zero data leakage on the exact same streams, whether dedicating half of its nonlinear feature bank to recurrent cross-interactions preserves continual adaptability on changing choices and million-step revisiting worlds, and how fast and memory-flat it runs under live recurrent gradient traces and adaptive input rewiring. That division of labor anchors [Acorn's mission](../../../MISSION.md) and Rich Sutton's *Big World Hypothesis*, *one continuous experience stream*, *Options and Knowledge* architecture, and *Alberta Plan for Artificial Intelligence Research*: formal proofs remain the sole correctness gate, quiet outside-the-repository diagnostics measure compiled learning behavior with zero approval standing, and sealed evaluation worlds stay completely untouched.

All **500 pre-registered runs**—five learners across five continual-learning courses on twenty brand-new, never-before-used seeds, totaling 188,346,242 unbroken wire steps—completed cleanly in 8.74 hours (139.79 core-hours, well inside the fourteen-hour wall-clock and one-hundred-sixty core-hour ceilings) with zero crashes, zero timeouts, and zero protocol violations. The diagnostic answered all four pre-registered questions decisively:

1. **Delayed-cue recurrent memory cleared the primary gate across every gap length and swept the upgraded memoryless whole agent twenty to zero:** On the changing delayed-cue hallway course, the compiled selective-latching learner reached 89.5 percent median overall turn accuracy (93.9 percent median conditional on taking a turn) and held 90.1 percent median accuracy even across the longest twelve-step distractor gap while adapting cleanly across all four cue-to-turn regimes. On the exact same twenty streams, the upgraded memoryless whole agent again guessed at fifty-fifty chance (47.8 percent median overall, 49.9 percent median conditional on turns), confirming zero cue leakage while the selective-latching learner swept it twenty to zero on both turn accuracy and cumulative reward (earning nearly twice the mean total reward, 19,776 versus 10,550).

2. **Continual adaptability did not regress—the selective-latching learner outperformed the upgraded memoryless whole agent on both changing choices and the million-step revisiting course:** Far from paying a plasticity penalty for dedicating half of its feature bank to recurrent cross-interactions, the selective-latching learner retained more than one hundred percent of the upgraded whole agent's excess reward over chance in median on both courses (winning sixteen to four on changing choices and nineteen to one across the million-step fifty-world revisiting course), stayed flat to slightly higher from the first to the final visit of the million-step course, closely matched the upgraded whole agent's rapid post-shift recovery on changing choices (658.5 versus 620.5 steps in median, well inside the 3,500-step ceiling), and recovered faster in median after regime shifts on the million-step course (256.0 versus 324.5 steps).

3. **Compiled step speed beat the upgraded whole agent on every course while holding resident memory completely flat near four-and-a-half megabytes:** Executing live recurrent updates, adaptive slot rewiring, and dead-unit resets stayed far inside the fifty-millisecond step budget (0.40 to 1.54 milliseconds per step in median across all five courses, roughly 18 to 29 times faster than the frozen original baseline and faster than the upgraded whole agent on every single course) with flat 4.42 to 4.63 megabyte median peak resident memory and zero growth across a full million steps.

4. **Expected perception and planning boundaries stayed honest and open:** Sharing the same thirty-two-bucket hashed token encoder and lacking reusable options or model-based planning, the standalone recurrent learner still did not transfer spatial reach goals in the large grid world or solve multi-step landmark navigation in the shifting corridor rooms—confirming those remain genuine open targets for representation, option, and planning work.

Under the pre-registered decision rules, clearing both delayed-cue memory and continual-adaptability gates alongside a clean baseline replication concludes the two-cycle autonomous diagnostic campaign under the circuit-breaker budget and grounds the selective-latching learner for human-owner review ahead of whole-agent integration—while carrying zero formal acceptance standing and triggering zero direct code changes inside the repository.

---

**Study identity and evidentiary standing:**

- **Protocol:** [protocol.md](protocol.md) (`Protocol revision 1`, immutable after pre-registration).
- **Manifest:** [study-manifest.json](study-manifest.json) (`status: "completed"`, `band: "band2_diagnostic"`, `acceptance_standing: "none"`, `owner_run_authorization: "standing_refereed_adr0011"` via [PR #623](https://github.com/rbeauchamp/acorn/pull/623), [Referee accept](https://github.com/rbeauchamp/acorn/pull/623#issuecomment-7681206779), and [issue #606 delegation Item 2](https://github.com/rbeauchamp/acorn/issues/606#issuecomment-7664266763)).
- **Seed list:** [seeds.txt](seeds.txt) (`20` brand-new deterministic SHA-256-derived seeds strictly disjoint from all `120` seeds across the six prior tracked studies; zero redraws, zero exclusions).
- **Raw archive manifest:** [raw-manifest.sha256](raw-manifest.sha256) (`2,002` unedited raw observation files; SHA-256 `16cf041f3cf48405645837a2309afdf508d3e70f69868a8bc866d39fc592d58e`).
- **Immutable evaluated commit:** `a74409739c67bdf83a78908c486647f7104421ac` (landing PR [#622](https://github.com/rbeauchamp/acorn/pull/622) atop PR [#616](https://github.com/rbeauchamp/acorn/pull/616) `f16b303f`; verified byte-identical `lean/`, `packages/`, and `scripts/` to registering commit `5e5fd47a0384cc44ee093d2e6c225bc8ce9299da`, PR [#623](https://github.com/rbeauchamp/acorn/pull/623)).
- **Matrix A (standalone *cslu*, primary candidate subject) verdict:** **`OR1-MEMORY-AND-PLASTICITY-CLEARED`** (secondary flags: `FALSIFIED-ENCODER`, `FALSIFIED-MULTI-STEP-CONTROL`).
- **Matrix B (upgraded *v2.2*, pre-OR-1 baseline & feedforward zero-leakage control) verdict:** **`OR4-PLASTICITY-CLEARED`** (secondary flags: `EXPECTED-MEMORY-ABSENT`, `FALSIFIED-ENCODER`, `FALSIFIED-MULTI-STEP-CONTROL`).
- **Joint comparative disposition:** **`Rule 2 (Cycle 2/2 clearance — #17 OR-1 empirically grounded alongside OR-4 plasticity, ready for owner checkpoint #606 and CSLU-to-acorn-agent-v2 composition)`**.

## Pre-registered triage verdicts and joint disposition

### Matrix A — Primary candidate subject (standalone *cslu*, `wire-agent --agent cslu`, OR-1)

Matrix A evaluates seven strictly total, mutually exclusive rules top-to-bottom (`(1) FALSIFIED-RUNTIME` → `(2) UNEXPECTED-MEMORY-LEAK-AUDIT` → `(3) FALSIFIED-OR1-MEMORY` → `(4) FALSIFIED-OR4-PLASTICITY` → `(5) FALSIFIED-CAPACITY-EXPLORATION` → `(6) ALL-SUITE-DIAGNOSTIC-CLEARED` → `(7) OR1-MEMORY-AND-PLASTICITY-CLEARED`), while recording every triggered predicate and secondary diagnostic flag verbatim.

| Precedence & rule (standalone *cslu*) | Verdict / flag | Status | Observed values vs. pre-registered threshold | Implicated *cslu* boundary / subsystem | Triage disposition |
|---:|---|---|---|---|---|
| 1 | `FALSIFIED-RUNTIME` | **PASSED** | Max median *cslu* latency `1.54 ms/step <= 50 ms/step` (range `0.40`–`1.54 ms/step`); B4 median `RSS_100 / RSS_25 = 1.0000 <= 2.0` (`4.50 MiB` flat across all 20 seeds, max ratio `1.0000`); `M_cslu = 0`, `M_v2 = 0`, other `M_c = 0` | Compiled `Acorn.Cslu.csluWireFactory` (RTRL traces, proposer slot rewiring, Pool-1 cross units, dead-unit G&T) | Flat `4.42`–`4.63 MiB` RSS and `650.0`–`2,503.8 steps/s` (faster than *v2.2* on all 5 suites) |
| 2 | `UNEXPECTED-MEMORY-LEAK-AUDIT` | **PASSED** | Feedforward control *v2.2* B2 median `acc_J = 0.4784 < 0.60` (turn-only `0.4993`, `D = 4/8/12`: `0.4725` / `0.4868` / `0.4812`) | Wire driver / B2 stream generator (feedforward control via `v2Step_action_seam_invariant`) | Zero cue leakage confirmed on identical 20 B2 streams |
| 3 | `FALSIFIED-OR1-MEMORY` | **PASSED** | B2 median `acc_J = 0.8951 >= 0.60` (turn `0.9389`); `acc_J(12) = 0.9009 >= 0.55` (`D = 4/8/12`: `0.8801` / `0.9220` / `0.9009`); `ρ_plast = 1.2288 (20/20) >= 0.70`; B2 *R*_cum `19,776.26` vs. EF `20–0` / `20–0`; vs. *v2.2* *acc*\_J `20–0–0` (`+0.4190`), *acc*\_J(12) `20–0–0` (`+0.4162`), *R*_cum `20–0–0` (`+9,226.58`) | `Acorn.Cslu` selective latching (`csluStep32`), online RTRL (`rtrlTrace32` / `computeJPrevCosted`), Pool-1 cross binding, proposer rewiring | Primary OR-1 delayed-cue memory gate cleared 20–0 over upgraded *v2.2* |
| 4 | `FALSIFIED-OR4-PLASTICITY` | **PASSED** | B1 mean *R*_cum `67,697.35` (`0.6770`/step): vs. `uniform-random` `20–0` (`+51,452.90`), vs. `constant-action` `20–0` (`+51,446.85`), vs. *v0* `20–0` (`L_v0 = 0 < 15`), vs. *v2.2* `16–4` (`+1,870.40`); `γ_ret = 1.0207 >= 0.80`; `ρ_plast = 1.3668 (20/20)`; `τ_half = 658.5 < 3,500` | Split-pool bank (`32` Pool-0 + `32` Pool-1) + unified `R2A2Cap` self-scaling log step sizes | Zero OR-4 regression — outperforms *v2.2* (`16–4`, `γ_ret = 1.0207`) on B1 |
| 5 | `FALSIFIED-CAPACITY-EXPLORATION` | **PASSED** | B4 full-stream *R*_cum `446,645.00` (`0.4466`/step): vs. EF `20–0` / `20–0`, vs. *v0* `20–0` (`L_v0 = 0 < 15`), vs. *v2.2* `19–1` (`+10,049.25`); Visit 3 vs. random `20–0` (`+108,468.70`); `γ_ret = 1.0204 >= 0.80`; `ρ_plast = 1.0090 (20/20)`; `τ_half = 256.0 < 3,500` | Split-pool G&T + selective latching + adaptive slot rewiring over `50`-regime revisits | Zero B4 regression — outperforms *v2.2* (`19–1`, `γ_ret = 1.0204`) across Visits 0–3 |
| 6 | `ALL-SUITE-DIAGNOSTIC-CLEARED` | **NOT MET** | Rules (1)–(5) all passed; secondary flags `FALSIFIED-ENCODER`=TRIGGERED, `FALSIFIED-MULTI-STEP-CONTROL`=TRIGGERED | Shared `32`-bucket hashed encoder (Suite A) & absent options/planning (B3) | Partitioned into Rule 7 (`OR1-MEMORY-AND-PLASTICITY-CLEARED`) |
| 7 | `OR1-MEMORY-AND-PLASTICITY-CLEARED` | **ASSIGNED (PRIMARY)** | Rules (1)–(5) all PASSED with secondary flags `FALSIFIED-ENCODER`, `FALSIFIED-MULTI-STEP-CONTROL` | Core OR-1 delayed-cue memory, OR-4 B1/B4 plasticity non-regression, and compiled runtime/RSS | Clears Band-2 Cycle `2/2` (Joint Rule 2) and grounds `#17` for `#606` owner review & `acorn-agent-v2` composition |
| Sec. 1 | `FALSIFIED-ENCODER` | **TRIGGERED (secondary)** | Suite A primary reach *I*: vs. `uniform-random` `0/0/20`, vs. `constant-action` `0/0/20`, vs. *v0* `0/0/20` (`mean reach_I = 0.00`); secondary total reward `31.00` | Shared `32`-bucket hashed token projection (`encodeObsCosted`) | High-token spatial representation remains open under **OR-2** ([#18](https://github.com/rbeauchamp/acorn/issues/18)) |
| Sec. 2 | `FALSIFIED-MULTI-STEP-CONTROL` | **TRIGGERED (secondary)** | B3 mean `17.20` vs. `uniform-random` `233.10` (`0–20`), vs. *v0* `40.05` (`1–18`); `τ_half = 25,000.0`; `ρ_plast = undefined (no early learning) (0/20)` | Explicit structural boundary: standalone *cslu* has no option/planning loop | Multi-step landmark navigation remains open under **OR-2** ([#18](https://github.com/rbeauchamp/acorn/issues/18)) and **OR-3** ([#15](https://github.com/rbeauchamp/acorn/issues/15)) |

### Matrix B — Upgraded pre-OR-1 baseline and feedforward zero-leakage control (*v2.2*, `wire-agent --agent v2`)

Upgraded *v2.2* evaluated under the exact 7-rule feedforward Matrix of [r2a2cap-or4-band2-diagnostic](../r2a2cap-or4-band2-diagnostic/protocol.md#matrix-a--primary-candidate-subject-r2a2cap-or-4) cleanly replicated Cycle `1/2` out of sample with primary verdict **`OR4-PLASTICITY-CLEARED`** (secondary flags: `EXPECTED-MEMORY-ABSENT`, `FALSIFIED-ENCODER`, `FALSIFIED-MULTI-STEP-CONTROL`; max median latency `1.92 ms/step`, B4 `RSS_100 / RSS_25 = 1.0000`, B1 mean `65,826.95` with `ρ_plast = 1.6606 (20/20)` and `τ_half = 620.5`, B2 mean `10,549.67` with median `acc_J = 0.4784 < 0.60` confirming zero cue leakage, B3 mean `12.90`, B4 mean `436,595.75` with `ρ_plast = 0.9872 (20/20)` and `τ_half = 324.5`).

### Head-to-head excess retention (`γ_ret`) and compiled resource comparison (*cslu* vs. upgraded *v2.2*)

On both purely continual-plasticity suites (B1 and B4), standalone *cslu* not only cleared the pre-registered `γ_ret >= 0.80` non-regression floor on `20/20` seeds, it exceeded `1.00` in both median and mean (outperforming *v2.2*): **B1** median `γ_ret = 1.0207` (mean `1.0392`, range `[0.9627, 1.1501]`, descriptive mean boot 95% CI `[1.0163, 1.0636]`); **B4** median `γ_ret = 1.0204` (mean `1.0240`, range `[0.9960, 1.0600]`, descriptive mean boot 95% CI `[1.0173, 1.0314]`). Each paired resource column below reports the paired per-seed mean alongside its descriptive 10,000-resample percentile bootstrap 95% CI over that paired per-seed mean, with the across-seed median in parentheses.

| Suite | Valid pairs | Mean latency ratio (*cslu* / *v2*) [mean boot 95% CI] (med) | Mean `Δus/step` (*cslu* − *v2*) [mean boot 95% CI] (med) | Mean `ΔRSS` MiB (*cslu* − *v2*) [mean boot 95% CI] (med) |
|---|---:|---|---|---|
| Suite A (GridWorld) | 20/20 | 0.80× [0.79×, 0.81×] (0.79×) | -392.4 [-411.6, -371.9] (-404.8) | -0.00 [-0.01, +0.00] (+0.00) |
| B1 (Bandit, 100k) | 20/20 | 0.60× [0.59×, 0.60×] (0.60×) | -300.6 [-303.9, -297.3] (-302.0) | +0.01 [+0.01, +0.03] (+0.01) |
| B2 (Delayed-Cue, 200k) | 20/20 | 0.74× [0.74×, 0.74×] (0.74×) | -141.4 [-143.1, -139.8] (-141.7) | +0.14 [+0.13, +0.15] (+0.14) |
| B3 (Corridor, 500k) | 20/20 | 0.63× [0.63×, 0.64×] (0.63×) | -239.1 [-240.8, -237.2] (-239.1) | +0.10 [+0.09, +0.11] (+0.09) |
| B4 (Revisiting, 1M) | 20/20 | 0.61× [0.60×, 0.62×] (0.60×) | -293.3 [-298.9, -286.6] (-298.9) | +0.01 [-0.00, +0.02] (+0.02) |

### Joint comparative disposition and evidentiary boundaries

- **Joint disposition:** **`Rule 2 (Cycle 2/2 clearance — #17 OR-1 empirically grounded alongside OR-4 plasticity, ready for owner checkpoint #606 and CSLU-to-acorn-agent-v2 composition)`**.
- **What this study establishes:** At immutable commit `a74409739c67bdf83a78908c486647f7104421ac` (PR [#616](https://github.com/rbeauchamp/acorn/pull/616) `f16b303f` through PR [#622](https://github.com/rbeauchamp/acorn/pull/622) `a7440973`), compiled standalone `wire-agent --agent cslu` (`cslu-v1`) clears `OR1-MEMORY-AND-PLASTICITY-CLEARED` out of sample across `20` fresh seeds (`37,375,123` unbroken *cslu* steps within `188,346,242` total study steps): breaking far above the `0.50` feedforward ceiling on B2 (`acc_J = 0.8951`, turn-only `0.9389`, `D = 4/8/12 = 0.8801/0.9220/0.9009`, `ρ_plast = 1.2288`) and sweeping upgraded feedforward *v2.2* `20–0` on both B2 *acc*\_J (`+0.4190`) and B2 *R*\_cum (`+9,226.58`) while *v2.2* simultaneously confirms `EXPECTED-MEMORY-ABSENT` (`acc_J = 0.4784 < 0.60`) and replicates `OR4-PLASTICITY-CLEARED` on the exact same `20` streams; preserving and slightly exceeding *v2.2*'s OR-4 continual plasticity on B1 (`γ_ret = 1.0207`, `16–4` vs. *v2.2*) and million-step B4 (`γ_ret = 1.0204`, `19–1` vs. *v2.2*, `ρ_plast = 1.0090`); and running in `0.40`–`1.54 ms/step` (`0.60×`–`0.79×` *v2.2*'s latency, `18.0×`–`28.6×` faster than frozen *v0*) inside a flat `4.42`–`4.63 MiB` RSS envelope (`RSS_100 / RSS_25 = 1.0000`). Because Cycle `2/2` reaches the autonomous circuit-breaker cap (`band2_cycles: 2 / 2` in [autonomous-budget.json](../autonomous-budget.json)), this concludes the two-cycle autonomous diagnostic campaign for human-owner checkpoint review at [#606](https://github.com/rbeauchamp/acorn/issues/606) ahead of `#17` CSLU composition into `acorn-agent-v2`.
- **What this study does not establish:** `acceptance_standing: "none"`. It does not alter any Band-1 formal proof, weaken `policy: forbid` in `.no-mistakes.yaml`, change [prior-art review](../../prior-art-review.md#current-default-qualification), populate `docs/pareto-frontier.json` Stage-2 cells, certify integrated `acorn-agent-v2` behavior (standalone *cslu* has not yet been composed into `acorn-agent-v2`), or authorize Class-C hyperparameter promotion without explicit human-owner confirmation ([ADR-0011](../../adr/0011-mechanism-backed-autonomy-and-provenance-budget.md) §3 and [ADR-0009](../../adr/0009-band-2-autopsy-and-read-only-phase-0-comparators.md) Decision 3).

## Suite-level results

### Arm-level performance across all five suites

All five comparators were evaluated across the `20` pre-registered seeds in [seeds.txt](seeds.txt) (`500/500` runs valid, `0` failed, `188,346,242` total unbroken wire steps). Suite A steps vary per seed because achieved goals end attempts early (maximum `136,000` steps); Suite B horizons are exact (`100,000`, `200,000`, `500,000`, and `1,000,000` steps).

| Suite | Comparator | Valid / 20 | Mean cumulative reward | Median cumulative reward | Range [min, max] | Mean reward/step | Suite-specific diagnostic summary |
|---|---|---:|---:|---:|---|---:|---|
| Suite A (GridWorld) | *cslu* | 20/20 (M=0) | 31.00 | 31.00 | [21.00, 39.00] | 0.000493 | reach *I* = 0.00 (med 0.00); reach = 0.00, collect/craft = 23.00, survive = 8.00; mean steps = 68,756.1 |
| Suite A (GridWorld) | *v2* | 20/20 (M=0) | 31.60 | 32.00 | [23.00, 38.00] | 0.000510 | reach *I* = -183.05 (med 0.00); reach = 0.15, collect/craft = 23.45, survive = 8.00; mean steps = 66,703.5 |
| Suite A (GridWorld) | *v0* | 20/20 (M=0) | 32.00 | 32.00 | [21.00, 40.00] | 0.000549 | reach *I* = 0.00 (med 0.00); reach = 0.00, collect/craft = 24.00, survive = 8.00; mean steps = 65,289.5 |
| Suite A (GridWorld) | `uniform-random` | 20/20 (M=0) | 26.70 | 24.00 | [8.00, 40.00] | 0.000459 | reach *I* = -554.40 (med 0.00); reach = 0.20, collect/craft = 18.50, survive = 8.00; mean steps = 80,562.9 |
| Suite A (GridWorld) | `constant-action` | 20/20 (M=0) | 8.00 | 8.00 | [8.00, 8.00] | 0.000059 | reach *I* = 0.00 (med 0.00); reach = 0.00, collect/craft = 0.00, survive = 8.00; mean steps = 136,000.0 |
| B1 (Bandit, 100k) | *cslu* | 20/20 (M=0) | 67,697.35 | 67,957.50 | [62,282.00, 71,672.00] | 0.676974 | early excess +0.40645, late +0.55617; `τ_half` = 658.5; `ρ_plast` = 1.3668 (20/20) |
| B1 (Bandit, 100k) | *v2* | 20/20 (M=0) | 65,826.95 | 66,293.50 | [61,696.00, 70,321.00] | 0.658270 | early excess +0.33416, late +0.54247; `τ_half` = 620.5; `ρ_plast` = 1.6606 (20/20) |
| B1 (Bandit, 100k) | *v0* | 20/20 (M=0) | 18,163.25 | 18,226.50 | [17,460.00, 18,875.00] | 0.181633 | early excess +0.01131, late +0.02720; `τ_half` = 5,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B1 (Bandit, 100k) | `uniform-random` | 20/20 (M=0) | 16,244.45 | 16,227.50 | [16,109.00, 16,434.00] | 0.162444 | early excess +0.00000, late +0.00000; `τ_half` = 5,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B1 (Bandit, 100k) | `constant-action` | 20/20 (M=0) | 16,250.50 | 16,217.50 | [16,041.00, 16,597.00] | 0.162505 | early excess +0.00029, late +0.00090; `τ_half` = 5,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B2 (Delayed-Cue, 200k) | *cslu* | 20/20 (M=0) | 19,776.26 | 19,762.38 | [18,817.90, 20,718.04] | 0.098881 | med acc_J = 0.8951 (turn 0.9389; D=4/8/12: 0.8801/0.9220/0.9009); `τ_half` = 645.0; `ρ_plast` = 1.2288 (20/20) |
| B2 (Delayed-Cue, 200k) | *v2* | 20/20 (M=0) | 10,549.67 | 10,586.88 | [10,094.34, 10,859.76] | 0.052748 | med acc_J = 0.4784 (turn 0.4993; D=4/8/12: 0.4725/0.4868/0.4812); `τ_half` = 250.0; `ρ_plast` = 1.1074 (20/20) |
| B2 (Delayed-Cue, 200k) | *v0* | 20/20 (M=0) | 7,936.92 | 7,946.53 | [6,238.54, 8,735.04] | 0.039685 | med acc_J = 0.4616 (turn 0.4992; D=4/8/12: 0.4578/0.4604/0.4734); `τ_half` = 250.0; `ρ_plast` = 1.3160 (20/20) |
| B2 (Delayed-Cue, 200k) | `uniform-random` | 20/20 (M=0) | -428.32 | -424.73 | [-495.48, -329.72] | -0.002142 | med acc_J = 0.2505 (turn 0.5026; D=4/8/12: 0.2490/0.2469/0.2474); `τ_half` = 50,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B2 (Delayed-Cue, 200k) | `constant-action` | 20/20 (M=0) | -522.23 | -531.98 | [-586.48, -435.48] | -0.002611 | med acc_J = 0.4956 (turn 0.4956; D=4/8/12: 0.4961/0.4968/0.4967); `τ_half` = 50,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B3 (Corridor, 500k) | *cslu* | 20/20 (M=0) | 17.20 | 17.00 | [6.00, 27.00] | 0.000034 | early excess -0.00041, late -0.00044; `τ_half` = 25,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B3 (Corridor, 500k) | *v2* | 20/20 (M=0) | 12.90 | 12.50 | [7.00, 26.00] | 0.000026 | early excess -0.00043, late -0.00044; `τ_half` = 25,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B3 (Corridor, 500k) | *v0* | 20/20 (M=0) | 40.05 | 39.00 | [15.00, 59.00] | 0.000080 | early excess -0.00036, late -0.00041; `τ_half` = 25,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B3 (Corridor, 500k) | `uniform-random` | 20/20 (M=0) | 233.10 | 232.00 | [210.00, 262.00] | 0.000466 | early excess +0.00000, late +0.00000; `τ_half` = 25,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B3 (Corridor, 500k) | `constant-action` | 20/20 (M=0) | 0.00 | 0.00 | [0.00, 0.00] | 0.000000 | early excess -0.00046, late -0.00047; `τ_half` = 25,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B4 (Revisiting, 1M) | *cslu* | 20/20 (M=0) | 446,645.00 | 446,634.50 | [441,620.00, 452,732.00] | 0.446645 | visits r/step [0.44306, 0.44663, 0.44898, 0.44790]; `τ_half` = 256.0; `ρ_plast` = 1.0090 (20/20) |
| B4 (Revisiting, 1M) | *v2* | 20/20 (M=0) | 436,595.75 | 438,543.00 | [420,628.00, 446,348.00] | 0.436596 | visits r/step [0.43887, 0.43571, 0.43692, 0.43488]; `τ_half` = 324.5; `ρ_plast` = 0.9872 (20/20) |
| B4 (Revisiting, 1M) | *v0* | 20/20 (M=0) | 208,795.65 | 225,525.50 | [70,553.00, 280,484.00] | 0.208796 | visits r/step [0.22778, 0.20963, 0.19374, 0.20403]; `τ_half` = 1,589.5; `ρ_plast` = 0.9602 (20/20) |
| B4 (Revisiting, 1M) | `uniform-random` | 20/20 (M=0) | 13,891.20 | 13,878.00 | [13,668.00, 14,133.00] | 0.013891 | visits r/step [0.01381, 0.01387, 0.01386, 0.01403]; `τ_half` = 5,000.0; `ρ_plast` = undefined (no early learning) (0/20) |
| B4 (Revisiting, 1M) | `constant-action` | 20/20 (M=0) | 0.00 | 0.00 | [0.00, 0.00] | 0.000000 | visits r/step [0.00000, 0.00000, 0.00000, 0.00000]; `τ_half` = 5,000.0; `ρ_plast` = undefined (no early learning) (0/20) |

### Paired comparisons — primary subject standalone *cslu* (*cslu* minus comparator, 20 paired seeds)

Win counts (*W*), losses (*L*), ties (*T*), and missing pairs (*M*) are exact across the 20 paired seeds. Exact Clopper–Pearson 95% intervals (`[lower(W), upper(W+M)]`, conservatively rounded outward to 3 dp) give finite-sample uncertainty on the population win fraction. Mean paired differences and `τ_half` median differences carry descriptive 10,000-resample percentile bootstrap 95% CIs (`SHA-256("acorn/cslu-or1-band2-diagnostic/r1/bootstrap")`, never exact bounds).

| Suite & metric | Comparator | W / L / T / M | Exact Clopper–Pearson 95% CI | Mean diff *D* (*cslu* − comp) | Descriptive bootstrap 95% CI | Median `Δτ_half` [95% CI] |
|---|---|---|---:|---:|---|---|
| Suite A: reach *I* (primary) | *v2* | 0 / 0 / 20 / 0 | [0.000, 0.169] | +183.05 | [+0.00, +434.65] | — |
| Suite A: reach *I* (primary) | *v0* | 0 / 0 / 20 / 0 | [0.000, 0.169] | +0.00 | [+0.00, +0.00] | — |
| Suite A: reach *I* (primary) | `uniform-random` | 0 / 0 / 20 / 0 | [0.000, 0.169] | +554.40 | [+134.05, +1,075.10] | — |
| Suite A: reach *I* (primary) | `constant-action` | 0 / 0 / 20 / 0 | [0.000, 0.169] | +0.00 | [+0.00, +0.00] | — |
| Suite A: total reward (secondary) | *v2* | 6 / 9 / 5 / 0 | [0.118, 0.543] | -0.60 | [-3.40, +2.10] | — |
| Suite A: total reward (secondary) | *v0* | 7 / 12 / 1 / 0 | [0.153, 0.593] | -1.00 | [-3.30, +1.35] | — |
| Suite A: total reward (secondary) | `uniform-random` | 12 / 8 / 0 / 0 | [0.360, 0.809] | +4.30 | [-0.45, +9.10] | — |
| Suite A: total reward (secondary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +23.00 | [+20.75, +25.20] | — |
| B1: total reward (primary) | *v2* | 16 / 4 / 0 / 0 | [0.563, 0.943] | +1,870.40 | [+775.44, +3,003.84] | +42.0 [-47.0, +68.0] |
| B1: total reward (primary) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +49,534.10 | [+48,541.30, +50,489.11] | -4,341.5 [-4,408.0, -4,313.5] |
| B1: total reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +51,452.90 | [+50,476.09, +52,365.01] | -4,341.5 [-4,408.0, -4,313.5] |
| B1: total reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +51,446.85 | [+50,405.74, +52,385.15] | -4,341.5 [-4,408.0, -4,313.5] |
| B2: total reward (primary) | *v2* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +9,226.58 | [+9,009.71, +9,446.14] | +395.0 [+237.5, +511.5] |
| B2: total reward (primary) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +11,839.33 | [+11,496.07, +12,194.67] | +395.0 [+237.5, +511.5] |
| B2: total reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +20,204.57 | [+20,003.19, +20,407.14] | -49,355.0 [-49,512.5, -49,238.5] |
| B2: total reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +20,298.49 | [+20,106.77, +20,495.88] | -49,355.0 [-49,512.5, -49,238.5] |
| B2: overall acc_J (OR-1 gate) | *v2* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +0.4190 | [+0.4114, +0.4269] | — |
| B2: longest-gap acc_J(12) (OR-1) | *v2* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +0.4162 | [+0.4043, +0.4275] | — |
| B3: total reward (primary) | *v2* | 14 / 6 / 0 / 0 | [0.457, 0.882] | +4.30 | [+1.40, +7.25] | +0.0 [+0.0, +0.0] |
| B3: total reward (primary) | *v0* | 1 / 18 / 1 / 0 | [0.001, 0.249] | -22.85 | [-27.45, -17.70] | +0.0 [+0.0, +0.0] |
| B3: total reward (primary) | `uniform-random` | 0 / 20 / 0 / 0 | [0.000, 0.169] | -215.90 | [-223.30, -208.75] | +0.0 [+0.0, +0.0] |
| B3: total reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +17.20 | [+14.95, +19.50] | +0.0 [+0.0, +0.0] |
| B4: full-stream reward (primary) | *v2* | 19 / 1 / 0 / 0 | [0.751, 0.999] | +10,049.25 | [+7,274.66, +13,070.42] | -61.5 [-87.5, -48.0] |
| B4: full-stream reward (primary) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +237,849.35 | [+214,475.78, +264,774.36] | -1,336.5 [-1,513.0, -1,033.5] |
| B4: full-stream reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +432,753.80 | [+431,471.22, +434,075.72] | -4,744.0 [-4,748.5, -4,733.0] |
| B4: full-stream reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +446,645.00 | [+445,343.28, +447,955.66] | -4,744.0 [-4,748.5, -4,733.0] |
| B4: Visit 3 reward (primary gate) | *v2* | 18 / 2 / 0 / 0 | [0.683, 0.988] | +3,254.35 | [+2,128.49, +4,482.26] | — |
| B4: Visit 3 reward (primary gate) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +60,968.30 | [+51,417.87, +70,963.69] | — |
| B4: Visit 3 reward (primary gate) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +108,468.70 | [+108,002.28, +108,908.81] | — |
| B4: Visit 3 reward (primary gate) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +111,975.55 | [+111,499.70, +112,425.66] | — |

### Paired comparisons — pre-OR-1 baseline upgraded *v2.2* (*v2* minus comparator, 20 paired seeds)

Win counts (*W*), losses (*L*), ties (*T*), and missing pairs (*M*) are exact across the 20 paired seeds. Exact Clopper–Pearson 95% intervals (`[lower(W), upper(W+M)]`, conservatively rounded outward to 3 dp) give finite-sample uncertainty on the population win fraction. Mean paired differences and `τ_half` median differences carry descriptive 10,000-resample percentile bootstrap 95% CIs (`SHA-256("acorn/cslu-or1-band2-diagnostic/r1/bootstrap")`, never exact bounds).

| Suite & metric | Comparator | W / L / T / M | Exact Clopper–Pearson 95% CI | Mean diff *D* (*v2* − comp) | Descriptive bootstrap 95% CI | Median `Δτ_half` [95% CI] |
|---|---|---|---:|---:|---|---|
| Suite A: reach *I* (primary) | *v0* | 0 / 0 / 20 / 0 | [0.000, 0.169] | -183.05 | [-434.65, +0.00] | — |
| Suite A: reach *I* (primary) | `uniform-random` | 0 / 0 / 20 / 0 | [0.000, 0.169] | +371.35 | [-165.75, +973.80] | — |
| Suite A: reach *I* (primary) | `constant-action` | 0 / 0 / 20 / 0 | [0.000, 0.169] | -183.05 | [-423.55, +0.00] | — |
| Suite A: total reward (secondary) | *v0* | 7 / 12 / 1 / 0 | [0.153, 0.593] | -0.40 | [-2.80, +2.35] | — |
| Suite A: total reward (secondary) | `uniform-random` | 13 / 7 / 0 / 0 | [0.407, 0.847] | +4.90 | [+0.30, +9.70] | — |
| Suite A: total reward (secondary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +23.60 | [+21.55, +25.60] | — |
| B1: total reward (primary) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +47,663.70 | [+46,686.04, +48,598.96] | -4,379.5 [-4,410.0, -4,332.0] |
| B1: total reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +49,582.50 | [+48,605.66, +50,556.35] | -4,379.5 [-4,410.0, -4,332.0] |
| B1: total reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +49,576.45 | [+48,569.15, +50,528.07] | -4,379.5 [-4,410.0, -4,332.0] |
| B2: total reward (primary) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +2,612.75 | [+2,330.62, +2,929.40] | +0.0 [+0.0, +0.0] |
| B2: total reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +10,977.99 | [+10,891.09, +11,057.65] | -49,750.0 [-49,750.0, -49,750.0] |
| B2: total reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +11,071.90 | [+10,977.45, +11,157.80] | -49,750.0 [-49,750.0, -49,750.0] |
| B3: total reward (primary) | *v0* | 0 / 20 / 0 / 0 | [0.000, 0.169] | -27.15 | [-32.25, -21.80] | +0.0 [+0.0, +0.0] |
| B3: total reward (primary) | `uniform-random` | 0 / 20 / 0 / 0 | [0.000, 0.169] | -220.20 | [-227.25, -213.60] | +0.0 [+0.0, +0.0] |
| B3: total reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +12.90 | [+10.95, +15.05] | +0.0 [+0.0, +0.0] |
| B4: full-stream reward (primary) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +227,800.10 | [+203,983.81, +255,259.99] | -1,230.0 [-1,465.5, -976.0] |
| B4: full-stream reward (primary) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +422,704.55 | [+419,463.26, +425,688.98] | -4,675.5 [-4,689.0, -4,656.5] |
| B4: full-stream reward (primary) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +436,595.75 | [+433,355.05, +439,567.13] | -4,675.5 [-4,689.0, -4,656.5] |
| B4: Visit 3 reward (primary gate) | *v0* | 20 / 0 / 0 / 0 | [0.831, 1.000] | +57,713.95 | [+48,020.15, +68,597.18] | — |
| B4: Visit 3 reward (primary gate) | `uniform-random` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +105,214.35 | [+103,868.65, +106,389.33] | — |
| B4: Visit 3 reward (primary gate) | `constant-action` | 20 / 0 / 0 / 0 | [0.831, 1.000] | +108,721.20 | [+107,389.14, +109,926.22] | — |

### Suite B plasticity, recovery half-life, delayed-cue memory, and revisiting dynamics

| Suite (`δ_stream`, block) | Arm | Mean early excess | Mean late excess | Mean `Δ_plast` [boot 95% CI] | Study med `ρ_plast` (defined/20) | Study med `τ_half` (steps) |
|---|---|---:|---:|---|---|---:|
| B1 (`0.05`, 5k) | *cslu* | +0.40645 | +0.55617 | +0.14972 [+0.12585, +0.17259] | 1.3668 (20/20) | 658.5 |
| B1 (`0.05`, 5k) | *v2* | +0.33416 | +0.54247 | +0.20831 [+0.17606, +0.23741] | 1.6606 (20/20) | 620.5 |
| B1 (`0.05`, 5k) | *v0* | +0.01131 | +0.02720 | +0.01588 [+0.01048, +0.02188] | undefined (no early learning) (0/20) | 5,000.0 |
| B1 (`0.05`, 5k) | `uniform-random` | +0.00000 | +0.00000 | +0.00000 [+0.00000, +0.00000] | undefined (no early learning) (0/20) | 5,000.0 |
| B1 (`0.05`, 5k) | `constant-action` | +0.00029 | +0.00090 | +0.00061 [-0.00076, +0.00199] | undefined (no early learning) (0/20) | 5,000.0 |
| B2 (`0.015`, 50k) | *cslu* | +0.08745 | +0.10680 | +0.01935 [+0.01709, +0.02165] | 1.2288 (20/20) | 645.0 |
| B2 (`0.015`, 50k) | *v2* | +0.05058 | +0.05648 | +0.00590 [+0.00475, +0.00706] | 1.1074 (20/20) | 250.0 |
| B2 (`0.015`, 50k) | *v0* | +0.03395 | +0.04448 | +0.01054 [+0.00702, +0.01381] | 1.3160 (20/20) | 250.0 |
| B2 (`0.015`, 50k) | `uniform-random` | +0.00000 | +0.00000 | +0.00000 [+0.00000, +0.00000] | undefined (no early learning) (0/20) | 50,000.0 |
| B2 (`0.015`, 50k) | `constant-action` | -0.00042 | -0.00047 | -0.00005 [-0.00044, +0.00035] | undefined (no early learning) (0/20) | 50,000.0 |
| B3 (`0.005`, 25k) | *cslu* | -0.00041 | -0.00044 | -0.00003 [-0.00006, +0.00001] | undefined (no early learning) (0/20) | 25,000.0 |
| B3 (`0.005`, 25k) | *v2* | -0.00043 | -0.00044 | -0.00002 [-0.00005, +0.00002] | undefined (no early learning) (0/20) | 25,000.0 |
| B3 (`0.005`, 25k) | *v0* | -0.00036 | -0.00041 | -0.00005 [-0.00009, +0.00000] | undefined (no early learning) (0/20) | 25,000.0 |
| B3 (`0.005`, 25k) | `uniform-random` | +0.00000 | +0.00000 | +0.00000 [+0.00000, +0.00000] | undefined (no early learning) (0/20) | 25,000.0 |
| B3 (`0.005`, 25k) | `constant-action` | -0.00046 | -0.00047 | -0.00000 [-0.00004, +0.00003] | undefined (no early learning) (0/20) | 25,000.0 |
| B4 (`0.05`, 5k) | *cslu* | +0.42925 | +0.43387 | +0.00462 [+0.00131, +0.00805] | 1.0090 (20/20) | 256.0 |
| B4 (`0.05`, 5k) | *v2* | +0.42506 | +0.42086 | -0.00420 [-0.00854, -0.00004] | 0.9872 (20/20) | 324.5 |
| B4 (`0.05`, 5k) | *v0* | +0.21397 | +0.19000 | -0.02397 [-0.06623, +0.01584] | 0.9602 (20/20) | 1,589.5 |
| B4 (`0.05`, 5k) | `uniform-random` | +0.00000 | +0.00000 | +0.00000 [+0.00000, +0.00000] | undefined (no early learning) (0/20) | 5,000.0 |
| B4 (`0.05`, 5k) | `constant-action` | -0.01381 | -0.01403 | -0.00022 [-0.00034, -0.00009] | undefined (no early learning) (0/20) | 5,000.0 |

**B2 delayed-cue T-junction accuracy by distractor gap (across-seed medians and means):**

| Comparator | Median overall acc_J (mean) | Median turn-only accuracy (mean) | Gap D = 4 med (mean) | Gap D = 8 med (mean) | Gap D = 12 med (mean) |
|---|---:|---:|---:|---:|---:|
| *cslu* | 0.8951 (0.8959) | 0.9389 (0.9376) | 0.8801 (0.8805) | 0.9220 (0.9206) | 0.9009 (0.8978) |
| *v2* | 0.4784 (0.4769) | 0.4993 (0.5000) | 0.4725 (0.4703) | 0.4868 (0.4862) | 0.4812 (0.4817) |
| *v0* | 0.4616 (0.4582) | 0.4992 (0.4986) | 0.4578 (0.4564) | 0.4604 (0.4568) | 0.4734 (0.4700) |
| `uniform-random` | 0.2505 (0.2505) | 0.5026 (0.5021) | 0.2490 (0.2507) | 0.2469 (0.2505) | 0.2474 (0.2497) |
| `constant-action` | 0.4956 (0.4971) | 0.4956 (0.4971) | 0.4961 (0.4978) | 0.4968 (0.4959) | 0.4967 (0.4965) |

**B4 revisiting-world per-visit mean reward/step and excess over `uniform-random` (cycles 0–3, 50 regimes × 5,000 steps per cycle):**

| Comparator | Visit 0 r/step (excess) | Visit 1 r/step (excess) | Visit 2 r/step (excess) | Visit 3 r/step (excess) |
|---|---:|---:|---:|---:|
| *cslu* | 0.44306 (+0.42925) | 0.44663 (+0.43277) | 0.44898 (+0.43512) | 0.44790 (+0.43387) |
| *v2* | 0.43887 (+0.42506) | 0.43571 (+0.42184) | 0.43692 (+0.42306) | 0.43488 (+0.42086) |
| *v0* | 0.22778 (+0.21397) | 0.20963 (+0.19576) | 0.19374 (+0.17988) | 0.20403 (+0.19000) |
| `uniform-random` | 0.01381 (+0.00000) | 0.01387 (+0.00000) | 0.01386 (+0.00000) | 0.01403 (+0.00000) |
| `constant-action` | 0.00000 (-0.01381) | 0.00000 (-0.01387) | 0.00000 (-0.01386) | 0.00000 (-0.01403) |

### Descriptive cross-seed reference: standalone *cslu* vs. Cycle 1/2 upgraded *v2.2* and *v0*

Per [protocol.md](protocol.md#pre-registered-metrics-and-statistical-uncertainty), the table below is strictly a **descriptive cross-seed reference** across disjoint 20-seed draws comparing Cycle `2/2` standalone *cslu* and *v2.2* (`a7440973` draw, this study) against Cycle `1/2` upgraded *v2.2* and frozen *v0* in [v2-or4-band2-diagnostic/results.md](../v2-or4-band2-diagnostic/results.md) (`28d66db7` draw).

| Suite | Cycle `1/2` *v2.2* (`28d66db7` draw) | Cycle `2/2` *v2.2* (`a7440973` draw) | Cycle `2/2` *cslu* (`a7440973` draw) | Descriptive shift (*cslu* vs. Cycle `2/2` *v2.2*) | Frozen *v0* Cycle `1/2` → Cycle `2/2` |
|---|---:|---:|---:|---|---:|
| Suite A (secondary total reward; reach *I*) | 31.80 (`I = 0.00`) | 31.60 (`I = -183.05`) | 31.00 (`I = 0.00`) | -0.60 secondary (reach still falsified) | 30.45 → 32.00 |
| B1 (mean reward; `τ_half`; `ρ_plast`) | 65,491.95 (`630.0`; `1.6766 (20/20)`) | 65,826.95 (`620.5`; `1.6606 (20/20)`) | 67,697.35 (`658.5`; `1.3668 (20/20)`) | +1,870.40 (`γ_ret = 1.0207`) | 18,718.75 → 18,163.25 |
| B2 (mean reward; *acc_J*; *turn_acc*) | 10,556.11 (`0.4782`; `0.5000`) | 10,549.67 (`0.4784`; `0.4993`) | 19,776.26 (`0.8951`; `0.9389`) | +9,226.58 (`1.87×`, `Δacc_J = +0.4190`) | 7,849.78 → 7,936.92 |
| B3 (mean reward; vs. random) | 10.20 (`0–20` vs. `237.00`) | 12.90 (`0–20` vs. `233.10`) | 17.20 (`0–20` vs. `233.10`) | +4.30 (no options/planning loop) | 40.10 → 40.05 |
| B4 (mean reward; `τ_half`; `ρ_plast`) | 436,828.50 (`332.0`; `0.9756 (20/20)`) | 436,595.75 (`324.5`; `0.9872 (20/20)`) | 446,645.00 (`256.0`; `1.0090 (20/20)`) | +10,049.25 (`γ_ret = 1.0204`) | 219,713.85 → 208,795.65 |

## Host resource observations

The figures below are **observations of one execution host** (`Apple M5 Max`, `18` CPU cores, `128 GiB` RAM, `macOS 27.2.1 (26B131)`, `16` concurrent worker processes) captured per child process via `/usr/bin/time -l` and host wall-clock timing; they are not formal performance bounds. Across all `500` runs (`188,346,242` unbroken wire steps), total host wall-clock elapsed time was **31,453.8 s** (8.74 hours <= `14` h budget; cumulative per-run elapsed time `503,247.7 s` = `139.79` core-hours <= `160` core-h budget: *v0* `450,319.0 s`, *v2* `27,849.8 s`, *cslu* `17,965.8 s`, `uniform-random` `3,257.1 s`, `constant-action` `3,856.0 s`), with maximum single-run elapsed time `13,944.3 s` (*v0* on B4), `763.4 s` (*v2* on B4), and `495.1 s` (*cslu* on B4). Compared with frozen *v0*, standalone *cslu* ran **18.0×–28.6× faster** and used **32.6×–51.0× less memory** (`4.42`–`4.63 MiB` peak RSS; `650.0`–`2,503.8 steps/s`). Relative to upgraded *v2.2* (`4.28`–`4.64 MiB`, `521.8`–`1,851.5 steps/s`, which runs `R2A2Cap` plus decoupled `DiagonalRtu` and `SmdpOptionPlanner` seams), standalone *cslu* ran faster on every suite (across-seed median latency ratio `0.60×`–`0.79×` *v2.2*, with `+0.00` to `+0.14 MiB` peak RSS delta).

| Suite | Comparator | Median us/step [min, max] | Median steps/s | Median peak RSS, MiB [min, max] |
|---|---|---|---:|---|
| Suite A (GridWorld) | *cslu* | 1,538.4 [1,469.7, 1,586.6] | 650.0 | 4.63 [4.62, 4.66] |
| Suite A (GridWorld) | *v2* | 1,916.4 [1,862.0, 1,972.4] | 521.8 | 4.64 [4.61, 4.67] |
| Suite A (GridWorld) | *v0* | 27,627.4 [24,902.3, 28,570.3] | 36.2 | 236.50 [233.05, 239.73] |
| Suite A (GridWorld) | `uniform-random` | 929.8 [877.3, 991.1] | 1,075.5 | 1.84 [1.84, 1.84] |
| Suite A (GridWorld) | `constant-action` | 930.9 [882.6, 963.3] | 1,074.2 | 1.84 [1.83, 1.84] |
| B1 (Bandit, 100k) | *cslu* | 446.1 [441.5, 455.0] | 2,241.5 | 4.52 [4.48, 4.56] |
| B1 (Bandit, 100k) | *v2* | 747.1 [739.0, 757.9] | 1,338.6 | 4.50 [4.47, 4.53] |
| B1 (Bandit, 100k) | *v0* | 11,059.1 [9,084.3, 11,734.3] | 90.4 | 203.04 [173.77, 214.09] |
| B1 (Bandit, 100k) | `uniform-random` | 43.7 [25.8, 50.2] | 22,892.5 | 1.84 [1.84, 1.84] |
| B1 (Bandit, 100k) | `constant-action` | 49.8 [49.5, 50.0] | 20,093.9 | 1.84 [1.83, 1.84] |
| B2 (Delayed-Cue, 200k) | *cslu* | 399.4 [394.2, 404.7] | 2,503.8 | 4.42 [4.39, 4.44] |
| B2 (Delayed-Cue, 200k) | *v2* | 540.1 [535.7, 547.8] | 1,851.5 | 4.28 [4.25, 4.31] |
| B2 (Delayed-Cue, 200k) | *v0* | 10,571.3 [9,958.9, 11,366.4] | 94.6 | 144.23 [142.28, 152.64] |
| B2 (Delayed-Cue, 200k) | `uniform-random` | 50.1 [50.0, 50.3] | 19,965.1 | 1.84 [1.83, 1.84] |
| B2 (Delayed-Cue, 200k) | `constant-action` | 49.8 [49.6, 50.0] | 20,072.3 | 1.84 [1.84, 1.84] |
| B3 (Corridor, 500k) | *cslu* | 412.5 [407.2, 417.6] | 2,424.1 | 4.44 [4.41, 4.47] |
| B3 (Corridor, 500k) | *v2* | 650.7 [647.4, 659.1] | 1,536.7 | 4.34 [4.33, 4.38] |
| B3 (Corridor, 500k) | *v0* | 9,281.4 [8,694.1, 9,598.8] | 107.7 | 172.09 [169.34, 177.09] |
| B3 (Corridor, 500k) | `uniform-random` | 49.8 [49.6, 50.1] | 20,067.1 | 1.84 [1.83, 1.84] |
| B3 (Corridor, 500k) | `constant-action` | 50.0 [49.9, 50.1] | 19,989.4 | 1.84 [1.84, 1.84] |
| B4 (Revisiting, 1M) | *cslu* | 453.7 [447.0, 495.1] | 2,203.9 | 4.52 [4.47, 4.53] |
| B4 (Revisiting, 1M) | *v2* | 753.8 [749.0, 763.4] | 1,326.6 | 4.50 [4.47, 4.52] |
| B4 (Revisiting, 1M) | *v0* | 12,986.4 [11,671.5, 13,944.3] | 77.0 | 203.31 [199.44, 208.09] |
| B4 (Revisiting, 1M) | `uniform-random` | 47.2 [40.2, 49.9] | 21,173.5 | 1.84 [1.84, 1.84] |
| B4 (Revisiting, 1M) | `constant-action` | 25.8 [10.7, 37.6] | 38,944.2 | 1.84 [1.84, 1.84] |

**B4 million-step stability checkpoints (25% / 50% / 75% / 100% of `1,000,000` unbroken steps, across-seed medians):**

| Comparator | RSS @ 25% (MiB) | RSS @ 50% (MiB) | RSS @ 75% (MiB) | RSS @ 100% (MiB) | Median `RSS_100 / RSS_25` | Step rate @ 25/50/75/100% (steps/s) |
|---|---:|---:|---:|---:|---:|---|
| *cslu* | 4.50 | 4.50 | 4.50 | 4.50 | 1.0000 | 2,148.0 / 2,209.3 / 2,211.4 / 2,208.6 |
| *v2* | 4.48 | 4.48 | 4.48 | 4.48 | 1.0000 | 1,329.0 / 1,326.4 / 1,322.9 / 1,323.5 |
| *v0* | 203.29 | 203.29 | 203.30 | 203.30 | 1.0000 | 77.3 / 76.3 / 76.2 / 78.9 |
| `uniform-random` | 1.83 | 1.83 | 1.83 | 1.83 | 1.0000 | 23,263.4 / 21,567.3 / 20,240.4 / 20,054.0 |
| `constant-action` | 1.83 | 1.83 | 1.83 | 1.83 | 1.0000 | 49,479.2 / 42,476.5 / 36,232.8 / 31,950.5 |

## Authorization, execution provenance, and integrity

Execution proceeded under standing refereed [ADR-0011](../../adr/0011-mechanism-backed-autonomy-and-provenance-budget.md) §4 Band-2 Cycle `2/2` authorization (`owner_run_authorization: "standing_refereed_adr0011"`) and bounded owner delegation ([issue #606 Item 2](https://github.com/rbeauchamp/acorn/issues/606#issuecomment-7664266763)) after [PR #623](https://github.com/rbeauchamp/acorn/pull/623) passed `./scripts/gate.sh` and `16/16` hosted CI checks, received an unconditional Independent Adversarial Referee `"accept"` verdict ([comment #7681206779](https://github.com/rbeauchamp/acorn/pull/623#issuecomment-7681206779)), and merged onto `main` at commit `5e5fd47a0384cc44ee093d2e6c225bc8ce9299da`. Before the first authorized run, all protocol preconditions passed on a clean, full-history off-repository clone of `5e5fd47a0384cc44ee093d2e6c225bc8ce9299da` strictly outside `acorn/`: `git status --porcelain` was empty, `git rev-parse --is-shallow-repository` returned `false`, `git diff --quiet a74409739c67bdf83a78908c486647f7104421ac HEAD -- lean packages scripts` exited `0`, `./scripts/gate.sh` passed completely (exit `0`), and `wire-agent` built cleanly from the off-repository clone before pinning outside the repository.

| Provenance item | Recorded value |
|---|---|
| Authorization record | `owner_run_authorization: "standing_refereed_adr0011"` ([PR #623](https://github.com/rbeauchamp/acorn/pull/623), [Referee accept](https://github.com/rbeauchamp/acorn/pull/623#issuecomment-7681206779), [issue #606 Item 2](https://github.com/rbeauchamp/acorn/issues/606#issuecomment-7664266763)) |
| Evaluated commit (`PR #622` / `PR #616` code) | `a74409739c67bdf83a78908c486647f7104421ac` |
| Registering commit (`PR #623`) | `5e5fd47a0384cc44ee093d2e6c225bc8ce9299da` |
| Lean toolchain (`lean/lean-toolchain`) | `leanprover/lean4:v4.36.0` |
| Execution host | `Apple M5 Max`, `18` cores, `128 GiB` RAM (`137438953472` bytes), `macOS 27.2.1 (26B131)` |
| Run window (UTC, `identity.txt` → `run-log.json`) | `2026-12-13T22:09:29Z` → `2026-12-14T06:54:00Z` |
| Compiled `wire-agent` SHA-256 | `c0fc657e9fd388dc0ac6707744183abf0e5334e35d8244eb969df852b3249f58` |
| Off-repo `suite-a-wire-host` SHA-256 | `2365515e8ad7b364946968a08b2b2e882948f0e31c2bebfed809bf8b6e0ff11e` |
| Off-repo `suite-b-wire-host` SHA-256 | `53463c092171a415c1c4d72df002e3277fa5ee72c739a5a4b79f9ebd12def644` |
| Off-repo `off-repo-wire-peer` SHA-256 | `c097774393c7d8460ee847253d7ccf6b21a18649ab8d4e845a742c1ad0975473` |
| Off-repo `run_study.py` SHA-256 | `6b09602808080e92c0982ccac68f9585a93b64496c4e7820645df6b488f74c94` |
| Off-repo `analyze.py` SHA-256 | `76678581739c05251ef73cd1ed7288088c717e94d6b73903215cb8836454ec80` |
| `docs/studies/cslu-or1-band2-diagnostic/protocol.md` SHA-256 | `0902e7e5b0657c5b6dd413e9ba998490a9d08eb52451e3811c7f962dc8ab4497` |
| Pre-run `study-manifest.json` SHA-256 | `74b404b757742eba4ac8247c52dc66283be825caae46f4dbf6d7f97ad55af338` |
| `docs/studies/cslu-or1-band2-diagnostic/seeds.txt` SHA-256 | `b0538333ef633b67fae4c673a2b30b5dbfe119365de5b0a70a3712ef1013b3fe` |
| Unedited `identity.txt` SHA-256 | `818183d1f82d82860da7e075353e05a8ab1cc63fb904356dd83825c01a228134` |
| Unedited `run-log.json` SHA-256 | `3a583dd0e51823f537575370375ce4dcd5ba09673c879fc1a000e64d8752bbca` |
| Deterministic `analysis-r1.json` SHA-256 | `49a5f6f8185ee6e0e59cbea3ff8c173938e87a0e02ad3a35d67e90b84f871224` |
| Committed [raw-manifest.sha256](raw-manifest.sha256) SHA-256 (`2,002` raw files) | `16cf041f3cf48405645837a2309afdf508d3e70f69868a8bc866d39fc592d58e` |

*(A content hash is a mutation detector, not formal correctness evidence; [study-manifest.json](study-manifest.json) was updated solely after analysis completed to record `status: "completed"`, results/raw-manifest references, and Matrix A / Matrix B / joint dispositions while leaving all pre-registration contract fields—including `owner_run_authorization: "standing_refereed_adr0011"`, `"compute_budget"`, `"post_run_causal_autopsy"`, `"stage2_isolation"`, `acceptance_standing: "none"`, `protocol.md`, `seeds.txt`, and `docs/pareto-frontier.json`—byte-identical.)*

### Prior access and deviations

- **Prior access:** Zero Acorn agents (*cslu*, *v2*, or *v0*) and zero seeds from [seeds.txt](seeds.txt) were executed prior to [PR #623](https://github.com/rbeauchamp/acorn/pull/623) Referee acceptance and merge onto `main`. Pre-run off-repo driver self-checks verified a freshly emitted `216`-byte Lean-to-C99 `Acorn.Wire` v1.0 codec fixture (`"LEAN_C99_WIRE_FIXTURE_BYTE_EXACT_MATCH"`), SHA-256 and codec self-checks in both Suite A and Suite B hosts, analyzer math and `140`-seed disjointness checks (`--check-math`), and synthetic seed `12345` (verified outside [seeds.txt](seeds.txt)) paired exclusively with the experience-free `uniform-random` external peer.
- **Deviations:** **Zero trajectory, seed, comparator, or derived-check deviations.** All `500/500` runs exited with status `0` (`0` failed), reached no per-run deadline, experienced zero interrupted child processes and zero reruns, emitted zero `WireError` / `protocolError` closes, and passed every fail-closed [derived integrity check](protocol.md#stopping-rule-exclusions-failed-runs-and-derived-checks) (`HandshakeAck` protocol version `1.0`, exact `"agentId"` / `"buildId"`, strictly sequential step indices, legal actions within `Poly.ActionMask`, exact `SessionClose` `.normal` reason and realized step counts, Suite A survive goals `0` and `11` at `200` and `800` steps, and B2 zero-leakage control `acc_J = 0.4784 < 0.60` on feedforward *v2.2*). Runs executed with `16` concurrent worker processes strictly outside `acorn/` logging directly to file; concurrency alters wall time only and changes no deterministic trajectory or reward. The full raw observation archive (`2,002` files, indexed by [raw-manifest.sha256](raw-manifest.sha256)) stays outside Git per [protocol.md](protocol.md#execution-preconditions-and-recordkeeping-strict-zero-run-lock--awaiting-referee-acceptance-and-merge).

## Canonical per-seed summary tables

All 20 seeds appear in the exact order of [seeds.txt](seeds.txt), generated programmatically from unedited per-seed wire telemetry summaries.

### Suite A — GridWorld repeated visits (per seed)

`7` reach-goal achievements occurred across all `800` reach attempts across the five comparators (row `#2`, seed `14834314167528295634` `uniform-random`: `reach_I = -2,619` (`1` reach hit); row `#3`, seed `6632351283645041687` `uniform-random`: `reach_I = -2,987` (`1` reach hit); row `#5`, seed `15222955417117349882` *v2*: `reach_I = -1,145` (`1` reach hit); row `#6`, seed `7087404813507802132` *v2*: `reach_I = -531` (`1` reach hit); row `#7`, seed `15057981830259687517` `uniform-random`: `reach_I = -2,801` (`1` reach hit); row `#10`, seed `3309426089729890816` *v2*: `reach_I = -1,985` (`1` reach hit); row `#12`, seed `8378051187084482232` `uniform-random`: `reach_I = -2,681` (`1` reach hit)); all other seeds and arms recorded `reach_I = 0`.

| # | Seed | *cslu* rew (*I*) | *v2* rew (*I*) | *v0* rew (*I*) | `uniform-random` rew (*I*) | `constant-action` rew | *cslu* steps (us/step, MiB) | *v2* steps (us/step, MiB) |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | `3243115126631470521` | 29.0 (0) | 38.0 (0) | 31.0 (0) | 8.0 (0) | 8.0 | 74,677 (1,478.0, 4.62) | 46,030 (1,919.0, 4.67) |
| 2 | `14834314167528295634` | 21.0 (0) | 36.0 (0) | 21.0 (0) | 25.0 (-2619) | 8.0 | 97,445 (1,512.1, 4.62) | 52,028 (1,943.7, 4.64) |
| 3 | `6632351283645041687` | 24.0 (0) | 24.0 (0) | 27.0 (0) | 21.0 (-2987) | 8.0 | 89,871 (1,470.7, 4.66) | 88,658 (1,901.1, 4.66) |
| 4 | `11656015073737239896` | 28.0 (0) | 28.0 (0) | 30.0 (0) | 24.0 (0) | 8.0 | 76,020 (1,518.4, 4.62) | 76,244 (1,964.3, 4.62) |
| 5 | `15222955417117349882` | 39.0 (0) | 38.0 (-1145) | 38.0 (0) | 40.0 (0) | 8.0 | 43,891 (1,469.7, 4.64) | 52,376 (1,918.4, 4.66) |
| 6 | `7087404813507802132` | 33.0 (0) | 26.0 (-531) | 27.0 (0) | 40.0 (0) | 8.0 | 62,941 (1,543.7, 4.66) | 85,851 (1,971.4, 4.64) |
| 7 | `15057981830259687517` | 32.0 (0) | 35.0 (0) | 33.0 (0) | 15.0 (-2801) | 8.0 | 65,778 (1,491.2, 4.66) | 55,027 (1,890.7, 4.64) |
| 8 | `7612366918045672798` | 39.0 (0) | 30.0 (0) | 37.0 (0) | 24.0 (0) | 8.0 | 45,491 (1,508.5, 4.62) | 70,339 (1,948.9, 4.61) |
| 9 | `13321305631499318556` | 31.0 (0) | 31.0 (0) | 34.0 (0) | 16.0 (0) | 8.0 | 69,583 (1,539.9, 4.64) | 67,023 (1,950.0, 4.62) |
| 10 | `3309426089729890816` | 35.0 (0) | 35.0 (-1985) | 38.0 (0) | 40.0 (0) | 8.0 | 55,861 (1,536.9, 4.66) | 56,251 (1,963.3, 4.64) |
| 11 | `13250153520333828019` | 32.0 (0) | 35.0 (0) | 26.0 (0) | 24.0 (0) | 8.0 | 67,347 (1,505.1, 4.62) | 60,477 (1,907.3, 4.61) |
| 12 | `8378051187084482232` | 31.0 (0) | 34.0 (0) | 37.0 (0) | 40.0 (-2681) | 8.0 | 69,900 (1,564.9, 4.62) | 60,859 (1,972.4, 4.66) |
| 13 | `3281363779099522193` | 30.0 (0) | 23.0 (0) | 29.0 (0) | 8.0 (0) | 8.0 | 72,501 (1,497.3, 4.64) | 92,776 (1,862.0, 4.64) |
| 14 | `11505463547608893451` | 29.0 (0) | 33.0 (0) | 38.0 (0) | 30.0 (0) | 8.0 | 73,495 (1,541.2, 4.62) | 61,025 (1,903.6, 4.64) |
| 15 | `2316847254211577115` | 33.0 (0) | 36.0 (0) | 40.0 (0) | 23.0 (0) | 8.0 | 64,114 (1,543.3, 4.64) | 52,805 (1,923.1, 4.64) |
| 16 | `6748433998279408418` | 36.0 (0) | 28.0 (0) | 38.0 (0) | 18.0 (0) | 8.0 | 53,830 (1,543.7, 4.62) | 76,020 (1,892.0, 4.64) |
| 17 | `12338965983303784647` | 22.0 (0) | 26.0 (0) | 30.0 (0) | 38.0 (0) | 8.0 | 94,014 (1,565.3, 4.64) | 82,580 (1,882.2, 4.62) |
| 18 | `6525217783593845238` | 29.0 (0) | 38.0 (0) | 37.0 (0) | 40.0 (0) | 8.0 | 76,944 (1,586.6, 4.64) | 47,343 (1,914.3, 4.64) |
| 19 | `10143445336279078475` | 28.0 (0) | 28.0 (0) | 22.0 (0) | 24.0 (0) | 8.0 | 78,389 (1,549.8, 4.62) | 77,768 (1,868.7, 4.67) |
| 20 | `6354129906094651968` | 39.0 (0) | 30.0 (0) | 27.0 (0) | 36.0 (0) | 8.0 | 43,031 (1,556.7, 4.62) | 72,590 (1,874.1, 4.62) |

### Suite B1 — Drifting contextual bandit, 100,000 steps (per seed)

| # | Seed | *cslu* rew | *v2* rew | *v0* rew | `uniform-random` rew | `constant-action` rew | *cslu* `τ_half` / `Δ_plast` / `ρ_plast` | `γ_ret` |
|---:|---|---:|---:|---:|---:|---:|---|---:|
| 1 | `3243115126631470521` | 67,188.0 | 66,336.0 | 17,460.0 | 16,175.0 | 16,041.0 | 712 / +0.13952 / 1.35 | 1.0170 |
| 2 | `14834314167528295634` | 64,334.0 | 63,999.0 | 18,416.0 | 16,283.0 | 16,597.0 | 628 / +0.24004 / 1.68 | 1.0070 |
| 3 | `6632351283645041687` | 68,718.0 | 64,645.0 | 18,454.0 | 16,222.0 | 16,214.0 | 599 / +0.15552 / 1.38 | 1.0841 |
| 4 | `11656015073737239896` | 67,286.0 | 66,251.0 | 18,288.0 | 16,109.0 | 16,167.0 | 554 / +0.15232 / 1.40 | 1.0206 |
| 5 | `15222955417117349882` | 68,075.0 | 61,696.0 | 18,482.0 | 16,185.0 | 16,121.0 | 582 / +0.12956 / 1.32 | 1.1402 |
| 6 | `7087404813507802132` | 68,629.0 | 66,350.0 | 17,980.0 | 16,162.0 | 16,342.0 | 568 / +0.14420 / 1.34 | 1.0454 |
| 7 | `15057981830259687517` | 68,843.0 | 70,321.0 | 18,844.0 | 16,208.0 | 16,396.0 | 650 / +0.16304 / 1.38 | 0.9727 |
| 8 | `7612366918045672798` | 64,694.0 | 66,113.0 | 18,068.0 | 16,168.0 | 16,086.0 | 681 / +0.10384 / 1.27 | 0.9716 |
| 9 | `13321305631499318556` | 68,537.0 | 61,715.0 | 18,285.0 | 16,251.0 | 16,446.0 | 680 / +0.08692 / 1.20 | 1.1501 |
| 10 | `3309426089729890816` | 67,727.0 | 66,712.0 | 18,173.0 | 16,310.0 | 16,259.0 | 892 / +0.03832 / 1.08 | 1.0201 |
| 11 | `13250153520333828019` | 70,886.0 | 67,343.0 | 17,636.0 | 16,244.0 | 16,082.0 | 569 / +0.19364 / 1.49 | 1.0693 |
| 12 | `8378051187084482232` | 67,481.0 | 67,278.0 | 18,238.0 | 16,207.0 | 16,169.0 | 578 / +0.02872 / 1.06 | 1.0040 |
| 13 | `3281363779099522193` | 67,876.0 | 64,943.0 | 17,922.0 | 16,315.0 | 16,221.0 | 585 / +0.22628 / 1.64 | 1.0603 |
| 14 | `11505463547608893451` | 70,353.0 | 69,260.0 | 18,447.0 | 16,375.0 | 16,366.0 | 649 / +0.15488 / 1.36 | 1.0207 |
| 15 | `2316847254211577115` | 68,855.0 | 66,684.0 | 18,875.0 | 16,434.0 | 16,307.0 | 772 / +0.17356 / 1.42 | 1.0432 |
| 16 | `6748433998279408418` | 62,282.0 | 63,157.0 | 18,267.0 | 16,332.0 | 16,435.0 | 751 / +0.19516 / 1.57 | 0.9813 |
| 17 | `12338965983303784647` | 68,039.0 | 67,127.0 | 18,024.0 | 16,154.0 | 16,061.0 | 735 / +0.21256 / 1.57 | 1.0179 |
| 18 | `6525217783593845238` | 66,115.0 | 68,045.0 | 18,215.0 | 16,310.0 | 16,208.0 | 684 / +0.14776 / 1.34 | 0.9627 |
| 19 | `10143445336279078475` | 71,672.0 | 65,018.0 | 17,660.0 | 16,212.0 | 16,126.0 | 667 / +0.17904 / 1.40 | 1.1363 |
| 20 | `6354129906094651968` | 66,357.0 | 63,546.0 | 17,531.0 | 16,233.0 | 16,366.0 | 689 / +0.12948 / 1.35 | 1.0594 |

### Suite B2 — Delayed-cue partial-observability stream, 200,000 steps (per seed)

| # | Seed | *cslu* rew | *v2* rew | *v0* rew | `uniform-random` rew | `constant-action` rew | *cslu* acc_J (D4/D8/D12) | *v2* acc_J | *cslu* `ρ_plast` |
|---:|---|---:|---:|---:|---:|---:|---|---:|---:|
| 1 | `3243115126631470521` | 20,193.36 | 10,624.54 | 8,555.48 | -420.34 | -519.48 | 0.9135 (0.911/0.941/0.843) | 0.4779 | 1.15 |
| 2 | `14834314167528295634` | 19,154.26 | 10,618.10 | 8,560.98 | -392.74 | -546.48 | 0.8749 (0.846/0.912/0.905) | 0.4783 | 1.19 |
| 3 | `6632351283645041687` | 20,502.80 | 10,582.62 | 7,483.34 | -446.72 | -498.48 | 0.9216 (0.915/0.934/0.916) | 0.4780 | 1.14 |
| 4 | `11656015073737239896` | 19,310.22 | 10,726.06 | 7,846.18 | -387.68 | -540.48 | 0.8811 (0.862/0.908/0.895) | 0.4816 | 1.23 |
| 5 | `15222955417117349882` | 19,912.46 | 10,158.70 | 8,510.42 | -490.44 | -586.48 | 0.9007 (0.884/0.927/0.906) | 0.4657 | 1.25 |
| 6 | `7087404813507802132` | 19,754.32 | 10,563.32 | 8,513.86 | -450.48 | -532.48 | 0.8925 (0.869/0.929/0.897) | 0.4799 | 1.23 |
| 7 | `15057981830259687517` | 19,830.72 | 10,859.76 | 8,031.24 | -420.84 | -540.48 | 0.8963 (0.886/0.911/0.902) | 0.4866 | 1.13 |
| 8 | `7612366918045672798` | 20,718.04 | 10,799.00 | 7,560.44 | -428.62 | -540.48 | 0.9300 (0.926/0.936/0.930) | 0.4856 | 1.12 |
| 9 | `13321305631499318556` | 19,559.68 | 10,641.14 | 6,238.54 | -483.74 | -571.48 | 0.8882 (0.875/0.911/0.886) | 0.4784 | 1.28 |
| 10 | `3309426089729890816` | 20,485.32 | 10,409.10 | 7,342.72 | -482.00 | -531.48 | 0.9184 (0.910/0.935/0.910) | 0.4716 | 1.18 |
| 11 | `13250153520333828019` | 19,284.62 | 10,577.42 | 8,292.70 | -453.74 | -461.48 | 0.8782 (0.863/0.905/0.874) | 0.4790 | 1.35 |
| 12 | `8378051187084482232` | 19,650.06 | 10,602.52 | 7,150.60 | -382.50 | -557.48 | 0.8913 (0.876/0.920/0.882) | 0.4764 | 1.28 |
| 13 | `3281363779099522193` | 19,808.48 | 10,482.36 | 8,519.88 | -329.72 | -552.48 | 0.8968 (0.866/0.935/0.931) | 0.4759 | 1.12 |
| 14 | `11505463547608893451` | 19,547.76 | 10,591.14 | 7,469.50 | -399.50 | -511.48 | 0.8832 (0.859/0.920/0.893) | 0.4789 | 1.33 |
| 15 | `2316847254211577115` | 19,741.60 | 10,556.18 | 8,735.04 | -404.50 | -488.48 | 0.8938 (0.867/0.929/0.917) | 0.4796 | 1.28 |
| 16 | `6748433998279408418` | 19,770.44 | 10,221.60 | 7,927.62 | -402.62 | -459.48 | 0.8993 (0.885/0.921/0.904) | 0.4661 | 1.25 |
| 17 | `12338965983303784647` | 20,020.66 | 10,094.34 | 7,965.44 | -454.56 | -435.48 | 0.9060 (0.894/0.928/0.899) | 0.4624 | 1.27 |
| 18 | `6525217783593845238` | 19,904.48 | 10,652.00 | 8,545.28 | -399.46 | -481.48 | 0.9036 (0.891/0.923/0.906) | 0.4795 | 1.20 |
| 19 | `10143445336279078475` | 19,557.94 | 10,750.24 | 7,562.14 | -495.48 | -530.48 | 0.8871 (0.884/0.891/0.891) | 0.4833 | 1.17 |
| 20 | `6354129906094651968` | 18,817.90 | 10,483.32 | 7,927.08 | -440.70 | -558.48 | 0.8610 (0.839/0.895/0.868) | 0.4726 | 1.36 |

### Suite B3 — Non-stationary corridor options, 500,000 steps (per seed)

| # | Seed | *cslu* rew | *v2* rew | *v0* rew | `uniform-random` rew | `constant-action` rew | *cslu* `τ_half` / `Δ_plast` |
|---:|---|---:|---:|---:|---:|---:|---|
| 1 | `3243115126631470521` | 17.0 | 19.0 | 53.0 | 217.0 | 0.0 | 25,000 / +0.000008 |
| 2 | `14834314167528295634` | 21.0 | 15.0 | 54.0 | 240.0 | 0.0 | 25,000 / -0.000088 |
| 3 | `6632351283645041687` | 17.0 | 13.0 | 47.0 | 247.0 | 0.0 | 25,000 / +0.000088 |
| 4 | `11656015073737239896` | 17.0 | 13.0 | 35.0 | 258.0 | 0.0 | 25,000 / -0.000032 |
| 5 | `15222955417117349882` | 18.0 | 26.0 | 39.0 | 234.0 | 0.0 | 25,000 / +0.000000 |
| 6 | `7087404813507802132` | 20.0 | 11.0 | 54.0 | 225.0 | 0.0 | 25,000 / -0.000104 |
| 7 | `15057981830259687517` | 15.0 | 12.0 | 46.0 | 262.0 | 0.0 | 25,000 / -0.000112 |
| 8 | `7612366918045672798` | 14.0 | 18.0 | 37.0 | 228.0 | 0.0 | 25,000 / -0.000104 |
| 9 | `13321305631499318556` | 14.0 | 19.0 | 39.0 | 230.0 | 0.0 | 25,000 / -0.000016 |
| 10 | `3309426089729890816` | 10.0 | 13.0 | 24.0 | 225.0 | 0.0 | 25,000 / -0.000080 |
| 11 | `13250153520333828019` | 6.0 | 7.0 | 33.0 | 253.0 | 0.0 | 25,000 / +0.000008 |
| 12 | `8378051187084482232` | 20.0 | 8.0 | 29.0 | 212.0 | 0.0 | 25,000 / +0.000112 |
| 13 | `3281363779099522193` | 25.0 | 15.0 | 34.0 | 216.0 | 0.0 | 25,000 / -0.000112 |
| 14 | `11505463547608893451` | 24.0 | 9.0 | 24.0 | 240.0 | 0.0 | 25,000 / +0.000064 |
| 15 | `2316847254211577115` | 14.0 | 13.0 | 40.0 | 221.0 | 0.0 | 25,000 / +0.000024 |
| 16 | `6748433998279408418` | 23.0 | 10.0 | 56.0 | 210.0 | 0.0 | 25,000 / +0.000072 |
| 17 | `12338965983303784647` | 12.0 | 7.0 | 38.0 | 227.0 | 0.0 | 25,000 / +0.000064 |
| 18 | `6525217783593845238` | 27.0 | 10.0 | 59.0 | 238.0 | 0.0 | 25,000 / -0.000064 |
| 19 | `10143445336279078475` | 11.0 | 8.0 | 45.0 | 236.0 | 0.0 | 25,000 / -0.000136 |
| 20 | `6354129906094651968` | 19.0 | 12.0 | 15.0 | 243.0 | 0.0 | 25,000 / -0.000144 |

### Suite B4 — Capacity-limited revisiting world, 1,000,000 steps (per seed)

| # | Seed | *cslu* full (V3) | *v2* full (V3) | *v0* full (V3) | `uniform-random` full (V3) | `constant-action` | *cslu* `τ_half` / `ρ_plast` | `γ_ret` |
|---:|---|---:|---:|---:|---:|---:|---|---:|
| 1 | `3243115126631470521` | 444,630 (113,068) | 446,348 (111,612) | 231,259 (59,676) | 13,985 (3,553) | 0 | 252 / 1.04 | 0.9960 |
| 2 | `14834314167528295634` | 445,828 (111,498) | 435,250 (107,706) | 222,131 (53,885) | 13,668 (3,536) | 0 | 264 / 1.02 | 1.0251 |
| 3 | `6632351283645041687` | 442,024 (110,861) | 430,483 (104,936) | 197,825 (50,528) | 13,907 (3,528) | 0 | 294 / 1.03 | 1.0277 |
| 4 | `11656015073737239896` | 442,250 (110,617) | 437,607 (108,299) | 70,553 (2,772) | 13,802 (3,463) | 0 | 289 / 1.00 | 1.0110 |
| 5 | `15222955417117349882` | 448,710 (112,389) | 438,589 (110,379) | 261,606 (70,919) | 13,814 (3,547) | 0 | 250 / 1.00 | 1.0238 |
| 6 | `7087404813507802132` | 447,202 (111,664) | 441,343 (109,285) | 214,805 (58,861) | 13,838 (3,506) | 0 | 258 / 1.00 | 1.0137 |
| 7 | `15057981830259687517` | 447,236 (113,177) | 442,454 (111,069) | 123,752 (7,915) | 13,955 (3,491) | 0 | 256 / 1.02 | 1.0112 |
| 8 | `7612366918045672798` | 445,042 (112,846) | 420,628 (106,467) | 199,562 (37,759) | 13,994 (3,526) | 0 | 254 / 1.05 | 1.0600 |
| 9 | `13321305631499318556` | 444,486 (112,232) | 434,491 (107,218) | 195,864 (54,250) | 13,911 (3,505) | 0 | 279 / 1.03 | 1.0238 |
| 10 | `3309426089729890816` | 452,732 (113,361) | 444,194 (112,857) | 80,800 (17,138) | 13,795 (3,509) | 0 | 250 / 1.00 | 1.0198 |
| 11 | `13250153520333828019` | 446,886 (112,916) | 438,497 (110,028) | 265,458 (79,015) | 14,133 (3,561) | 0 | 250 / 1.03 | 1.0198 |
| 12 | `8378051187084482232` | 446,383 (111,433) | 425,777 (104,051) | 177,277 (35,329) | 13,886 (3,444) | 0 | 260 / 1.00 | 1.0500 |
| 13 | `3281363779099522193` | 448,492 (112,379) | 445,092 (111,137) | 240,224 (54,213) | 13,803 (3,491) | 0 | 251 / 1.01 | 1.0079 |
| 14 | `11505463547608893451` | 445,320 (111,337) | 440,375 (110,126) | 173,762 (20,851) | 14,008 (3,546) | 0 | 275 / 0.98 | 1.0116 |
| 15 | `2316847254211577115` | 450,742 (112,939) | 441,281 (108,025) | 264,246 (80,044) | 13,846 (3,512) | 0 | 250 / 1.01 | 1.0221 |
| 16 | `6748433998279408418` | 448,531 (111,508) | 440,300 (109,188) | 228,920 (68,434) | 14,113 (3,502) | 0 | 256 / 0.99 | 1.0193 |
| 17 | `12338965983303784647` | 441,620 (110,698) | 422,559 (100,640) | 234,957 (73,381) | 13,883 (3,458) | 0 | 270 / 1.00 | 1.0466 |
| 18 | `6525217783593845238` | 451,407 (113,387) | 429,372 (108,877) | 275,231 (70,922) | 13,770 (3,397) | 0 | 250 / 1.02 | 1.0530 |
| 19 | `10143445336279078475` | 444,715 (109,487) | 435,900 (110,630) | 237,197 (61,498) | 13,873 (3,559) | 0 | 271 / 0.99 | 1.0209 |
| 20 | `6354129906094651968` | 448,664 (111,714) | 441,375 (111,894) | 280,484 (62,755) | 13,840 (3,503) | 0 | 256 / 0.99 | 1.0170 |
