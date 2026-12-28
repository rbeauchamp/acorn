# Residual Cross-Role FIFO Queue Cutoff Addendum: OR-3 (`#15`) *or3\_fifo\_eps* Provenance Closure

## Plain-English overview

When a continual-learning planner prioritizes which internal map edges to update in its bounded planning queue, a tiny convergence cutoff decides whether a value or exploration change is large enough to push a state back into the queue. If a shared constant originally chosen for action-selection tie-breaking is quietly reused as that queue cutoff without being tested in its new role, the planner's apparent stability could secretly depend on a fragile knife-edge. Guided by [Acorn's mission](../../../../MISSION.md) and Rich Sutton's *Big World Hypothesis*, *Options and Knowledge* architecture, and *Alberta Plan for Artificial Intelligence Research*, Acorn keeps mathematical Lean 4 proofs as the sole acceptance gate for code while requiring every off-repository structural default—even cross-role reuses—to carry transparent, pre-registered virgin provenance evidence.

This concise provenance addendum closes the single remaining un-swept cross-role queue convergence cutoff carried forward from [the prior planner provenance closure](../or3-provenance-closure/SPEC.md), without editing any earlier Campaign-6 dossier or introducing any retuned setting. Across eighty brand-new virgin off-repository runs spanning halved and doubled cutoffs on both shifting-landmark control and novel scalar-coupled streams, the unmodified one-in-a-million default clears both ten-for-ten dominance over the baseline and the stricter fifteen-percent flatness check with zero floating-point exceptions; like every off-repository dossier, it carries zero formal acceptance standing, skips the blind-distractor stream already verified inactive in the prior closure, and leaves Campaign 6's open spatial-reach and pruned-stream frontiers unchanged.

## Scope and Cross-References

`acceptance_standing: "none"`

- **Prior Dossiers (Unmodified):** Closed `OR-2 + OR-3` state equations and Band-1 proof obligations live in [../or2-or3-cslu/SPEC.md](../or2-or3-cslu/SPEC.md) (`#682`); `OR-2` (`#18`) closure and the first `9` `OR-3` perturbation families live in [../or2-or3-cslu-provenance/SPEC.md](../or2-or3-cslu-provenance/SPEC.md) (`#685`); the `350`-run `OR-3` constant & fixed-geometry accounting lives in [../or3-provenance-closure/SPEC.md](../or3-provenance-closure/SPEC.md) (`#686`), whose §1.6 explicitly tracked this single remaining un-swept cross-role cutoff. None of those three dossiers is modified here.
- **Frozen Campaign-6 Source & Audit Basis:** Frozen Campaign-6 commit `1c684f87b6c78522b819e52d8be6bbf5cd1490a4` (`19/19` frozen files SHA-256 verified, *results/frozen-1c684f87-hashes.sha256* SHA-256 `f5f723297ee7309462314c44731c4bb20270d02cdcd82ce0feb1cc1f6029673a`; `28` *src/* files differing from `C6-Provenance` *src/* strictly in *or3\_plan.hpp* and *prov\_cli.hpp*, *results/source-hashes.sha256* SHA-256 `8aa55107867f2f7e6c95937c2388e27f4eefc4f31a285b183fe0c3059c238f31`), `20` fresh deterministic virgin seeds (`n = 10` × `{B3, O_novel_c6a}` from `int.from_bytes(SHA-256("acorn/phase0-or3-fifo-eps/v1/<stream>/seed-<00..09>")[:8], "little")`, `0` overlap against `4,656` prior unique seeds across all tracked studies, all prior off-repository seed files, `716` formulaic prior seeds, and `10,470` prior raw JSONs), `80` virgin runs (`2.9010 CPU-h`, `44.36 min` wall at `<= 6` workers under `nice -n 15 taskpolicy -b`, `max_fp_flags = 0`), archived in [htv-report.md](htv-report.md) (`hard-to-vary` EMPIRICAL `VERIFIED 5/5`) and [raw-manifest.sha256](raw-manifest.sha256) (`80` lines, SHA-256 `da89e7ee637591f39fa5513a74d4fd55925ce3dedb9ec26d7494a22970a1cd18`).
- **Canonical Zero-File-Drawer Ledgers:** [OR-3 #15 C6 base](https://github.com/rbeauchamp/acorn/issues/15#issuecomment-8116086516), [OR-3 #15 C6-Provenance (`920`-run sweep)](https://github.com/rbeauchamp/acorn/issues/15#issuecomment-8125563592), [OR-3 #15 Provenance Closure (`350`-run sweep)](https://github.com/rbeauchamp/acorn/issues/15#issuecomment-8130578787), and [OR-3 #15 Residual *or3\_fifo\_eps* Closure (`80`-run sweep)](https://github.com/rbeauchamp/acorn/issues/15#issuecomment-8133283091), governed by [ADR-0011](../../../adr/0011-mechanism-backed-autonomy-and-provenance-budget.md) §3 and [ADR-0013](../../../adr/0013-radical-governance-simplification.md), targeting [#464](https://github.com/rbeauchamp/acorn/issues/464).

---

## 1. Targeted Cross-Role Sites & Strict Isolation

| Layer / source file | Exact FIFO queue cutoff sites | Action-selection tie sites (untouched Class A) |
|---|---|---|
| Frozen Campaign-6 `1c684f87` *src/or3\_plan.hpp* | Lines `772` (*Base::TIE\_WINDOW.less(dQ) \|\| Base::TIE\_WINDOW.less(dExp)*) and `799` (*Base::TIE\_WINDOW.less(duQ) \|\| Base::TIE\_WINDOW.less(duE)*) | Lines `926`, `935` (*Base::selectTie32* inside *recordPolicyPi*) |
| Parameterized sandbox *src/or3\_plan.hpp* & *src/prov\_cli.hpp* | *src/or3\_plan.hpp:65* (*or3\_fifo\_eps* `{0x358637bdu}`), `:787` (*admitNonneg32*), `:793` (*fifoEps.less(dQ) \|\| fifoEps.less(dExp)*), `:820` (*fifoEps.less(duQ) \|\| fifoEps.less(duE)*); CLI `--or3-fifo-eps` in *src/prov\_cli.hpp:29,50,82,103* (note: sandbox *sweep-spec.json* / *report.md* recorded the pre-parameterization `c6-prov` line offset `791,818` prior to the two added declaration/load lines) | Lines `948`, `957` (*Base::selectTie32* untouched) |
| Layer-1 Lean 4 [AcornPrimitives.Or3Plan](../../../../packages/acorn-primitives/AcornPrimitives/Or3Plan.lean) | Lines `545` (`or3TieWindow.less bOut.maxDiff \|\| or3TieWindow.less duE` inside `Acorn.Or3.backupOneInEdgeCosted`, helper of `Acorn.Or3.runFifoBackupsCosted`) and `714` (`or3TieWindow.less bOut.maxDiff \|\| or3TieWindow.less dExp` inside `Acorn.Or3.finishPlannerBackupsCosted`, helper of `Acorn.Or3.updatePlannerCosted`), both referencing `Acorn.Or3.or3TieWindow` (`= Acorn.R2A2Cap.defaultTieWindow = 1e-6`, `0x358637bd`) | `Acorn.Or3.or3SelectTie32` (line `74`) in [AcornPrimitives.Or3Core](../../../../packages/acorn-primitives/AcornPrimitives/Or3Core.lean); `Acorn.Or3.recordPolicyPiCosted` (line `104`; calls `or3SelectTie32` at line `125` and via `Acorn.Or3.policyPiCountsCosted` at line `98`) in [AcornPrimitives.Or3Discover](../../../../packages/acorn-primitives/AcornPrimitives/Or3Discover.lean) (`#686` §1.1 Class A) |

---

## 2. Stage-0 Bit-Exact Identity & Virgin `[c/2, c0, 2c]` Sweep Results

### 2.1 Stage-0 Bit-Exact Wrapper Parity & Live-Parameter Check (Spent Sanity Seed `621021904580599381`, `fp_flags = 0`)

| Stream | Reference `c6-prov` == *fifo*(default) == *fifo*(`1e-6`) | *fifo*(`5e-7`, `c/2`) | *fifo*(`2e-6`, `2c`) |
|---|---|---|---|
| *B3* | `action_fnv64 = 108285e75a306823`, reward `18,431.0`, backups `6,932,212`, resets `31` | `46a6e047a0b84d1a`, reward `17,755.0`, backups `6,927,306` | `2c55cd2b671b8621`, reward `17,153.0`, backups `6,662,169` |
| *O*\_novel\_c6a | `action_fnv64 = e8db08b84af35753`, reward `10,547.0`, backups `863,870`, resets `20` | `9d8baa9ac4ce3ca8`, reward `9,097.0`, backups `824,555` | `9329ee9f4df7be9a`, reward `10,887.0`, backups `941,598` |

### 2.2 Pre-Registered `80`-Run Virgin `[5e-7, 1e-6, 2e-6]` Sweep (`n = 10` Virgin Seeds / Stream, `10,000`-Resample Paired Percentile Bootstrap CIs, RNG Seed `20261230`, `max_fp_flags = 0`)

Pre-registered strict verdict criteria: `|mean_delta vs 1e-6| <= 15.0%` on both `5e-7` (`c/2`) and `2e-6` (`2c`) across BOTH *B3* and *O*\_novel\_c6a, `10/10` wins over unmodified *wide32* with 95% paired CI low `> 0` on all three arms, and `max_fp_flags == 0`.

| Stream | *wide32* mean [95% CI] | `5e-7` (`c/2`) mean & paired Δ vs. `1e-6` [95% CI] | `1e-6` (`c0`) mean [95% CI] | `2e-6` (`2c`) mean & paired Δ vs. `1e-6` [95% CI] | Wins vs. *wide32* (`5e-7 / 1e-6 / 2e-6`) | Mean *plan\_backups* (`5e-7 / 1e-6 / 2e-6`) | Same *fnv64* vs. `1e-6` (`5e-7 / 2e-6`) | Verdict |
|---|---|---|---|---|---|---|---|---|
| *B3* | `19.0 [16.5, 21.4]` | `19,181.6` (`+11.84% [+1.16%, +21.78%]`, Δ `+2,030.7 [+213.9, +3,488.4]`) | `17,150.9 [15,580.0, 18,846.2]` | `18,147.4` (`+5.81% [-5.40%, +19.36%]`, Δ `+996.5 [-1,000.8, +3,114.2]`) | `10/10` / `10/10` / `10/10` | `6,883,130.2` / `6,634,397.9` / `6,503,087.4` | `0/10` / `0/10` | **PLATEAU PASS** |
| *O*\_novel\_c6a | `2,724.2 [2,358.6, 3,160.5]` | `8,108.3` (`-0.35% [-9.44%, +9.54%]`, Δ `-28.1 [-809.2, +707.2]`) | `8,136.4 [7,233.9, 9,102.0]` | `8,515.2` (`+4.66% [-7.29%, +20.22%]`, Δ `+378.8 [-644.9, +1,490.0]`) | `10/10` / `10/10` / `10/10` | `802,147.5` / `786,252.6` / `810,612.2` | `0/10` / `0/10` | **PLATEAU PASS** |

---

## 3. Summary Disposition & Preserved Honest Boundaries

- **Final `#686` §1.6 Residual Cleared (`PLATEAU PASS`, `0` Class-C Retunings):** Retaining unmodified Campaign-6 `c0` `Acorn.Or3.or3TieWindow = 1e-6` (`0x358637bd`) at both FIFO queue reinsertion sites (`AcornPrimitives.Or3Plan` lines `545`, `714`) clears both normative [ADR-0011](../../../adr/0011-mechanism-backed-autonomy-and-provenance-budget.md) §3 Gate 3 (`10/10` dominance over *wide32* with 95% paired CI low `> 0`, `0` FP flags) and the stricter `<= 15%` flatness rule across `[5e-7, 2e-6]` on virgin *B3* and *O*\_novel\_c6a, leaving `0` remaining un-swept cross-role constants in `OR-3` (`#15`).
- **Scoped *Mblind* Coverage (`0` *Mblind* Runs Here):** *Mblind* was not re-run in this `80`-run FIFO cutoff check because `#686` ([../or3-provenance-closure/htv-report.md](../or3-provenance-closure/htv-report.md)) verified `ctrl_chans_max == 0` on `10/10` *Mblind* seeds (`0/10` terminal and ever-ctrl false admissions), so `OR-3` graph planning and FIFO backups never activate on *Mblind*.
- **Preserved Prior Disclosures & Open Frontier:** All `#686` §1.4 `<= 15%` flatness catches (*S6\_or3\_alpha\_p* at memoryless `2c = 1.00`, *or3\_eta\_lin* `0.075` alongside *CandA* / *CandB*), `#685` *or3\_det\_thresh* `{0.25, 0.50, 0.75}` Lens-2 disposition, and Campaign 6's `overall_verdict = PARTIAL` (`Suite A` `1024×1024` spatial reach `0/10 >= 1,200` and Case-B-pruned *O*\_novel\_c6b) remain preserved verbatim, and every study artifact carries `acceptance_standing: "none"`.
