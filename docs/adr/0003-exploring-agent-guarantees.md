# ADR-0003: Probabilistic guarantees, horizons, and lapses for exploring agents (Fork F4)

## Plain-English overview

Imagine a curious explorer who deliberately takes an occasional random detour even after finding a good route, just in case a better shortcut opens up or the landscape shifts. Because those detours never stop, you cannot promise that the explorer will never miss a single turn for all eternity—nor can you easily check every one of trillions of possible random coin-flip sequences by brute force.

Under [Acorn's mission](../../MISSION.md) and Rich Sutton's Options and Knowledge architecture and Alberta Plan, continual learners keep exploring throughout life. This record explains how Acorn states honest, mathematically sharp guarantees for exploring agents without forcing them to shut off exploration or hiding randomness assumptions behind hidden axioms.

## Status

Accepted (Fork F4 delegated design decision, paired with the owner's horizon-and-lapses decision under `#248`). Reflected in [the mission contract](../mission-contract.md#fork-f4-how-guarantees-for-exploring-agents-are-stated), [proof-shaped specifications](../../CONTRIBUTING.md#proof-shaped-specifications), and Layer-0 Frame 2 (`packages/acorn-contracts-verif/AcornContractsVerif/Frame2.lean`).

## Context

Three constraints collide when formally verifying an exploring continual learner in Lean 4:

1. **Persistent exploration breaks universal zero-lapse retention:** Under Acorn's constant exploratory rate (0.01 per non-committed decision), the chance that zero exploratory runs start across 576 decisions is roughly 0.3% (`0.99^576`). Promising zero misses on every later visit therefore fails on almost every run unless exploration is shut off (violating temporal uniformity and continual adaptation).
2. **Deterministic generators versus ideal random draws:** Acorn's executing code uses deterministic seeded generators (`Acorn.Rng`, SplitMix64 and xoshiro256**). Exact counting facts over single range selections (`current_range_card`) are proved, yet no affordable proof route exists today to prove end-to-end learning guarantees counted directly across all `2^64` concrete generator seeds.
3. **Finite-horizon quantification vs. trivial late wins:** A probabilistic family over draw sequences is finite only when it inspects finitely many draws before a horizon, and an unbounded "eventually" promise would admit an agent whose sole win occurs too late for retention to be tested.

## Decision

1. **Probability is a modeling option, never a blanket excuse.** Where a guarantee requires no randomness (for example deterministic exploration schedules or fixed-seed proofs), it holds on every run (`allBut_zero`).
2. **Explicit high-probability, PAC, and expected-regret proof-shaped forms.** Where a guarantee rests on random draws, it is stated in symbolic proof-shaped form over an explicit distribution:
   - *All-but-delta high probability:* holds on all but at most a fraction delta of runs (`AllBut`, `visits_mission_allBut`, and in Layer-0 Frame 2 `HighProbSpec` and `δ`-indexed `PacHighProbResult` / `PolyPacHighProbResult` so finite classes do not collapse to deterministic solvability as delta shrinks).
   - *Finite-time expected regret:* symbolic finite-time nonnegative expected regret bounds over genuine finite probability distributions (`SeedDist`, `ExpectedRegretSpec`).
3. **Explicit ideal-draw hypothesis in the trusted base (never an axiom).** Any theorem modeling generator draws as independent and uniform carries that premise explicitly as a theorem hypothesis—never a custom Lean axiom—acknowledging the gap to concrete deterministic seeds (open [Obligation 12](../mission-contract.md#open-obligations)).
4. **Horizon and bounded lapses (`#248`).** For persistently exploring agents in visits, retention is asked visit by visit before a stated horizon allowing at most a stated number of lapses (`RetainsBut`, decomposed into calm-visit retention `RetainsOn` / *ExecutedCalm* plus exploration-frequency counts `AdmitsBut` and `AdmitsOnce`). Separation must arrive early enough before the horizon (`limit + lapses < horizon`) that every member solved on the advantage visit must be solved again (`advantage_solved_again`, `rulesOutAdvantageOnce`).

## Rejected alternatives

- **Disabling exploration after a goal is solved:** Rejected because turning off exploration violates Contract 3's temporal uniformity and prevents an agent from adapting when a big world shifts.
- **Requiring exact `2^64`-seed counting before stating any exploring-agent theorem:** Rejected as presently intractable; exact generator-seed guarantees stay tracked openly as [Obligation 12](../mission-contract.md#open-obligations) and hash mixing as `#184`.
- **Averaging empirical sample runs to pick failure thresholds:** Rejected under Acorn's zero-run proof-first standard ([proof-shaped specifications](../../CONTRIBUTING.md#proof-shaped-specifications)); bounds must be symbolically derived over the quantified class.
- **Allowing unindexed `∀ δ > 0` with a fixed finite horizon:** Rejected in Layer-0 Frame 2 because a fixed horizon with arbitrarily small positive failure probability over a finite seed distribution collapses to deterministic solvability; Frame 2 indexes horizon, cutoff, goal, seed space, and distribution by `δ` in `PacHighProbResult`.

## Consequences and negative-knowledge lessons

- Deterministic and probabilistic regimes unify cleanly (`allBut_zero`, `AllBut.and`), and Frame 2 proves non-collapsing uniform-seed PAC inhabitation (`inhabited_pacHighProb_growingHorizon`).
- The gap between ideal independent draws and Acorn's seeded SplitMix64/xoshiro256** stream remains an explicit, auditable trusted-base boundary until [Obligation 12](../mission-contract.md#open-obligations) and [Obligation 15](../mission-contract.md#open-obligations) are discharged.

## References

- [Mission contract — Fork F4](../mission-contract.md#fork-f4-how-guarantees-for-exploring-agents-are-stated)
- [Proof-shaped specifications](../../CONTRIBUTING.md#proof-shaped-specifications)
- [ADR-0001](0001-four-mission-contracts-and-postcondition.md)
- `packages/acorn-contracts-verif/AcornContractsVerif/Frame2.lean`
