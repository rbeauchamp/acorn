module

public import AcornVerif.Intent.StreamPostcondition

@[expose] public section

namespace AcornVerif.Intent.StreamPostcondition.BlindReading

open LeanIntent WorldInterface Postcondition StreamPostcondition

inductive BlindReachable {Obs Act : Type} (M : Postcondition.Member Obs Act) :
    M.State → Prop where
  | start : BlindReachable M M.start
  | step {s : M.State} (a : Act) : BlindReachable M s → BlindReachable M (M.step s a)

inductive BlindReachableMemIn {Obs Act : Type} (A : Agent Obs Act) (m₀ : A.Memory) :
    Nat → A.Memory → Prop where
  | zero : BlindReachableMemIn A m₀ 0 m₀
  | succ {k : Nat} {m : A.Memory} (o : Obs × Rat) :
      BlindReachableMemIn A m₀ k m → BlindReachableMemIn A m₀ (k + 1) (A.act m o).2

def blindKeepsNoExperience {Obs Act : Type} (A : Agent Obs Act) : Prop :=
  ∀ (m : A.Memory) (o o' : Obs × Rat), (A.act m o).2 = (A.act m o').2

def blindReadsAtMostReward {Obs Act : Type} (A : Agent Obs Act) : Prop :=
  ∀ (m : A.Memory) (o o' : Obs) (r : Rat), A.act m (o, r) = A.act m (o', r)

def blindStopsLearningFrom (w : StreamTrial) (R : Agent w.Obs w.Act) : Prop :=
  ∀ i ∈ w.counted, ∀ k : Nat, ∀ m : R.Memory,
    w.stopStep + k < w.horizonSteps →
    BlindReachableMemIn R (w.memoryAt R i w.stopStep) k m →
    ∀ o o' : w.Obs × Rat, (R.act m o).2 = (R.act m o').2

def blindGoalReachesAsReward (w : StreamTrial) : Prop :=
  ∀ i ∈ w.counted, ∀ s : (w.member i).State,
    BlindReachable (w.member i) s →
    (w.member i).goal s = true →
    (0 : Rat) < (w.member i).reward s

def blindLapsesInWindow (w : StreamTrial) (i : w.Index) (n k : Nat) : Nat :=
  ((List.range k).filter fun n' => decide (n < n') && !(w.solves w.agent i n')).length

def blindKeepsSolvingBoundedLapses (w : StreamTrial) : Prop :=
  ∀ i ∈ w.counted, ∀ n : Nat, n < w.horizon →
    w.solves w.agent i n = true →
    ∀ k : Nat, k ≤ w.horizon →
      (∀ m : Nat, n ≤ m → m < k → w.SameProblem i n m) →
      blindLapsesInWindow w i n k ≤ w.lapses

def blindResolvesWithinLapsesPlusOne (w : StreamTrial) : Prop :=
  ∀ i ∈ w.counted, ∀ n : Nat, n + w.lapses + 1 < w.horizon →
    w.solves w.agent i n = true →
    (∀ n' : Nat, n ≤ n' → n' < w.horizon → w.SameProblem i n n') →
    ∃ n' : Nat, n < n' ∧ n' ≤ n + w.lapses + 1 ∧ w.solves w.agent i n' = true

def blindSolvesEarlyEnough (w : StreamTrial) : Prop :=
  ∃ i ∈ w.counted, ∃ n : Nat,
    n + w.lapses + 1 < w.horizon ∧ w.solves w.agent i n = true

def streamPostconditionBlind : IntentRecord StreamTrial where
  shape := Shape.value StreamTrial
  dom := [
    { name := "counted_nodup",
      holds := fun w => w.counted.Nodup },
    { name := "stop_before_horizon",
      holds := fun w => w.stopStep < w.horizonSteps },
    { name := "horizon_room_for_lapses",
      holds := fun w => w.lapses + 1 < w.horizon },
    { name := "goal_reaches_as_reward",
      holds := blindGoalReachesAsReward }
  ]
  props := [
    { name := "agent_within_bound",
      holds := fun w => w.WithinBound w.agent },
    { name := "beats_keeps_no_experience",
      holds := fun w =>
        ∀ R : Agent w.Obs w.Act, blindKeepsNoExperience R →
          w.totalStreamReward R < w.totalStreamReward w.agent },
    { name := "beats_reads_at_most_reward",
      holds := fun w =>
        w.mode = .threeRivals →
        ∀ R : Agent w.Obs w.Act, blindReadsAtMostReward R →
          w.totalStreamReward R < w.totalStreamReward w.agent },
    { name := "beats_bounded_stopping_rival",
      holds := fun w =>
        ∀ R : Agent w.Obs w.Act, w.WithinBound R → blindStopsLearningFrom w R →
          w.totalStreamReward R < w.totalStreamReward w.agent },
    { name := "solves_early_enough",
      holds := blindSolvesEarlyEnough },
    { name := "keeps_solving_bounded_lapses",
      holds := blindKeepsSolvingBoundedLapses },
    { name := "resolves_within_lapses_plus_one",
      holds := blindResolvesWithinLapsesPlusOne }
  ]
  vocab := [
    { name := "BlindReachable",
      Arg := (Obs : Type) × ((Act : Type) × ((M : Postcondition.Member Obs Act) × M.State)),
      holds := fun ⟨_, ⟨_, ⟨M, s⟩⟩⟩ => BlindReachable M s },
    { name := "BlindReachableMemIn",
      Arg := (Obs : Type) × ((Act : Type) × ((A : Agent Obs Act) × (A.Memory × Nat × A.Memory))),
      holds := fun ⟨_, ⟨_, ⟨A, (m₀, k, m)⟩⟩⟩ => BlindReachableMemIn A m₀ k m },
    { name := "blindKeepsNoExperience",
      Arg := (Obs : Type) × ((Act : Type) × Agent Obs Act),
      holds := fun ⟨_, ⟨_, A⟩⟩ => blindKeepsNoExperience A },
    { name := "blindReadsAtMostReward",
      Arg := (Obs : Type) × ((Act : Type) × Agent Obs Act),
      holds := fun ⟨_, ⟨_, A⟩⟩ => blindReadsAtMostReward A },
    { name := "blindStopsLearningFrom",
      Arg := (w : StreamTrial) × Agent w.Obs w.Act,
      holds := fun ⟨w, R⟩ => blindStopsLearningFrom w R },
    { name := "WithinBound",
      Arg := (w : StreamTrial) × Agent w.Obs w.Act,
      holds := fun ⟨w, A⟩ => w.WithinBound A },
    { name := "solves",
      Arg := (w : StreamTrial) × ((_ : Agent w.Obs w.Act) × (w.Index × Nat)),
      holds := fun ⟨w, ⟨A, (i, n)⟩⟩ => w.solves A i n = true },
    { name := "SameProblem",
      Arg := (w : StreamTrial) × (w.Index × Nat × Nat),
      holds := fun ⟨w, (i, n, n')⟩ => w.SameProblem i n n' }
  ]

end AcornVerif.Intent.StreamPostcondition.BlindReading

end
