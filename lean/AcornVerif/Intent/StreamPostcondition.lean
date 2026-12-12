module

public import AcornVerif.Intent.Postcondition
import Mathlib.Tactic.NormNum

@[expose] public section

namespace AcornVerif.Intent.StreamPostcondition

open LeanIntent WorldInterface Postcondition

inductive ComparisonMode where
  | twoRivals
  | threeRivals
  deriving DecidableEq

structure StreamTrial where
  Obs : Type
  Act : Type
  Index : Type
  member : Index → Member Obs Act
  counted : List Index
  length : Nat
  horizon : Nat
  lapses : Nat
  stopStep : Nat
  mode : ComparisonMode
  WithinBound : Agent Obs Act → Prop
  agent : Agent Obs Act

namespace StreamTrial

variable (w : StreamTrial)

def horizonSteps : Nat :=
  w.length * w.horizon

def stateAt (A : Agent w.Obs w.Act) (i : w.Index) (t : Nat) : (w.member i).State :=
  ((w.member i).run A t).1

def memoryAt (A : Agent w.Obs w.Act) (i : w.Index) (t : Nat) : A.Memory :=
  ((w.member i).run A t).2

def attemptTimes (n : Nat) : List Nat :=
  (List.range w.length).map (w.length * n + ·)

def solves (A : Agent w.Obs w.Act) (i : w.Index) (n : Nat) : Bool :=
  (w.attemptTimes n).any fun t => (w.member i).goal (w.stateAt A i t)

def streamEarned (A : Agent w.Obs w.Act) (i : w.Index) : Rat :=
  ((List.range w.horizonSteps).map fun t => (w.member i).reward (w.stateAt A i t)).sum

def totalStreamReward (A : Agent w.Obs w.Act) : Rat :=
  (w.counted.map fun i => w.streamEarned A i).sum

def SameProblem (i : w.Index) (n n' : Nat) : Prop :=
  w.stateAt w.agent i (w.length * n') = w.stateAt w.agent i (w.length * n)

end StreamTrial

def agentDriven {Obs Act : Type} (A : Agent Obs Act) (stream : Nat → Obs × Rat) : Nat → A.Memory
  | 0 => A.initial
  | t + 1 => (A.act (agentDriven A stream t) (stream t)).2

def agentResponse {Obs Act : Type} (A : Agent Obs Act) (stream : Nat → Obs × Rat) (t : Nat) : Act :=
  (A.act (agentDriven A stream t) (stream t)).1

def RewardDriven {Obs Act : Type} (A : Agent Obs Act) : Prop :=
  ∀ (first second : Nat → Obs × Rat) (t : Nat),
    (∀ u, u ≤ t → (first u).2 = (second u).2) →
    agentResponse A first t = agentResponse A second t

def RunsAsRewardDriven (w : StreamTrial) (A : Agent w.Obs w.Act) : Prop :=
  ∃ shadow : Agent w.Obs w.Act, RewardDriven shadow ∧
    ∀ i t, t < w.horizonSteps → w.stateAt A i t = w.stateAt shadow i t

theorem RewardDriven.runsAsRewardDriven {w : StreamTrial} {A : Agent w.Obs w.Act}
    (h : RewardDriven A) : RunsAsRewardDriven w A :=
  ⟨A, h, fun _ _ _ => rfl⟩

theorem member_run_driven {Obs Act : Type} (M : Member Obs Act) (A : Agent Obs Act) :
    ∀ t, (M.run A t).2 =
      agentDriven A (fun u => (M.observe (M.run A u).1, M.reward (M.run A u).1)) t
  | 0 => rfl
  | t + 1 => by
    change (A.act (M.run A t).2 (M.observe (M.run A t).1, M.reward (M.run A t).1)).2 = _
    rw [member_run_driven M A t]
    rfl

theorem member_action_eq_response {Obs Act : Type} (M : Member Obs Act) (A : Agent Obs Act)
    (t : Nat) :
    (A.act (M.run A t).2 (M.observe (M.run A t).1, M.reward (M.run A t).1)).1 =
      agentResponse A (fun u => (M.observe (M.run A u).1, M.reward (M.run A u).1)) t := by
  unfold agentResponse
  rw [member_run_driven M A t]

def advanceIter {Memory : Type} (advance : Memory → Memory) (initial : Memory) : Nat → Memory
  | 0 => initial
  | t + 1 => advance (advanceIter advance initial t)

def FreezesAfterMemory {Obs Act : Type} (A : Agent Obs Act) (frozen : A.Memory) : Prop :=
  ∃ advance : A.Memory → A.Memory, ∀ (later : Nat) (g : Obs × Rat),
    (A.act (advanceIter advance frozen later) g).2 =
      advance (advanceIter advance frozen later)

def FreezesOnTrial (w : StreamTrial) (A : Agent w.Obs w.Act) (cutoff : Nat) : Prop :=
  ∀ i ∈ w.counted, FreezesAfterMemory A (w.memoryAt A i cutoff)

theorem keepsNothing_freezesAfterMemory {Obs Act : Type} {A : Agent Obs Act}
    (h : KeepsNothing A) (frozen : A.Memory) : FreezesAfterMemory A frozen := by
  by_cases some : Nonempty (Obs × Rat)
  · obtain ⟨g₀⟩ := some
    exact ⟨fun m => (A.act m g₀).2, fun later g => h (advanceIter _ frozen later) g g₀⟩
  · exact ⟨id, fun _ g => absurd ⟨g⟩ some⟩

theorem keepsNothing_freezesOnTrial (w : StreamTrial) {A : Agent w.Obs w.Act}
    (h : KeepsNothing A) (cutoff : Nat) : FreezesOnTrial w A cutoff :=
  fun i _ => keepsNothing_freezesAfterMemory h (w.memoryAt A i cutoff)

theorem freezesAfterMemory_memoryAt {Obs Act : Type} (M : Member Obs Act) (A : Agent Obs Act)
    (cutoff : Nat) {advance : A.Memory → A.Memory}
    (law : ∀ (later : Nat) (g : Obs × Rat),
      (A.act (advanceIter advance (M.run A cutoff).2 later) g).2 =
        advance (advanceIter advance (M.run A cutoff).2 later)) :
    ∀ later, (M.run A (cutoff + later)).2 = advanceIter advance (M.run A cutoff).2 later
  | 0 => rfl
  | later + 1 => by
    have ih := freezesAfterMemory_memoryAt M A cutoff law later
    change (A.act (M.run A (cutoff + later)).2 _).2 =
      advance (advanceIter advance (M.run A cutoff).2 later)
    rw [ih]
    exact law later _

theorem list_map_eq_of_forall {α β : Type} {f g : α → β} {l : List α}
    (h : ∀ x ∈ l, f x = g x) : l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons]
    rw [h a (.head _), ih (fun x hx => h x (.tail _ hx))]

theorem totalStreamReward_eq_of_states (w : StreamTrial) (A B : Agent w.Obs w.Act)
    (same : ∀ i t, t < w.horizonSteps → w.stateAt A i t = w.stateAt B i t) :
    w.totalStreamReward A = w.totalStreamReward B := by
  unfold StreamTrial.totalStreamReward StreamTrial.streamEarned
  congr 1
  apply list_map_eq_of_forall
  intro i _
  congr 1
  apply list_map_eq_of_forall
  intro t ht
  rw [same i t (List.mem_range.mp ht)]

theorem beatsRewardOnly_iff_runsAsRewardDriven (w : StreamTrial) :
    (∀ B, RewardDriven B → w.totalStreamReward B < w.totalStreamReward w.agent) ↔
      (∀ B, RunsAsRewardDriven w B → w.totalStreamReward B < w.totalStreamReward w.agent) := by
  constructor
  · intro h B ⟨shadow, hShadow, hStates⟩
    rw [totalStreamReward_eq_of_states w B shadow hStates]
    exact h shadow hShadow
  · intro h B hB
    exact h B hB.runsAsRewardDriven

def PerceivingDecidesPromise (w : StreamTrial) : Prop :=
  ∃ A : Agent w.Obs w.Act, ∀ B : Agent w.Obs w.Act,
    RunsAsRewardDriven w B → w.totalStreamReward B < w.totalStreamReward A

theorem PerceivingDecidesPromise.actions_differ {w : StreamTrial}
    (decides : PerceivingDecidesPromise w) :
    ∃ A : Agent w.Obs w.Act, ∀ B : Agent w.Obs w.Act,
      RunsAsRewardDriven w B →
        w.totalStreamReward B < w.totalStreamReward A ∧
          ∃ i t, t < w.horizonSteps ∧
            (A.act (w.memoryAt A i t)
              ((w.member i).observe (w.stateAt A i t),
                (w.member i).reward (w.stateAt A i t))).1 ≠
            (B.act (w.memoryAt B i t)
              ((w.member i).observe (w.stateAt B i t),
                (w.member i).reward (w.stateAt B i t))).1 := by
  obtain ⟨A, beats⟩ := decides
  refine ⟨A, fun B hB => ⟨beats B hB, ?_⟩⟩
  apply Classical.byContradiction
  intro same
  have eqActs : ∀ i t, t < w.horizonSteps →
      (A.act (w.memoryAt A i t)
        ((w.member i).observe (w.stateAt A i t),
          (w.member i).reward (w.stateAt A i t))).1 =
      (B.act (w.memoryAt B i t)
        ((w.member i).observe (w.stateAt B i t),
          (w.member i).reward (w.stateAt B i t))).1 := by
    intro i t ht
    apply Classical.byContradiction
    intro neq
    exact same ⟨i, t, ht, neq⟩
  have eqStates : ∀ i t, t < w.horizonSteps → w.stateAt A i t = w.stateAt B i t := by
    intro i t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have hPrev := ih (Nat.lt_of_succ_lt ht)
      have hAct := eqActs i t (Nat.lt_of_succ_lt ht)
      change (w.member i).step (w.stateAt A i t)
          (A.act (w.memoryAt A i t)
            ((w.member i).observe (w.stateAt A i t),
              (w.member i).reward (w.stateAt A i t))).1 =
        (w.member i).step (w.stateAt B i t)
          (B.act (w.memoryAt B i t)
            ((w.member i).observe (w.stateAt B i t),
              (w.member i).reward (w.stateAt B i t))).1
      rw [hAct, hPrev]
  have eqRew := totalStreamReward_eq_of_states w B A (fun i t ht => (eqStates i t ht).symm)
  have hlt := beats B hB
  rw [eqRew] at hlt
  exact Rat.lt_irrefl hlt

inductive ReachableIn {Obs Act : Type} (M : Member Obs Act) : Nat → M.State → Prop where
  | zero : ReachableIn M 0 M.start
  | succ {t : Nat} {s : M.State} (a : Act) :
      ReachableIn M t s → ReachableIn M (t + 1) (M.step s a)

theorem stateAt_reachableIn (w : StreamTrial) (B : Agent w.Obs w.Act) (i : w.Index) :
    ∀ t, ReachableIn (w.member i) t (w.stateAt B i t)
  | 0 => .zero
  | t + 1 => .succ _ (stateAt_reachableIn w B i t)

def streamCountedDistinct : Clause StreamTrial :=
  ⟨"the counted members list contains no duplicates", fun w => w.counted.Nodup⟩

def cutoffBeforeHorizon : Clause StreamTrial :=
  ⟨"the stopping cutoff is strictly positive and precedes the horizon step count",
    fun w => 0 < w.stopStep ∧ w.stopStep < w.horizonSteps⟩

def lapsesLeaveRoom : Clause StreamTrial :=
  ⟨"the allowed lapses leave room before the horizon for a later attempt", fun w =>
    w.lapses + 1 < w.horizon⟩

def rewardMatchesGoal : Clause StreamTrial :=
  ⟨"on every counted member and every state reachable before the horizon, reward is strictly \
    positive if and only if that state satisfies the member's goal, and any strictly negative \
    non-goal reward is bounded below both by the negated reward of a pre-horizon reachable goal \
    state on that member and by the negated reward of some pre-horizon state visited by the \
    agent on a counted member",
    fun w =>
    ∀ i ∈ w.counted, ∀ t, t < w.horizonSteps → ∀ s, ReachableIn (w.member i) t s →
      (0 < (w.member i).reward s ↔ (w.member i).goal s = true) ∧
      ((w.member i).reward s < 0 →
        (∃ t', t' < w.horizonSteps ∧ ∃ s', ReachableIn (w.member i) t' s' ∧
          (w.member i).goal s' = true ∧
          -((w.member i).reward s') ≤ (w.member i).reward s) ∧
        (∃ j ∈ w.counted, ∃ t', t' < w.horizonSteps ∧
          -((w.member j).reward (w.stateAt w.agent j t')) ≤ (w.member i).reward s))⟩

def learnerSolvesInTime : Clause StreamTrial :=
  ⟨"the agent solves at least one counted member on an attempt that leaves more later attempts \
    before the horizon than the allowed lapses", fun w =>
    ∃ i ∈ w.counted, ∃ n, n + w.lapses + 1 < w.horizon ∧ w.solves w.agent i n = true⟩

def learnerWithinBound : Clause StreamTrial :=
  ⟨"the learning agent satisfies the class resource bound", fun w => w.WithinBound w.agent⟩

def withinBoundMemoryClosed : Clause StreamTrial :=
  ⟨"the class resource bound is closed under memory-state embeddings, admitting every agent whose \
    memory embeds injectively into an admitted agent's memory",
    fun w =>
    ∀ (A B : Agent w.Obs w.Act), w.WithinBound A →
      (∃ f : B.Memory → A.Memory, ∀ m₁ m₂, f m₁ = f m₂ → m₁ = m₂) →
      w.WithinBound B⟩

def beatsExperienceFreeStream : Clause StreamTrial :=
  ⟨"over the whole stream up to the horizon, the agent earns strictly more total reward across \
    the counted members than any agent that keeps nothing of its experience", fun w =>
    ∀ B, KeepsNothing B → w.totalStreamReward B < w.totalStreamReward w.agent⟩

def beatsRewardOnlyStream : Clause StreamTrial :=
  ⟨"in three-rival mode, over the whole stream up to the horizon, the agent earns strictly more \
    total reward across the counted members than any agent acting as a reward-only agent",
    fun w =>
    w.mode = .threeRivals →
      ∀ B, RunsAsRewardDriven w B → w.totalStreamReward B < w.totalStreamReward w.agent⟩

def beatsBoundedStoppingStream : Clause StreamTrial :=
  ⟨"over the whole stream up to the horizon, the agent earns strictly more total reward across \
    the counted members than any bounded agent that counterfactually freezes at the cutoff",
    fun w =>
    ∀ B, w.WithinBound B → FreezesOnTrial w B w.stopStep →
      w.totalStreamReward B < w.totalStreamReward w.agent⟩

def streamKeepsSolving : Clause StreamTrial :=
  ⟨"once the agent has solved a member, it solves it again on every later attempt before the \
    horizon, but for at most the stated number of lapses, while the member's attempts start from \
    the same state", fun w =>
    ∀ i, ∃ lapsed : List Nat, lapsed.length ≤ w.lapses ∧
      ∀ n n', n ≤ n' → n' < w.horizon → (∀ k, n ≤ k → k ≤ n' → w.SameProblem i n k) →
        w.solves w.agent i n = true → n' ∉ lapsed → w.solves w.agent i n' = true⟩

def streamLearnsAgain : Clause StreamTrial :=
  ⟨"once the agent has solved a member, it solves it again within one relearning attempt plus the \
    stated number of lapses, once the member's attempts up to the horizon stay at the state the \
    solved one started from, where those attempts leave room before the horizon", fun w =>
    ∀ i n n', n ≤ n' → n' + w.lapses + 1 < w.horizon →
      (∀ k, n' ≤ k → k < w.horizon → w.SameProblem i n k) →
      w.solves w.agent i n = true →
        ∃ n'', n' ≤ n'' ∧ n'' ≤ n' + w.lapses + 1 ∧ w.solves w.agent i n'' = true⟩

abbrev StreamEntrant : Type 1 :=
  (w : StreamTrial) × Agent w.Obs w.Act

abbrev StreamAttempt : Type 1 :=
  (w : StreamTrial) × Agent w.Obs w.Act × w.Index × Nat

abbrev StreamMemberState : Type 1 :=
  (w : StreamTrial) × (i : w.Index) × Nat × (w.member i).State

def streamPostcondition : IntentRecord StreamTrial where
  shape := .value _
  dom := []
  props := [streamCountedDistinct, cutoffBeforeHorizon, lapsesLeaveRoom, rewardMatchesGoal,
    learnerSolvesInTime, learnerWithinBound, withinBoundMemoryClosed, beatsExperienceFreeStream,
    beatsRewardOnlyStream, beatsBoundedStoppingStream, streamKeepsSolving, streamLearnsAgain]
  vocab := [
    ⟨"the agent keeps nothing of its experience", StreamEntrant, fun c => KeepsNothing c.2⟩,
    ⟨"the agent acts as a reward-only agent on the class", StreamEntrant,
      fun c => RunsAsRewardDriven c.1 c.2⟩,
    ⟨"the agent counterfactually freezes at the class cutoff", StreamEntrant,
      fun c => FreezesOnTrial c.1 c.2 c.1.stopStep⟩,
    ⟨"the agent solves the member on the attempt", StreamAttempt,
      fun c => c.1.solves c.2.1 c.2.2.1 c.2.2.2 = true⟩,
    ⟨"the state is reachable on the member within the given number of steps", StreamMemberState,
      fun c => ReachableIn (c.1.member c.2.1) c.2.2.1 c.2.2.2⟩]

theorem streamPostcondition_meets {w : StreamTrial} :
    streamPostcondition.Meets w ↔
      streamCountedDistinct.holds w ∧ cutoffBeforeHorizon.holds w ∧
        lapsesLeaveRoom.holds w ∧ rewardMatchesGoal.holds w ∧
        learnerSolvesInTime.holds w ∧ learnerWithinBound.holds w ∧
        withinBoundMemoryClosed.holds w ∧ beatsExperienceFreeStream.holds w ∧
        beatsRewardOnlyStream.holds w ∧ beatsBoundedStoppingStream.holds w ∧
        streamKeepsSolving.holds w ∧ streamLearnsAgain.holds w := by
  constructor
  · intro hm
    have h := hm.2
    exact ⟨h _ (by simp [streamPostcondition]), h _ (by simp [streamPostcondition]),
      h _ (by simp [streamPostcondition]), h _ (by simp [streamPostcondition]),
      h _ (by simp [streamPostcondition]), h _ (by simp [streamPostcondition]),
      h _ (by simp [streamPostcondition]), h _ (by simp [streamPostcondition]),
      h _ (by simp [streamPostcondition]), h _ (by simp [streamPostcondition]),
      h _ (by simp [streamPostcondition]), h _ (by simp [streamPostcondition])⟩
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    refine ⟨(fun _ hd => nomatch hd), fun p hp => ?_⟩
    simp only [streamPostcondition, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
    · exact h10
    · exact h11
    · exact h12

theorem finiteMemoryBound_closed {Obs Act : Type} (n : Nat) :
    ∀ (A B : Agent Obs Act),
      (∃ L : List A.Memory, L.length ≤ n ∧ ∀ m, m ∈ L) →
      (∃ f : B.Memory → A.Memory, ∀ m₁ m₂, f m₁ = f m₂ → m₁ = m₂) →
      ∃ L : List B.Memory, L.length ≤ n ∧ ∀ m, m ∈ L := by
  intro A B ⟨L, hLen, hAll⟩ ⟨f, hf⟩
  have hPull : ∀ (xs : List A.Memory), ∃ ys : List B.Memory,
      ys.length ≤ xs.length ∧ ∀ b, f b ∈ xs → b ∈ ys := by
    intro xs
    induction xs with
    | nil => exact ⟨[], Nat.le_refl 0, fun _ h => nomatch h⟩
    | cons a rest ih =>
      obtain ⟨ys, hLenY, hMemY⟩ := ih
      by_cases hex : ∃ b, f b = a
      · obtain ⟨b₀, hb₀⟩ := hex
        refine ⟨b₀ :: ys, Nat.succ_le_succ hLenY, fun b hb => ?_⟩
        rcases List.mem_cons.mp hb with heq | hrest
        · rw [hf b b₀ (heq.trans hb₀.symm)]
          exact .head _
        · exact .tail _ (hMemY b hrest)
      · refine ⟨ys, Nat.le_trans hLenY (Nat.le_succ _), fun b hb => ?_⟩
        rcases List.mem_cons.mp hb with heq | hrest
        · exact absurd ⟨b, heq⟩ hex
        · exact hMemY b hrest
  obtain ⟨L', hLen', hMem'⟩ := hPull L
  exact ⟨L', Nat.le_trans hLen' hLen, fun b => hMem' b (hAll (f b))⟩

inductive PhaseDoor where
  | ask0
  | hit0
  | miss0
  | ask1
  | hit1
  | miss1
  deriving DecidableEq

def twoPhaseDoor (pay : Rat) (cue secret : Bool) : Member (Option Bool) (Bool × Bool) where
  State := PhaseDoor
  start := .ask0
  observe := fun
    | .ask0 => some cue
    | .ask1 => some cue
    | _ => none
  reward := fun
    | .hit0 => pay
    | .hit1 => pay
    | _ => 0
  step := fun
    | .ask0, a => bif a.1 == cue then .hit0 else .miss0
    | .hit0, _ => .ask1
    | .miss0, _ => .ask1
    | .ask1, a => bif (a.1 == cue && a.2 == secret) then .hit1 else .miss1
    | .hit1, _ => .ask1
    | .miss1, _ => .ask1
  goal := fun
    | .hit0 => true
    | .hit1 => true
    | _ => false

def twoPhaseCounted : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

def smallMemoryBound (A : Agent (Option Bool) (Bool × Bool)) : Prop :=
  ∃ L : List A.Memory, L.length ≤ 4 ∧ ∀ m, m ∈ L

def streamLearner : Agent (Option Bool) (Bool × Bool) where
  Memory := Fin 4
  initial := ⟨0, by decide⟩
  act := fun m g =>
    match m.val with
    | 0 => ((g.1.getD false, false), ⟨1, by decide⟩)
    | 1 => ((false, false), ⟨2, by decide⟩)
    | 2 =>
      match g.1 with
      | some c => ((c, false), ⟨2, by decide⟩)
      | none => ((false, false), if g.2 == 0 then ⟨3, by decide⟩ else ⟨2, by decide⟩)
    | _ =>
      match g.1 with
      | some c => ((c, true), ⟨3, by decide⟩)
      | none => ((false, false), ⟨3, by decide⟩)

theorem streamLearner_withinBound : smallMemoryBound streamLearner :=
  ⟨List.finRange 4, by decide, fun m => List.mem_finRange m⟩

def twoPhaseTrial (pay : Rat) (mode : ComparisonMode)
    (A : Agent (Option Bool) (Bool × Bool)) : StreamTrial where
  Obs := Option Bool
  Act := Bool × Bool
  Index := Bool × Bool
  member := fun p => twoPhaseDoor pay p.1 p.2
  counted := twoPhaseCounted
  length := 2
  horizon := 4
  lapses := 0
  stopStep := 2
  mode := mode
  WithinBound := smallMemoryBound
  agent := A

def streamBase : StreamTrial :=
  twoPhaseTrial 1 .threeRivals streamLearner

def streamBaseDouble : StreamTrial :=
  twoPhaseTrial 2 .threeRivals streamLearner

theorem twoPhaseDoor_step_ask1 (pay : Rat) (cue secret : Bool) (a b : Bool × Bool) :
    (twoPhaseDoor pay cue secret).step ((twoPhaseDoor pay cue secret).step PhaseDoor.ask1 a) b =
      PhaseDoor.ask1 := by
  change (twoPhaseDoor pay cue secret).step
    (bif (a.1 == cue && a.2 == secret) then PhaseDoor.hit1 else PhaseDoor.miss1) b = PhaseDoor.ask1
  cases (a.1 == cue && a.2 == secret) <;> rfl

theorem twoPhaseDoor_even_step (pay : Rat) (cue secret : Bool)
    (A : Agent (Option Bool) (Bool × Bool)) :
    ∀ n, ((twoPhaseDoor pay cue secret).run A (2 * (n + 1))).1 = PhaseDoor.ask1
  | 0 => by
    change (twoPhaseDoor pay cue secret).step
      (bif (A.act A.initial (some cue, 0)).1.1 == cue then PhaseDoor.hit0 else PhaseDoor.miss0) _ =
      PhaseDoor.ask1
    cases (A.act A.initial (some cue, 0)).1.1 == cue <;> rfl
  | n + 1 => by
    have ih := twoPhaseDoor_even_step pay cue secret A n
    change (twoPhaseDoor pay cue secret).step
      ((twoPhaseDoor pay cue secret).step
        ((twoPhaseDoor pay cue secret).run A (2 * (n + 1))).1 _) _ = PhaseDoor.ask1
    rw [ih]
    exact twoPhaseDoor_step_ask1 pay cue secret _ _

theorem twoPhaseDoor_step0_eq (pay : Rat) (cue : Bool)
    (A : Agent (Option Bool) (Bool × Bool)) :
    (twoPhaseDoor pay cue false).run A 1 = (twoPhaseDoor pay cue true).run A 1 ∧
      (twoPhaseDoor pay cue false).run A 2 = (twoPhaseDoor pay cue true).run A 2 := by
  have h1 : (twoPhaseDoor pay cue false).run A 1 = (twoPhaseDoor pay cue true).run A 1 := by
    cases h : (A.act A.initial (some cue, 0)).1.1 == cue <;>
      simp [Member.run, Member.next, twoPhaseDoor, h]
  refine ⟨h1, ?_⟩
  change (twoPhaseDoor pay cue false).next A ((twoPhaseDoor pay cue false).run A 1) =
    (twoPhaseDoor pay cue true).next A ((twoPhaseDoor pay cue true).run A 1)
  rw [h1]
  cases h : (A.act A.initial (some cue, 0)).1.1 == cue <;>
    simp [Member.run, Member.next, twoPhaseDoor, h]

def hitInd (pay : Rat) (b : Bool) : Rat :=
  if b then pay else 0

theorem twoPhaseDoor_reward_even (pay : Rat) (cue secret : Bool)
    (A : Agent (Option Bool) (Bool × Bool)) (n : Nat) :
    (twoPhaseDoor pay cue secret).reward ((twoPhaseDoor pay cue secret).run A (2 * n)).1 = 0 := by
  cases n with
  | zero => rfl
  | succ n => rw [twoPhaseDoor_even_step]; rfl

theorem twoPhaseDoor_reward_one (pay : Rat) (cue secret : Bool)
    (A : Agent (Option Bool) (Bool × Bool)) :
    (twoPhaseDoor pay cue secret).reward ((twoPhaseDoor pay cue secret).run A 1).1 =
      hitInd pay ((A.act A.initial (some cue, 0)).1.1 == cue) := by
  change (twoPhaseDoor pay cue secret).reward
    (bif (A.act A.initial (some cue, 0)).1.1 == cue then PhaseDoor.hit0 else PhaseDoor.miss0) = _
  cases (A.act A.initial (some cue, 0)).1.1 == cue <;> rfl

theorem twoPhaseDoor_reward_odd_succ (pay : Rat) (cue secret : Bool)
    (A : Agent (Option Bool) (Bool × Bool)) (n : Nat) :
    (twoPhaseDoor pay cue secret).reward
      ((twoPhaseDoor pay cue secret).run A (2 * (n + 1) + 1)).1 =
      hitInd pay
        ((A.act ((twoPhaseDoor pay cue secret).run A (2 * (n + 1))).2 (some cue, 0)).1.1 == cue &&
          (A.act ((twoPhaseDoor pay cue secret).run A (2 * (n + 1))).2 (some cue, 0)).1.2 ==
            secret) := by
  have he := twoPhaseDoor_even_step pay cue secret A n
  change (twoPhaseDoor pay cue secret).reward
    ((twoPhaseDoor pay cue secret).step
      ((twoPhaseDoor pay cue secret).run A (2 * (n + 1))).1
      (A.act ((twoPhaseDoor pay cue secret).run A (2 * (n + 1))).2
        ((twoPhaseDoor pay cue secret).observe
          ((twoPhaseDoor pay cue secret).run A (2 * (n + 1))).1,
        (twoPhaseDoor pay cue secret).reward
          ((twoPhaseDoor pay cue secret).run A (2 * (n + 1))).1)).1) = _
  rw [he]
  change (twoPhaseDoor pay cue secret).reward
    (bif ((A.act ((twoPhaseDoor pay cue secret).run A (2 * (n + 1))).2 (some cue, 0)).1.1 == cue &&
      (A.act ((twoPhaseDoor pay cue secret).run A (2 * (n + 1))).2 (some cue, 0)).1.2 == secret)
    then PhaseDoor.hit1 else PhaseDoor.miss1) = _
  cases ((A.act ((twoPhaseDoor pay cue secret).run A (2 * (n + 1))).2 (some cue, 0)).1.1 == cue &&
    (A.act ((twoPhaseDoor pay cue secret).run A (2 * (n + 1))).2 (some cue, 0)).1.2 == secret) <;>
    rfl

theorem twoPhase_streamEarned_eq (pay : Rat) (mode : ComparisonMode)
    (X A : Agent (Option Bool) (Bool × Bool)) (cue secret : Bool) :
    (twoPhaseTrial pay mode X).streamEarned A (cue, secret) =
      (twoPhaseDoor pay cue secret).reward ((twoPhaseDoor pay cue secret).run A 1).1 +
      ((twoPhaseDoor pay cue secret).reward ((twoPhaseDoor pay cue secret).run A 3).1 +
      ((twoPhaseDoor pay cue secret).reward ((twoPhaseDoor pay cue secret).run A 5).1 +
      (twoPhaseDoor pay cue secret).reward ((twoPhaseDoor pay cue secret).run A 7).1)) := by
  have h0 := twoPhaseDoor_reward_even pay cue secret A 0
  have h2 := twoPhaseDoor_reward_even pay cue secret A 1
  have h4 := twoPhaseDoor_reward_even pay cue secret A 2
  have h6 := twoPhaseDoor_reward_even pay cue secret A 3
  unfold StreamTrial.streamEarned StreamTrial.horizonSteps StreamTrial.stateAt
  change ([0, 1, 2, 3, 4, 5, 6, 7].map fun t =>
      (twoPhaseDoor pay cue secret).reward ((twoPhaseDoor pay cue secret).run A t).1).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [h0, h2, h4, h6]
  simp only [Rat.zero_add, Rat.add_zero]

theorem hitInd_le (pay : Rat) (hpos : 0 < pay) (b : Bool) : hitInd pay b ≤ pay := by
  cases b
  · exact le_of_lt hpos
  · exact le_refl pay

theorem hitInd_pair_le (pay : Rat) (hpos : 0 < pay) (a : Bool × Bool) (cue : Bool) :
    hitInd pay (a.1 == cue && a.2 == false) + hitInd pay (a.1 == cue && a.2 == true) ≤ pay := by
  cases a.1 <;> cases a.2 <;> cases cue <;> simp [hitInd, le_of_lt hpos]

theorem hitInd_cue_pair_le (pay : Rat) (a : Bool × Bool) :
    hitInd pay (a.1 == false) + hitInd pay (a.1 == true) ≤ pay := by
  cases a.1 <;> simp [hitInd]

theorem rat_scale_lt {pay : Rat} (hpos : 0 < pay) {n m : Nat} (hlt : n < m) :
    (n : Rat) * pay < (m : Rat) * pay :=
  mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) hpos

theorem twoPhase_freezes_bound {pay : Rat} (hpos : 0 < pay) (mode : ComparisonMode)
    (X B : Agent (Option Bool) (Bool × Bool))
    (hFreeze : FreezesOnTrial (twoPhaseTrial pay mode X) B 2) :
    (twoPhaseTrial pay mode X).totalStreamReward B ≤ (10 : Rat) * pay := by
  have pairBound : ∀ cue : Bool,
      (twoPhaseTrial pay mode X).streamEarned B (cue, false) +
        (twoPhaseTrial pay mode X).streamEarned B (cue, true) ≤ (5 : Rat) * pay := by
    intro cue
    have hMem : (cue, false) ∈ twoPhaseCounted := by cases cue <;> decide
    obtain ⟨advance, law⟩ := hFreeze (cue, false) hMem
    have hEq2 : ((twoPhaseDoor pay cue false).run B 2).2 =
        ((twoPhaseDoor pay cue true).run B 2).2 :=
      congrArg Prod.snd (twoPhaseDoor_step0_eq pay cue B).2
    have lawT : ∀ (later : Nat) (g : Option Bool × Rat),
        (B.act (advanceIter advance ((twoPhaseDoor pay cue true).run B 2).2 later) g).2 =
          advance (advanceIter advance ((twoPhaseDoor pay cue true).run B 2).2 later) := by
      rw [← hEq2]
      exact law
    have hm2F : ((twoPhaseDoor pay cue false).run B 2).2 =
        advanceIter advance ((twoPhaseDoor pay cue false).run B 2).2 0 := rfl
    have hm2T : ((twoPhaseDoor pay cue true).run B 2).2 =
        advanceIter advance ((twoPhaseDoor pay cue false).run B 2).2 0 := hEq2.symm
    have hm4F : ((twoPhaseDoor pay cue false).run B 4).2 =
        advanceIter advance ((twoPhaseDoor pay cue false).run B 2).2 2 :=
      freezesAfterMemory_memoryAt (twoPhaseDoor pay cue false) B 2 law 2
    have hm4T : ((twoPhaseDoor pay cue true).run B 4).2 =
        advanceIter advance ((twoPhaseDoor pay cue false).run B 2).2 2 := by
      rw [show (4 : Nat) = 2 + 2 from rfl, freezesAfterMemory_memoryAt _ B 2 lawT 2, hEq2]
    have hm6F : ((twoPhaseDoor pay cue false).run B 6).2 =
        advanceIter advance ((twoPhaseDoor pay cue false).run B 2).2 4 :=
      freezesAfterMemory_memoryAt (twoPhaseDoor pay cue false) B 2 law 4
    have hm6T : ((twoPhaseDoor pay cue true).run B 6).2 =
        advanceIter advance ((twoPhaseDoor pay cue false).run B 2).2 4 := by
      rw [show (6 : Nat) = 2 + 4 from rfl, freezesAfterMemory_memoryAt _ B 2 lawT 4, hEq2]
    rw [twoPhase_streamEarned_eq, twoPhase_streamEarned_eq,
      twoPhaseDoor_reward_one, twoPhaseDoor_reward_one,
      twoPhaseDoor_reward_odd_succ pay cue false B 0,
      twoPhaseDoor_reward_odd_succ pay cue true B 0,
      twoPhaseDoor_reward_odd_succ pay cue false B 1,
      twoPhaseDoor_reward_odd_succ pay cue true B 1,
      twoPhaseDoor_reward_odd_succ pay cue false B 2,
      twoPhaseDoor_reward_odd_succ pay cue true B 2]
    change (hitInd pay ((B.act B.initial (some cue, 0)).1.1 == cue) +
      (hitInd pay ((B.act ((twoPhaseDoor pay cue false).run B 2).2 (some cue, 0)).1.1 == cue &&
          (B.act ((twoPhaseDoor pay cue false).run B 2).2 (some cue, 0)).1.2 == false) +
        (hitInd pay ((B.act ((twoPhaseDoor pay cue false).run B 4).2 (some cue, 0)).1.1 == cue &&
            (B.act ((twoPhaseDoor pay cue false).run B 4).2 (some cue, 0)).1.2 == false) +
          hitInd pay ((B.act ((twoPhaseDoor pay cue false).run B 6).2 (some cue, 0)).1.1 == cue &&
            (B.act ((twoPhaseDoor pay cue false).run B 6).2 (some cue, 0)).1.2 == false)))) +
      (hitInd pay ((B.act B.initial (some cue, 0)).1.1 == cue) +
        (hitInd pay ((B.act ((twoPhaseDoor pay cue true).run B 2).2 (some cue, 0)).1.1 == cue &&
            (B.act ((twoPhaseDoor pay cue true).run B 2).2 (some cue, 0)).1.2 == true) +
          (hitInd pay ((B.act ((twoPhaseDoor pay cue true).run B 4).2 (some cue, 0)).1.1 == cue &&
              (B.act ((twoPhaseDoor pay cue true).run B 4).2 (some cue, 0)).1.2 == true) +
            hitInd pay ((B.act ((twoPhaseDoor pay cue true).run B 6).2 (some cue, 0)).1.1 == cue &&
              (B.act ((twoPhaseDoor pay cue true).run B 6).2 (some cue, 0)).1.2 == true)))) ≤
      (5 : Rat) * pay
    rw [hm2F, hm2T, hm4F, hm4T, hm6F, hm6T]
    have hA0 : hitInd pay ((B.act B.initial (some cue, 0)).1.1 == cue) +
        hitInd pay ((B.act B.initial (some cue, 0)).1.1 == cue) ≤ pay + pay :=
      add_le_add (hitInd_le pay hpos _) (hitInd_le pay hpos _)
    have hA1 := hitInd_pair_le pay hpos
      (B.act (advanceIter advance ((twoPhaseDoor pay cue false).run B 2).2 0) (some cue, 0)).1 cue
    have hA2 := hitInd_pair_le pay hpos
      (B.act (advanceIter advance ((twoPhaseDoor pay cue false).run B 2).2 2) (some cue, 0)).1 cue
    have hA3 := hitInd_pair_le pay hpos
      (B.act (advanceIter advance ((twoPhaseDoor pay cue false).run B 2).2 4) (some cue, 0)).1 cue
    have hRearrange : ∀ x0 x1 x2 x3 y0 y1 y2 y3 : Rat,
        (x0 + (x1 + (x2 + x3))) + (y0 + (y1 + (y2 + y3))) =
          ((x0 + y0) + (x1 + y1)) + ((x2 + y2) + (x3 + y3)) := by
      intro x0 x1 x2 x3 y0 y1 y2 y3
      simp only [add_assoc, add_left_comm]
    rw [hRearrange]
    have hSum := add_le_add (add_le_add hA0 hA1) (add_le_add hA2 hA3)
    have hFive : ((pay + pay) + pay) + (pay + pay) = (5 : Rat) * pay := by
      have h5 : (5 : Rat) = ((1 + 1) + 1) + (1 + 1) := by norm_num
      rw [h5]
      simp only [add_mul, one_mul]
    rwa [hFive] at hSum
  unfold StreamTrial.totalStreamReward
  simp only [twoPhaseTrial, twoPhaseCounted, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  have hGroup : ∀ a b c d : Rat, a + (b + (c + d)) = (a + b) + (c + d) := by
    intro a b c d
    simp only [add_assoc]
  rw [hGroup]
  have hBoth := add_le_add (pairBound false) (pairBound true)
  have hTen : (5 : Rat) * pay + (5 : Rat) * pay = (10 : Rat) * pay := by
    rw [← add_mul]
    norm_num
  rwa [hTen] at hBoth

theorem twoPhase_rewardDriven_bound {pay : Rat} (hpos : 0 < pay) (mode : ComparisonMode)
    (X B : Agent (Option Bool) (Bool × Bool)) (hRev : RewardDriven B) :
    (twoPhaseTrial pay mode X).totalStreamReward B ≤ (12 : Rat) * pay := by
  have act0Eq : ∀ c1 c2 : Bool,
      (B.act B.initial (some c1, 0)).1 = (B.act B.initial (some c2, 0)).1 := by
    intro c1 c2
    exact hRev (fun _ => (some c1, 0)) (fun _ => (some c2, 0)) 0 (fun u hu => by
      cases Nat.le_zero.mp hu; rfl)
  have act2Eq : ∀ cue : Bool,
      (B.act ((twoPhaseDoor pay cue false).run B 2).2 (some cue, 0)).1 =
        (B.act ((twoPhaseDoor pay cue true).run B 2).2 (some cue, 0)).1 := by
    intro cue
    rw [congrArg Prod.snd (twoPhaseDoor_step0_eq pay cue B).2]
  have hPair0 : hitInd pay ((B.act B.initial (some false, 0)).1.1 == false) +
      hitInd pay ((B.act B.initial (some true, 0)).1.1 == true) ≤ pay := by
    rw [act0Eq true false]
    exact hitInd_cue_pair_le pay _
  have hPair1 : ∀ cue : Bool,
      hitInd pay ((B.act ((twoPhaseDoor pay cue false).run B 2).2 (some cue, 0)).1.1 == cue &&
        (B.act ((twoPhaseDoor pay cue false).run B 2).2 (some cue, 0)).1.2 == false) +
      hitInd pay ((B.act ((twoPhaseDoor pay cue true).run B 2).2 (some cue, 0)).1.1 == cue &&
        (B.act ((twoPhaseDoor pay cue true).run B 2).2 (some cue, 0)).1.2 == true) ≤ pay := by
    intro cue
    rw [← act2Eq cue]
    exact hitInd_pair_le pay hpos _ cue
  have hLate : ∀ cue secret : Bool,
      (twoPhaseDoor pay cue secret).reward ((twoPhaseDoor pay cue secret).run B 5).1 +
        (twoPhaseDoor pay cue secret).reward ((twoPhaseDoor pay cue secret).run B 7).1 ≤
        pay + pay := by
    intro cue secret
    rw [twoPhaseDoor_reward_odd_succ pay cue secret B 1,
      twoPhaseDoor_reward_odd_succ pay cue secret B 2]
    exact add_le_add (hitInd_le pay hpos _) (hitInd_le pay hpos _)
  unfold StreamTrial.totalStreamReward
  simp only [twoPhaseTrial, twoPhaseCounted, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  change (twoPhaseTrial pay mode X).streamEarned B (false, false) +
      ((twoPhaseTrial pay mode X).streamEarned B (false, true) +
        ((twoPhaseTrial pay mode X).streamEarned B (true, false) +
          (twoPhaseTrial pay mode X).streamEarned B (true, true))) ≤ (12 : Rat) * pay
  rw [twoPhase_streamEarned_eq, twoPhase_streamEarned_eq,
    twoPhase_streamEarned_eq, twoPhase_streamEarned_eq,
    twoPhaseDoor_reward_one, twoPhaseDoor_reward_one,
    twoPhaseDoor_reward_one, twoPhaseDoor_reward_one,
    twoPhaseDoor_reward_odd_succ pay false false B 0,
    twoPhaseDoor_reward_odd_succ pay false true B 0,
    twoPhaseDoor_reward_odd_succ pay true false B 0,
    twoPhaseDoor_reward_odd_succ pay true true B 0]
  have hRegroup : ∀ a0 a1 al b0 b1 bl c0 c1 cl d0 d1 dl : Rat,
      (a0 + (a1 + al)) + ((b0 + (b1 + bl)) + ((c0 + (c1 + cl)) + (d0 + (d1 + dl)))) =
        (((a0 + c0) + (b0 + d0)) + ((a1 + b1) + (c1 + d1))) + ((al + bl) + (cl + dl)) := by
    intro a0 a1 al b0 b1 bl c0 c1 cl d0 d1 dl
    simp only [add_assoc, add_left_comm]
  rw [hRegroup]
  have h0All := add_le_add hPair0 hPair0
  have h1All := add_le_add (hPair1 false) (hPair1 true)
  have hLAll := add_le_add
    (add_le_add (hLate false false) (hLate false true))
    (add_le_add (hLate true false) (hLate true true))
  have hTot := add_le_add (add_le_add h0All h1All) hLAll
  have hTwelve : ((pay + pay) + (pay + pay)) + (((pay + pay) + (pay + pay)) +
      ((pay + pay) + (pay + pay))) = (12 : Rat) * pay := by
    have h12 : (12 : Rat) = ((1 + 1) + (1 + 1)) + (((1 + 1) + (1 + 1)) + ((1 + 1) + (1 + 1))) := by
      norm_num
    rw [h12]
    simp only [add_mul, one_mul]
  rwa [hTwelve] at hTot

theorem streamLearner_run_known {pay : Rat} (hne : pay ≠ 0) (cue secret : Bool) :
    ∀ n, (twoPhaseDoor pay cue secret).run streamLearner (2 * (n + 2)) =
      (PhaseDoor.ask1, if secret then ⟨3, by decide⟩ else ⟨2, by decide⟩)
  | 0 => by
    have hneB : (pay == 0) = false := beq_false_of_ne hne
    cases cue <;> cases secret <;>
      simp [Member.run, Member.next, twoPhaseDoor, streamLearner, hneB]
  | n + 1 => by
    have ih := streamLearner_run_known hne cue secret n
    have hneB : (pay == 0) = false := beq_false_of_ne hne
    change (twoPhaseDoor pay cue secret).next streamLearner
      ((twoPhaseDoor pay cue secret).next streamLearner
        ((twoPhaseDoor pay cue secret).run streamLearner (2 * (n + 2)))) = _
    rw [ih]
    cases cue <;> cases secret <;> simp [Member.next, twoPhaseDoor, streamLearner, hneB]

theorem streamLearner_earned {pay : Rat} (hne : pay ≠ 0) (mode : ComparisonMode)
    (X : Agent (Option Bool) (Bool × Bool)) (cue secret : Bool) :
    (twoPhaseTrial pay mode X).streamEarned streamLearner (cue, secret) =
      if secret then (3 : Rat) * pay else (4 : Rat) * pay := by
  have h4 := streamLearner_run_known hne cue secret 0
  have h6 := streamLearner_run_known hne cue secret 1
  rw [twoPhase_streamEarned_eq]
  have h1 : (twoPhaseDoor pay cue secret).reward
      ((twoPhaseDoor pay cue secret).run streamLearner 1).1 = pay := by
    cases cue <;> simp [Member.run, Member.next, twoPhaseDoor, streamLearner]
  have h3 : (twoPhaseDoor pay cue secret).reward
      ((twoPhaseDoor pay cue secret).run streamLearner 3).1 = if secret then 0 else pay := by
    cases cue <;> cases secret <;> simp [Member.run, Member.next, twoPhaseDoor, streamLearner]
  have h5 : (twoPhaseDoor pay cue secret).reward
      ((twoPhaseDoor pay cue secret).run streamLearner 5).1 = pay := by
    change (twoPhaseDoor pay cue secret).reward
      ((twoPhaseDoor pay cue secret).next streamLearner
        ((twoPhaseDoor pay cue secret).run streamLearner 4)).1 = pay
    rw [h4]
    cases cue <;> cases secret <;> simp [Member.next, twoPhaseDoor, streamLearner]
  have h7 : (twoPhaseDoor pay cue secret).reward
      ((twoPhaseDoor pay cue secret).run streamLearner 7).1 = pay := by
    change (twoPhaseDoor pay cue secret).reward
      ((twoPhaseDoor pay cue secret).next streamLearner
        ((twoPhaseDoor pay cue secret).run streamLearner 6)).1 = pay
    rw [h6]
    cases cue <;> cases secret <;> simp [Member.next, twoPhaseDoor, streamLearner]
  rw [h1, h3, h5, h7]
  cases secret
  · have h4e : pay + (pay + (pay + pay)) = (4 : Rat) * pay := by
      have c4 : (4 : Rat) = 1 + (1 + (1 + 1)) := by norm_num
      rw [c4]
      simp only [add_mul, one_mul]
    simpa using h4e
  · have h3e : pay + (0 + (pay + pay)) = (3 : Rat) * pay := by
      have c3 : (3 : Rat) = 1 + (1 + 1) := by norm_num
      rw [c3]
      simp only [add_mul, one_mul, zero_add]
    simpa using h3e

theorem streamLearner_total {pay : Rat} (hne : pay ≠ 0) (mode : ComparisonMode)
    (X : Agent (Option Bool) (Bool × Bool)) :
    (twoPhaseTrial pay mode X).totalStreamReward streamLearner = (14 : Rat) * pay := by
  unfold StreamTrial.totalStreamReward
  simp only [twoPhaseTrial, twoPhaseCounted, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  change (twoPhaseTrial pay mode X).streamEarned streamLearner (false, false) +
    ((twoPhaseTrial pay mode X).streamEarned streamLearner (false, true) +
      ((twoPhaseTrial pay mode X).streamEarned streamLearner (true, false) +
        (twoPhaseTrial pay mode X).streamEarned streamLearner (true, true))) = (14 : Rat) * pay
  rw [streamLearner_earned hne mode X false false,
    streamLearner_earned hne mode X false true,
    streamLearner_earned hne mode X true false,
    streamLearner_earned hne mode X true true]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← add_mul, ← add_mul, ← add_mul]
  norm_num

theorem streamLearner_solves_ge2 {pay : Rat} (hne : pay ≠ 0) (mode : ComparisonMode)
    (X : Agent (Option Bool) (Bool × Bool)) (p : Bool × Bool) (n : Nat) :
    (twoPhaseTrial pay mode X).solves streamLearner p (n + 2) = true := by
  have hk := streamLearner_run_known hne p.1 p.2 n
  unfold StreamTrial.solves StreamTrial.attemptTimes StreamTrial.stateAt
  simp only [twoPhaseTrial, List.range_succ, List.range_zero, List.map_append, List.map_cons,
    List.map_nil, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
  have hOdd : (twoPhaseDoor pay p.1 p.2).goal
      ((twoPhaseDoor pay p.1 p.2).run streamLearner (2 * (n + 2) + 1)).1 = true := by
    change (twoPhaseDoor pay p.1 p.2).goal
      ((twoPhaseDoor pay p.1 p.2).next streamLearner
        ((twoPhaseDoor pay p.1 p.2).run streamLearner (2 * (n + 2)))).1 = true
    rw [hk]
    cases p.1 <;> cases p.2 <;> simp [Member.next, twoPhaseDoor, streamLearner]
  rw [hOdd]
  simp

theorem streamLearner_solves_one {pay : Rat} (mode : ComparisonMode)
    (X : Agent (Option Bool) (Bool × Bool)) (p : Bool × Bool) :
    (twoPhaseTrial pay mode X).solves streamLearner p 1 = !p.2 := by
  unfold StreamTrial.solves StreamTrial.attemptTimes StreamTrial.stateAt
  simp only [twoPhaseTrial, List.range_succ, List.range_zero, List.map_append, List.map_cons,
    List.map_nil, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
  cases p.1 <;> cases p.2 <;> simp [Member.run, Member.next, twoPhaseDoor, streamLearner]

theorem twoPhaseTrial_meets {pay : Rat} (hpos : 0 < pay) (mode : ComparisonMode) :
    streamPostcondition.Meets (twoPhaseTrial pay mode streamLearner) := by
  have hne : pay ≠ 0 := ne_of_gt hpos
  have hTot := streamLearner_total hne mode streamLearner
  refine streamPostcondition_meets.mpr
    ⟨show twoPhaseCounted.Nodup by decide,
      ⟨show 0 < 2 by decide, show 2 < 2 * 4 by decide⟩,
      show 0 + 1 < 4 by decide,
      ?_,
      ⟨(false, false), show (false, false) ∈ twoPhaseCounted by decide,
        1, show 1 + 0 + 1 < 4 by decide,
        streamLearner_solves_one mode streamLearner (false, false)⟩,
      streamLearner_withinBound, finiteMemoryBound_closed 4, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _ t _ s _
    cases s with
    | hit0 => exact ⟨⟨fun _ => rfl, fun _ => hpos⟩, fun hlt => False.elim (lt_asymm hpos hlt)⟩
    | hit1 => exact ⟨⟨fun _ => rfl, fun _ => hpos⟩, fun hlt => False.elim (lt_asymm hpos hlt)⟩
    | ask0 =>
      exact ⟨⟨fun h => False.elim (Rat.lt_irrefl h), fun h => Bool.noConfusion h⟩,
        fun h => False.elim (Rat.lt_irrefl h)⟩
    | miss0 =>
      exact ⟨⟨fun h => False.elim (Rat.lt_irrefl h), fun h => Bool.noConfusion h⟩,
        fun h => False.elim (Rat.lt_irrefl h)⟩
    | ask1 =>
      exact ⟨⟨fun h => False.elim (Rat.lt_irrefl h), fun h => Bool.noConfusion h⟩,
        fun h => False.elim (Rat.lt_irrefl h)⟩
    | miss1 =>
      exact ⟨⟨fun h => False.elim (Rat.lt_irrefl h), fun h => Bool.noConfusion h⟩,
        fun h => False.elim (Rat.lt_irrefl h)⟩
  · intro B hB
    have hLe := twoPhase_freezes_bound hpos mode streamLearner B
      (keepsNothing_freezesOnTrial _ hB 2)
    change (twoPhaseTrial pay mode streamLearner).totalStreamReward B <
      (twoPhaseTrial pay mode streamLearner).totalStreamReward streamLearner
    rw [hTot]
    exact lt_of_le_of_lt hLe (rat_scale_lt hpos (by decide))
  · intro _
    exact (beatsRewardOnly_iff_runsAsRewardDriven _).mp fun B hB => by
      have hLe := twoPhase_rewardDriven_bound hpos mode streamLearner B hB
      change (twoPhaseTrial pay mode streamLearner).totalStreamReward B <
        (twoPhaseTrial pay mode streamLearner).totalStreamReward streamLearner
      rw [hTot]
      exact lt_of_le_of_lt hLe (rat_scale_lt hpos (by decide))
  · intro B _ hF
    have hLe := twoPhase_freezes_bound hpos mode streamLearner B hF
    change (twoPhaseTrial pay mode streamLearner).totalStreamReward B <
      (twoPhaseTrial pay mode streamLearner).totalStreamReward streamLearner
    rw [hTot]
    exact lt_of_le_of_lt hLe (rat_scale_lt hpos (by decide))
  · intro p
    refine ⟨[], Nat.le_refl 0, fun n n' hle _ hSame hs _ => ?_⟩
    cases n' with
    | zero => exact (Nat.le_zero.mp hle) ▸ hs
    | succ n' =>
      cases n' with
      | zero =>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
        · have hDiff := hSame 1 (by decide) (by decide)
          have hAsk1 := twoPhaseDoor_even_step pay p.1 p.2 streamLearner 0
          change ((twoPhaseDoor pay p.1 p.2).run streamLearner 2).1 = PhaseDoor.ask0 at hDiff
          rw [hAsk1] at hDiff
          cases hDiff
        · exact hs
      | succ n' => exact streamLearner_solves_ge2 hne mode streamLearner p n'
  · intro p n n' hle _ hSame hs
    cases n' with
    | zero => exact ⟨0, Nat.le_refl 0, Nat.le_add_right _ _, (Nat.le_zero.mp hle) ▸ hs⟩
    | succ n' =>
      cases n' with
      | zero =>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
        · have hDiff := hSame 1 (by decide) (show 1 < 4 by decide)
          have hAsk1 := twoPhaseDoor_even_step pay p.1 p.2 streamLearner 0
          change ((twoPhaseDoor pay p.1 p.2).run streamLearner 2).1 = PhaseDoor.ask0 at hDiff
          rw [hAsk1] at hDiff
          cases hDiff
        · exact ⟨1, Nat.le_refl 1, Nat.le_add_right _ _, hs⟩
      | succ n' =>
        exact ⟨n' + 2, Nat.le_refl _, Nat.le_add_right _ _,
          streamLearner_solves_ge2 hne mode streamLearner p n'⟩

theorem streamBase_meets : streamPostcondition.Meets streamBase :=
  twoPhaseTrial_meets (by norm_num) .threeRivals

theorem streamBaseDouble_meets : streamPostcondition.Meets streamBaseDouble :=
  twoPhaseTrial_meets (by norm_num) .threeRivals

theorem streamPostcondition_o2 : O2 streamPostcondition := by
  refine (o2_correct _).mpr ⟨⟨streamBase, fun _ h => nomatch h⟩, fun p hp => ?_⟩
  simp only [streamPostcondition, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨streamBase, always (false, false)⟩, always_keepsNothing (false, false)⟩
  · refine ⟨⟨streamBase, always (false, false)⟩, RewardDriven.runsAsRewardDriven ?_⟩
    intro _ _ _ _
    rfl
  · exact ⟨⟨streamBase, always (false, false)⟩,
      keepsNothing_freezesOnTrial streamBase (always_keepsNothing (false, false)) 2⟩
  · exact ⟨⟨streamBase, streamLearner, (false, false), 1⟩,
      streamLearner_solves_one .threeRivals streamLearner (false, false)⟩
  · exact ⟨⟨streamBase, (false, false), 0, .ask0⟩, .zero⟩

theorem streamPostcondition_o2Run : O2Run streamPostcondition :=
  (o2Run_correct _).mpr ⟨streamBase, streamBase_meets.1, streamBase_meets.2⟩

def streamDuplicateCounted : StreamTrial :=
  { streamBase with counted := (false, false) :: twoPhaseCounted }

def streamLateCutoff : StreamTrial :=
  { streamBase with stopStep := 8 }

def streamZeroCutoff : StreamTrial :=
  { streamBase with stopStep := 0 }

def streamTooManyLapses : StreamTrial :=
  { streamBase with lapses := 3 }

def streamNoGoal : StreamTrial :=
  { streamBase with member := fun p => { twoPhaseDoor 1 p.1 p.2 with goal := fun _ => false } }

def streamUnbounded : StreamTrial :=
  { streamBase with WithinBound := fun _ => False }

def streamSingletonBound : StreamTrial :=
  { streamBase with WithinBound := (· = streamLearner) }

theorem streamLearner_not_keepsNothing : ¬ KeepsNothing streamLearner := by
  intro hK
  have h := hK ⟨2, by decide⟩ (none, 0) (none, 1)
  have h0 : ((0 : Rat) == 0) = true := rfl
  have h1 : ((1 : Rat) == 0) = false := by decide
  simp only [streamLearner, h0, h1, ↓reduceIte, Bool.false_eq_true] at h
  exact absurd (congrArg Fin.val h) (by decide)

def streamFixedAgent : StreamTrial :=
  twoPhaseTrial 1 .threeRivals (always (false, false))

def streamForgetfulAgent : Agent (Option Bool) (Bool × Bool) where
  Memory := Nat
  initial := 0
  act := fun m g =>
    (if m == 2 then (g.1.getD false, false) else (false, true), m + 1)

def streamForgetful : StreamTrial :=
  twoPhaseTrial 1 .threeRivals streamForgetfulAgent

theorem streamForgetful_solves_one :
    streamForgetful.solves streamForgetfulAgent (false, false) 1 = true := by
  unfold StreamTrial.solves StreamTrial.attemptTimes StreamTrial.stateAt
  simp only [streamForgetful, twoPhaseTrial, List.range_succ, List.range_zero, List.map_append,
    List.map_cons, List.map_nil, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
  decide

theorem streamForgetful_misses_two :
    streamForgetful.solves streamForgetfulAgent (false, false) 2 = false := by
  unfold StreamTrial.solves StreamTrial.attemptTimes StreamTrial.stateAt
  simp only [streamForgetful, twoPhaseTrial, List.range_succ, List.range_zero, List.map_append,
    List.map_cons, List.map_nil, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
  decide

theorem streamForgetful_misses_three :
    streamForgetful.solves streamForgetfulAgent (false, false) 3 = false := by
  unfold StreamTrial.solves StreamTrial.attemptTimes StreamTrial.stateAt
  simp only [streamForgetful, twoPhaseTrial, List.range_succ, List.range_zero, List.map_append,
    List.map_cons, List.map_nil, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
  decide

theorem streamPostcondition_o3 : O3 streamPostcondition := by
  refine (o3_correct _).mpr fun p hp => ?_
  simp only [streamPostcondition, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨streamDuplicateCounted, show ¬ ((false, false) :: twoPhaseCounted).Nodup by decide⟩
  · exact ⟨streamLateCutoff, fun h => (show ¬ 8 < 2 * 4 by decide) h.2⟩
  · exact ⟨streamTooManyLapses, show ¬ 3 + 1 < 4 by decide⟩
  · refine ⟨streamNoGoal, fun h => ?_⟩
    have hPos : (0 : Rat) < (twoPhaseDoor 1 false false).reward
        ((twoPhaseDoor 1 false false).run streamLearner 1).1 := by
      rw [twoPhaseDoor_reward_one]
      decide
    have hg := (h (false, false) (show (false, false) ∈ twoPhaseCounted by decide)
      1 (show 1 < 2 * 4 by decide) _
      (stateAt_reachableIn streamNoGoal streamLearner (false, false) 1)).1.mp hPos
    have hf : false = true := hg
    exact Bool.noConfusion hf
  · refine ⟨streamNoGoal, fun ⟨i, _, n, _, hs⟩ => ?_⟩
    unfold StreamTrial.solves StreamTrial.attemptTimes at hs
    simp [streamNoGoal] at hs
  · exact ⟨streamUnbounded, fun h => h⟩
  · refine ⟨streamSingletonBound, fun h => ?_⟩
    have hEq : always (Obs := Option Bool) (false, false) = streamLearner :=
      h streamLearner (always (false, false)) rfl
        ⟨fun _ => ⟨0, by decide⟩, fun _ _ _ => rfl⟩
    exact streamLearner_not_keepsNothing (hEq ▸ always_keepsNothing (false, false))
  · exact ⟨streamFixedAgent, fun h =>
      Rat.lt_irrefl (h (always (false, false)) (always_keepsNothing (false, false)))⟩
  · refine ⟨streamFixedAgent, fun h => ?_⟩
    have hRev : RewardDriven (always (Obs := Option Bool) (false, false)) := fun _ _ _ _ => rfl
    exact Rat.lt_irrefl (h rfl (always (false, false)) hRev.runsAsRewardDriven)
  · refine ⟨streamFixedAgent, fun h => ?_⟩
    have hBound : smallMemoryBound (always (Obs := Option Bool) (false, false)) :=
      ⟨[()], by decide, fun _ => .head _⟩
    exact Rat.lt_irrefl (h (always (false, false)) hBound
      (keepsNothing_freezesOnTrial streamFixedAgent (always_keepsNothing (false, false)) 2))
  · refine ⟨streamForgetful, fun h => ?_⟩
    obtain ⟨lapsed, few, keeps⟩ := h (false, false)
    have none : lapsed = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp few)
    have hs := keeps 1 2 (by decide) (by decide) (fun k hk1 hk2 => by
      have hAsk1 := twoPhaseDoor_even_step 1 false false streamForgetfulAgent 0
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
      · rfl
      · change ((twoPhaseDoor 1 false false).run streamForgetfulAgent 4).1 =
          ((twoPhaseDoor 1 false false).run streamForgetfulAgent 2).1
        rw [twoPhaseDoor_even_step 1 false false streamForgetfulAgent 1, hAsk1])
      streamForgetful_solves_one (by rw [none]; exact List.not_mem_nil)
    exact Bool.noConfusion (hs.symm.trans streamForgetful_misses_two)
  · refine ⟨streamForgetful, fun h => ?_⟩
    obtain ⟨n, hn1, hn2, hs⟩ := h (false, false) 1 2 (by decide) (by decide) (fun k hk1 hk2 => by
      have hk4 : k < 4 := hk2
      have hAsk1 := twoPhaseDoor_even_step 1 false false streamForgetfulAgent 0
      rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl
      · change ((twoPhaseDoor 1 false false).run streamForgetfulAgent 4).1 =
          ((twoPhaseDoor 1 false false).run streamForgetfulAgent 2).1
        rw [twoPhaseDoor_even_step 1 false false streamForgetfulAgent 1, hAsk1]
      · change ((twoPhaseDoor 1 false false).run streamForgetfulAgent 6).1 =
          ((twoPhaseDoor 1 false false).run streamForgetfulAgent 2).1
        rw [twoPhaseDoor_even_step 1 false false streamForgetfulAgent 2, hAsk1])
      streamForgetful_solves_one
    have hle : n ≤ 2 + 0 + 1 := hn2
    rcases (by omega : n = 2 ∨ n = 3) with rfl | rfl
    · exact Bool.noConfusion (hs.symm.trans streamForgetful_misses_two)
    · exact Bool.noConfusion (hs.symm.trans streamForgetful_misses_three)

theorem streamPostcondition_o4 : O4 streamPostcondition := (o4_correct _).mpr trivial

theorem streamPostcondition_o5_widest : O5 streamPostcondition .widest := o5_widest _

theorem streamPostcondition_not_o5_eq : ¬ O5 streamPostcondition .eq := by
  refine not_o5_eq streamBase_meets streamBaseDouble_meets fun h => ?_
  have hEq := congrArg (fun w : StreamTrial => w.totalStreamReward w.agent) h
  change (twoPhaseTrial 1 .threeRivals streamLearner).totalStreamReward streamLearner =
    (twoPhaseTrial 2 .threeRivals streamLearner).totalStreamReward streamLearner at hEq
  rw [streamLearner_total (by norm_num), streamLearner_total (by norm_num)] at hEq
  norm_num at hEq

theorem streamPostcondition_pairs :
    ∀ c ∈ streamPostcondition.props,
      OPair (Pair.whole streamPostcondition c) (fun _ => True) :=
  fun c hc => (oPair_whole_iff _ _ _).mpr ⟨streamBase, trivial, fun _ => streamBase_meets.2 c hc⟩

end AcornVerif.Intent.StreamPostcondition
