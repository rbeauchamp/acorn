module

public import AcornVerif.Intent.StreamPostcondition
import Mathlib.Tactic.NormNum

@[expose] public section

namespace AcornVerif.Intent.StreamPostcondition

open LeanIntent WorldInterface Postcondition

def streamLearnerKeepsSomething : Consequence StreamTrial :=
  ⟨"the agent keeps something of its experience", .entailment, fun w => ¬ KeepsNothing w.agent⟩

theorem streamLearnerKeepsSomething_holds :
    streamLearnerKeepsSomething.HoldsOf streamPostcondition :=
  fun _ hw hK => Rat.lt_irrefl ((streamPostcondition_meets.mp hw).2.2.2.2.2.2.2.1 _ hK)

def streamLearnerNotFreezes : Consequence StreamTrial :=
  ⟨"the agent does not counterfactually freeze at the class cutoff", .entailment, fun w =>
    ¬ FreezesOnTrial w w.agent w.stopStep⟩

theorem streamLearnerNotFreezes_holds :
    streamLearnerNotFreezes.HoldsOf streamPostcondition := fun _ hw hF =>
  let h := streamPostcondition_meets.mp hw
  Rat.lt_irrefl (h.2.2.2.2.2.2.2.2.2.1 _ h.2.2.2.2.2.1 hF)

def streamThreeRivalsNotRewardDriven : Consequence StreamTrial :=
  ⟨"in three-rival mode, the agent does not act as a reward-only agent on the class",
    .entailment, fun w => w.mode = .threeRivals → ¬ RunsAsRewardDriven w w.agent⟩

theorem streamThreeRivalsNotRewardDriven_holds :
    streamThreeRivalsNotRewardDriven.HoldsOf streamPostcondition := fun _ hw hMode hRev =>
  Rat.lt_irrefl ((streamPostcondition_meets.mp hw).2.2.2.2.2.2.2.2.1 hMode _ hRev)

def streamThreeRivalsPerceivingDecidesPromise : Consequence StreamTrial :=
  ⟨"in three-rival mode, perceiving decides the class stream-reward promise",
    .entailment, fun w => w.mode = .threeRivals → PerceivingDecidesPromise w⟩

theorem streamThreeRivalsPerceivingDecidesPromise_holds :
    streamThreeRivalsPerceivingDecidesPromise.HoldsOf streamPostcondition := fun w hw hMode =>
  ⟨w.agent, (streamPostcondition_meets.mp hw).2.2.2.2.2.2.2.2.1 hMode⟩

def streamCountsSomeMember : Consequence StreamTrial :=
  ⟨"the class counts at least one member", .entailment, fun w => w.counted ≠ []⟩

theorem streamCountsSomeMember_holds :
    streamCountsSomeMember.HoldsOf streamPostcondition := by
  intro w hw hEmpty
  have hBeats := (streamPostcondition_meets.mp hw).2.2.2.2.2.2.2.1
  let blank : Agent w.Obs w.Act :=
    { Memory := Unit
      initial := ()
      act := fun _ g => ((w.agent.act w.agent.initial g).1, ()) }
  have hFree : KeepsNothing blank := fun _ _ _ => rfl
  have hLt := hBeats blank hFree
  unfold StreamTrial.totalStreamReward at hLt
  rw [hEmpty] at hLt
  exact Rat.lt_irrefl hLt

def streamCutoffPositive : Consequence StreamTrial :=
  ⟨"the stopping cutoff is strictly positive and precedes the horizon step count", .entailment,
    fun w => 0 < w.stopStep ∧ w.stopStep < w.horizonSteps⟩

theorem streamCutoffPositive_holds :
    streamCutoffPositive.HoldsOf streamPostcondition :=
  fun _ hw => (streamPostcondition_meets.mp hw).2.1

def streamHorizonPositive : Consequence StreamTrial :=
  ⟨"both attempt length and horizon are positive", .entailment, fun w =>
    0 < w.length ∧ 0 < w.horizon⟩

theorem streamHorizonPositive_holds :
    streamHorizonPositive.HoldsOf streamPostcondition := by
  intro w hw
  have hCut : w.stopStep < w.length * w.horizon := (streamPostcondition_meets.mp hw).2.1.2
  have hProd : 0 < w.length * w.horizon := Nat.lt_of_le_of_lt (Nat.zero_le _) hCut
  exact ⟨Nat.pos_of_mul_pos_right hProd, Nat.pos_of_mul_pos_left hProd⟩

theorem stream_unmet_of_lapses {w : StreamTrial} (tooMany : w.horizon ≤ w.lapses + 1) :
    ¬ streamPostcondition.Meets w := by
  intro hw
  have hRoom : w.lapses + 1 < w.horizon := (streamPostcondition_meets.mp hw).2.2.1
  omega

def streamLearnerSolvesInTime : Consequence StreamTrial :=
  ⟨"the agent solves some counted member with room for later attempts before the horizon",
    .entailment, fun w =>
    ∃ i ∈ w.counted, ∃ n, n + w.lapses + 1 < w.horizon ∧ w.solves w.agent i n = true⟩

theorem streamLearnerSolvesInTime_holds :
    streamLearnerSolvesInTime.HoldsOf streamPostcondition :=
  fun _ hw => (streamPostcondition_meets.mp hw).2.2.2.2.1

theorem streamDuplicateCounted_fails : ¬ streamPostcondition.Meets streamDuplicateCounted :=
  fun h => (show ¬ ((false, false) :: twoPhaseCounted).Nodup by decide)
    (streamPostcondition_meets.mp h).1

def streamRulesOutDuplicateCounted : Consequence StreamTrial :=
  ⟨"a stream trial with duplicate counted members is ruled out", .entailment,
    fun w => w ≠ streamDuplicateCounted⟩

theorem streamRulesOutDuplicateCounted_holds :
    streamRulesOutDuplicateCounted.HoldsOf streamPostcondition :=
  fun _ hw he => streamDuplicateCounted_fails (he ▸ hw)

theorem streamLateCutoff_fails : ¬ streamPostcondition.Meets streamLateCutoff :=
  fun h => (show ¬ 8 < 2 * 4 by decide)
    (streamPostcondition_meets.mp h).2.1.2

def streamRulesOutLateCutoff : Consequence StreamTrial :=
  ⟨"a stream trial whose stopping cutoff is not before the horizon step count is ruled out",
    .entailment, fun w => w ≠ streamLateCutoff⟩

theorem streamRulesOutLateCutoff_holds :
    streamRulesOutLateCutoff.HoldsOf streamPostcondition :=
  fun _ hw he => streamLateCutoff_fails (he ▸ hw)

theorem streamZeroCutoff_fails : ¬ streamPostcondition.Meets streamZeroCutoff :=
  fun h => (show ¬ 0 < 0 by decide) (streamPostcondition_meets.mp h).2.1.1

def streamRulesOutZeroCutoff : Consequence StreamTrial :=
  ⟨"a stream trial whose stopping cutoff is zero is ruled out",
    .entailment, fun w => w ≠ streamZeroCutoff⟩

theorem streamRulesOutZeroCutoff_holds :
    streamRulesOutZeroCutoff.HoldsOf streamPostcondition :=
  fun _ hw he => streamZeroCutoff_fails (he ▸ hw)

theorem streamTooManyLapses_fails : ¬ streamPostcondition.Meets streamTooManyLapses :=
  stream_unmet_of_lapses (show 4 ≤ 3 + 1 by decide)

def streamRulesOutTooManyLapses : Consequence StreamTrial :=
  ⟨"a stream trial whose allowed lapses leave no room before the horizon is ruled out",
    .entailment, fun w => w ≠ streamTooManyLapses⟩

theorem streamRulesOutTooManyLapses_holds :
    streamRulesOutTooManyLapses.HoldsOf streamPostcondition :=
  fun _ hw he => streamTooManyLapses_fails (he ▸ hw)

theorem streamNoGoal_fails : ¬ streamPostcondition.Meets streamNoGoal := by
  intro hw
  obtain ⟨i, _, n, _, hs⟩ := (streamPostcondition_meets.mp hw).2.2.2.2.1
  unfold StreamTrial.solves StreamTrial.attemptTimes at hs
  simp [streamNoGoal] at hs

def streamRulesOutNoGoal : Consequence StreamTrial :=
  ⟨"a stream trial whose members never satisfy their goal is ruled out", .entailment,
    fun w => w ≠ streamNoGoal⟩

theorem streamRulesOutNoGoal_holds :
    streamRulesOutNoGoal.HoldsOf streamPostcondition :=
  fun _ hw he => streamNoGoal_fails (he ▸ hw)

theorem streamUnbounded_fails : ¬ streamPostcondition.Meets streamUnbounded :=
  fun h => (streamPostcondition_meets.mp h).2.2.2.2.2.1

def streamRulesOutUnbounded : Consequence StreamTrial :=
  ⟨"a stream trial whose learner violates the shared resource bound is ruled out",
    .entailment, fun w => w ≠ streamUnbounded⟩

theorem streamRulesOutUnbounded_holds :
    streamRulesOutUnbounded.HoldsOf streamPostcondition :=
  fun _ hw he => streamUnbounded_fails (he ▸ hw)

theorem streamSingletonBound_fails : ¬ streamPostcondition.Meets streamSingletonBound := by
  intro hw
  have hClosed := (streamPostcondition_meets.mp hw).2.2.2.2.2.2.1
  have hEq : always (Obs := Option Bool) (false, false) = streamLearner :=
    hClosed streamLearner (always (false, false)) rfl
      ⟨fun _ => ⟨0, by decide⟩, fun _ _ _ => rfl⟩
  exact streamLearner_not_keepsNothing (hEq ▸ always_keepsNothing (false, false))

def streamRulesOutSingletonBound : Consequence StreamTrial :=
  ⟨"a stream trial whose resource bound admits only the learning agent itself is ruled out",
    .entailment, fun w => w ≠ streamSingletonBound⟩

theorem streamRulesOutSingletonBound_holds :
    streamRulesOutSingletonBound.HoldsOf streamPostcondition :=
  fun _ hw he => streamSingletonBound_fails (he ▸ hw)

def streamWithinBoundAdmitsFrozen : Consequence StreamTrial :=
  ⟨"the class resource bound admits a distinct counterfactually freezing rival agent",
    .entailment, fun w =>
    ∃ B, B ≠ w.agent ∧ w.WithinBound B ∧ FreezesOnTrial w B w.stopStep⟩

theorem streamWithinBoundAdmitsFrozen_holds :
    streamWithinBoundAdmitsFrozen.HoldsOf streamPostcondition := by
  intro w hw
  have hM := streamPostcondition_meets.mp hw
  let B : Agent w.Obs w.Act :=
    { Memory := Unit
      initial := ()
      act := fun _ g => ((w.agent.act w.agent.initial g).1, ()) }
  have hK : KeepsNothing B := fun _ _ _ => rfl
  have hBound : w.WithinBound B :=
    hM.2.2.2.2.2.2.1 w.agent B hM.2.2.2.2.2.1 ⟨fun _ => w.agent.initial, fun _ _ _ => rfl⟩
  have hNe : B ≠ w.agent := fun hEq =>
    streamLearnerKeepsSomething_holds w hw (hEq ▸ hK)
  exact ⟨B, hNe, hBound, keepsNothing_freezesOnTrial w hK w.stopStep⟩

def blindPhaseDoor (secret : Bool) : Member Unit Bool where
  State := PhaseDoor
  start := .ask0
  observe := fun _ => ()
  reward := fun
    | .hit0 => 1
    | .hit1 => 1
    | _ => 0
  step := fun
    | .ask0, _ => .hit0
    | .hit0, _ => .ask1
    | .miss0, _ => .ask1
    | .ask1, a => bif a == secret then .hit1 else .miss1
    | .hit1, _ => .ask1
    | .miss1, _ => .ask1
  goal := fun
    | .hit0 => true
    | .hit1 => true
    | _ => false

def unitMemoryBound (A : Agent Unit Bool) : Prop :=
  ∃ L : List A.Memory, L.length ≤ 6 ∧ ∀ m, m ∈ L

def rewardOnlyLearner : Agent Unit Bool where
  Memory := Fin 6
  initial := ⟨0, by decide⟩
  act := fun m g =>
    match m.val with
    | 0 => (false, ⟨1, by decide⟩)
    | 1 => (false, ⟨2, by decide⟩)
    | 2 => (false, ⟨3, by decide⟩)
    | 3 => (false, if g.2 == 0 then ⟨5, by decide⟩ else ⟨4, by decide⟩)
    | 4 => (false, ⟨4, by decide⟩)
    | _ => (true, ⟨5, by decide⟩)

theorem rewardOnlyLearner_withinBound : unitMemoryBound rewardOnlyLearner :=
  ⟨List.finRange 6, by decide, fun m => List.mem_finRange m⟩

theorem unitObs_rewardDriven {Act : Type} (A : Agent Unit Act) : RewardDriven A := by
  intro first second t same
  have eqStream : ∀ u, u ≤ t → first u = second u := fun u hu =>
    Prod.ext (Subsingleton.elim _ _) (same u hu)
  have hMem : ∀ k, k ≤ t → agentDriven A first k = agentDriven A second k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      change (A.act (agentDriven A first k) (first k)).2 =
        (A.act (agentDriven A second k) (second k)).2
      rw [ih (Nat.le_of_succ_le hk), eqStream k (Nat.le_of_succ_le hk)]
  change (A.act (agentDriven A first t) (first t)).1 =
    (A.act (agentDriven A second t) (second t)).1
  rw [hMem t (Nat.le_refl t), eqStream t (Nat.le_refl t)]

def twoRivalsRewardOnlyTrial : StreamTrial where
  Obs := Unit
  Act := Bool
  Index := Bool
  member := blindPhaseDoor
  counted := [false, true]
  length := 2
  horizon := 4
  lapses := 0
  stopStep := 2
  mode := .twoRivals
  WithinBound := unitMemoryBound
  agent := rewardOnlyLearner

theorem blindPhaseDoor_step_ask1 (secret : Bool) (a b : Bool) :
    (blindPhaseDoor secret).step ((blindPhaseDoor secret).step PhaseDoor.ask1 a) b =
      PhaseDoor.ask1 := by
  change (blindPhaseDoor secret).step
    (bif a == secret then PhaseDoor.hit1 else PhaseDoor.miss1) b = PhaseDoor.ask1
  cases a == secret <;> rfl

theorem blindPhaseDoor_even_step (secret : Bool) (A : Agent Unit Bool) :
    ∀ n, ((blindPhaseDoor secret).run A (2 * (n + 1))).1 = PhaseDoor.ask1
  | 0 => rfl
  | n + 1 => by
    have ih := blindPhaseDoor_even_step secret A n
    change (blindPhaseDoor secret).step
      ((blindPhaseDoor secret).step ((blindPhaseDoor secret).run A (2 * (n + 1))).1 _) _ =
      PhaseDoor.ask1
    rw [ih]
    exact blindPhaseDoor_step_ask1 secret _ _

theorem blindPhaseDoor_step2_eq (A : Agent Unit Bool) :
    (blindPhaseDoor false).run A 2 = (blindPhaseDoor true).run A 2 := rfl

theorem blindPhaseDoor_reward_even (secret : Bool) (A : Agent Unit Bool) (n : Nat) :
    (blindPhaseDoor secret).reward ((blindPhaseDoor secret).run A (2 * n)).1 = 0 := by
  cases n with
  | zero => rfl
  | succ n => rw [blindPhaseDoor_even_step]; rfl

theorem blindPhaseDoor_reward_odd_succ (secret : Bool) (A : Agent Unit Bool) (n : Nat) :
    (blindPhaseDoor secret).reward ((blindPhaseDoor secret).run A (2 * (n + 1) + 1)).1 =
      hitInd 1 ((A.act ((blindPhaseDoor secret).run A (2 * (n + 1))).2 ((), 0)).1 == secret) := by
  have he := blindPhaseDoor_even_step secret A n
  change (blindPhaseDoor secret).reward
    ((blindPhaseDoor secret).step ((blindPhaseDoor secret).run A (2 * (n + 1))).1
      (A.act ((blindPhaseDoor secret).run A (2 * (n + 1))).2
        ((blindPhaseDoor secret).observe ((blindPhaseDoor secret).run A (2 * (n + 1))).1,
        (blindPhaseDoor secret).reward ((blindPhaseDoor secret).run A (2 * (n + 1))).1)).1) = _
  rw [he]
  change (blindPhaseDoor secret).reward
    (bif (A.act ((blindPhaseDoor secret).run A (2 * (n + 1))).2 ((), 0)).1 == secret
    then PhaseDoor.hit1 else PhaseDoor.miss1) = _
  cases (A.act ((blindPhaseDoor secret).run A (2 * (n + 1))).2 ((), 0)).1 == secret <;> rfl

theorem blindPhase_streamEarned_eq (A : Agent Unit Bool) (secret : Bool) :
    twoRivalsRewardOnlyTrial.streamEarned A secret =
      1 + ((blindPhaseDoor secret).reward ((blindPhaseDoor secret).run A 3).1 +
        ((blindPhaseDoor secret).reward ((blindPhaseDoor secret).run A 5).1 +
          (blindPhaseDoor secret).reward ((blindPhaseDoor secret).run A 7).1)) := by
  have h0 := blindPhaseDoor_reward_even secret A 0
  have h2 := blindPhaseDoor_reward_even secret A 1
  have h4 := blindPhaseDoor_reward_even secret A 2
  have h6 := blindPhaseDoor_reward_even secret A 3
  unfold StreamTrial.streamEarned StreamTrial.horizonSteps StreamTrial.stateAt
  change ([0, 1, 2, 3, 4, 5, 6, 7].map fun t =>
      (blindPhaseDoor secret).reward ((blindPhaseDoor secret).run A t).1).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [h0, h2, h4, h6]
  have h1 : (blindPhaseDoor secret).reward ((blindPhaseDoor secret).run A 1).1 = 1 := rfl
  rw [h1]
  simp only [zero_add, add_zero]

theorem blindPhase_freezes_bound (B : Agent Unit Bool)
    (hFreeze : FreezesOnTrial twoRivalsRewardOnlyTrial B 2) :
    twoRivalsRewardOnlyTrial.totalStreamReward B ≤ 5 := by
  obtain ⟨advance, law⟩ := hFreeze false (show false ∈ ([false, true] : List Bool) by decide)
  have hEq2 : ((blindPhaseDoor false).run B 2).2 = ((blindPhaseDoor true).run B 2).2 := rfl
  have hm4F : ((blindPhaseDoor false).run B 4).2 =
      advanceIter advance ((blindPhaseDoor false).run B 2).2 2 :=
    freezesAfterMemory_memoryAt (blindPhaseDoor false) B 2 law 2
  have hm4T : ((blindPhaseDoor true).run B 4).2 =
      advanceIter advance ((blindPhaseDoor false).run B 2).2 2 :=
    freezesAfterMemory_memoryAt (blindPhaseDoor true) B 2 law 2
  have hm6F : ((blindPhaseDoor false).run B 6).2 =
      advanceIter advance ((blindPhaseDoor false).run B 2).2 4 :=
    freezesAfterMemory_memoryAt (blindPhaseDoor false) B 2 law 4
  have hm6T : ((blindPhaseDoor true).run B 6).2 =
      advanceIter advance ((blindPhaseDoor false).run B 2).2 4 :=
    freezesAfterMemory_memoryAt (blindPhaseDoor true) B 2 law 4
  unfold StreamTrial.totalStreamReward
  simp only [twoRivalsRewardOnlyTrial, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero]
  change twoRivalsRewardOnlyTrial.streamEarned B false +
      twoRivalsRewardOnlyTrial.streamEarned B true ≤ 5
  rw [blindPhase_streamEarned_eq, blindPhase_streamEarned_eq,
    blindPhaseDoor_reward_odd_succ false B 0, blindPhaseDoor_reward_odd_succ true B 0,
    blindPhaseDoor_reward_odd_succ false B 1, blindPhaseDoor_reward_odd_succ true B 1,
    blindPhaseDoor_reward_odd_succ false B 2, blindPhaseDoor_reward_odd_succ true B 2]
  change (1 + (hitInd 1 ((B.act ((blindPhaseDoor false).run B 2).2 ((), 0)).1 == false) +
      (hitInd 1 ((B.act ((blindPhaseDoor false).run B 4).2 ((), 0)).1 == false) +
        hitInd 1 ((B.act ((blindPhaseDoor false).run B 6).2 ((), 0)).1 == false)))) +
    (1 + (hitInd 1 ((B.act ((blindPhaseDoor true).run B 2).2 ((), 0)).1 == true) +
      (hitInd 1 ((B.act ((blindPhaseDoor true).run B 4).2 ((), 0)).1 == true) +
        hitInd 1 ((B.act ((blindPhaseDoor true).run B 6).2 ((), 0)).1 == true)))) ≤ 5
  rw [hEq2, hm4F, hm4T, hm6F, hm6T]
  have hPair : ∀ b : Bool, hitInd 1 (b == false) + hitInd 1 (b == true) = 1 := by
    intro b; cases b <;> norm_num [hitInd]
  have hRegroup : ∀ x1 x2 x3 y1 y2 y3 : Rat,
      (1 + (x1 + (x2 + x3))) + (1 + (y1 + (y2 + y3))) =
        (1 + 1) + ((x1 + y1) + ((x2 + y2) + (x3 + y3))) := by
    intro x1 x2 x3 y1 y2 y3
    simp only [add_assoc, add_left_comm]
  rw [hRegroup, hPair, hPair, hPair]
  norm_num

theorem rewardOnlyLearner_known (secret : Bool) :
    ∀ n, (blindPhaseDoor secret).run rewardOnlyLearner (2 * (n + 2)) =
      (PhaseDoor.ask1, if secret then ⟨5, by decide⟩ else ⟨4, by decide⟩)
  | 0 => by cases secret <;> rfl
  | n + 1 => by
    have ih := rewardOnlyLearner_known secret n
    change (blindPhaseDoor secret).next rewardOnlyLearner
      ((blindPhaseDoor secret).next rewardOnlyLearner
        ((blindPhaseDoor secret).run rewardOnlyLearner (2 * (n + 2)))) = _
    rw [ih]
    cases secret <;> rfl

theorem rewardOnlyLearner_solves_ge2 (secret : Bool) (n : Nat) :
    twoRivalsRewardOnlyTrial.solves rewardOnlyLearner secret (n + 2) = true := by
  have hk := rewardOnlyLearner_known secret n
  unfold StreamTrial.solves StreamTrial.attemptTimes StreamTrial.stateAt
  simp only [twoRivalsRewardOnlyTrial, List.range_succ, List.range_zero, List.map_append,
    List.map_cons, List.map_nil, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
  have hOdd : (blindPhaseDoor secret).goal
      ((blindPhaseDoor secret).run rewardOnlyLearner (2 * (n + 2) + 1)).1 = true := by
    change (blindPhaseDoor secret).goal
      ((blindPhaseDoor secret).next rewardOnlyLearner
        ((blindPhaseDoor secret).run rewardOnlyLearner (2 * (n + 2)))).1 = true
    rw [hk]
    cases secret <;> rfl
  rw [hOdd]
  simp

theorem rewardOnlyLearner_total :
    twoRivalsRewardOnlyTrial.totalStreamReward rewardOnlyLearner = 7 := by
  have h4F := rewardOnlyLearner_known false 0
  have h4T := rewardOnlyLearner_known true 0
  have h6F := rewardOnlyLearner_known false 1
  have h6T := rewardOnlyLearner_known true 1
  unfold StreamTrial.totalStreamReward
  simp only [twoRivalsRewardOnlyTrial, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero]
  change twoRivalsRewardOnlyTrial.streamEarned rewardOnlyLearner false +
      twoRivalsRewardOnlyTrial.streamEarned rewardOnlyLearner true = 7
  rw [blindPhase_streamEarned_eq, blindPhase_streamEarned_eq]
  have h3F : (blindPhaseDoor false).reward ((blindPhaseDoor false).run rewardOnlyLearner 3).1 = 1 :=
    rfl
  have h3T : (blindPhaseDoor true).reward ((blindPhaseDoor true).run rewardOnlyLearner 3).1 = 0 :=
    rfl
  have h5F : (blindPhaseDoor false).reward ((blindPhaseDoor false).run rewardOnlyLearner 5).1 = 1 :=
    by
    change (blindPhaseDoor false).reward ((blindPhaseDoor false).next rewardOnlyLearner
      ((blindPhaseDoor false).run rewardOnlyLearner 4)).1 = 1
    rw [h4F]; rfl
  have h5T : (blindPhaseDoor true).reward ((blindPhaseDoor true).run rewardOnlyLearner 5).1 = 1 :=
    by
    change (blindPhaseDoor true).reward ((blindPhaseDoor true).next rewardOnlyLearner
      ((blindPhaseDoor true).run rewardOnlyLearner 4)).1 = 1
    rw [h4T]; rfl
  have h7F : (blindPhaseDoor false).reward ((blindPhaseDoor false).run rewardOnlyLearner 7).1 = 1 :=
    by
    change (blindPhaseDoor false).reward ((blindPhaseDoor false).next rewardOnlyLearner
      ((blindPhaseDoor false).run rewardOnlyLearner 6)).1 = 1
    rw [h6F]; rfl
  have h7T : (blindPhaseDoor true).reward ((blindPhaseDoor true).run rewardOnlyLearner 7).1 = 1 :=
    by
    change (blindPhaseDoor true).reward ((blindPhaseDoor true).next rewardOnlyLearner
      ((blindPhaseDoor true).run rewardOnlyLearner 6)).1 = 1
    rw [h6T]; rfl
  rw [h3F, h3T, h5F, h5T, h7F, h7T]
  norm_num

theorem twoRivalsRewardOnlyTrial_meets :
    streamPostcondition.Meets twoRivalsRewardOnlyTrial := by
  refine streamPostcondition_meets.mpr
    ⟨show ([false, true] : List Bool).Nodup by decide,
      ⟨show 0 < 2 by decide, show 2 < 2 * 4 by decide⟩,
      show 0 + 1 < 4 by decide,
      ?_,
      ⟨false, show false ∈ ([false, true] : List Bool) by decide,
        2, show 2 + 0 + 1 < 4 by decide, rewardOnlyLearner_solves_ge2 false 0⟩,
      rewardOnlyLearner_withinBound, finiteMemoryBound_closed 6, ?_, ?_, ?_, ?_, ?_⟩
  · intro secret _ t _ s _
    cases s with
    | hit0 =>
      exact ⟨⟨fun _ => rfl, fun _ => show (0 : Rat) < 1 by norm_num⟩,
        fun h => False.elim (lt_asymm (show (0 : Rat) < 1 by norm_num) h)⟩
    | hit1 =>
      exact ⟨⟨fun _ => rfl, fun _ => show (0 : Rat) < 1 by norm_num⟩,
        fun h => False.elim (lt_asymm (show (0 : Rat) < 1 by norm_num) h)⟩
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
    have hLe := blindPhase_freezes_bound B (keepsNothing_freezesOnTrial _ hB 2)
    change twoRivalsRewardOnlyTrial.totalStreamReward B <
      twoRivalsRewardOnlyTrial.totalStreamReward rewardOnlyLearner
    rw [rewardOnlyLearner_total]
    exact lt_of_le_of_lt hLe (by norm_num)
  · intro hMode
    cases hMode
  · intro B _ hF
    have hLe := blindPhase_freezes_bound B hF
    change twoRivalsRewardOnlyTrial.totalStreamReward B <
      twoRivalsRewardOnlyTrial.totalStreamReward rewardOnlyLearner
    rw [rewardOnlyLearner_total]
    exact lt_of_le_of_lt hLe (by norm_num)
  · intro secret
    refine ⟨[], Nat.le_refl 0, fun n n' hle _ hSame hs _ => ?_⟩
    cases n' with
    | zero => exact (Nat.le_zero.mp hle) ▸ hs
    | succ n' =>
      cases n' with
      | zero =>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
        · have hDiff := hSame 1 (by decide) (by decide)
          have hAsk1 := blindPhaseDoor_even_step secret rewardOnlyLearner 0
          change ((blindPhaseDoor secret).run rewardOnlyLearner 2).1 = PhaseDoor.ask0 at hDiff
          rw [hAsk1] at hDiff
          cases hDiff
        · exact hs
      | succ n' => exact rewardOnlyLearner_solves_ge2 secret n'
  · intro secret n n' hle _ hSame hs
    cases n' with
    | zero => exact ⟨0, Nat.le_refl 0, by omega, (Nat.le_zero.mp hle) ▸ hs⟩
    | succ n' =>
      cases n' with
      | zero =>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
        · have hDiff := hSame 1 (by decide) (by decide)
          have hAsk1 := blindPhaseDoor_even_step secret rewardOnlyLearner 0
          change ((blindPhaseDoor secret).run rewardOnlyLearner 2).1 = PhaseDoor.ask0 at hDiff
          rw [hAsk1] at hDiff
          cases hDiff
        · exact ⟨1, Nat.le_refl 1, by omega, hs⟩
      | succ n' =>
        exact ⟨n' + 2, Nat.le_refl _, by omega,
          rewardOnlyLearner_solves_ge2 secret n'⟩

def streamTwoRivalsAllowsRewardOnly : Consequence StreamTrial :=
  ⟨"in two-rival mode, a reward-only learner may meet the stream postcondition", .possibility,
    fun w => w.mode = .twoRivals ∧ RewardDriven w.agent⟩

theorem streamTwoRivalsAllowsRewardOnly_holds :
    streamTwoRivalsAllowsRewardOnly.HoldsOf streamPostcondition :=
  ⟨twoRivalsRewardOnlyTrial, twoRivalsRewardOnlyTrial_meets, rfl,
    unitObs_rewardDriven rewardOnlyLearner⟩

theorem streamThreeRivals_refuses_rewardDriven {w : StreamTrial}
    (hMode : w.mode = .threeRivals) (hMeets : streamPostcondition.Meets w) :
    ¬ RewardDriven w.agent :=
  fun hRev => streamThreeRivalsNotRewardDriven_holds w hMeets hMode hRev.runsAsRewardDriven

def streamGoalEarnsPositiveReward : Consequence StreamTrial :=
  ⟨"every goal state reached by the agent on a counted member before the horizon earns strictly \
    positive reward", .entailment, fun w =>
    ∀ i ∈ w.counted, ∀ t, t < w.horizonSteps →
      (w.member i).goal (w.stateAt w.agent i t) = true →
        0 < (w.member i).reward (w.stateAt w.agent i t)⟩

theorem streamGoalEarnsPositiveReward_holds :
    streamGoalEarnsPositiveReward.HoldsOf streamPostcondition :=
  fun w hw i hi t ht hg =>
    ((streamPostcondition_meets.mp hw).2.2.2.1 i hi t ht _
      (stateAt_reachableIn w w.agent i t)).1.mpr hg

def streamPositiveRewardMeansGoal : Consequence StreamTrial :=
  ⟨"every strictly positive reward earned by the agent on a counted member before the horizon \
    occurs at a goal state", .entailment, fun w =>
    ∀ i ∈ w.counted, ∀ t, t < w.horizonSteps →
      0 < (w.member i).reward (w.stateAt w.agent i t) →
        (w.member i).goal (w.stateAt w.agent i t) = true⟩

theorem streamPositiveRewardMeansGoal_holds :
    streamPositiveRewardMeansGoal.HoldsOf streamPostcondition :=
  fun w hw i hi t ht hrew =>
    ((streamPostcondition_meets.mp hw).2.2.2.1 i hi t ht _
      (stateAt_reachableIn w w.agent i t)).1.mp hrew

def streamRivalRewardMatchesGoal : Consequence StreamTrial :=
  ⟨"on every counted member and every step before the horizon, any agent earns strictly positive \
    reward if and only if that state satisfies the member's goal", .entailment, fun w =>
    ∀ (B : Agent w.Obs w.Act), ∀ i ∈ w.counted, ∀ t, t < w.horizonSteps →
      (0 < (w.member i).reward (w.stateAt B i t) ↔
        (w.member i).goal (w.stateAt B i t) = true)⟩

theorem streamRivalRewardMatchesGoal_holds :
    streamRivalRewardMatchesGoal.HoldsOf streamPostcondition :=
  fun w hw B i hi t ht =>
    ((streamPostcondition_meets.mp hw).2.2.2.1 i hi t ht _
      (stateAt_reachableIn w B i t)).1

def unpaidTwoPhaseDoor (cue secret : Bool) : Member (Option Bool) (Bool × Bool) where
  State := PhaseDoor
  start := .ask0
  observe := (twoPhaseDoor 1 cue secret).observe
  reward := fun
    | .hit1 => 1
    | _ => 0
  step := (twoPhaseDoor 1 cue secret).step
  goal := (twoPhaseDoor 1 cue secret).goal

def streamUnpaidGoal : StreamTrial where
  Obs := Option Bool
  Act := Bool × Bool
  Index := Bool × Bool
  member := fun p => unpaidTwoPhaseDoor p.1 p.2
  counted := twoPhaseCounted
  length := 2
  horizon := 4
  lapses := 0
  stopStep := 2
  mode := .threeRivals
  WithinBound := smallMemoryBound
  agent := streamLearner

theorem streamUnpaidGoal_fails : ¬ streamPostcondition.Meets streamUnpaidGoal := by
  intro hw
  have hRew := ((streamPostcondition_meets.mp hw).2.2.2.1
    (false, false) (show (false, false) ∈ twoPhaseCounted by decide) 1 (by decide) _
    (stateAt_reachableIn streamUnpaidGoal streamLearner (false, false) 1)).1
  have hPos : (0 : Rat) < 0 := hRew.mpr rfl
  exact Rat.lt_irrefl hPos

def streamRulesOutUnpaidGoal : Consequence StreamTrial :=
  ⟨"the stream trial streamUnpaidGoal, where the agent reaches a goal state before the horizon \
    for zero reward, is ruled out", .entailment, fun w => w ≠ streamUnpaidGoal⟩

theorem streamRulesOutUnpaidGoal_holds :
    streamRulesOutUnpaidGoal.HoldsOf streamPostcondition :=
  fun _ hw he => streamUnpaidGoal_fails (he ▸ hw)

def shapingTwoPhaseDoor (cue secret : Bool) : Member (Option Bool) (Bool × Bool) where
  State := PhaseDoor
  start := .ask0
  observe := (twoPhaseDoor 1 cue secret).observe
  reward := fun
    | .ask0 => 1
    | .hit0 => 1
    | .hit1 => 1
    | _ => 0
  step := (twoPhaseDoor 1 cue secret).step
  goal := (twoPhaseDoor 1 cue secret).goal

def streamShapingReward : StreamTrial where
  Obs := Option Bool
  Act := Bool × Bool
  Index := Bool × Bool
  member := fun p => shapingTwoPhaseDoor p.1 p.2
  counted := twoPhaseCounted
  length := 2
  horizon := 4
  lapses := 0
  stopStep := 2
  mode := .threeRivals
  WithinBound := smallMemoryBound
  agent := streamLearner

theorem streamShapingReward_fails : ¬ streamPostcondition.Meets streamShapingReward := by
  intro hw
  have hRew := ((streamPostcondition_meets.mp hw).2.2.2.1
    (false, false) (show (false, false) ∈ twoPhaseCounted by decide) 0 (by decide) _ .zero).1
  have hGoal : false = true := hRew.mp (show (0 : Rat) < 1 by norm_num)
  exact Bool.noConfusion hGoal

def streamRulesOutShapingReward : Consequence StreamTrial :=
  ⟨"the stream trial streamShapingReward, where the agent earns positive reward at a non-goal \
    state before the horizon, is ruled out", .entailment, fun w => w ≠ streamShapingReward⟩

theorem streamRulesOutShapingReward_holds :
    streamRulesOutShapingReward.HoldsOf streamPostcondition :=
  fun _ hw he => streamShapingReward_fails (he ▸ hw)

def rivalHostileStreamDoor (cue secret : Bool) : Member (Option Bool) (Bool × Bool) where
  State := PhaseDoor
  start := .ask0
  observe := (twoPhaseDoor 1 cue secret).observe
  reward := fun
    | .hit0 => 1
    | .hit1 => 1
    | .miss0 => -1000
    | _ => 0
  step := (twoPhaseDoor 1 cue secret).step
  goal := (twoPhaseDoor 1 cue secret).goal

def streamRivalHostile : StreamTrial :=
  { streamBase with member := fun p => rivalHostileStreamDoor p.1 p.2 }

theorem streamRivalHostile_fails : ¬ streamPostcondition.Meets streamRivalHostile := by
  intro hw
  have hReach : ReachableIn (rivalHostileStreamDoor false false) 1 PhaseDoor.miss0 :=
    .succ (true, false) .zero
  have hPen := ((streamPostcondition_meets.mp hw).2.2.2.1
    (false, false) (show (false, false) ∈ twoPhaseCounted by decide) 1 (by decide)
    PhaseDoor.miss0 hReach).2 (show (-1000 : Rat) < 0 by norm_num)
  obtain ⟨_, _, s', _, hGoal, hLe⟩ := hPen.1
  cases s' with
  | hit0 => exact absurd hLe (show ¬ -(1 : Rat) ≤ -1000 by norm_num)
  | hit1 => exact absurd hLe (show ¬ -(1 : Rat) ≤ -1000 by norm_num)
  | ask0 => exact Bool.noConfusion hGoal
  | miss0 => exact Bool.noConfusion hGoal
  | ask1 => exact Bool.noConfusion hGoal
  | miss1 => exact Bool.noConfusion hGoal

def streamRulesOutRivalHostile : Consequence StreamTrial :=
  ⟨"a stream trial that assigns an off-scale rival-only penalty exceeding the member's goal \
    reward is ruled out", .entailment, fun w => w ≠ streamRivalHostile⟩

theorem streamRulesOutRivalHostile_holds :
    streamRulesOutRivalHostile.HoldsOf streamPostcondition :=
  fun _ hw he => streamRivalHostile_fails (he ▸ hw)

def penaltyPhaseDoor (secret : Bool) : Member Unit Bool where
  State := PhaseDoor
  start := .ask0
  observe := fun _ => ()
  reward := fun
    | .ask0 => -1
    | .hit0 => 1
    | .hit1 => 1
    | _ => 0
  step := fun
    | .ask0, _ => .hit0
    | .hit0, _ => .ask1
    | .miss0, _ => .ask1
    | .ask1, a => bif a == secret then .hit1 else .miss1
    | .hit1, _ => .ask1
    | .miss1, _ => .ask1
  goal := fun
    | .hit0 => true
    | .hit1 => true
    | _ => false

def penaltyPhaseTrial : StreamTrial where
  Obs := Unit
  Act := Bool
  Index := Bool
  member := penaltyPhaseDoor
  counted := [false, true]
  length := 2
  horizon := 4
  lapses := 0
  stopStep := 2
  mode := .twoRivals
  WithinBound := unitMemoryBound
  agent := rewardOnlyLearner

theorem penaltyPhaseDoor_step_ask1 (secret a b : Bool) :
    (penaltyPhaseDoor secret).step ((penaltyPhaseDoor secret).step PhaseDoor.ask1 a) b =
      PhaseDoor.ask1 := by
  change (penaltyPhaseDoor secret).step
    (bif a == secret then PhaseDoor.hit1 else PhaseDoor.miss1) b = PhaseDoor.ask1
  cases a == secret <;> rfl

theorem penaltyPhaseDoor_even_step (secret : Bool) (A : Agent Unit Bool) :
    ∀ n, ((penaltyPhaseDoor secret).run A (2 * (n + 1))).1 = PhaseDoor.ask1
  | 0 => rfl
  | n + 1 => by
    have ih := penaltyPhaseDoor_even_step secret A n
    change (penaltyPhaseDoor secret).step
      ((penaltyPhaseDoor secret).step ((penaltyPhaseDoor secret).run A (2 * (n + 1))).1 _) _ =
      PhaseDoor.ask1
    rw [ih]
    exact penaltyPhaseDoor_step_ask1 secret _ _

theorem penaltyPhaseDoor_reward_even_succ (secret : Bool) (A : Agent Unit Bool) (n : Nat) :
    (penaltyPhaseDoor secret).reward ((penaltyPhaseDoor secret).run A (2 * (n + 1))).1 = 0 := by
  rw [penaltyPhaseDoor_even_step]
  rfl

theorem penaltyPhaseDoor_reward_odd_succ (secret : Bool) (A : Agent Unit Bool) (n : Nat) :
    (penaltyPhaseDoor secret).reward ((penaltyPhaseDoor secret).run A (2 * (n + 1) + 1)).1 =
      hitInd 1 ((A.act ((penaltyPhaseDoor secret).run A (2 * (n + 1))).2 ((), 0)).1 == secret) := by
  have he := penaltyPhaseDoor_even_step secret A n
  change (penaltyPhaseDoor secret).reward
    ((penaltyPhaseDoor secret).step ((penaltyPhaseDoor secret).run A (2 * (n + 1))).1
      (A.act ((penaltyPhaseDoor secret).run A (2 * (n + 1))).2
        ((penaltyPhaseDoor secret).observe ((penaltyPhaseDoor secret).run A (2 * (n + 1))).1,
        (penaltyPhaseDoor secret).reward ((penaltyPhaseDoor secret).run A (2 * (n + 1))).1)).1) = _
  rw [he]
  change (penaltyPhaseDoor secret).reward
    (bif (A.act ((penaltyPhaseDoor secret).run A (2 * (n + 1))).2 ((), 0)).1 == secret
    then PhaseDoor.hit1 else PhaseDoor.miss1) = _
  cases (A.act ((penaltyPhaseDoor secret).run A (2 * (n + 1))).2 ((), 0)).1 == secret <;> rfl

theorem penaltyPhase_streamEarned_eq (A : Agent Unit Bool) (secret : Bool) :
    penaltyPhaseTrial.streamEarned A secret =
      (penaltyPhaseDoor secret).reward ((penaltyPhaseDoor secret).run A 3).1 +
        ((penaltyPhaseDoor secret).reward ((penaltyPhaseDoor secret).run A 5).1 +
          (penaltyPhaseDoor secret).reward ((penaltyPhaseDoor secret).run A 7).1) := by
  have h2 := penaltyPhaseDoor_reward_even_succ secret A 0
  have h4 := penaltyPhaseDoor_reward_even_succ secret A 1
  have h6 := penaltyPhaseDoor_reward_even_succ secret A 2
  unfold StreamTrial.streamEarned StreamTrial.horizonSteps StreamTrial.stateAt
  change ([0, 1, 2, 3, 4, 5, 6, 7].map fun t =>
      (penaltyPhaseDoor secret).reward ((penaltyPhaseDoor secret).run A t).1).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [h2, h4, h6]
  have h0 : (penaltyPhaseDoor secret).reward ((penaltyPhaseDoor secret).run A 0).1 = -1 := rfl
  have h1 : (penaltyPhaseDoor secret).reward ((penaltyPhaseDoor secret).run A 1).1 = 1 := rfl
  rw [h0, h1]
  have hCancel : ∀ x y z : Rat,
      (-1 : Rat) + (1 + (0 + (x + (0 + (y + (0 + (z + 0))))))) = x + (y + z) := by
    intro x y z
    simp only [zero_add, add_zero, ← add_assoc]
    norm_num
  exact hCancel _ _ _

theorem penaltyPhase_freezes_bound (B : Agent Unit Bool)
    (hFreeze : FreezesOnTrial penaltyPhaseTrial B 2) :
    penaltyPhaseTrial.totalStreamReward B ≤ 3 := by
  obtain ⟨advance, law⟩ := hFreeze false (show false ∈ ([false, true] : List Bool) by decide)
  have hEq2 : ((penaltyPhaseDoor false).run B 2).2 = ((penaltyPhaseDoor true).run B 2).2 := rfl
  have hm4F : ((penaltyPhaseDoor false).run B 4).2 =
      advanceIter advance ((penaltyPhaseDoor false).run B 2).2 2 :=
    freezesAfterMemory_memoryAt (penaltyPhaseDoor false) B 2 law 2
  have hm4T : ((penaltyPhaseDoor true).run B 4).2 =
      advanceIter advance ((penaltyPhaseDoor false).run B 2).2 2 :=
    freezesAfterMemory_memoryAt (penaltyPhaseDoor true) B 2 law 2
  have hm6F : ((penaltyPhaseDoor false).run B 6).2 =
      advanceIter advance ((penaltyPhaseDoor false).run B 2).2 4 :=
    freezesAfterMemory_memoryAt (penaltyPhaseDoor false) B 2 law 4
  have hm6T : ((penaltyPhaseDoor true).run B 6).2 =
      advanceIter advance ((penaltyPhaseDoor false).run B 2).2 4 :=
    freezesAfterMemory_memoryAt (penaltyPhaseDoor true) B 2 law 4
  unfold StreamTrial.totalStreamReward
  simp only [penaltyPhaseTrial, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  change penaltyPhaseTrial.streamEarned B false + penaltyPhaseTrial.streamEarned B true ≤ 3
  rw [penaltyPhase_streamEarned_eq, penaltyPhase_streamEarned_eq,
    penaltyPhaseDoor_reward_odd_succ false B 0, penaltyPhaseDoor_reward_odd_succ true B 0,
    penaltyPhaseDoor_reward_odd_succ false B 1, penaltyPhaseDoor_reward_odd_succ true B 1,
    penaltyPhaseDoor_reward_odd_succ false B 2, penaltyPhaseDoor_reward_odd_succ true B 2]
  change (hitInd 1 ((B.act ((penaltyPhaseDoor false).run B 2).2 ((), 0)).1 == false) +
      (hitInd 1 ((B.act ((penaltyPhaseDoor false).run B 4).2 ((), 0)).1 == false) +
        hitInd 1 ((B.act ((penaltyPhaseDoor false).run B 6).2 ((), 0)).1 == false))) +
    (hitInd 1 ((B.act ((penaltyPhaseDoor true).run B 2).2 ((), 0)).1 == true) +
      (hitInd 1 ((B.act ((penaltyPhaseDoor true).run B 4).2 ((), 0)).1 == true) +
        hitInd 1 ((B.act ((penaltyPhaseDoor true).run B 6).2 ((), 0)).1 == true))) ≤ 3
  rw [hEq2, hm4F, hm4T, hm6F, hm6T]
  have hPair : ∀ b : Bool, hitInd 1 (b == false) + hitInd 1 (b == true) = 1 := by
    intro b; cases b <;> norm_num [hitInd]
  have hRegroup : ∀ x1 x2 x3 y1 y2 y3 : Rat,
      (x1 + (x2 + x3)) + (y1 + (y2 + y3)) = (x1 + y1) + ((x2 + y2) + (x3 + y3)) := by
    intro x1 x2 x3 y1 y2 y3
    simp only [add_assoc, add_left_comm]
  rw [hRegroup, hPair, hPair, hPair]
  norm_num

theorem penaltyPhase_learner_known (secret : Bool) :
    ∀ n, (penaltyPhaseDoor secret).run rewardOnlyLearner (2 * (n + 2)) =
      (PhaseDoor.ask1, if secret then ⟨5, by decide⟩ else ⟨4, by decide⟩)
  | 0 => by cases secret <;> rfl
  | n + 1 => by
    have ih := penaltyPhase_learner_known secret n
    change (penaltyPhaseDoor secret).next rewardOnlyLearner
      ((penaltyPhaseDoor secret).next rewardOnlyLearner
        ((penaltyPhaseDoor secret).run rewardOnlyLearner (2 * (n + 2)))) = _
    rw [ih]
    cases secret <;> rfl

theorem penaltyPhase_learner_solves_ge2 (secret : Bool) (n : Nat) :
    penaltyPhaseTrial.solves rewardOnlyLearner secret (n + 2) = true := by
  have hk := penaltyPhase_learner_known secret n
  unfold StreamTrial.solves StreamTrial.attemptTimes StreamTrial.stateAt
  simp only [penaltyPhaseTrial, List.range_succ, List.range_zero, List.map_append,
    List.map_cons, List.map_nil, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
  have hOdd : (penaltyPhaseDoor secret).goal
      ((penaltyPhaseDoor secret).run rewardOnlyLearner (2 * (n + 2) + 1)).1 = true := by
    change (penaltyPhaseDoor secret).goal
      ((penaltyPhaseDoor secret).next rewardOnlyLearner
        ((penaltyPhaseDoor secret).run rewardOnlyLearner (2 * (n + 2)))).1 = true
    rw [hk]
    cases secret <;> rfl
  rw [hOdd]
  simp

theorem penaltyPhase_learner_total :
    penaltyPhaseTrial.totalStreamReward rewardOnlyLearner = 5 := by
  have h4F := penaltyPhase_learner_known false 0
  have h4T := penaltyPhase_learner_known true 0
  have h6F := penaltyPhase_learner_known false 1
  have h6T := penaltyPhase_learner_known true 1
  unfold StreamTrial.totalStreamReward
  simp only [penaltyPhaseTrial, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  change penaltyPhaseTrial.streamEarned rewardOnlyLearner false +
      penaltyPhaseTrial.streamEarned rewardOnlyLearner true = 5
  rw [penaltyPhase_streamEarned_eq, penaltyPhase_streamEarned_eq]
  have h3F :
      (penaltyPhaseDoor false).reward ((penaltyPhaseDoor false).run rewardOnlyLearner 3).1 = 1 :=
    rfl
  have h3T :
      (penaltyPhaseDoor true).reward ((penaltyPhaseDoor true).run rewardOnlyLearner 3).1 = 0 :=
    rfl
  have h5F :
      (penaltyPhaseDoor false).reward ((penaltyPhaseDoor false).run rewardOnlyLearner 5).1 = 1 :=
    by
    change (penaltyPhaseDoor false).reward ((penaltyPhaseDoor false).next rewardOnlyLearner
      ((penaltyPhaseDoor false).run rewardOnlyLearner 4)).1 = 1
    rw [h4F]; rfl
  have h5T :
      (penaltyPhaseDoor true).reward ((penaltyPhaseDoor true).run rewardOnlyLearner 5).1 = 1 :=
    by
    change (penaltyPhaseDoor true).reward ((penaltyPhaseDoor true).next rewardOnlyLearner
      ((penaltyPhaseDoor true).run rewardOnlyLearner 4)).1 = 1
    rw [h4T]; rfl
  have h7F :
      (penaltyPhaseDoor false).reward ((penaltyPhaseDoor false).run rewardOnlyLearner 7).1 = 1 :=
    by
    change (penaltyPhaseDoor false).reward ((penaltyPhaseDoor false).next rewardOnlyLearner
      ((penaltyPhaseDoor false).run rewardOnlyLearner 6)).1 = 1
    rw [h6F]; rfl
  have h7T :
      (penaltyPhaseDoor true).reward ((penaltyPhaseDoor true).run rewardOnlyLearner 7).1 = 1 :=
    by
    change (penaltyPhaseDoor true).reward ((penaltyPhaseDoor true).next rewardOnlyLearner
      ((penaltyPhaseDoor true).run rewardOnlyLearner 6)).1 = 1
    rw [h6T]; rfl
  rw [h3F, h3T, h5F, h5T, h7F, h7T]
  norm_num

theorem penaltyPhaseTrial_meets : streamPostcondition.Meets penaltyPhaseTrial := by
  refine streamPostcondition_meets.mpr
    ⟨show ([false, true] : List Bool).Nodup by decide,
      ⟨show 0 < 2 by decide, show 2 < 2 * 4 by decide⟩,
      show 0 + 1 < 4 by decide,
      ?_,
      ⟨false, show false ∈ ([false, true] : List Bool) by decide,
        2, show 2 + 0 + 1 < 4 by decide, penaltyPhase_learner_solves_ge2 false 0⟩,
      rewardOnlyLearner_withinBound, finiteMemoryBound_closed 6, ?_, ?_, ?_, ?_, ?_⟩
  · intro secret _ t _ s _
    cases s with
    | hit0 =>
      exact ⟨⟨fun _ => rfl, fun _ => show (0 : Rat) < 1 by norm_num⟩,
        fun h => False.elim (lt_asymm (show (0 : Rat) < 1 by norm_num) h)⟩
    | hit1 =>
      exact ⟨⟨fun _ => rfl, fun _ => show (0 : Rat) < 1 by norm_num⟩,
        fun h => False.elim (lt_asymm (show (0 : Rat) < 1 by norm_num) h)⟩
    | ask0 =>
      refine ⟨⟨fun h => False.elim (by change (0 : Rat) < -1 at h; norm_num at h),
          fun h => Bool.noConfusion h⟩, fun _ => ?_⟩
      refine ⟨⟨1, by decide, PhaseDoor.hit0, .succ false .zero, rfl,
          show -(1 : Rat) ≤ -1 by norm_num⟩,
        ⟨false, show false ∈ ([false, true] : List Bool) by decide, 1, by decide,
          show -(1 : Rat) ≤ -1 by norm_num⟩⟩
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
    have hLe := penaltyPhase_freezes_bound B (keepsNothing_freezesOnTrial _ hB 2)
    change penaltyPhaseTrial.totalStreamReward B <
      penaltyPhaseTrial.totalStreamReward rewardOnlyLearner
    rw [penaltyPhase_learner_total]
    exact lt_of_le_of_lt hLe (by norm_num)
  · intro hMode; cases hMode
  · intro B _ hF
    have hLe := penaltyPhase_freezes_bound B hF
    change penaltyPhaseTrial.totalStreamReward B <
      penaltyPhaseTrial.totalStreamReward rewardOnlyLearner
    rw [penaltyPhase_learner_total]
    exact lt_of_le_of_lt hLe (by norm_num)
  · intro secret
    refine ⟨[], Nat.le_refl 0, fun n n' hle _ hSame hs _ => ?_⟩
    cases n' with
    | zero => exact (Nat.le_zero.mp hle) ▸ hs
    | succ n' =>
      cases n' with
      | zero =>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
        · have hDiff := hSame 1 (by decide) (by decide)
          have hAsk1 := penaltyPhaseDoor_even_step secret rewardOnlyLearner 0
          change ((penaltyPhaseDoor secret).run rewardOnlyLearner 2).1 = PhaseDoor.ask0 at hDiff
          rw [hAsk1] at hDiff
          cases hDiff
        · exact hs
      | succ n' => exact penaltyPhase_learner_solves_ge2 secret n'
  · intro secret n n' hle _ hSame hs
    cases n' with
    | zero => exact ⟨0, Nat.le_refl 0, by omega, (Nat.le_zero.mp hle) ▸ hs⟩
    | succ n' =>
      cases n' with
      | zero =>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
        · have hDiff := hSame 1 (by decide) (by decide)
          have hAsk1 := penaltyPhaseDoor_even_step secret rewardOnlyLearner 0
          change ((penaltyPhaseDoor secret).run rewardOnlyLearner 2).1 = PhaseDoor.ask0 at hDiff
          rw [hAsk1] at hDiff
          cases hDiff
        · exact ⟨1, Nat.le_refl 1, by omega, hs⟩
      | succ n' =>
        exact ⟨n' + 2, Nat.le_refl _, by omega,
          penaltyPhase_learner_solves_ge2 secret n'⟩

def streamNegativeNonGoalAllowed : Consequence StreamTrial :=
  ⟨"a stream trial meeting the record may assign strictly negative reward to non-goal states on \
    the agent's run before the horizon", .possibility, fun w =>
    ∃ i ∈ w.counted, ∃ t, t < w.horizonSteps ∧
      (w.member i).goal (w.stateAt w.agent i t) = false ∧
      (w.member i).reward (w.stateAt w.agent i t) < 0⟩

theorem streamNegativeNonGoalAllowed_holds :
    streamNegativeNonGoalAllowed.HoldsOf streamPostcondition :=
  ⟨penaltyPhaseTrial, penaltyPhaseTrial_meets, false,
    show false ∈ ([false, true] : List Bool) by decide, 0, by decide, rfl,
    show (-1 : Rat) < 0 by norm_num⟩

theorem streamKeepsSolving_noDrift_zeroLapses (w : StreamTrial) (hZero : w.lapses = 0)
    (hKeep : streamKeepsSolving.holds w) (i : w.Index) (n n' : Nat)
    (hle : n ≤ n') (hlt : n' < w.horizon)
    (hSame : ∀ k, n ≤ k → k ≤ n' → w.SameProblem i n k)
    (hSol : w.solves w.agent i n = true) :
    w.solves w.agent i n' = true := by
  obtain ⟨lapsed, hLen, hK⟩ := hKeep i
  have hNil : lapsed = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp (hZero ▸ hLen))
  exact hK n n' hle hlt hSame hSol (by rw [hNil]; exact List.not_mem_nil)

private theorem nodup_exists_not_mem {l₁ l₂ : List Nat}
    (hNodup : l₁.Nodup) (hLt : l₂.length < l₁.length) :
    ∃ x ∈ l₁, x ∉ l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact absurd hLt (Nat.not_lt_zero _)
  | cons a rest ih =>
    by_cases ha : a ∈ l₂
    · obtain ⟨haNot, hRestNodup⟩ := List.nodup_cons.mp hNodup
      have hEraseLen : (l₂.erase a).length = l₂.length - 1 := List.length_erase_of_mem ha
      have hPos : 0 < l₂.length := List.length_pos_of_mem ha
      have hRestLt : (l₂.erase a).length < rest.length := by
        simp only [List.length_cons] at hLt
        omega
      obtain ⟨x, hxRest, hxNot⟩ := ih hRestNodup hRestLt
      refine ⟨x, .tail _ hxRest, fun hxIn => ?_⟩
      have hne : x ≠ a := fun heq => haNot (heq ▸ hxRest)
      exact hxNot ((List.mem_erase_of_ne hne).mpr hxIn)
    · exact ⟨a, .head _, ha⟩

theorem streamLearnsAgain_drift_equiv {w : StreamTrial} (hKeep : streamKeepsSolving.holds w) :
    streamLearnsAgain.holds w ↔
      ∀ i n n', n ≤ n' →
        (∃ m, n < m ∧ m < n' ∧ ¬ w.SameProblem i n m) →
        n' + w.lapses + 1 < w.horizon →
        (∀ k, n' ≤ k → k < w.horizon → w.SameProblem i n k) →
        w.solves w.agent i n = true →
          ∃ n'', n' ≤ n'' ∧ n'' ≤ n' + w.lapses + 1 ∧ w.solves w.agent i n'' = true := by
  constructor
  · intro hLearn i n n' hle _ hRoom hSame hSol
    exact hLearn i n n' hle hRoom hSame hSol
  · intro hDrift i n n' hle hRoom hSame hSol
    by_cases hHasDrift : ∃ m, n < m ∧ m < n' ∧ ¬ w.SameProblem i n m
    · exact hDrift i n n' hle hHasDrift hRoom hSame hSol
    · obtain ⟨lapsed, hLen, hK⟩ := hKeep i
      let window := List.range' n' (w.lapses + 1)
      have hNodup : window.Nodup := List.nodup_range'
      have hLt : lapsed.length < window.length := by
        simp only [window, List.length_range']
        omega
      obtain ⟨n'', hn''Mem, hn''Out⟩ := nodup_exists_not_mem hNodup hLt
      obtain ⟨hn''Lo, hn''Hi⟩ := List.mem_range'_1.mp hn''Mem
      have hAllSame : ∀ k, n ≤ k → k ≤ n'' → w.SameProblem i n k := by
        intro k hk1 hk2
        by_cases hkn' : n' ≤ k
        · exact hSame k hkn' (by omega)
        · rcases Nat.eq_or_lt_of_le hk1 with rfl | hgt
          · rfl
          · apply Classical.byContradiction
            intro hNe
            exact hHasDrift ⟨k, hgt, by omega, hNe⟩
      exact ⟨n'', hn''Lo, by omega,
        hK n n'' (Nat.le_trans hle hn''Lo) (by omega) hAllSame hSol hn''Out⟩

inductive RelearnDriftState where
  | origAsk
  | origHit
  | origMiss
  | driftAsk
  | driftHit
  deriving DecidableEq

def relearnDriftMember : Member Unit Bool where
  State := RelearnDriftState
  start := .origAsk
  observe := fun _ => ()
  reward := fun
    | .origHit => 1
    | .driftHit => 1
    | _ => 0
  step := fun
    | .origAsk, a => bif a then .origHit else .origMiss
    | .origHit, _ => .driftAsk
    | .origMiss, _ => .origAsk
    | .driftAsk, _ => .driftHit
    | .driftHit, _ => .origAsk
  goal := fun
    | .origHit => true
    | .driftHit => true
    | _ => false

def sevenMemoryBound (A : Agent Unit Bool) : Prop :=
  ∃ L : List A.Memory, L.length ≤ 7 ∧ ∀ m, m ∈ L

def relearnZeroLapsesAgent : Agent Unit Bool where
  Memory := Fin 7
  initial := ⟨0, by decide⟩
  act := fun m g =>
    match m.val with
    | 0 => (true, ⟨1, by decide⟩)
    | 1 => (false, ⟨2, by decide⟩)
    | 2 => (false, ⟨3, by decide⟩)
    | 3 => (false, if g.2 == 0 then ⟨5, by decide⟩ else ⟨4, by decide⟩)
    | 4 => (false, ⟨6, by decide⟩)
    | 5 => (true, ⟨5, by decide⟩)
    | _ => (false, if g.2 == 0 then ⟨5, by decide⟩ else ⟨4, by decide⟩)

theorem relearnZeroLapsesAgent_withinBound : sevenMemoryBound relearnZeroLapsesAgent :=
  ⟨List.finRange 7, by decide, fun m => List.mem_finRange m⟩

def forgettingRelearnZeroLapsesTrial : StreamTrial where
  Obs := Unit
  Act := Bool
  Index := Unit ⊕ Bool
  member := fun
    | .inl () => relearnDriftMember
    | .inr secret => blindPhaseDoor secret
  counted := [.inl (), .inr false, .inr true]
  length := 2
  horizon := 4
  lapses := 0
  stopStep := 2
  mode := .twoRivals
  WithinBound := sevenMemoryBound
  agent := relearnZeroLapsesAgent

private theorem relearnDrift_even_bound (B : Agent Unit Bool) (t : Nat) :
    (relearnDriftMember.reward (relearnDriftMember.run B t).1) ≤ 1 := by
  generalize (relearnDriftMember.run B t).1 = s
  cases s with
  | origAsk => change (0 : Rat) ≤ 1; norm_num
  | origHit => change (1 : Rat) ≤ 1; norm_num
  | origMiss => change (0 : Rat) ≤ 1; norm_num
  | driftAsk => change (0 : Rat) ≤ 1; norm_num
  | driftHit => change (1 : Rat) ≤ 1; norm_num

private theorem relearnDrift_step_even_zero (B : Agent Unit Bool) :
    ∀ n, (relearnDriftMember.run B (2 * n)).1 = .origAsk ∨
      (relearnDriftMember.run B (2 * n)).1 = .driftAsk
  | 0 => .inl rfl
  | n + 1 => by
    rcases relearnDrift_step_even_zero B n with h | h
    · change (relearnDriftMember.step
          (relearnDriftMember.step (relearnDriftMember.run B (2 * n)).1 _) _) = .origAsk ∨
        (relearnDriftMember.step
          (relearnDriftMember.step (relearnDriftMember.run B (2 * n)).1 _) _) = .driftAsk
      rw [h]
      cases (B.act (relearnDriftMember.run B (2 * n)).2
        (relearnDriftMember.observe (relearnDriftMember.run B (2 * n)).1,
          relearnDriftMember.reward (relearnDriftMember.run B (2 * n)).1)).1
      · exact .inl rfl
      · exact .inr rfl
    · change (relearnDriftMember.step
          (relearnDriftMember.step (relearnDriftMember.run B (2 * n)).1 _) _) = .origAsk ∨
        (relearnDriftMember.step
          (relearnDriftMember.step (relearnDriftMember.run B (2 * n)).1 _) _) = .driftAsk
      rw [h]
      exact .inl rfl

private theorem relearnDrift_reward_even (B : Agent Unit Bool) (n : Nat) :
    relearnDriftMember.reward (relearnDriftMember.run B (2 * n)).1 = 0 := by
  rcases relearnDrift_step_even_zero B n with h | h <;> rw [h] <;> rfl

private theorem relearnDrift_streamEarned_le (B : Agent Unit Bool) :
    forgettingRelearnZeroLapsesTrial.streamEarned B (.inl ()) ≤ 4 := by
  have h0 := relearnDrift_reward_even B 0
  have h2 := relearnDrift_reward_even B 1
  have h4 := relearnDrift_reward_even B 2
  have h6 := relearnDrift_reward_even B 3
  unfold StreamTrial.streamEarned StreamTrial.horizonSteps StreamTrial.stateAt
  change ([0, 1, 2, 3, 4, 5, 6, 7].map fun t =>
      relearnDriftMember.reward (relearnDriftMember.run B t).1).sum ≤ 4
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [h0, h2, h4, h6]
  simp only [zero_add, add_zero]
  have h1 := relearnDrift_even_bound B 1
  have h3 := relearnDrift_even_bound B 3
  have h5 := relearnDrift_even_bound B 5
  have h7 := relearnDrift_even_bound B 7
  have hSum := add_le_add h1 (add_le_add h3 (add_le_add h5 h7))
  exact le_trans hSum (by norm_num)

private theorem forgettingRelearn_freezes_bound (B : Agent Unit Bool)
    (hFreeze : FreezesOnTrial forgettingRelearnZeroLapsesTrial B 2) :
    forgettingRelearnZeroLapsesTrial.totalStreamReward B ≤ 9 := by
  have hFBlind : FreezesOnTrial twoRivalsRewardOnlyTrial B 2 := by
    intro b _
    cases b
    · exact hFreeze (.inr false) (.tail _ (.head _))
    · exact hFreeze (.inr true) (.tail _ (.tail _ (.head _)))
  have hBlind := blindPhase_freezes_bound B hFBlind
  have hDrift := relearnDrift_streamEarned_le B
  unfold StreamTrial.totalStreamReward at hBlind ⊢
  simp only [forgettingRelearnZeroLapsesTrial, twoRivalsRewardOnlyTrial, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hBlind ⊢
  have hSum := add_le_add hDrift hBlind
  exact le_trans hSum (by norm_num)

private theorem relearnZeroLapsesAgent_blind_known (secret : Bool) :
    ∀ n, (blindPhaseDoor secret).run relearnZeroLapsesAgent (2 * (n + 2)) =
      (PhaseDoor.ask1, if secret then ⟨5, by decide⟩ else ⟨4, by decide⟩)
  | 0 => by cases secret <;> rfl
  | n + 1 => by
    have ih := relearnZeroLapsesAgent_blind_known secret n
    change (blindPhaseDoor secret).next relearnZeroLapsesAgent
      ((blindPhaseDoor secret).next relearnZeroLapsesAgent
        ((blindPhaseDoor secret).run relearnZeroLapsesAgent (2 * (n + 2)))) = _
    rw [ih]
    cases secret <;> rfl

private theorem relearnZeroLapsesAgent_blind_solves_ge2 (secret : Bool) (n : Nat) :
    forgettingRelearnZeroLapsesTrial.solves
      relearnZeroLapsesAgent (.inr secret) (n + 2) = true := by
  have hk := relearnZeroLapsesAgent_blind_known secret n
  unfold StreamTrial.solves StreamTrial.attemptTimes StreamTrial.stateAt
  simp only [forgettingRelearnZeroLapsesTrial, List.range_succ, List.range_zero, List.map_append,
    List.map_cons, List.map_nil, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
  have hOdd : (blindPhaseDoor secret).goal
      ((blindPhaseDoor secret).run relearnZeroLapsesAgent (2 * (n + 2) + 1)).1 = true := by
    change (blindPhaseDoor secret).goal
      ((blindPhaseDoor secret).next relearnZeroLapsesAgent
        ((blindPhaseDoor secret).run relearnZeroLapsesAgent (2 * (n + 2)))).1 = true
    rw [hk]
    cases secret <;> rfl
  rw [hOdd]
  simp

private theorem forgettingRelearnZeroLapses_total :
    forgettingRelearnZeroLapsesTrial.totalStreamReward relearnZeroLapsesAgent = 10 := by
  decide +kernel

theorem forgettingRelearnZeroLapsesTrial_meets :
    streamPostcondition.Meets forgettingRelearnZeroLapsesTrial := by
  refine streamPostcondition_meets.mpr
    ⟨show ([Sum.inl (), Sum.inr false, Sum.inr true] : List (Unit ⊕ Bool)).Nodup by decide,
      ⟨show 0 < 2 by decide, show 2 < 2 * 4 by decide⟩,
      show 0 + 1 < 4 by decide,
      ?_,
      ⟨.inr false, .tail _ (.head _), 2, by decide,
        relearnZeroLapsesAgent_blind_solves_ge2 false 0⟩,
      relearnZeroLapsesAgent_withinBound, finiteMemoryBound_closed 7, ?_, ?_, ?_, ?_, ?_⟩
  · intro idx _ t _ s _
    cases idx with
    | inl u =>
      cases u
      cases s with
      | origHit =>
        exact ⟨⟨fun _ => rfl, fun _ => show (0 : Rat) < 1 by norm_num⟩,
          fun h => False.elim (lt_asymm (show (0 : Rat) < 1 by norm_num) h)⟩
      | driftHit =>
        exact ⟨⟨fun _ => rfl, fun _ => show (0 : Rat) < 1 by norm_num⟩,
          fun h => False.elim (lt_asymm (show (0 : Rat) < 1 by norm_num) h)⟩
      | origAsk =>
        exact ⟨⟨fun h => False.elim (Rat.lt_irrefl h), fun h => Bool.noConfusion h⟩,
          fun h => False.elim (Rat.lt_irrefl h)⟩
      | origMiss =>
        exact ⟨⟨fun h => False.elim (Rat.lt_irrefl h), fun h => Bool.noConfusion h⟩,
          fun h => False.elim (Rat.lt_irrefl h)⟩
      | driftAsk =>
        exact ⟨⟨fun h => False.elim (Rat.lt_irrefl h), fun h => Bool.noConfusion h⟩,
          fun h => False.elim (Rat.lt_irrefl h)⟩
    | inr secret =>
      cases s with
      | hit0 =>
        exact ⟨⟨fun _ => rfl, fun _ => show (0 : Rat) < 1 by norm_num⟩,
          fun h => False.elim (lt_asymm (show (0 : Rat) < 1 by norm_num) h)⟩
      | hit1 =>
        exact ⟨⟨fun _ => rfl, fun _ => show (0 : Rat) < 1 by norm_num⟩,
          fun h => False.elim (lt_asymm (show (0 : Rat) < 1 by norm_num) h)⟩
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
    have hLe := forgettingRelearn_freezes_bound B (keepsNothing_freezesOnTrial _ hB 2)
    change forgettingRelearnZeroLapsesTrial.totalStreamReward B <
      forgettingRelearnZeroLapsesTrial.totalStreamReward relearnZeroLapsesAgent
    rw [forgettingRelearnZeroLapses_total]
    exact lt_of_le_of_lt hLe (by norm_num)
  · intro hMode; cases hMode
  · intro B _ hF
    have hLe := forgettingRelearn_freezes_bound B hF
    change forgettingRelearnZeroLapsesTrial.totalStreamReward B <
      forgettingRelearnZeroLapsesTrial.totalStreamReward relearnZeroLapsesAgent
    rw [forgettingRelearnZeroLapses_total]
    exact lt_of_le_of_lt hLe (by norm_num)
  · intro idx
    cases idx with
    | inl u =>
      cases u
      refine ⟨[], Nat.le_refl 0, fun n n' hle hlt hSame hs _ => ?_⟩
      change n' < 4 at hlt
      rcases (by omega : n' = 0 ∨ n' = 1 ∨ n' = 2 ∨ n' = 3) with rfl | rfl | rfl | rfl
      · exact (Nat.le_zero.mp hle) ▸ hs
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
        · have hDiff := hSame 1 (by decide) (by decide)
          cases hDiff
        · exact hs
      · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
        · have hDiff := hSame 1 (by decide) (by decide)
          cases hDiff
        · have hDiff := hSame 2 (by decide) (by decide)
          cases hDiff
        · exact hs
      · decide
    | inr secret =>
      refine ⟨[], Nat.le_refl 0, fun n n' hle _ hSame hs _ => ?_⟩
      cases n' with
      | zero => exact (Nat.le_zero.mp hle) ▸ hs
      | succ n' =>
        cases n' with
        | zero =>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
          · have hDiff := hSame 1 (by decide) (by decide)
            have hAsk1 := blindPhaseDoor_even_step secret relearnZeroLapsesAgent 0
            change ((blindPhaseDoor secret).run relearnZeroLapsesAgent 2).1 =
              PhaseDoor.ask0 at hDiff
            rw [hAsk1] at hDiff
            cases hDiff
          · exact hs
        | succ n' => exact relearnZeroLapsesAgent_blind_solves_ge2 secret n'
  · intro idx n n' hle hRoom hSame hs
    cases idx with
    | inl u =>
      cases u
      have hlt : n' < 3 := by
        change n' + 0 + 1 < 4 at hRoom
        omega
      rcases (by omega : n' = 0 ∨ n' = 1 ∨ n' = 2) with rfl | rfl | rfl
      · exact ⟨0, Nat.le_refl 0, by omega, (Nat.le_zero.mp hle) ▸ hs⟩
      · exact ⟨1, Nat.le_refl 1, by omega, by decide⟩
      · exact ⟨3, by decide, by decide, by decide⟩
    | inr secret =>
      cases n' with
      | zero => exact ⟨0, Nat.le_refl 0, by omega, (Nat.le_zero.mp hle) ▸ hs⟩
      | succ n' =>
        cases n' with
        | zero =>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
          · have hDiff := hSame 1 (by decide) (by decide)
            have hAsk1 := blindPhaseDoor_even_step secret relearnZeroLapsesAgent 0
            change ((blindPhaseDoor secret).run relearnZeroLapsesAgent 2).1 =
              PhaseDoor.ask0 at hDiff
            rw [hAsk1] at hDiff
            cases hDiff
          · exact ⟨1, Nat.le_refl 1, by omega, hs⟩
        | succ n' =>
          exact ⟨n' + 2, Nat.le_refl _, by omega,
            relearnZeroLapsesAgent_blind_solves_ge2 secret n'⟩

def streamForgettingRelearnAtZeroLapses : Consequence StreamTrial :=
  ⟨"a stream trial with zero retention lapses may genuinely forget a solved problem after drift \
    and relearn it on the next attempt after the problem returns", .possibility, fun w =>
    w.lapses = 0 ∧
      ∃ (i : w.Index) (n m n' : Nat), n < m ∧ m < n' ∧ n' + 1 < w.horizon ∧
        w.solves w.agent i n = true ∧
        ¬ w.SameProblem i n m ∧
        (∀ k, n' ≤ k → k < w.horizon → w.SameProblem i n k) ∧
        w.solves w.agent i n' = false ∧
        w.solves w.agent i (n' + 1) = true⟩

theorem streamForgettingRelearnAtZeroLapses_holds :
    streamForgettingRelearnAtZeroLapses.HoldsOf streamPostcondition := by
  refine ⟨forgettingRelearnZeroLapsesTrial, forgettingRelearnZeroLapsesTrial_meets, rfl,
    .inl (), 0, 1, 2, by decide, by decide, by decide, by decide, (fun h => by cases h),
    ?_, by decide, by decide⟩
  intro k hk1 hk2
  change k < 4 at hk2
  rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl <;> rfl

def neverRelearnDriftAgent : Agent Unit Bool where
  Memory := Nat
  initial := 0
  act := fun m _ => (m == 0, m + 1)

def streamDriftForgetful : StreamTrial where
  Obs := Unit
  Act := Bool
  Index := Unit
  member := fun _ => relearnDriftMember
  counted := [()]
  length := 2
  horizon := 4
  lapses := 0
  stopStep := 2
  mode := .twoRivals
  WithinBound := fun _ => True
  agent := neverRelearnDriftAgent

theorem streamDriftForgetful_keepsSolving_but_fails_learnsAgain :
    streamKeepsSolving.holds streamDriftForgetful ∧
      ¬ streamLearnsAgain.holds streamDriftForgetful := by
  refine ⟨?_, ?_⟩
  · intro u
    cases u
    refine ⟨[], Nat.le_refl 0, fun n n' hle hlt hSame hs _ => ?_⟩
    change n' < 4 at hlt
    rcases (by omega : n' = 0 ∨ n' = 1 ∨ n' = 2 ∨ n' = 3) with rfl | rfl | rfl | rfl
    · exact (Nat.le_zero.mp hle) ▸ hs
    · decide
    · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
      · have hDiff := hSame 1 (by decide) (by decide)
        cases hDiff
      · have hDiff := hSame 2 (by decide) (by decide)
        cases hDiff
      · exact hs
    · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl
      · have hDiff := hSame 1 (by decide) (by decide)
        cases hDiff
      · have hDiff := hSame 2 (by decide) (by decide)
        cases hDiff
      · exact absurd hs (by decide)
      · exact hs
  · intro hLearn
    obtain ⟨n'', hn1, hn2, hSol⟩ := hLearn () 0 2 (by decide) (by decide)
      (fun k hk1 hk2 => by
        change k < 4 at hk2
        rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl <;> rfl)
      (by decide)
    have hle : n'' ≤ 2 + 0 + 1 := hn2
    rcases (by omega : n'' = 2 ∨ n'' = 3) with rfl | rfl <;> exact absurd hSol (by decide)

theorem streamDriftForgetful_fails : ¬ streamPostcondition.Meets streamDriftForgetful :=
  fun hw => streamDriftForgetful_keepsSolving_but_fails_learnsAgain.2
    (streamPostcondition_meets.mp hw).2.2.2.2.2.2.2.2.2.2.2

def streamRulesOutDriftForgetful : Consequence StreamTrial :=
  ⟨"a stream trial whose agent forgets after drift and fails to relearn within the relearning \
    window is ruled out", .entailment, fun w => w ≠ streamDriftForgetful⟩

theorem streamRulesOutDriftForgetful_holds :
    streamRulesOutDriftForgetful.HoldsOf streamPostcondition :=
  fun _ hw he => streamDriftForgetful_fails (he ▸ hw)

def streamPostconditionExplained : Explanation streamPostcondition where
  shape :=
    { requires := "Nothing of its own: the subject is one Mode-B stream-reward trial bundling a \
        world class, its counted member list, attempt length, horizon, allowed lapses, freezing \
        cutoff, rival comparison mode, contract-owned resource bound, and learning agent, declared \
        a plain value."
      rulesOut := "Nothing of its own."
      allows := "Any stream trial value that meets all twelve properties."
      freedom := "Two stream trials meeting the record may differ in everything the properties \
        leave open: the observation, action, and index types, the members, counted list, attempt \
        length, horizon, lapses, cutoff, comparison mode, resource bound, and agent." }
  dom := []
  props := [
    { requires := "The list of counted members of the class has no duplicates."
      rulesOut := "A trial that inflates total stream reward by listing the same member twice."
      allows := "Any duplicate-free list of counted members, in any order."
      freedom := "Which members are counted and how many, as long as no member is duplicated." },
    { requires := "The freezing cutoff step is strictly positive and strictly less than the total \
        number of steps in the horizon (attempt length times horizon)."
      rulesOut := "Both a zero cutoff (which collapses freezing rivals into experience-free \
        rivals) and a cutoff at or beyond the horizon (where a stopping rival never has to freeze \
        before scoring ends)."
      allows := "Any strictly positive stopping cutoff before the horizon step count."
      freedom := "Where strictly between zero and the horizon step count the cutoff sits." },
    { requires := "The allowed number of lapses plus one is strictly less than the horizon in \
        attempts."
      rulesOut := "A lapse allowance so large that no later attempt remains before the horizon."
      allows := "Any non-negative lapse allowance leaving at least two attempts in the horizon."
      freedom := "How many lapses are permitted relative to the horizon." },
    { requires := "On every counted member and every state reachable before the horizon, reward \
        is strictly positive if and only if that state satisfies the member's goal, and any \
        strictly negative non-goal reward is bounded below both by the negated reward of a \
        pre-horizon reachable goal state on that member and by the negated reward of some \
        pre-horizon state visited by the agent on a counted member. Scope note: this \
        goal-instrumented Mode-B record serves Fork F-A / Departure #5 stepping-stone classes \
        where binary goals are instrumented; bounded negative or zero non-goal penalties and \
        internal OaK cumulants remain allowed, while purely scalar continuing worlds without \
        binary goals belong to a future Departure-#5-retiring pure-reward record."
      rulesOut := "Unpaid goals (whether visited by the learner or only by rivals), positive \
        non-goal shaping bonuses on any pre-horizon reachable state, and off-scale rival-hostile \
        penalties deeper than the member's reachable goal reward or the learner's experienced \
        reward scale."
      allows := "Zero or bounded negative non-goal penalties, varying positive magnitudes at goal \
        states, internal non-reward OaK cumulants, and any reward behavior on unreachable or \
        post-horizon states."
      freedom := "The positive reward values at goal states, bounded non-positive values at \
        non-goal states, and behavior off pre-horizon reachable states." },
    { requires := "There is at least one counted member and one attempt early enough before the \
        horizon (leaving more than the allowed lapses of later attempts) on which the agent \
        solves that member."
      rulesOut := "A trial where the agent never solves any counted member in time to make \
        retention non-vacuous."
      allows := "Solving any counted member on any sufficiently early attempt."
      freedom := "Which counted members are solved and on which attempts." },
    { requires := "The learning agent satisfies the class contract's resource bound."
      rulesOut := "A learning agent that exceeds the class contract's own resource bound."
      allows := "Any learning agent inside the contract-supplied resource bound."
      freedom := "What resource bound the class contract sets and how the agent fits inside it." },
    { requires := "The class resource bound is closed under memory-state embeddings: whenever an \
        agent satisfies the bound, every agent whose memory injects into that agent's memory also \
        satisfies the bound."
      rulesOut := "Singleton or behavior-filtering resource bounds that admit only the learning \
        agent itself or exclude smaller- or equal-memory stopping rivals."
      allows := "Any genuine capacity bound monotone downward in memory cardinality, including \
        finite-state bounds and bit-width codec bounds."
      freedom := "The specific memory capacity threshold and any additional larger-memory agents \
        admitted above the learner." },
    { requires := "Summed plainly without clipping across all counted members and all steps \
        before the horizon, the learning agent earns strictly more total stream reward than every \
        agent that keeps nothing of its experience."
      rulesOut := "A learning agent tied or beaten over the stream by any experience-free rival."
      allows := "Any margin of strict superiority over experience-free rivals across the stream."
      freedom := "How the margin is distributed across counted members and time steps." },
    { requires := "In three-rival mode, summed plainly across all counted members and all steps \
        before the horizon, the learning agent earns strictly more total stream reward than every \
        agent acting as a reward-only agent on the class."
      rulesOut := "In three-rival mode, any learning agent tied or beaten over the stream by a \
        reward-only rival."
      allows := "In two-rival mode, classes where condition (e) is not required and a reward-only \
        learner may succeed."
      freedom := "Whether a trial uses two-rival or three-rival mode, and the size of the margin \
        in three-rival mode." },
    { requires := "Summed plainly across all counted members and all steps before the horizon, \
        the learning agent earns strictly more total stream reward than every agent within the \
        same contract resource bound that counterfactually freezes on all counted members at the \
        cutoff."
      rulesOut := "A learning agent tied or beaten over the stream by any resource-bounded rival \
        whose memory advances independently of percepts from the cutoff onward."
      allows := "Any resource-bounded continuing learner strictly outperforming all bounded \
        counterfactually frozen rivals."
      freedom := "How much further learning occurs after the cutoff and how the reward margin \
        accumulates." },
    { requires := "For every member, there is a list of at most the allowed number of lapsed \
        attempts such that once the agent solves that member on an attempt, it solves it again on \
        every non-lapsed later attempt before the horizon while intermediate attempts start from \
        the same state."
      rulesOut := "An agent that forgets how to solve a member on more than the allowed number of \
        stable-start later attempts before the horizon."
      allows := "Up to the allowed number of lapses, and misses when the member's starting state \
        drifts."
      freedom := "Which attempts lapse, within the count, and behavior after the horizon or after \
        state drift." },
    { requires := "For every member, once the agent solves it on an attempt and later attempts \
        from some point up to the horizon all start from that same state with room for one \
        relearning attempt plus the allowed lapses before the horizon, the agent solves it again \
        within one relearning attempt plus the allowed lapses."
      rulesOut := "An agent that stays unable to re-solve a member across a run exceeding one \
        relearning attempt plus the allowed lapses once its start state returns and stays stable \
        through the horizon."
      allows := "Genuine forgetting after state drift followed by relearning on the returned \
        problem even when retention lapses equal zero."
      freedom := "Which attempt within the relearning window re-solves the member." }]
  vocab := [
    { requires := "The agent's next memory never depends on the observation or reward it receives."
      rulesOut := "Any agent whose memory update reads its observation or reward."
      allows := "Stateless or clocked open-loop agents whose actions may still read the current \
        percept."
      freedom := "None of its own: it is a definition the properties are written in." },
    { requires := "There is a reward-driven shadow agent whose actions depend only on past and \
        current rewards and whose world states match the agent's states at every step before the \
        horizon on every member of the class."
      rulesOut := "Agents whose trajectory before the horizon on some member of the class \
        genuinely depends on observations."
      allows := "Agents observationally equivalent before the horizon across all members of the \
        class to a reward-driven agent."
      freedom := "None of its own: it is a definition the properties are written in." },
    { requires := "On every counted member, from the memory reached at the cutoff step onward, \
        there is an advance function such that the agent's next memory follows that function \
        independently of all future observations and rewards."
      rulesOut := "Agents whose memory update still depends on percepts after the cutoff on some \
        counted member."
      allows := "Agents that learn before the cutoff and then freeze counterfactually on all \
        continuations afterward."
      freedom := "None of its own: it is a definition the properties are written in." },
    { requires := "On the given member and attempt, at least one step within the attempt's time \
        window visits a state where the member's goal predicate returns true."
      rulesOut := "Attempts during which the member's goal is never satisfied."
      allows := "Attempts that hit the goal on one or more steps."
      freedom := "None of its own: it is a definition the properties are written in." },
    { requires := "The state is reached from the member's start state in the given number of \
        action steps."
      rulesOut := "States unreachable in that many steps from the member's start state."
      allows := "Any state reachable along any action sequence of that length."
      freedom := "None of its own: it is a definition the properties are written in." }]
  restatement := .confirmed (.of "owner")
  consequences := [
    ⟨streamLearnerKeepsSomething, streamLearnerKeepsSomething_holds,
      { requires := "The learning agent does not keep nothing of its experience."
        rulesOut := "Any experience-free learning agent."
        allows := "Nothing more."
        freedom := "How the learning agent uses its experience." }, .derived⟩,
    ⟨streamLearnerNotFreezes, streamLearnerNotFreezes_holds,
      { requires := "The learning agent does not counterfactually freeze on the counted members \
          at the class cutoff."
        rulesOut := "Any learning agent that stops learning at or before the cutoff."
        allows := "Nothing more."
        freedom := "How the learning agent continues learning after the cutoff." }, .derived⟩,
    ⟨streamThreeRivalsNotRewardDriven, streamThreeRivalsNotRewardDriven_holds,
      { requires := "In three-rival mode, the learning agent does not act as a reward-only agent \
          on the class."
        rulesOut := "Any reward-only learner in three-rival mode."
        allows := "Reward-only learners in two-rival mode."
        freedom := "How the learner uses observations in three-rival mode." }, .derived⟩,
    ⟨streamThreeRivalsPerceivingDecidesPromise, streamThreeRivalsPerceivingDecidesPromise_holds,
      { requires := "In three-rival mode, perceiving decides the class stream-reward promise: \
          some agent strictly beats every reward-only agent over the stream."
        rulesOut := "Three-rival trials where observations are unnecessary to match the agent."
        allows := "Nothing more."
        freedom := "Which observations separate the learner from reward-only rivals." }, .derived⟩,
    ⟨streamCountsSomeMember, streamCountsSomeMember_holds,
      { requires := "The counted member list is nonempty."
        rulesOut := "Empty counted lists where total stream reward is trivially zero for all \
          agents."
        allows := "Any nonempty duplicate-free counted list."
        freedom := "How many counted members the class has." }, .derived⟩,
    ⟨streamCutoffPositive, streamCutoffPositive_holds,
      { requires := "The stopping cutoff is strictly positive and strictly below the horizon \
          step count."
        rulesOut := "Zero cutoffs and cutoffs at or past the horizon."
        allows := "Any interior stopping cutoff."
        freedom := "Which positive pre-horizon step is chosen as the cutoff." }, .derived⟩,
    ⟨streamHorizonPositive, streamHorizonPositive_holds,
      { requires := "Both the attempt length and the horizon in attempts are strictly positive."
        rulesOut := "Zero-length attempts or zero-attempt horizons."
        allows := "Any positive attempt length and horizon."
        freedom := "The exact positive attempt length and horizon." }, .derived⟩,
    ⟨streamLearnerSolvesInTime, streamLearnerSolvesInTime_holds,
      { requires := "The agent solves at least one counted member early enough before the horizon \
          to leave more than the allowed lapses of later attempts."
        rulesOut := "Trials where the agent solves nothing early enough for retention to bite."
        allows := "Nothing more."
        freedom := "Which member is solved and on which early attempt." }, .derived⟩,
    ⟨streamWithinBoundAdmitsFrozen, streamWithinBoundAdmitsFrozen_holds,
      { requires := "The class resource bound admits at least one counterfactually freezing rival \
          distinct from the learning agent."
        rulesOut := "Degenerate bounds that admit only the learning agent itself."
        allows := "Any monotone memory-capacity bound containing the learner."
        freedom := "Which additional rivals satisfy the resource bound." }, .derived⟩,
    ⟨streamGoalEarnsPositiveReward, streamGoalEarnsPositiveReward_holds,
      { requires := "Every goal state reached by the agent on a counted member before the horizon \
          earns strictly positive reward."
        rulesOut := "Unpaid goal states on the agent's pre-horizon run."
        allows := "Any positive reward magnitude at goal states."
        freedom := "How much positive reward each goal state pays." }, .derived⟩,
    ⟨streamPositiveRewardMeansGoal, streamPositiveRewardMeansGoal_holds,
      { requires := "Every strictly positive reward earned by the agent on a counted member \
          before the horizon occurs at a goal state."
        rulesOut := "Positive non-goal shaping bonuses on the agent's pre-horizon run."
        allows := "Zero or bounded negative reward at non-goal states."
        freedom := "Which bounded non-positive rewards occur at non-goal states." }, .derived⟩,
    ⟨streamRivalRewardMatchesGoal, streamRivalRewardMatchesGoal_holds,
      { requires := "For every agent (learner or rival), every counted member, and every step \
          before the horizon, strictly positive reward coincides with the member's goal."
        rulesOut := "Unpaid goals or positive shaping rewards placed off the learner's path."
        allows := "Bounded negative or zero rewards at non-goal states."
        freedom := "Reward magnitudes respecting the biconditional and penalty floor." }, .derived⟩,
    ⟨streamRulesOutDuplicateCounted, streamRulesOutDuplicateCounted_holds,
      { requires := "The trial streamDuplicateCounted, which lists a counted member twice, does \
          not meet the record."
        rulesOut := "That trial; streamBase with deduplicated counted members meets the record \
          (streamBase_meets)."
        allows := "Nothing more."
        freedom := "Everything except being that trial." }, .derived⟩,
    ⟨streamRulesOutLateCutoff, streamRulesOutLateCutoff_holds,
      { requires := "The trial streamLateCutoff, whose cutoff equals the horizon step count, does \
          not meet the record."
        rulesOut := "That trial; streamBase with cutoff 2 < 8 meets the record \
          (streamBase_meets)."
        allows := "Nothing more."
        freedom := "Everything except being that trial." }, .derived⟩,
    ⟨streamRulesOutZeroCutoff, streamRulesOutZeroCutoff_holds,
      { requires := "The trial streamZeroCutoff, whose cutoff is zero, does not meet the record."
        rulesOut := "That trial; streamBase with positive cutoff 2 meets the record \
          (streamBase_meets)."
        allows := "Nothing more."
        freedom := "Everything except being that trial." }, .derived⟩,
    ⟨streamRulesOutTooManyLapses, streamRulesOutTooManyLapses_holds,
      { requires := "The trial streamTooManyLapses, whose lapses leave no later attempt before \
          the horizon, does not meet the record."
        rulesOut := "That trial; streamBase with 0 lapses meets the record (streamBase_meets)."
        allows := "Nothing more."
        freedom := "Everything except being that trial." }, .derived⟩,
    ⟨streamRulesOutNoGoal, streamRulesOutNoGoal_holds,
      { requires := "The trial streamNoGoal, whose members never satisfy their goal, does not \
          meet the record."
        rulesOut := "That trial; streamBase meets the record (streamBase_meets)."
        allows := "Nothing more."
        freedom := "Everything except being that trial." }, .derived⟩,
    ⟨streamRulesOutUnpaidGoal, streamRulesOutUnpaidGoal_holds,
      { requires := "The trial streamUnpaidGoal, where the agent reaches goal state hit0 at step \
          1 for zero reward, does not meet the record."
        rulesOut := "That trial; streamBase, which pays positive reward at both hit0 and hit1, \
          meets the record (streamBase_meets)."
        allows := "Nothing more."
        freedom := "Everything except being that trial." }, .derived⟩,
    ⟨streamRulesOutShapingReward, streamRulesOutShapingReward_holds,
      { requires := "The trial streamShapingReward, where the agent earns positive reward at \
          non-goal state ask0 at step 0, does not meet the record."
        rulesOut := "That trial; streamBase, which pays zero at ask0, meets the record \
          (streamBase_meets)."
        allows := "Nothing more."
        freedom := "Everything except being that trial." }, .derived⟩,
    ⟨streamRulesOutRivalHostile, streamRulesOutRivalHostile_holds,
      { requires := "The trial streamRivalHostile, which imposes a -1000 rival-only penalty \
          exceeding its unit goal reward, does not meet the record."
        rulesOut := "That trial; streamBase meets the record (streamBase_meets)."
        allows := "Nothing more."
        freedom := "Everything except being that trial." }, .derived⟩,
    ⟨streamRulesOutUnbounded, streamRulesOutUnbounded_holds,
      { requires := "The trial streamUnbounded, whose learner violates the resource bound, does \
          not meet the record."
        rulesOut := "That trial; streamBase meets the record (streamBase_meets)."
        allows := "Nothing more."
        freedom := "Everything except being that trial." }, .derived⟩,
    ⟨streamRulesOutSingletonBound, streamRulesOutSingletonBound_holds,
      { requires := "The trial streamSingletonBound, whose resource bound admits only the \
          learning agent itself, does not meet the record."
        rulesOut := "That trial; streamBase with smallMemoryBound meets the record \
          (streamBase_meets)."
        allows := "Nothing more."
        freedom := "Everything except being that trial." }, .derived⟩,
    ⟨streamRulesOutDriftForgetful, streamRulesOutDriftForgetful_holds,
      { requires := "The trial streamDriftForgetful, whose agent forgets after drift and never \
          relearns upon return, does not meet the record."
        rulesOut := "That trial; forgettingRelearnZeroLapsesTrial meets the record \
          (forgettingRelearnZeroLapsesTrial_meets)."
        allows := "Nothing more."
        freedom := "Everything except being that trial." }, .derived⟩,
    ⟨streamTwoRivalsAllowsRewardOnly, streamTwoRivalsAllowsRewardOnly_holds,
      { requires := "Nothing more: some trial in two-rival mode meeting the record has a \
          reward-only learning agent (twoRivalsRewardOnlyTrial_meets)."
        rulesOut := "Nothing."
        allows := "Two-rival classes where condition (e) is inactive."
        freedom := "Whether a trial enforces two-rival or three-rival comparison." }, .derived⟩,
    ⟨streamNegativeNonGoalAllowed, streamNegativeNonGoalAllowed_holds,
      { requires := "Nothing more: some trial meeting the record assigns strictly negative reward \
          to a non-goal state visited by the agent before the horizon (penaltyPhaseTrial_meets)."
        rulesOut := "Nothing."
        allows := "Bounded negative non-goal step costs or penalties alongside the Option-C \
          biconditional."
        freedom := "How non-goal states are penalized within the bounded floor." }, .derived⟩,
    ⟨streamForgettingRelearnAtZeroLapses, streamForgettingRelearnAtZeroLapses_holds,
      { requires := "Nothing more: some trial with zero retention lapses meeting the record \
          genuinely forgets a solved problem after drift and relearns it on the next attempt \
          after return (forgettingRelearnZeroLapsesTrial_meets)."
        rulesOut := "Nothing."
        allows := "Continual forgetting-then-relearning without inflating retention lapses."
        freedom := "Whether a learner forgets during drift and relearns within the relearning \
          window." }, .derived⟩]

end AcornVerif.Intent.StreamPostcondition
