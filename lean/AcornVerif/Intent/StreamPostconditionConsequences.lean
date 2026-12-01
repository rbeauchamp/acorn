module

public import AcornVerif.Intent.StreamPostcondition
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum

@[expose] public section

namespace AcornVerif.Intent.StreamPostcondition

open LeanIntent WorldInterface Postcondition

def streamLearnerKeepsSomething : Consequence StreamTrial :=
  ⟨"the agent keeps something of its experience", .entailment, fun w => ¬ KeepsNothing w.agent⟩

theorem streamLearnerKeepsSomething_holds :
    streamLearnerKeepsSomething.HoldsOf streamPostcondition :=
  fun _ hw hK => Rat.lt_irrefl ((streamPostcondition_meets.mp hw).2.2.2.2.2.2.1 _ hK)

def streamLearnerNotFreezes : Consequence StreamTrial :=
  ⟨"the agent does not counterfactually freeze at the class cutoff", .entailment, fun w =>
    ¬ FreezesOnTrial w w.agent w.stopStep⟩

theorem streamLearnerNotFreezes_holds :
    streamLearnerNotFreezes.HoldsOf streamPostcondition := fun _ hw hF =>
  let h := streamPostcondition_meets.mp hw
  Rat.lt_irrefl (h.2.2.2.2.2.2.2.2.1 _ h.2.2.2.2.2.1 hF)

def streamThreeRivalsNotRewardDriven : Consequence StreamTrial :=
  ⟨"in three-rival mode, the agent does not act as a reward-only agent on the class",
    .entailment, fun w => w.mode = .threeRivals → ¬ RunsAsRewardDriven w w.agent⟩

theorem streamThreeRivalsNotRewardDriven_holds :
    streamThreeRivalsNotRewardDriven.HoldsOf streamPostcondition := fun _ hw hMode hRev =>
  Rat.lt_irrefl ((streamPostcondition_meets.mp hw).2.2.2.2.2.2.2.1 hMode _ hRev)

def streamThreeRivalsPerceivingDecidesPromise : Consequence StreamTrial :=
  ⟨"in three-rival mode, perceiving decides the class stream-reward promise",
    .entailment, fun w => w.mode = .threeRivals → PerceivingDecidesPromise w⟩

theorem streamThreeRivalsPerceivingDecidesPromise_holds :
    streamThreeRivalsPerceivingDecidesPromise.HoldsOf streamPostcondition := fun w hw hMode =>
  ⟨w.agent, (streamPostcondition_meets.mp hw).2.2.2.2.2.2.2.1 hMode⟩

def streamCountsSomeMember : Consequence StreamTrial :=
  ⟨"the class counts at least one member", .entailment, fun w => w.counted ≠ []⟩

theorem streamCountsSomeMember_holds :
    streamCountsSomeMember.HoldsOf streamPostcondition := by
  intro w hw hEmpty
  have hBeats := (streamPostcondition_meets.mp hw).2.2.2.2.2.2.1
  let blank : Agent w.Obs w.Act :=
    { Memory := Unit
      initial := ()
      act := fun _ g => ((w.agent.act w.agent.initial g).1, ()) }
  have hFree : KeepsNothing blank := fun _ _ _ => rfl
  have hLt := hBeats blank hFree
  unfold StreamTrial.totalStreamReward at hLt
  rw [hEmpty] at hLt
  exact Rat.lt_irrefl hLt

def streamHorizonPositive : Consequence StreamTrial :=
  ⟨"both attempt length and horizon are positive", .entailment, fun w =>
    0 < w.length ∧ 0 < w.horizon⟩

theorem streamHorizonPositive_holds :
    streamHorizonPositive.HoldsOf streamPostcondition := by
  intro w hw
  have hCut : w.stopStep < w.length * w.horizon := (streamPostcondition_meets.mp hw).2.1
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
    (streamPostcondition_meets.mp h).2.1

def streamRulesOutLateCutoff : Consequence StreamTrial :=
  ⟨"a stream trial whose stopping cutoff is not before the horizon step count is ruled out",
    .entailment, fun w => w ≠ streamLateCutoff⟩

theorem streamRulesOutLateCutoff_holds :
    streamRulesOutLateCutoff.HoldsOf streamPostcondition :=
  fun _ hw he => streamLateCutoff_fails (he ▸ hw)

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
      show 2 < 2 * 4 by decide,
      show 0 + 1 < 4 by decide,
      ?_,
      ⟨false, show false ∈ ([false, true] : List Bool) by decide,
        2, show 2 + 0 + 1 < 4 by decide, rewardOnlyLearner_solves_ge2 false 0⟩,
      rewardOnlyLearner_withinBound, ?_, ?_, ?_, ?_, ?_⟩
  · intro secret _ t _ hrew
    change (blindPhaseDoor secret).goal ((blindPhaseDoor secret).run rewardOnlyLearner t).1 = true
    change 0 < (blindPhaseDoor secret).reward
      ((blindPhaseDoor secret).run rewardOnlyLearner t).1 at hrew
    generalize ((blindPhaseDoor secret).run rewardOnlyLearner t).1 = s at hrew ⊢
    cases s <;> first | rfl | exact False.elim (Rat.lt_irrefl hrew)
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
    | zero => exact ⟨0, Nat.le_refl 0, Nat.le_add_right _ _, (Nat.le_zero.mp hle) ▸ hs⟩
    | succ n' =>
      cases n' with
      | zero =>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
        · have hDiff := hSame 1 (by decide) (by decide)
          have hAsk1 := blindPhaseDoor_even_step secret rewardOnlyLearner 0
          change ((blindPhaseDoor secret).run rewardOnlyLearner 2).1 = PhaseDoor.ask0 at hDiff
          rw [hAsk1] at hDiff
          cases hDiff
        · exact ⟨1, Nat.le_refl 1, Nat.le_add_right _ _, hs⟩
      | succ n' =>
        exact ⟨n' + 2, Nat.le_refl _, Nat.le_add_right _ _,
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

end AcornVerif.Intent.StreamPostcondition
