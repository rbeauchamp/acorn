module

public import AcornVerif.Intent.StreamPostconditionConsequences
public import AcornVerif.Intent.StreamPostconditionBlindReading
import Mathlib.Tactic.NormNum

@[expose] public section

namespace AcornVerif.Intent.StreamPostcondition.Compare

open LeanIntent WorldInterface Postcondition AcornVerif.Intent.StreamPostcondition
open AcornVerif.Intent.StreamPostcondition.BlindReading

theorem streamPostconditionBlind_meets {w : StreamTrial} :
    streamPostconditionBlind.Meets w ↔
      w.counted.Nodup ∧
      w.stopStep < w.horizonSteps ∧
      w.lapses + 1 < w.horizon ∧
      blindGoalReachesAsReward w ∧
      w.WithinBound w.agent ∧
      (∀ R : Agent w.Obs w.Act, blindKeepsNoExperience R →
        w.totalStreamReward R < w.totalStreamReward w.agent) ∧
      (w.mode = .threeRivals →
        ∀ R : Agent w.Obs w.Act, blindReadsAtMostReward R →
          w.totalStreamReward R < w.totalStreamReward w.agent) ∧
      (∀ R : Agent w.Obs w.Act, w.WithinBound R → blindStopsLearningFrom w R →
        w.totalStreamReward R < w.totalStreamReward w.agent) ∧
      blindSolvesEarlyEnough w ∧
      blindKeepsSolvingBoundedLapses w ∧
      blindResolvesWithinLapsesPlusOne w := by
  constructor
  · intro hm
    have hd := hm.1
    have hp := hm.2
    exact ⟨hd _ (.head _),
      hd _ (.tail _ (.head _)),
      hd _ (.tail _ (.tail _ (.head _))),
      hd _ (.tail _ (.tail _ (.tail _ (.head _)))),
      hp _ (.head _),
      hp _ (.tail _ (.head _)),
      hp _ (.tail _ (.tail _ (.head _))),
      hp _ (.tail _ (.tail _ (.tail _ (.head _)))),
      hp _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
      hp _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),
      hp _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))⟩
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    refine ⟨(fun d hd => ?_), fun p hp => ?_⟩
    · simp only [streamPostconditionBlind, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h4
    · simp only [streamPostconditionBlind, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h5
      · exact h6
      · exact h7
      · exact h8
      · exact h9
      · exact h10
      · exact h11

theorem dom_split_fulfilled_lateCutoff :
    streamPostconditionBlind.Fulfilled streamLateCutoff ∧
      ¬ streamPostcondition.Fulfilled streamLateCutoff := by
  refine ⟨(fun hDom => ?_), fun hFul =>
    streamLateCutoff_fails ⟨(fun _ h => nomatch h), hFul (fun _ h => nomatch h)⟩⟩
  have hCut : streamLateCutoff.stopStep < streamLateCutoff.horizonSteps :=
    hDom _ (.tail _ (.head _))
  exact absurd hCut (by decide)

theorem blindReadsAtMostReward_implies_rewardDriven {Obs Act : Type} {R : Agent Obs Act}
    (h : blindReadsAtMostReward R) : RewardDriven R := by
  intro first second t same
  have hMem : ∀ k, k ≤ t → agentDriven R first k = agentDriven R second k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hle : k ≤ t := Nat.le_of_succ_le hk
      change (R.act (agentDriven R first k) (first k)).2 =
        (R.act (agentDriven R second k) (second k)).2
      rw [ih hle]
      have hr : (first k).2 = (second k).2 := same k hle
      have hact : R.act (agentDriven R second k) ((first k).1, (first k).2) =
          R.act (agentDriven R second k) ((second k).1, (second k).2) := by
        rw [hr]
        exact h _ (first k).1 (second k).1 (second k).2
      exact congrArg Prod.snd hact
  change (R.act (agentDriven R first t) (first t)).1 =
    (R.act (agentDriven R second t) (second t)).1
  rw [hMem t (Nat.le_refl t)]
  have hr : (first t).2 = (second t).2 := same t (Nat.le_refl t)
  have hact : R.act (agentDriven R second t) ((first t).1, (first t).2) =
      R.act (agentDriven R second t) ((second t).1, (second t).2) := by
    rw [hr]
    exact h _ (first t).1 (second t).1 (second t).2
  exact congrArg Prod.fst hact

theorem blindReadsAtMostReward_implies_runsAsRewardDriven {w : StreamTrial}
    {R : Agent w.Obs w.Act} (h : blindReadsAtMostReward R) : RunsAsRewardDriven w R :=
  (blindReadsAtMostReward_implies_rewardDriven h).runsAsRewardDriven

def obsStoringRewardAgent : Agent Bool Bool where
  Memory := Option Bool
  initial := none
  act := fun _ g => (false, some g.1)

theorem obsStoringRewardAgent_separates :
    RewardDriven obsStoringRewardAgent ∧ ¬ blindReadsAtMostReward obsStoringRewardAgent := by
  refine ⟨(fun _ _ _ _ => rfl), fun h => ?_⟩
  have hEq := congrArg Prod.snd (h none false true 0)
  change (some false : Option Bool) = some true at hEq
  exact absurd hEq (by decide)

def rewardOnlyShadow {Obs Act : Type} (o₀ : Obs) (B : Agent Obs Act) : Agent Obs Act where
  Memory := B.Memory
  initial := B.initial
  act := fun m g => B.act m (o₀, g.2)

theorem rewardOnlyShadow_blind {Obs Act : Type} (o₀ : Obs) (B : Agent Obs Act) :
    blindReadsAtMostReward (rewardOnlyShadow o₀ B) :=
  fun _ _ _ _ => rfl

theorem rewardOnlyShadow_driven {Obs Act : Type} (o₀ : Obs) (B : Agent Obs Act)
    (stream : Nat → Obs × Rat) :
    ∀ t, agentDriven (rewardOnlyShadow o₀ B) stream t =
      agentDriven B (fun u => (o₀, (stream u).2)) t
  | 0 => rfl
  | t + 1 => by
    change (B.act (agentDriven (rewardOnlyShadow o₀ B) stream t) (o₀, (stream t).2)).2 =
      (B.act (agentDriven B (fun u => (o₀, (stream u).2)) t) (o₀, (stream t).2)).2
    rw [rewardOnlyShadow_driven o₀ B stream t]

theorem rewardOnlyShadow_response {Obs Act : Type} (o₀ : Obs) {B : Agent Obs Act}
    (hRev : RewardDriven B) (stream : Nat → Obs × Rat) (t : Nat) :
    agentResponse (rewardOnlyShadow o₀ B) stream t = agentResponse B stream t := by
  change (B.act (agentDriven (rewardOnlyShadow o₀ B) stream t) (o₀, (stream t).2)).1 =
    agentResponse B stream t
  rw [rewardOnlyShadow_driven o₀ B stream t]
  exact hRev (fun u => (o₀, (stream u).2)) stream t (fun _ _ => rfl)

theorem rewardOnlyShadow_stateAt {Obs Act : Type} (o₀ : Obs) {B : Agent Obs Act}
    (hRev : RewardDriven B) (M : Postcondition.Member Obs Act) :
    ∀ t, (M.run (rewardOnlyShadow o₀ B) t).1 = (M.run B t).1
  | 0 => rfl
  | t + 1 => by
    have ih := rewardOnlyShadow_stateAt o₀ hRev M t
    change M.step (M.run (rewardOnlyShadow o₀ B) t).1
        ((rewardOnlyShadow o₀ B).act (M.run (rewardOnlyShadow o₀ B) t).2
          (M.observe (M.run (rewardOnlyShadow o₀ B) t).1,
            M.reward (M.run (rewardOnlyShadow o₀ B) t).1)).1 =
      M.step (M.run B t).1
        (B.act (M.run B t).2 (M.observe (M.run B t).1, M.reward (M.run B t).1)).1
    rw [member_action_eq_response M (rewardOnlyShadow o₀ B) t,
      member_action_eq_response M B t,
      rewardOnlyShadow_response o₀ hRev]
    have hSame : ∀ u, u ≤ t →
        ((M.observe (M.run (rewardOnlyShadow o₀ B) u).1,
          M.reward (M.run (rewardOnlyShadow o₀ B) u).1)).2 =
        ((M.observe (M.run B u).1, M.reward (M.run B u).1)).2 := fun u _ =>
      congrArg M.reward (rewardOnlyShadow_stateAt o₀ hRev M u)
    rw [hRev _ _ t hSame, ih]

theorem beatsRewardOnly_iff_blindReadsAtMostReward {w : StreamTrial}
    (hNonEmpty : w.counted ≠ []) :
    beatsRewardOnlyStream.holds w ↔
      (w.mode = .threeRivals →
        ∀ R : Agent w.Obs w.Act, blindReadsAtMostReward R →
          w.totalStreamReward R < w.totalStreamReward w.agent) := by
  constructor
  · intro h hMode R hR
    exact h hMode R (blindReadsAtMostReward_implies_runsAsRewardDriven hR)
  · intro h hMode
    cases hc : w.counted with
    | nil => exact absurd hc hNonEmpty
    | cons i₀ _ =>
      let o₀ : w.Obs := (w.member i₀).observe (w.member i₀).start
      exact (beatsRewardOnly_iff_runsAsRewardDriven w).mp fun B hRev => by
        have hEq := totalStreamReward_eq_of_states w B (rewardOnlyShadow o₀ B)
          (fun i t _ => (rewardOnlyShadow_stateAt o₀ hRev (w.member i) t).symm)
        rw [hEq]
        exact h hMode (rewardOnlyShadow o₀ B) (rewardOnlyShadow_blind o₀ B)

theorem freezesAfterMemory_reachableMemIn {Obs Act : Type} {A : Agent Obs Act}
    {m₀ : A.Memory} {advance : A.Memory → A.Memory}
    (law : ∀ (later : Nat) (g : Obs × Rat),
      (A.act (advanceIter advance m₀ later) g).2 = advance (advanceIter advance m₀ later)) :
    ∀ {k m}, BlindReachableMemIn A m₀ k m → m = advanceIter advance m₀ k
  | _, _, .zero => rfl
  | _, _, .succ o h => by
    rw [freezesAfterMemory_reachableMemIn law h]
    exact law _ o

theorem freezesOnTrial_implies_blindStopsLearningFrom {w : StreamTrial}
    {R : Agent w.Obs w.Act} (h : FreezesOnTrial w R w.stopStep) :
    blindStopsLearningFrom w R := by
  intro i hi k m _ hReach o o'
  obtain ⟨advance, law⟩ := h i hi
  have hm := freezesAfterMemory_reachableMemIn law hReach
  rw [hm, law k o, law k o']

theorem beatsBlindStopping_implies_beatsFreezing {w : StreamTrial}
    (h : ∀ R : Agent w.Obs w.Act, w.WithinBound R → blindStopsLearningFrom w R →
      w.totalStreamReward R < w.totalStreamReward w.agent) :
    beatsBoundedStoppingStream.holds w :=
  fun R hBound hFreeze => h R hBound (freezesOnTrial_implies_blindStopsLearningFrom hFreeze)

private theorem nodup_length_le_of_subset :
    ∀ {l₁ l₂ : List Nat}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, l₂, hNodup, hSub => by
    obtain ⟨hxNotMem, hxsNodup⟩ := List.nodup_cons.mp hNodup
    have hxIn : x ∈ l₂ := hSub x (.head _)
    have hSubErase : ∀ y ∈ xs, y ∈ l₂.erase x := by
      intro y hy
      have hne : y ≠ x := fun heq => hxNotMem (heq ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hSub y (.tail _ hy))
    have ih := nodup_length_le_of_subset hxsNodup hSubErase
    have hErase := List.length_erase_of_mem hxIn
    have hPos : 0 < l₂.length := List.length_pos_of_mem hxIn
    simp only [List.length_cons]
    omega

theorem streamKeepsSolving_implies_blind {w : StreamTrial} (h : streamKeepsSolving.holds w) :
    blindKeepsSolvingBoundedLapses w := by
  intro i _ n _ hSolved k hk hSame
  obtain ⟨lapsed, hLen, hKeeps⟩ := h i
  have hNodup : ((List.range k).filter fun n' =>
      decide (n < n') && !(w.solves w.agent i n')).Nodup :=
    List.Pairwise.filter _ List.nodup_range
  have hSub : ∀ n' ∈ ((List.range k).filter fun n' =>
      decide (n < n') && !(w.solves w.agent i n')), n' ∈ lapsed := by
    intro n' hn'
    have hMem := List.mem_filter.mp hn'
    have hLtK : n' < k := List.mem_range.mp hMem.1
    have hCond := Bool.and_eq_true_iff.mp hMem.2
    have hGtN : n < n' := of_decide_eq_true hCond.1
    have hMiss : w.solves w.agent i n' = false := by
      cases hs : w.solves w.agent i n'
      · rfl
      · rw [hs] at hCond
        exact Bool.noConfusion hCond.2
    apply Classical.byContradiction
    intro hNotIn
    have hHit := hKeeps n n' (Nat.le_of_lt hGtN) (Nat.lt_of_lt_of_le hLtK hk)
      (fun m hm1 hm2 => hSame m hm1 (Nat.lt_of_le_of_lt hm2 hLtK)) hSolved hNotIn
    exact Bool.noConfusion (hHit.symm.trans hMiss)
  exact Nat.le_trans (nodup_length_le_of_subset hNodup hSub) hLen

theorem streamLearnsAgain_implies_blind {w : StreamTrial} (h : streamLearnsAgain.holds w) :
    blindResolvesWithinLapsesPlusOne w := by
  intro i _ n hRoom hSolved hSame
  have hRoom' : (n + 1) + w.lapses < w.horizon := by omega
  obtain ⟨n'', hn1, hn2, hHit⟩ :=
    h i n (n + 1) (Nat.le_succ n) hRoom'
      (fun k hk1 hk2 => hSame k (Nat.le_trans (Nat.le_succ n) hk1) hk2) hSolved
  exact ⟨n'', Nat.lt_of_succ_le hn1, by omega, hHit⟩

theorem mine_implies_theirs_of {w : StreamTrial}
    (hMine : streamPostcondition.Meets w)
    (hGoalReward : blindGoalReachesAsReward w)
    (hBeatsHorizonFrozen : ∀ R : Agent w.Obs w.Act, w.WithinBound R →
      blindStopsLearningFrom w R → w.totalStreamReward R < w.totalStreamReward w.agent) :
    streamPostconditionBlind.Meets w := by
  obtain ⟨h1, h2, h3, _, h5, h6, h7, h8, _, h10, h11⟩ := streamPostcondition_meets.mp hMine
  exact streamPostconditionBlind_meets.mpr
    ⟨h1, h2, h3, hGoalReward, h6, h7,
      fun hMode R hR => h8 hMode R (blindReadsAtMostReward_implies_runsAsRewardDriven hR),
      hBeatsHorizonFrozen, h5,
      streamKeepsSolving_implies_blind h10,
      streamLearnsAgain_implies_blind h11⟩

theorem theirs_implies_mine_of {w : StreamTrial}
    (hTheirs : streamPostconditionBlind.Meets w)
    (hRewardGoal : rewardMatchesGoal.holds w)
    (hKeeps : streamKeepsSolving.holds w)
    (hLearnsAgain : streamLearnsAgain.holds w) :
    streamPostcondition.Meets w := by
  obtain ⟨h1, h2, h3, _, h5, h6, h7, h8, h9, _, _⟩ := streamPostconditionBlind_meets.mp hTheirs
  have hNonEmpty : w.counted ≠ [] := by
    obtain ⟨i, hi, _⟩ := h9
    intro hEmpty
    rw [hEmpty] at hi
    exact nomatch hi
  exact streamPostcondition_meets.mpr
    ⟨h1, h2, h3, hRewardGoal, h9, h5, h6,
      (beatsRewardOnly_iff_blindReadsAtMostReward hNonEmpty).mpr h7,
      beatsBlindStopping_implies_beatsFreezing h8,
      hKeeps, hLearnsAgain⟩

def unpaidGoalDoor (secret : Bool) : Postcondition.Member Unit Bool where
  State := PhaseDoor
  start := .ask0
  observe := fun _ => ()
  reward := fun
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

def unpaidGoalTrial : StreamTrial where
  Obs := Unit
  Act := Bool
  Index := Bool
  member := unpaidGoalDoor
  counted := [false, true]
  length := 2
  horizon := 4
  lapses := 0
  stopStep := 2
  mode := .twoRivals
  WithinBound := unitMemoryBound
  agent := rewardOnlyLearner

theorem unpaidGoalDoor_step_ask1 (secret a b : Bool) :
    (unpaidGoalDoor secret).step ((unpaidGoalDoor secret).step PhaseDoor.ask1 a) b =
      PhaseDoor.ask1 := by
  change (unpaidGoalDoor secret).step
    (bif a == secret then PhaseDoor.hit1 else PhaseDoor.miss1) b = PhaseDoor.ask1
  cases a == secret <;> rfl

theorem unpaidGoalDoor_even_step (secret : Bool) (A : Agent Unit Bool) :
    ∀ n, ((unpaidGoalDoor secret).run A (2 * (n + 1))).1 = PhaseDoor.ask1
  | 0 => rfl
  | n + 1 => by
    have ih := unpaidGoalDoor_even_step secret A n
    change (unpaidGoalDoor secret).step
      ((unpaidGoalDoor secret).step ((unpaidGoalDoor secret).run A (2 * (n + 1))).1 _) _ =
      PhaseDoor.ask1
    rw [ih]
    exact unpaidGoalDoor_step_ask1 secret _ _

theorem unpaidGoalDoor_reward_even (secret : Bool) (A : Agent Unit Bool) (n : Nat) :
    (unpaidGoalDoor secret).reward ((unpaidGoalDoor secret).run A (2 * n)).1 = 0 := by
  cases n with
  | zero => rfl
  | succ n => rw [unpaidGoalDoor_even_step]; rfl

theorem unpaidGoalDoor_reward_odd_succ (secret : Bool) (A : Agent Unit Bool) (n : Nat) :
    (unpaidGoalDoor secret).reward ((unpaidGoalDoor secret).run A (2 * (n + 1) + 1)).1 =
      hitInd 1 ((A.act ((unpaidGoalDoor secret).run A (2 * (n + 1))).2 ((), 0)).1 == secret) := by
  have he := unpaidGoalDoor_even_step secret A n
  change (unpaidGoalDoor secret).reward
    ((unpaidGoalDoor secret).step ((unpaidGoalDoor secret).run A (2 * (n + 1))).1
      (A.act ((unpaidGoalDoor secret).run A (2 * (n + 1))).2
        ((unpaidGoalDoor secret).observe ((unpaidGoalDoor secret).run A (2 * (n + 1))).1,
        (unpaidGoalDoor secret).reward ((unpaidGoalDoor secret).run A (2 * (n + 1))).1)).1) = _
  rw [he]
  change (unpaidGoalDoor secret).reward
    (bif (A.act ((unpaidGoalDoor secret).run A (2 * (n + 1))).2 ((), 0)).1 == secret
    then PhaseDoor.hit1 else PhaseDoor.miss1) = _
  cases (A.act ((unpaidGoalDoor secret).run A (2 * (n + 1))).2 ((), 0)).1 == secret <;> rfl

theorem unpaidGoal_streamEarned_eq (A : Agent Unit Bool) (secret : Bool) :
    unpaidGoalTrial.streamEarned A secret =
      (unpaidGoalDoor secret).reward ((unpaidGoalDoor secret).run A 3).1 +
        ((unpaidGoalDoor secret).reward ((unpaidGoalDoor secret).run A 5).1 +
          (unpaidGoalDoor secret).reward ((unpaidGoalDoor secret).run A 7).1) := by
  have h0 := unpaidGoalDoor_reward_even secret A 0
  have h2 := unpaidGoalDoor_reward_even secret A 1
  have h4 := unpaidGoalDoor_reward_even secret A 2
  have h6 := unpaidGoalDoor_reward_even secret A 3
  unfold StreamTrial.streamEarned StreamTrial.horizonSteps StreamTrial.stateAt
  change ([0, 1, 2, 3, 4, 5, 6, 7].map fun t =>
      (unpaidGoalDoor secret).reward ((unpaidGoalDoor secret).run A t).1).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [h0, h2, h4, h6]
  have h1 : (unpaidGoalDoor secret).reward ((unpaidGoalDoor secret).run A 1).1 = 0 := rfl
  rw [h1]
  simp only [zero_add, add_zero]

theorem unpaidGoal_freezes_bound (B : Agent Unit Bool)
    (hFreeze : FreezesOnTrial unpaidGoalTrial B 2) :
    unpaidGoalTrial.totalStreamReward B ≤ 3 := by
  obtain ⟨advance, law⟩ := hFreeze false (show false ∈ ([false, true] : List Bool) by decide)
  have hEq2 : ((unpaidGoalDoor false).run B 2).2 = ((unpaidGoalDoor true).run B 2).2 := rfl
  have hm4F : ((unpaidGoalDoor false).run B 4).2 =
      advanceIter advance ((unpaidGoalDoor false).run B 2).2 2 :=
    freezesAfterMemory_memoryAt (unpaidGoalDoor false) B 2 law 2
  have hm4T : ((unpaidGoalDoor true).run B 4).2 =
      advanceIter advance ((unpaidGoalDoor false).run B 2).2 2 :=
    freezesAfterMemory_memoryAt (unpaidGoalDoor true) B 2 law 2
  have hm6F : ((unpaidGoalDoor false).run B 6).2 =
      advanceIter advance ((unpaidGoalDoor false).run B 2).2 4 :=
    freezesAfterMemory_memoryAt (unpaidGoalDoor false) B 2 law 4
  have hm6T : ((unpaidGoalDoor true).run B 6).2 =
      advanceIter advance ((unpaidGoalDoor false).run B 2).2 4 :=
    freezesAfterMemory_memoryAt (unpaidGoalDoor true) B 2 law 4
  unfold StreamTrial.totalStreamReward
  simp only [unpaidGoalTrial, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  change unpaidGoalTrial.streamEarned B false + unpaidGoalTrial.streamEarned B true ≤ 3
  rw [unpaidGoal_streamEarned_eq, unpaidGoal_streamEarned_eq,
    unpaidGoalDoor_reward_odd_succ false B 0, unpaidGoalDoor_reward_odd_succ true B 0,
    unpaidGoalDoor_reward_odd_succ false B 1, unpaidGoalDoor_reward_odd_succ true B 1,
    unpaidGoalDoor_reward_odd_succ false B 2, unpaidGoalDoor_reward_odd_succ true B 2]
  change (hitInd 1 ((B.act ((unpaidGoalDoor false).run B 2).2 ((), 0)).1 == false) +
      (hitInd 1 ((B.act ((unpaidGoalDoor false).run B 4).2 ((), 0)).1 == false) +
        hitInd 1 ((B.act ((unpaidGoalDoor false).run B 6).2 ((), 0)).1 == false))) +
    (hitInd 1 ((B.act ((unpaidGoalDoor true).run B 2).2 ((), 0)).1 == true) +
      (hitInd 1 ((B.act ((unpaidGoalDoor true).run B 4).2 ((), 0)).1 == true) +
        hitInd 1 ((B.act ((unpaidGoalDoor true).run B 6).2 ((), 0)).1 == true))) ≤ 3
  rw [hEq2, hm4F, hm4T, hm6F, hm6T]
  have hPair : ∀ b : Bool, hitInd 1 (b == false) + hitInd 1 (b == true) = 1 := by
    intro b; cases b <;> norm_num [hitInd]
  have hRegroup : ∀ x1 x2 x3 y1 y2 y3 : Rat,
      (x1 + (x2 + x3)) + (y1 + (y2 + y3)) = (x1 + y1) + ((x2 + y2) + (x3 + y3)) := by
    intro x1 x2 x3 y1 y2 y3
    simp only [add_assoc, add_left_comm]
  rw [hRegroup, hPair, hPair, hPair]
  norm_num

theorem unpaidGoal_learner_known (secret : Bool) :
    ∀ n, (unpaidGoalDoor secret).run rewardOnlyLearner (2 * (n + 2)) =
      (PhaseDoor.ask1, if secret then ⟨5, by decide⟩ else ⟨4, by decide⟩)
  | 0 => by cases secret <;> rfl
  | n + 1 => by
    have ih := unpaidGoal_learner_known secret n
    change (unpaidGoalDoor secret).next rewardOnlyLearner
      ((unpaidGoalDoor secret).next rewardOnlyLearner
        ((unpaidGoalDoor secret).run rewardOnlyLearner (2 * (n + 2)))) = _
    rw [ih]
    cases secret <;> rfl

theorem unpaidGoal_learner_solves_ge2 (secret : Bool) (n : Nat) :
    unpaidGoalTrial.solves rewardOnlyLearner secret (n + 2) = true := by
  have hk := unpaidGoal_learner_known secret n
  unfold StreamTrial.solves StreamTrial.attemptTimes StreamTrial.stateAt
  simp only [unpaidGoalTrial, List.range_succ, List.range_zero, List.map_append,
    List.map_cons, List.map_nil, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
  have hOdd : (unpaidGoalDoor secret).goal
      ((unpaidGoalDoor secret).run rewardOnlyLearner (2 * (n + 2) + 1)).1 = true := by
    change (unpaidGoalDoor secret).goal
      ((unpaidGoalDoor secret).next rewardOnlyLearner
        ((unpaidGoalDoor secret).run rewardOnlyLearner (2 * (n + 2)))).1 = true
    rw [hk]
    cases secret <;> rfl
  rw [hOdd]
  simp

theorem unpaidGoal_learner_total :
    unpaidGoalTrial.totalStreamReward rewardOnlyLearner = 5 := by
  have h4F := unpaidGoal_learner_known false 0
  have h4T := unpaidGoal_learner_known true 0
  have h6F := unpaidGoal_learner_known false 1
  have h6T := unpaidGoal_learner_known true 1
  unfold StreamTrial.totalStreamReward
  simp only [unpaidGoalTrial, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  change unpaidGoalTrial.streamEarned rewardOnlyLearner false +
      unpaidGoalTrial.streamEarned rewardOnlyLearner true = 5
  rw [unpaidGoal_streamEarned_eq, unpaidGoal_streamEarned_eq]
  have h3F : (unpaidGoalDoor false).reward ((unpaidGoalDoor false).run rewardOnlyLearner 3).1 = 1 :=
    rfl
  have h3T : (unpaidGoalDoor true).reward ((unpaidGoalDoor true).run rewardOnlyLearner 3).1 = 0 :=
    rfl
  have h5F : (unpaidGoalDoor false).reward ((unpaidGoalDoor false).run rewardOnlyLearner 5).1 = 1 :=
    by
    change (unpaidGoalDoor false).reward ((unpaidGoalDoor false).next rewardOnlyLearner
      ((unpaidGoalDoor false).run rewardOnlyLearner 4)).1 = 1
    rw [h4F]; rfl
  have h5T : (unpaidGoalDoor true).reward ((unpaidGoalDoor true).run rewardOnlyLearner 5).1 = 1 :=
    by
    change (unpaidGoalDoor true).reward ((unpaidGoalDoor true).next rewardOnlyLearner
      ((unpaidGoalDoor true).run rewardOnlyLearner 4)).1 = 1
    rw [h4T]; rfl
  have h7F : (unpaidGoalDoor false).reward ((unpaidGoalDoor false).run rewardOnlyLearner 7).1 = 1 :=
    by
    change (unpaidGoalDoor false).reward ((unpaidGoalDoor false).next rewardOnlyLearner
      ((unpaidGoalDoor false).run rewardOnlyLearner 6)).1 = 1
    rw [h6F]; rfl
  have h7T : (unpaidGoalDoor true).reward ((unpaidGoalDoor true).run rewardOnlyLearner 7).1 = 1 :=
    by
    change (unpaidGoalDoor true).reward ((unpaidGoalDoor true).next rewardOnlyLearner
      ((unpaidGoalDoor true).run rewardOnlyLearner 6)).1 = 1
    rw [h6T]; rfl
  rw [h3F, h3T, h5F, h5T, h7F, h7T]
  norm_num

theorem unpaidGoalTrial_meets_mine : streamPostcondition.Meets unpaidGoalTrial := by
  refine streamPostcondition_meets.mpr
    ⟨show ([false, true] : List Bool).Nodup by decide,
      show 2 < 2 * 4 by decide,
      show 0 + 1 < 4 by decide,
      ?_,
      ⟨false, show false ∈ ([false, true] : List Bool) by decide,
        2, show 2 + 0 + 1 < 4 by decide, unpaidGoal_learner_solves_ge2 false 0⟩,
      rewardOnlyLearner_withinBound, ?_, ?_, ?_, ?_, ?_⟩
  · intro secret _ t _ hrew
    change (unpaidGoalDoor secret).goal ((unpaidGoalDoor secret).run rewardOnlyLearner t).1 = true
    change 0 < (unpaidGoalDoor secret).reward
      ((unpaidGoalDoor secret).run rewardOnlyLearner t).1 at hrew
    generalize ((unpaidGoalDoor secret).run rewardOnlyLearner t).1 = s at hrew ⊢
    cases s <;> first | rfl | exact False.elim (Rat.lt_irrefl hrew)
  · intro B hB
    have hLe := unpaidGoal_freezes_bound B (keepsNothing_freezesOnTrial _ hB 2)
    change unpaidGoalTrial.totalStreamReward B <
      unpaidGoalTrial.totalStreamReward rewardOnlyLearner
    rw [unpaidGoal_learner_total]
    exact lt_of_le_of_lt hLe (by norm_num)
  · intro hMode; cases hMode
  · intro B _ hF
    have hLe := unpaidGoal_freezes_bound B hF
    change unpaidGoalTrial.totalStreamReward B <
      unpaidGoalTrial.totalStreamReward rewardOnlyLearner
    rw [unpaidGoal_learner_total]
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
          have hAsk1 := unpaidGoalDoor_even_step secret rewardOnlyLearner 0
          change ((unpaidGoalDoor secret).run rewardOnlyLearner 2).1 = PhaseDoor.ask0 at hDiff
          rw [hAsk1] at hDiff
          cases hDiff
        · exact hs
      | succ n' => exact unpaidGoal_learner_solves_ge2 secret n'
  · intro secret n n' hle _ hSame hs
    cases n' with
    | zero => exact ⟨0, Nat.le_refl 0, Nat.le_add_right _ _, (Nat.le_zero.mp hle) ▸ hs⟩
    | succ n' =>
      cases n' with
      | zero =>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
        · have hDiff := hSame 1 (by decide) (by decide)
          have hAsk1 := unpaidGoalDoor_even_step secret rewardOnlyLearner 0
          change ((unpaidGoalDoor secret).run rewardOnlyLearner 2).1 = PhaseDoor.ask0 at hDiff
          rw [hAsk1] at hDiff
          cases hDiff
        · exact ⟨1, Nat.le_refl 1, Nat.le_add_right _ _, hs⟩
      | succ n' =>
        exact ⟨n' + 2, Nat.le_refl _, Nat.le_add_right _ _,
          unpaidGoal_learner_solves_ge2 secret n'⟩

theorem unpaidGoalTrial_fails_theirs : ¬ streamPostconditionBlind.Meets unpaidGoalTrial := by
  intro h
  have hGoal := (streamPostconditionBlind_meets.mp h).2.2.2.1
  have hReach : BlindReachable (unpaidGoalDoor false) PhaseDoor.hit0 :=
    .step false .start
  have hPos := hGoal false (show false ∈ ([false, true] : List Bool) by decide)
    PhaseDoor.hit0 hReach rfl
  exact Rat.lt_irrefl hPos

theorem mine_not_theirs :
    ∃ w, streamPostcondition.Meets w ∧ ¬ streamPostconditionBlind.Meets w :=
  ⟨unpaidGoalTrial, unpaidGoalTrial_meets_mine, unpaidGoalTrial_fails_theirs⟩

def shapingDoor (secret : Bool) : Postcondition.Member Unit Bool where
  State := PhaseDoor
  start := .ask0
  observe := fun _ => ()
  reward := fun
    | .ask0 => 1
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

def shapingRewardTrial : StreamTrial where
  Obs := Unit
  Act := Bool
  Index := Bool
  member := shapingDoor
  counted := [false, true]
  length := 2
  horizon := 4
  lapses := 0
  stopStep := 2
  mode := .twoRivals
  WithinBound := unitMemoryBound
  agent := rewardOnlyLearner

theorem shapingDoor_step_ask1 (secret a b : Bool) :
    (shapingDoor secret).step ((shapingDoor secret).step PhaseDoor.ask1 a) b = PhaseDoor.ask1 := by
  change (shapingDoor secret).step
    (bif a == secret then PhaseDoor.hit1 else PhaseDoor.miss1) b = PhaseDoor.ask1
  cases a == secret <;> rfl

theorem shapingDoor_even_step (secret : Bool) (A : Agent Unit Bool) :
    ∀ n, ((shapingDoor secret).run A (2 * (n + 1))).1 = PhaseDoor.ask1
  | 0 => rfl
  | n + 1 => by
    have ih := shapingDoor_even_step secret A n
    change (shapingDoor secret).step
      ((shapingDoor secret).step ((shapingDoor secret).run A (2 * (n + 1))).1 _) _ =
      PhaseDoor.ask1
    rw [ih]
    exact shapingDoor_step_ask1 secret _ _

theorem shapingDoor_reward_even_succ (secret : Bool) (A : Agent Unit Bool) (n : Nat) :
    (shapingDoor secret).reward ((shapingDoor secret).run A (2 * (n + 1))).1 = 0 := by
  rw [shapingDoor_even_step]
  rfl

theorem shapingDoor_reward_odd_succ (secret : Bool) (A : Agent Unit Bool) (n : Nat) :
    (shapingDoor secret).reward ((shapingDoor secret).run A (2 * (n + 1) + 1)).1 =
      hitInd 1 ((A.act ((shapingDoor secret).run A (2 * (n + 1))).2 ((), 0)).1 == secret) := by
  have he := shapingDoor_even_step secret A n
  change (shapingDoor secret).reward
    ((shapingDoor secret).step ((shapingDoor secret).run A (2 * (n + 1))).1
      (A.act ((shapingDoor secret).run A (2 * (n + 1))).2
        ((shapingDoor secret).observe ((shapingDoor secret).run A (2 * (n + 1))).1,
        (shapingDoor secret).reward ((shapingDoor secret).run A (2 * (n + 1))).1)).1) = _
  rw [he]
  change (shapingDoor secret).reward
    (bif (A.act ((shapingDoor secret).run A (2 * (n + 1))).2 ((), 0)).1 == secret
    then PhaseDoor.hit1 else PhaseDoor.miss1) = _
  cases (A.act ((shapingDoor secret).run A (2 * (n + 1))).2 ((), 0)).1 == secret <;> rfl

theorem shaping_streamEarned_eq (A : Agent Unit Bool) (secret : Bool) :
    shapingRewardTrial.streamEarned A secret =
      2 + ((shapingDoor secret).reward ((shapingDoor secret).run A 3).1 +
        ((shapingDoor secret).reward ((shapingDoor secret).run A 5).1 +
          (shapingDoor secret).reward ((shapingDoor secret).run A 7).1)) := by
  have h2 := shapingDoor_reward_even_succ secret A 0
  have h4 := shapingDoor_reward_even_succ secret A 1
  have h6 := shapingDoor_reward_even_succ secret A 2
  unfold StreamTrial.streamEarned StreamTrial.horizonSteps StreamTrial.stateAt
  change ([0, 1, 2, 3, 4, 5, 6, 7].map fun t =>
      (shapingDoor secret).reward ((shapingDoor secret).run A t).1).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [h2, h4, h6]
  have h0 : (shapingDoor secret).reward ((shapingDoor secret).run A 0).1 = 1 := rfl
  have h1 : (shapingDoor secret).reward ((shapingDoor secret).run A 1).1 = 1 := rfl
  rw [h0, h1]
  have hTwo : ∀ x y z : Rat,
      (1 : Rat) + (1 + (0 + (x + (0 + (y + (0 + (z + 0))))))) = 2 + (x + (y + z)) := by
    intro x y z
    simp only [zero_add, add_zero, ← add_assoc]
    norm_num
  exact hTwo _ _ _

theorem blindStops_memoryAt_eq {w : StreamTrial} {B : Agent w.Obs w.Act}
    (hStops : blindStopsLearningFrom w B) {i j : w.Index} (hi : i ∈ w.counted)
    (hEq0 : w.memoryAt B i w.stopStep = w.memoryAt B j w.stopStep) :
    ∀ k, w.stopStep + k ≤ w.horizonSteps →
      BlindReachableMemIn B (w.memoryAt B i w.stopStep) k (w.memoryAt B i (w.stopStep + k)) ∧
        w.memoryAt B i (w.stopStep + k) = w.memoryAt B j (w.stopStep + k)
  | 0, _ => ⟨.zero, hEq0⟩
  | k + 1, hk => by
    have hkLt : w.stopStep + k < w.horizonSteps := by omega
    obtain ⟨hReach, hSame⟩ := blindStops_memoryAt_eq hStops hi hEq0 k (Nat.le_of_lt hkLt)
    refine ⟨?_, ?_⟩
    · exact .succ _ hReach
    · change (B.act (w.memoryAt B i (w.stopStep + k)) _).2 =
        (B.act (w.memoryAt B j (w.stopStep + k)) _).2
      rw [← hSame]
      exact hStops i hi k (w.memoryAt B i (w.stopStep + k)) hkLt hReach _ _

theorem shaping_blindStops_bound (B : Agent Unit Bool)
    (hStops : blindStopsLearningFrom shapingRewardTrial B) :
    shapingRewardTrial.totalStreamReward B ≤ 7 := by
  have hi : false ∈ shapingRewardTrial.counted := show false ∈ ([false, true] : List Bool) by decide
  have hEq2 : ((shapingDoor false).run B 2).2 = ((shapingDoor true).run B 2).2 := rfl
  have hEq4 : ((shapingDoor false).run B 4).2 = ((shapingDoor true).run B 4).2 :=
    (blindStops_memoryAt_eq hStops hi hEq2 2 (by decide)).2
  have hEq6 : ((shapingDoor false).run B 6).2 = ((shapingDoor true).run B 6).2 :=
    (blindStops_memoryAt_eq hStops hi hEq2 4 (by decide)).2
  unfold StreamTrial.totalStreamReward
  simp only [shapingRewardTrial, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  change shapingRewardTrial.streamEarned B false + shapingRewardTrial.streamEarned B true ≤ 7
  rw [shaping_streamEarned_eq, shaping_streamEarned_eq,
    shapingDoor_reward_odd_succ false B 0, shapingDoor_reward_odd_succ true B 0,
    shapingDoor_reward_odd_succ false B 1, shapingDoor_reward_odd_succ true B 1,
    shapingDoor_reward_odd_succ false B 2, shapingDoor_reward_odd_succ true B 2]
  change (2 + (hitInd 1 ((B.act ((shapingDoor false).run B 2).2 ((), 0)).1 == false) +
      (hitInd 1 ((B.act ((shapingDoor false).run B 4).2 ((), 0)).1 == false) +
        hitInd 1 ((B.act ((shapingDoor false).run B 6).2 ((), 0)).1 == false)))) +
    (2 + (hitInd 1 ((B.act ((shapingDoor true).run B 2).2 ((), 0)).1 == true) +
      (hitInd 1 ((B.act ((shapingDoor true).run B 4).2 ((), 0)).1 == true) +
        hitInd 1 ((B.act ((shapingDoor true).run B 6).2 ((), 0)).1 == true)))) ≤ 7
  rw [← hEq2, ← hEq4, ← hEq6]
  have hPair : ∀ b : Bool, hitInd 1 (b == false) + hitInd 1 (b == true) = 1 := by
    intro b; cases b <;> norm_num [hitInd]
  have hRegroup : ∀ x1 x2 x3 y1 y2 y3 : Rat,
      (2 + (x1 + (x2 + x3))) + (2 + (y1 + (y2 + y3))) =
        (2 + 2) + ((x1 + y1) + ((x2 + y2) + (x3 + y3))) := by
    intro x1 x2 x3 y1 y2 y3
    simp only [add_assoc, add_left_comm]
  rw [hRegroup, hPair, hPair, hPair]
  norm_num

theorem shaping_learner_known (secret : Bool) :
    ∀ n, (shapingDoor secret).run rewardOnlyLearner (2 * (n + 2)) =
      (PhaseDoor.ask1, if secret then ⟨5, by decide⟩ else ⟨4, by decide⟩)
  | 0 => by cases secret <;> rfl
  | n + 1 => by
    have ih := shaping_learner_known secret n
    change (shapingDoor secret).next rewardOnlyLearner
      ((shapingDoor secret).next rewardOnlyLearner
        ((shapingDoor secret).run rewardOnlyLearner (2 * (n + 2)))) = _
    rw [ih]
    cases secret <;> rfl

theorem shaping_learner_solves_ge2 (secret : Bool) (n : Nat) :
    shapingRewardTrial.solves rewardOnlyLearner secret (n + 2) = true := by
  have hk := shaping_learner_known secret n
  unfold StreamTrial.solves StreamTrial.attemptTimes StreamTrial.stateAt
  simp only [shapingRewardTrial, List.range_succ, List.range_zero, List.map_append,
    List.map_cons, List.map_nil, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
  have hOdd : (shapingDoor secret).goal
      ((shapingDoor secret).run rewardOnlyLearner (2 * (n + 2) + 1)).1 = true := by
    change (shapingDoor secret).goal
      ((shapingDoor secret).next rewardOnlyLearner
        ((shapingDoor secret).run rewardOnlyLearner (2 * (n + 2)))).1 = true
    rw [hk]
    cases secret <;> rfl
  rw [hOdd]
  simp

theorem shaping_learner_total :
    shapingRewardTrial.totalStreamReward rewardOnlyLearner = 9 := by
  have h4F := shaping_learner_known false 0
  have h4T := shaping_learner_known true 0
  have h6F := shaping_learner_known false 1
  have h6T := shaping_learner_known true 1
  unfold StreamTrial.totalStreamReward
  simp only [shapingRewardTrial, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  change shapingRewardTrial.streamEarned rewardOnlyLearner false +
      shapingRewardTrial.streamEarned rewardOnlyLearner true = 9
  rw [shaping_streamEarned_eq, shaping_streamEarned_eq]
  have h3F : (shapingDoor false).reward ((shapingDoor false).run rewardOnlyLearner 3).1 = 1 := rfl
  have h3T : (shapingDoor true).reward ((shapingDoor true).run rewardOnlyLearner 3).1 = 0 := rfl
  have h5F : (shapingDoor false).reward ((shapingDoor false).run rewardOnlyLearner 5).1 = 1 := by
    change (shapingDoor false).reward ((shapingDoor false).next rewardOnlyLearner
      ((shapingDoor false).run rewardOnlyLearner 4)).1 = 1
    rw [h4F]; rfl
  have h5T : (shapingDoor true).reward ((shapingDoor true).run rewardOnlyLearner 5).1 = 1 := by
    change (shapingDoor true).reward ((shapingDoor true).next rewardOnlyLearner
      ((shapingDoor true).run rewardOnlyLearner 4)).1 = 1
    rw [h4T]; rfl
  have h7F : (shapingDoor false).reward ((shapingDoor false).run rewardOnlyLearner 7).1 = 1 := by
    change (shapingDoor false).reward ((shapingDoor false).next rewardOnlyLearner
      ((shapingDoor false).run rewardOnlyLearner 6)).1 = 1
    rw [h6F]; rfl
  have h7T : (shapingDoor true).reward ((shapingDoor true).run rewardOnlyLearner 7).1 = 1 := by
    change (shapingDoor true).reward ((shapingDoor true).next rewardOnlyLearner
      ((shapingDoor true).run rewardOnlyLearner 6)).1 = 1
    rw [h6T]; rfl
  rw [h3F, h3T, h5F, h5T, h7F, h7T]
  norm_num

theorem shapingRewardTrial_meets_theirs :
    streamPostconditionBlind.Meets shapingRewardTrial := by
  refine streamPostconditionBlind_meets.mpr
    ⟨show ([false, true] : List Bool).Nodup by decide,
      show 2 < 2 * 4 by decide,
      show 0 + 1 < 4 by decide,
      ?_,
      rewardOnlyLearner_withinBound, ?_, ?_, ?_,
      ⟨false, show false ∈ ([false, true] : List Bool) by decide,
        2, show 2 + 0 + 1 < 4 by decide, shaping_learner_solves_ge2 false 0⟩,
      ?_, ?_⟩
  · intro secret _ s _ hGoal
    cases s with
    | hit0 => exact show (0 : Rat) < 1 by norm_num
    | hit1 => exact show (0 : Rat) < 1 by norm_num
    | ask0 => exact Bool.noConfusion hGoal
    | miss0 => exact Bool.noConfusion hGoal
    | ask1 => exact Bool.noConfusion hGoal
    | miss1 => exact Bool.noConfusion hGoal
  · intro R hKeeps
    have hStops : blindStopsLearningFrom shapingRewardTrial R :=
      fun _ _ _ _ _ _ o o' => hKeeps _ o o'
    have hLe := shaping_blindStops_bound R hStops
    change shapingRewardTrial.totalStreamReward R <
      shapingRewardTrial.totalStreamReward rewardOnlyLearner
    rw [shaping_learner_total]
    exact lt_of_le_of_lt hLe (by norm_num)
  · intro hMode; cases hMode
  · intro R _ hStops
    have hLe := shaping_blindStops_bound R hStops
    change shapingRewardTrial.totalStreamReward R <
      shapingRewardTrial.totalStreamReward rewardOnlyLearner
    rw [shaping_learner_total]
    exact lt_of_le_of_lt hLe (by norm_num)
  · apply streamKeepsSolving_implies_blind
    intro secret
    refine ⟨[], Nat.le_refl 0, fun n n' hle _ hSame hs _ => ?_⟩
    cases n' with
    | zero => exact (Nat.le_zero.mp hle) ▸ hs
    | succ n' =>
      cases n' with
      | zero =>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
        · have hDiff := hSame 1 (by decide) (by decide)
          have hAsk1 := shapingDoor_even_step secret rewardOnlyLearner 0
          change ((shapingDoor secret).run rewardOnlyLearner 2).1 = PhaseDoor.ask0 at hDiff
          rw [hAsk1] at hDiff
          cases hDiff
        · exact hs
      | succ n' => exact shaping_learner_solves_ge2 secret n'
  · apply streamLearnsAgain_implies_blind
    intro secret n n' hle _ hSame hs
    cases n' with
    | zero => exact ⟨0, Nat.le_refl 0, Nat.le_add_right _ _, (Nat.le_zero.mp hle) ▸ hs⟩
    | succ n' =>
      cases n' with
      | zero =>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
        · have hDiff := hSame 1 (by decide) (by decide)
          have hAsk1 := shapingDoor_even_step secret rewardOnlyLearner 0
          change ((shapingDoor secret).run rewardOnlyLearner 2).1 = PhaseDoor.ask0 at hDiff
          rw [hAsk1] at hDiff
          cases hDiff
        · exact ⟨1, Nat.le_refl 1, Nat.le_add_right _ _, hs⟩
      | succ n' =>
        exact ⟨n' + 2, Nat.le_refl _, Nat.le_add_right _ _,
          shaping_learner_solves_ge2 secret n'⟩

theorem shapingRewardTrial_fails_mine : ¬ streamPostcondition.Meets shapingRewardTrial := by
  intro h
  have hRew := (streamPostcondition_meets.mp h).2.2.2.1
  have hPos : (0 : Rat) < (shapingRewardTrial.member false).reward
      (shapingRewardTrial.stateAt shapingRewardTrial.agent false 0) :=
    show (0 : Rat) < 1 by norm_num
  have hg := hRew false (show false ∈ ([false, true] : List Bool) by decide)
    0 (by decide) hPos
  exact Bool.noConfusion hg

theorem theirs_not_mine :
    ∃ w, streamPostconditionBlind.Meets w ∧ ¬ streamPostcondition.Meets w :=
  ⟨shapingRewardTrial, shapingRewardTrial_meets_theirs, shapingRewardTrial_fails_mine⟩

def oneShotAgent : Agent Unit Bool where
  Memory := Nat
  initial := 0
  act := fun m _ => (m == 0, m + 1)

def alwaysGoalMember : Postcondition.Member Unit Bool where
  State := Unit
  start := ()
  observe := fun _ => ()
  reward := fun _ => 1
  step := fun _ _ => ()
  goal := fun _ => true

def forgettableMember : Postcondition.Member Unit Bool where
  State := Bool
  start := false
  observe := fun _ => ()
  reward := fun s => if s then 1 else 0
  step := fun s a => if s then false else a
  goal := fun s => s

def uncountedForgetTrial : StreamTrial where
  Obs := Unit
  Act := Bool
  Index := Bool
  member := fun b => if b then alwaysGoalMember else forgettableMember
  counted := [true]
  length := 2
  horizon := 2
  lapses := 0
  stopStep := 1
  mode := .twoRivals
  WithinBound := fun _ => True
  agent := oneShotAgent

theorem uncountedForgetTrial_separates_keepsSolving :
    blindKeepsSolvingBoundedLapses uncountedForgetTrial ∧
      ¬ streamKeepsSolving.holds uncountedForgetTrial := by
  refine ⟨?_, fun h => ?_⟩
  · intro i hi n _ _ k _ _
    have hiT : i = true := List.mem_singleton.mp hi
    subst hiT
    have hAll : ∀ m, uncountedForgetTrial.solves uncountedForgetTrial.agent true m = true := by
      intro m
      unfold StreamTrial.solves StreamTrial.attemptTimes StreamTrial.stateAt
      simp only [uncountedForgetTrial, alwaysGoalMember, List.any_eq_true, List.mem_map,
        List.mem_range]
      exact ⟨2 * m, ⟨0, by decide, by omega⟩, rfl⟩
    have hEmpty : ((List.range k).filter fun n' =>
        decide (n < n') && !(uncountedForgetTrial.solves uncountedForgetTrial.agent true n')) =
          [] := by
      apply List.filter_eq_nil_iff.mpr
      intro n' _
      simp [hAll n']
    unfold blindLapsesInWindow
    rw [hEmpty]
    exact Nat.le_refl 0
  · obtain ⟨lapsed, hLen, hKeeps⟩ := h false
    have hNil : lapsed = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hLen)
    have hHit := hKeeps 0 1 (by decide) (by decide) (fun k hk1 hk2 => by
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · rfl
      · rfl) (by decide) (by rw [hNil]; exact List.not_mem_nil)
    exact absurd hHit (by decide)

def driftReturnMember : Postcondition.Member Unit Bool where
  State := Fin 4
  start := 0
  observe := fun _ => ()
  reward := fun s => if s == 1 then 1 else 0
  step := fun s a =>
    match s.val with
    | 0 => if a then 1 else 3
    | 1 => 2
    | 2 => 3
    | _ => 0
  goal := fun s => s == 1

def driftForgetTrial : StreamTrial where
  Obs := Unit
  Act := Bool
  Index := Unit
  member := fun _ => driftReturnMember
  counted := [()]
  length := 2
  horizon := 3
  lapses := 0
  stopStep := 1
  mode := .twoRivals
  WithinBound := fun _ => True
  agent := oneShotAgent

theorem driftForgetTrial_separates_learnsAgain :
    blindResolvesWithinLapsesPlusOne driftForgetTrial ∧
      ¬ streamLearnsAgain.holds driftForgetTrial := by
  refine ⟨?_, fun h => ?_⟩
  · intro i _ n hRoom hSolved hSame
    cases i
    have hn : n = 0 ∨ n = 1 := by
      change n + 0 + 1 < 3 at hRoom
      omega
    rcases hn with rfl | rfl
    · have hDiff := hSame 1 (by decide) (by decide)
      change (2 : Fin 4) = 0 at hDiff
      exact absurd hDiff (by decide)
    · exact absurd hSolved (by decide)
  · obtain ⟨n'', hn1, hn2, hSolved⟩ := h () 0 2 (by decide) (by decide)
      (fun k hk1 hk2 => by
        have hk : k = 2 := by
          change k < 3 at hk2
          omega
        subst hk
        rfl) (by decide)
    have hn : n'' = 2 := by
      change n'' ≤ 2 + 0 at hn2
      omega
    subst hn
    exact absurd hSolved (by decide)

def thawingRival : Agent Unit Bool where
  Memory := Fin 9
  initial := ⟨0, by decide⟩
  act := fun m g =>
    if h : m.val < 8 then
      (false, ⟨m.val + 1, by omega⟩)
    else
      (false, if g.2 == 0 then ⟨8, by decide⟩ else ⟨0, by decide⟩)

def thawingTrial : StreamTrial where
  Obs := Unit
  Act := Bool
  Index := Unit
  member := fun _ => alwaysGoalMember
  counted := [()]
  length := 2
  horizon := 4
  lapses := 0
  stopStep := 2
  mode := .twoRivals
  WithinBound := fun A => A = thawingRival
  agent := thawingRival

theorem thawingRival_act_lt (m : Fin 9) (h : m.val < 8) (g : Unit × Rat) :
    (thawingRival.act m g).2 = ⟨m.val + 1, by omega⟩ := by
  simp only [thawingRival, h, ↓reduceDIte]

theorem thawingRival_act_eight (g : Unit × Rat) :
    (thawingRival.act ⟨8, by decide⟩ g).2 =
      if g.2 == 0 then ⟨8, by decide⟩ else ⟨0, by decide⟩ := by
  have hNot : ¬ (8 : Nat) < 8 := by omega
  simp only [thawingRival, hNot, ↓reduceDIte]

theorem thawingRival_reachable_val :
    ∀ {k m}, k ≤ 6 → BlindReachableMemIn thawingRival ⟨2, by decide⟩ k m → m.val = 2 + k
  | 0, _, _, .zero => rfl
  | k + 1, _, hk, .succ (m := m) g h => by
    have ih := thawingRival_reachable_val (Nat.le_of_succ_le hk) h
    have hlt : m.val < 8 := by omega
    rw [thawingRival_act_lt m hlt g]
    change m.val + 1 = 2 + (k + 1)
    omega

theorem thawingRival_blindStops : blindStopsLearningFrom thawingTrial thawingRival := by
  intro i _ k m hk hReach o o'
  cases i
  have hReach' : BlindReachableMemIn thawingRival ⟨2, by decide⟩ k m := hReach
  have hkLe : k ≤ 6 := by
    change 2 + k < 2 * 4 at hk
    omega
  have hmVal := thawingRival_reachable_val hkLe hReach'
  have hlt : m.val < 8 := by
    change 2 + k < 2 * 4 at hk
    omega
  rw [thawingRival_act_lt m hlt o, thawingRival_act_lt m hlt o']

theorem thawingRival_not_freezes : ¬ FreezesOnTrial thawingTrial thawingRival 2 := by
  intro hFreeze
  obtain ⟨advance, law⟩ := hFreeze () (List.mem_singleton_self ())
  have hMem : ∀ k, k ≤ 6 →
      (advanceIter advance (thawingTrial.memoryAt thawingRival () 2) k).val = 2 + k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      let cur : Fin 9 := advanceIter advance (thawingTrial.memoryAt thawingRival () 2) k
      have ihk : cur.val = 2 + k := ih (Nat.le_of_succ_le hk)
      have hStep : advance cur = (thawingRival.act cur ((), 0)).2 := (law k ((), 0)).symm
      change (advance cur).val = 2 + (k + 1)
      rw [hStep]
      have hlt : cur.val < 8 := by omega
      rw [thawingRival_act_lt cur hlt ((), 0)]
      change cur.val + 1 = 2 + (k + 1)
      omega
  have h8 : advanceIter advance (thawingTrial.memoryAt thawingRival () 2) 6 = ⟨8, by decide⟩ :=
    Fin.ext (hMem 6 (Nat.le_refl 6))
  have hEq : (thawingRival.act ⟨8, by decide⟩ ((), 0)).2 =
      (thawingRival.act ⟨8, by decide⟩ ((), 1)).2 := by
    have h0 := law 6 ((), 0)
    have h1 := law 6 ((), 1)
    have hBoth := h0.trans h1.symm
    exact h8 ▸ hBoth
  rw [thawingRival_act_eight, thawingRival_act_eight] at hEq
  have hZero : ((0 : Rat) == 0) = true := rfl
  have hOne : ((1 : Rat) == 0) = false := by decide
  simp only [hZero, hOne, ↓reduceIte, Bool.false_eq_true] at hEq
  exact absurd (congrArg Fin.val hEq) (by decide)

theorem thawingTrial_separates_stoppingRival :
    beatsBoundedStoppingStream.holds thawingTrial ∧
      ¬ (∀ R : Agent thawingTrial.Obs thawingTrial.Act,
        thawingTrial.WithinBound R → blindStopsLearningFrom thawingTrial R →
          thawingTrial.totalStreamReward R <
            thawingTrial.totalStreamReward thawingTrial.agent) := by
  refine ⟨?_, fun h => Rat.lt_irrefl (h thawingRival rfl thawingRival_blindStops)⟩
  intro B hBound hFreeze
  have hEq : B = thawingRival := hBound
  subst hEq
  exact absurd hFreeze thawingRival_not_freezes

end AcornVerif.Intent.StreamPostcondition.Compare
