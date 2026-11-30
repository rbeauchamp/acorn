module

public import AcornVerif.Intent.Postcondition

@[expose] public section

namespace AcornVerif.Intent.Postcondition

open LeanIntent WorldInterface

def Member.world {Obs Act : Type} (M : Member Obs Act) : World where
  State := M.State
  Obs := Obs
  Act := Act
  start := M.start
  observe := M.observe
  reward := M.reward
  available := fun _ _ => True
  step := M.step

theorem run_reaches {Obs Act : Type} (M : Member Obs Act) (A : Agent Obs Act) :
    ∀ t, (couple M.world A).Reaches neverStop t (M.run A t).1 (M.run A t).2
  | 0 => .start
  | t + 1 => .next (run_reaches M A t) rfl

def learnerKeepsSomething : Consequence Trial :=
  ⟨"the agent keeps something of its experience", .entailment, fun w => ¬ KeepsNothing w.agent⟩

theorem learnerKeepsSomething_holds : learnerKeepsSomething.HoldsOf postcondition :=
  fun _ hw hk => not_earnsMore_of_keepsNothing hk (postcondition_meets.mp hw).2.1

def solvesMoreInTime : Consequence Trial :=
  ⟨"on some attempt that leaves more later attempts before the stated attempt than the stated \
    number of lapses, the agent solves more members than any agent that keeps nothing of its \
    experience solves on any attempt", .entailment, fun w =>
    ∃ n, n + w.lapses + 1 < w.horizon ∧
      ∀ B, KeepsNothing B → ∀ k, w.solvedCount B k < w.solvedCount w.agent n⟩

theorem solvesMoreInTime_holds : solvesMoreInTime.HoldsOf postcondition :=
  fun w hw =>
    let ⟨h1, ⟨n, room, hn⟩, _, _⟩ := postcondition_meets.mp hw
    ⟨n, room, fun B hB k => (h1 w.agent B (.inl rfl) (.inr hB) n k).mp (hn B hB k)⟩

def advantageSolvedAgain : Consequence Trial :=
  ⟨"each member the agent solves on the attempt of its advantage it solves again on a later \
    attempt before the stated attempt, where the member's later attempts start from the same \
    state", .entailment, fun w =>
    ∃ n, (∀ B, KeepsNothing B → ∀ k, w.classReward B k < w.classReward w.agent n) ∧
      ∀ i, w.solves w.agent i n = true → (∀ k, n < k → w.SameProblem i n k) →
        ∃ n', n < n' ∧ n' < w.horizon ∧ w.solves w.agent i n' = true⟩

theorem advantageSolvedAgain_holds : advantageSolvedAgain.HoldsOf postcondition :=
  fun w hw =>
    let ⟨_, ⟨n, room, more⟩, _, again⟩ := postcondition_meets.mp hw
    ⟨n, more, fun i solved same =>
      let ⟨n', low, high, hs⟩ := again i n (n + 1) (Nat.le_succ n) (by omega)
        (fun k later => same k later) solved
      ⟨n', low, by omega, hs⟩⟩

def shell {Obs Act : Type} (A : Agent Obs Act) : Agent Obs Act where
  Memory := Unit
  initial := ()
  act := fun _ o => ((A.act A.initial o).1, ())

theorem shell_keepsNothing {Obs Act : Type} (A : Agent Obs Act) : KeepsNothing (shell A) :=
  fun _ _ _ => rfl

def countsSomeMember : Consequence Trial :=
  ⟨"the class counts at least one member", .entailment, fun w => w.counted ≠ []⟩

theorem countsSomeMember_holds : countsSomeMember.HoldsOf postcondition := by
  intro w hw he
  obtain ⟨n, -, hn⟩ := (postcondition_meets.mp hw).2.1
  have h := hn (shell w.agent) (shell_keepsNothing _) n
  unfold Trial.classReward at h
  rw [he] at h
  exact Rat.lt_irrefl h

theorem fixed_fails : ¬ postcondition.Meets fixed := fun h =>
  not_earnsMore_of_keepsNothing (w := fixed) (always_keepsNothing true)
    (postcondition_meets.mp h).2.1

def rulesOutFixedAgent : Consequence Trial :=
  ⟨"the trial fixed, whose agent tries the same door on every attempt, is ruled out", .entailment,
    fun w => w ≠ fixed⟩

theorem rulesOutFixedAgent_holds : rulesOutFixedAgent.HoldsOf postcondition :=
  fun _ hw he => fixed_fails (he ▸ hw)

theorem unpaid_fails : ¬ postcondition.Meets unpaid := fun h => by
  have hlt : unpaid.classReward (always true) 0 < unpaid.classReward finder 1 :=
    ((postcondition_meets.mp h).1 finder (always true) (.inl rfl)
      (.inr (always_keepsNothing true)) 1 0).mpr (by decide)
  exact absurd hlt (by decide +kernel)

def rulesOutUnpaidGoals : Consequence Trial :=
  ⟨"the trial unpaid, whose members generate no reward at their goals, is ruled out", .entailment,
    fun w => w ≠ unpaid⟩

theorem rulesOutUnpaidGoals_holds : rulesOutUnpaidGoals.HoldsOf postcondition :=
  fun _ hw he => unpaid_fails (he ▸ hw)

theorem forgetful_fails : ¬ postcondition.Meets forgetful := fun h => by
  obtain ⟨lapsed, few, keeps⟩ := (postcondition_meets.mp h).2.2.1 true
  have none : lapsed = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp few)
  exact absurd (keeps 0 1 (by decide) (by decide)
    (fun k _ _ => doors_sameProblem List.sum 1 once true 0 k) rfl
    (by rw [none]; exact List.not_mem_nil)) (by decide)

def rulesOutSolvingOnce : Consequence Trial :=
  ⟨"the trial forgetful, whose agent solves a member on its first attempt and never again, is \
    ruled out", .entailment, fun w => w ≠ forgetful⟩

theorem rulesOutSolvingOnce_holds : rulesOutSolvingOnce.HoldsOf postcondition :=
  fun _ hw he => forgetful_fails (he ▸ hw)

def flash : Agent (Option Bool) Bool where
  Memory := Nat × Option Bool
  initial := (0, none)
  act := fun m o =>
    (if m.1 == 0 then true else if m.1 == 2 then m.2.getD true else !(m.2.getD true),
      (m.1 + 1, if m.1 == 1 then o.1 else m.2))

theorem flash_memory (pay : Rat) (b : Bool) :
    ∀ t, ((door pay b).run flash (t + 2)).2 = (t + 2, some b)
  | 0 => by cases b <;> rfl
  | t + 1 => by
    have ih := flash_memory pay b t
    show (flash.act ((door pay b).run flash (t + 2)).2 _).2 = _
    rw [ih]
    rfl

theorem flash_hits (total : List Rat → Rat) (pay : Rat) (X : Agent (Option Bool) Bool)
    (b : Bool) : (doors total pay X).solves flash b 1 = true := by
  rw [doors_solves]
  cases b <;> rfl

theorem flash_misses (total : List Rat → Rat) (pay : Rat) (X : Agent (Option Bool) Bool)
    (b : Bool) (n : Nat) : (doors total pay X).solves flash b (n + 2) = false := by
  have h : tried pay flash b (n + 2) = !b := by
    unfold tried
    have e : 2 * (n + 2) = 2 * n + 2 + 2 := by omega
    rw [e, flash_memory]
    rfl
  rw [doors_solves, h]
  cases b <;> rfl

def flashy : Trial := doors List.sum 1 flash

theorem flashy_earnsMore : earnsMoreInTime.holds flashy := by
  refine ⟨1, show 1 + 0 + 1 < 3 by decide, fun (B : Agent (Option Bool) Bool) hB k => ?_⟩
  show (doors List.sum 1 flash).classReward B k < (doors List.sum 1 flash).classReward flash 1
  rw [doors_classReward, doors_classReward, flash_hits, flash_hits, doors_solves, doors_solves,
    keepsNothing_tried 1 hB, keepsNothing_tried 1 hB]
  exact (fair_sum_one _ _ _ _).mpr (by cases guess B k <;> decide)

theorem flashy_fails : ¬ postcondition.Meets flashy := fun h => by
  obtain ⟨lapsed, few, keeps⟩ := (postcondition_meets.mp h).2.2.1 true
  have none : lapsed = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp few)
  have again := keeps 1 2 (by decide) (by decide)
    (fun k _ _ => doors_sameProblem List.sum 1 flash true 1 k) (flash_hits List.sum 1 flash true)
    (by rw [none]; exact List.not_mem_nil)
  exact Bool.noConfusion (again.symm.trans (flash_misses List.sum 1 flash true 0))

def rulesOutAdvantageOnce : Consequence Trial :=
  ⟨"the trial flashy, whose agent earns the advantage on its second attempt and solves no member \
    afterwards, is ruled out", .entailment, fun w => w ≠ flashy⟩

theorem rulesOutAdvantageOnce_holds : rulesOutAdvantageOnce.HoldsOf postcondition :=
  fun _ hw he => flashy_fails (he ▸ hw)

def uncounted : Trial := { base with counted := [] }

theorem uncounted_fails : ¬ postcondition.Meets uncounted := fun h =>
  countsSomeMember_holds _ h rfl

def noFirstAttemptAdvantage : Consequence Trial :=
  ⟨"on its first attempt the agent may earn no more than an agent that keeps nothing of its \
    experience", .possibility, fun w =>
    ∃ B, KeepsNothing B ∧ ¬ w.classReward B 0 < w.classReward w.agent 0⟩

theorem noFirstAttemptAdvantage_holds : noFirstAttemptAdvantage.HoldsOf postcondition :=
  ⟨base, base_meets, always true, always_keepsNothing true, by decide +kernel⟩

def firstAttemptMayFail : Consequence Trial :=
  ⟨"the agent may fail to solve a member on its first attempt", .possibility, fun w =>
    ∃ i, i ∈ w.counted ∧ w.solves w.agent i 0 = false⟩

theorem firstAttemptMayFail_holds : firstAttemptMayFail.HoldsOf postcondition :=
  ⟨base, base_meets, false, .tail _ (.head _), rfl⟩

theorem keepsSolving_of_lapses (w : Trial) (covered : w.horizon ≤ w.lapses + 1) :
    keepsSolving.holds w :=
  fun _ => ⟨List.range' 1 (w.horizon - 1), by rw [List.length_range']; omega,
    fun n n' hle before _ hs out => by
      have zero : n' = 0 := by
        rcases Nat.eq_zero_or_pos n' with h | h
        · exact h
        · exact absurd (List.mem_range'_1.mpr ⟨h, by omega⟩) out
      subst zero
      have first : n = 0 := Nat.le_zero.mp hle
      subst first
      exact hs⟩

theorem learnsAgain_of_lapses (w : Trial) (covered : w.horizon ≤ w.lapses + 1) :
    learnsAgain.holds w :=
  fun _ n n' hle room _ hs => by
    have zero : n' = 0 := by omega
    subst zero
    have first : n = 0 := Nat.le_zero.mp hle
    subst first
    exact ⟨0, Nat.le_refl 0, Nat.zero_le _, hs⟩

def hurried : Trial := { base with horizon := 2 }

theorem hurried_fails : ¬ postcondition.Meets hurried := fun h => by
  obtain ⟨n, room, more⟩ := (postcondition_meets.mp h).2.1
  have small : n + 0 + 1 < 2 := room
  have first : n = 0 := by omega
  subst first
  exact absurd (more (always true) (always_keepsNothing true) 0) (by decide +kernel)

def rulesOutLateAdvantage : Consequence Trial :=
  ⟨"the trial hurried, whose agent earns the advantage on the last attempt before the stated \
    attempt, is ruled out", .entailment, fun w => w ≠ hurried⟩

theorem rulesOutLateAdvantage_holds : rulesOutLateAdvantage.HoldsOf postcondition :=
  fun _ hw he => hurried_fails (he ▸ hw)

theorem unmet_of_lapses (w : Trial) (covered : w.horizon ≤ w.lapses + 1) :
    ¬ postcondition.Meets w := fun h => by
  obtain ⟨n, room, -⟩ := (postcondition_meets.mp h).2.1
  omega

theorem boundedPostcondition_of_postcondition {w : Trial} (distinct : w.counted.Nodup)
    (sameStart : ∀ i n k, w.SameProblem i n k) (h : postcondition.Meets w) :
    boundedPostcondition.Meets w := by
  obtain ⟨h1, ⟨n, room, hmore⟩, h3, h4⟩ := postcondition_meets.mp h
  exact boundedPostcondition_meets.mpr ⟨distinct,
    fun A B hA hB m k _ _ => h1 A B hA hB m k,
    ⟨n, room, fun B hB k _ => hmore B hB k⟩,
    h3,
    fun i m m' hle hroom _ hs => h4 i m m' hle hroom (fun k _ => sameStart i m k) hs⟩

theorem duplicateCounted_meets_postcondition : postcondition.Meets duplicateCounted := by
  have rewardEq : ∀ (A : Agent (Option Bool) Bool) (n : Nat),
      duplicateCounted.classReward A n =
        paid List.sum 1 ((doors List.sum 1 finder).solves A true n) +
          (paid List.sum 1 ((doors List.sum 1 finder).solves A true n) +
            (paid List.sum 1 ((doors List.sum 1 finder).solves A false n) + 0)) := by
    intro A n
    change (doors List.sum 1 finder).earned A true n +
        ((doors List.sum 1 finder).earned A true n +
          ((doors List.sum 1 finder).earned A false n + 0)) = _
    rw [doors_earned, doors_earned]
  have countEq : ∀ (A : Agent (Option Bool) Bool) (n : Nat),
      duplicateCounted.solvedCount A n =
        (bif (doors List.sum 1 finder).solves A true n then 1 else 0) +
          ((bif (doors List.sum 1 finder).solves A true n then 1 else 0) +
            (bif (doors List.sum 1 finder).solves A false n then 1 else 0)) := by
    intro A n
    show ([true, true, false].filter fun i => (doors List.sum 1 finder).solves A i n).length = _
    cases h1 : (doors List.sum 1 finder).solves A true n <;>
      cases h2 : (doors List.sum 1 finder).solves A false n <;>
        simp only [List.filter, h1, h2] <;> rfl
  refine postcondition_meets.mpr
    ⟨fun (A B : Agent (Option Bool) Bool) _ _ n k => ?_, ?_, ?_, ?_⟩
  · show duplicateCounted.classReward B k < duplicateCounted.classReward A n ↔
      duplicateCounted.solvedCount B k < duplicateCounted.solvedCount A n
    rw [rewardEq, rewardEq, countEq, countEq]
    cases (doors List.sum 1 finder).solves A true n <;>
      cases (doors List.sum 1 finder).solves A false n <;>
      cases (doors List.sum 1 finder).solves B true k <;>
      cases (doors List.sum 1 finder).solves B false k <;>
        decide +kernel
  · refine ⟨1, show 1 + 0 + 1 < 3 by decide, fun (B : Agent (Option Bool) Bool) hB k => ?_⟩
    show duplicateCounted.classReward B k < duplicateCounted.classReward finder 1
    rw [rewardEq, rewardEq, finder_solves List.sum 1 finder true 0,
      finder_solves List.sum 1 finder false 0, doors_solves, doors_solves,
      keepsNothing_tried 1 hB, keepsNothing_tried 1 hB]
    cases guess B k <;> decide +kernel
  · intro (b : Bool)
    refine ⟨[], Nat.le_refl 0, fun n n' hle _ _ hs _ => ?_⟩
    cases n' with
    | zero => exact (Nat.le_zero.mp hle) ▸ hs
    | succ n' => exact finder_solves List.sum 1 finder b n'
  · intro (b : Bool) n n' hle _ _ hs
    cases n' with
    | zero => exact ⟨0, Nat.le_refl 0, Nat.le_add_right _ _, (Nat.le_zero.mp hle) ▸ hs⟩
    | succ n' => exact ⟨n' + 1, Nat.le_refl _, Nat.le_add_right _ _,
        finder_solves List.sum 1 finder b n'⟩

theorem duplicateCounted_fails_bounded : ¬ boundedPostcondition.Meets duplicateCounted := fun h =>
  (by simp [countedDistinct, duplicateCounted, base, doors] :
    ¬ countedDistinct.holds duplicateCounted) (boundedPostcondition_meets.mp h).1

def timedDoor (latePay : Rat) (b : Bool) : Member (Option Bool) Bool where
  State := Door × Nat
  start := (.ask, 0)
  observe := fun s =>
    match s.1 with
    | .ask => none
    | .hit => some true
    | .miss => some false
  reward := fun s =>
    match s.1 with
    | .hit => if s.2 < 6 then 1 else latePay
    | _ => 0
  step := fun s a =>
    match s.1 with
    | .ask => (bif a == b then .hit else .miss, s.2 + 1)
    | _ => (.ask, s.2 + 1)
  goal := fun s =>
    match s.1 with
    | .hit => true
    | _ => false

theorem timedDoor_run (latePay : Rat) (b : Bool) (A : Agent (Option Bool) Bool) :
    ∀ t, t ≤ 6 →
      ((timedDoor latePay b).run A t).1 = (((door 1 b).run A t).1, t) ∧
        ((timedDoor latePay b).run A t).2 = ((door 1 b).run A t).2
  | 0, _ => ⟨rfl, rfl⟩
  | t + 1, ht => by
    obtain ⟨ihs, ihm⟩ := timedDoor_run latePay b A t (Nat.le_of_succ_le ht)
    have hlt : t < 6 := Nat.lt_of_succ_le ht
    have hobs : (timedDoor latePay b).observe ((timedDoor latePay b).run A t).1 =
        (door 1 b).observe ((door 1 b).run A t).1 := by
      rw [ihs]
      cases ((door 1 b).run A t).1 <;> rfl
    have hrew : (timedDoor latePay b).reward ((timedDoor latePay b).run A t).1 =
        (door 1 b).reward ((door 1 b).run A t).1 := by
      rw [ihs]
      cases ((door 1 b).run A t).1 <;> simp [timedDoor, door, hlt]
    refine ⟨?_, ?_⟩
    · show (timedDoor latePay b).step ((timedDoor latePay b).run A t).1
          (A.act ((timedDoor latePay b).run A t).2
            ((timedDoor latePay b).observe ((timedDoor latePay b).run A t).1,
              (timedDoor latePay b).reward ((timedDoor latePay b).run A t).1)).1 =
        ((door 1 b).step ((door 1 b).run A t).1
          (A.act ((door 1 b).run A t).2
            ((door 1 b).observe ((door 1 b).run A t).1,
              (door 1 b).reward ((door 1 b).run A t).1)).1, t + 1)
      rw [hobs, hrew, ihs, ihm]
      cases ((door 1 b).run A t).1 <;> rfl
    · show (A.act ((timedDoor latePay b).run A t).2
          ((timedDoor latePay b).observe ((timedDoor latePay b).run A t).1,
            (timedDoor latePay b).reward ((timedDoor latePay b).run A t).1)).2 = _
      rw [hobs, hrew, ihm]
      rfl

def postHorizonRival : Trial where
  Obs := Option Bool
  Act := Bool
  Index := Bool
  member := timedDoor 10
  counted := [true, false]
  length := 2
  total := List.sum
  horizon := 3
  lapses := 0
  agent := finder

theorem postHorizonRival_solves_before (b : Bool) (A : Agent (Option Bool) Bool)
    (n : Nat) (hn : n < 3) :
    postHorizonRival.solves A b n = base.solves A b n := by
  have h0 := (timedDoor_run 10 b A (2 * n) (by omega)).1
  have h1 := (timedDoor_run 10 b A (2 * n + 1) (by omega)).1
  show ((timedDoor 10 b).goal ((timedDoor 10 b).run A (2 * n)).1 ||
      ((timedDoor 10 b).goal ((timedDoor 10 b).run A (2 * n + 1)).1 || false)) =
    ((door 1 b).goal ((door 1 b).run A (2 * n)).1 ||
      ((door 1 b).goal ((door 1 b).run A (2 * n + 1)).1 || false))
  rw [h0, h1]
  cases ((door 1 b).run A (2 * n)).1 <;> cases ((door 1 b).run A (2 * n + 1)).1 <;> rfl

theorem postHorizonRival_earned_before (b : Bool) (A : Agent (Option Bool) Bool)
    (n : Nat) (hn : n < 3) :
    postHorizonRival.earned A b n = base.earned A b n := by
  have h0 := (timedDoor_run 10 b A (2 * n) (by omega)).1
  have h1 := (timedDoor_run 10 b A (2 * n + 1) (by omega)).1
  have hlt0 : 2 * n < 6 := by omega
  have hlt1 : 2 * n + 1 < 6 := by omega
  show (timedDoor 10 b).reward ((timedDoor 10 b).run A (2 * n)).1 +
      ((timedDoor 10 b).reward ((timedDoor 10 b).run A (2 * n + 1)).1 + 0) =
    (door 1 b).reward ((door 1 b).run A (2 * n)).1 +
      ((door 1 b).reward ((door 1 b).run A (2 * n + 1)).1 + 0)
  rw [h0, h1]
  cases ((door 1 b).run A (2 * n)).1 <;> cases ((door 1 b).run A (2 * n + 1)).1 <;>
    simp [timedDoor, door, hlt0, hlt1]

theorem postHorizonRival_meets_bounded : boundedPostcondition.Meets postHorizonRival := by
  have hbase := boundedPostcondition_meets.mp base_meets_bounded
  have hcr : ∀ (A : Agent (Option Bool) Bool) n, n < 3 →
      postHorizonRival.classReward A n = base.classReward A n := by
    intro A n hn
    show postHorizonRival.earned A true n + (postHorizonRival.earned A false n + 0) =
      base.earned A true n + (base.earned A false n + 0)
    rw [postHorizonRival_earned_before true A n hn, postHorizonRival_earned_before false A n hn]
  have hsc : ∀ (A : Agent (Option Bool) Bool) n, n < 3 →
      postHorizonRival.solvedCount A n = base.solvedCount A n := by
    intro A n hn
    show ([true, false].filter fun i => postHorizonRival.solves A i n).length =
      ([true, false].filter fun i => base.solves A i n).length
    rw [show (fun i => postHorizonRival.solves A i n) = fun i => base.solves A i n from
      funext fun i => postHorizonRival_solves_before i A n hn]
    rfl
  refine boundedPostcondition_meets.mpr
    ⟨by simp [countedDistinct, postHorizonRival],
      fun (A B : Agent (Option Bool) Bool) hA hB n k hn hk => ?_, ?_, ?_, ?_⟩
  · show postHorizonRival.classReward B k < postHorizonRival.classReward A n ↔
      postHorizonRival.solvedCount B k < postHorizonRival.solvedCount A n
    have hn3 : n < 3 := hn
    have hk3 : k < 3 := hk
    rw [hcr B k hk3, hcr A n hn3, hsc B k hk3, hsc A n hn3]
    exact hbase.2.1 A B hA hB n k hn3 hk3
  · refine ⟨1, show 1 + 0 + 1 < 3 by decide,
      fun (B : Agent (Option Bool) Bool) hB k hk => ?_⟩
    have hk3 : k < 3 := hk
    show postHorizonRival.classReward B k < postHorizonRival.classReward finder 1
    rw [hcr B k hk3, hcr finder 1 (by decide)]
    change (doors List.sum 1 finder).classReward B k <
      (doors List.sum 1 finder).classReward finder 1
    rw [doors_classReward, doors_classReward, finder_solves List.sum 1 finder true 0,
      finder_solves List.sum 1 finder false 0, doors_solves, doors_solves,
      keepsNothing_tried 1 hB, keepsNothing_tried 1 hB]
    exact (fair_sum_one _ _ _ _).mpr (by cases guess B k <;> decide)
  · intro (b : Bool)
    refine ⟨[], Nat.le_refl 0, fun n n' hle hlt _ hs _ => ?_⟩
    have hlt3 : n' < 3 := hlt
    show postHorizonRival.solves finder b n' = true
    rw [postHorizonRival_solves_before b finder n' hlt3]
    cases n' with
    | zero =>
      have hz : n = 0 := Nat.le_zero.mp hle
      subst hz
      have hs0 : postHorizonRival.solves finder b 0 = true := hs
      rwa [postHorizonRival_solves_before b finder 0 (by decide)] at hs0
    | succ n' => exact finder_solves List.sum 1 finder b n'
  · intro (b : Bool) n n' hle hroom _ hs
    have hlt3 : n' < 3 := by
      have hr : n' + 0 < 3 := hroom
      omega
    cases n' with
    | zero => exact ⟨0, Nat.le_refl 0, Nat.le_add_right _ _, (Nat.le_zero.mp hle) ▸ hs⟩
    | succ n' =>
      refine ⟨n' + 1, Nat.le_refl _, Nat.le_add_right _ _, ?_⟩
      show postHorizonRival.solves finder b (n' + 1) = true
      rw [postHorizonRival_solves_before b finder (n' + 1) hlt3]
      exact finder_solves List.sum 1 finder b n'

theorem postHorizonRival_fails_postcondition : ¬ postcondition.Meets postHorizonRival := by
  intro h
  obtain ⟨n, hroom, hmore⟩ := (postcondition_meets.mp h).2.1
  have hn : n < 3 := by
    have hr : n + 0 + 1 < 3 := hroom
    omega
  have hlt : postHorizonRival.classReward (always true) 3 < postHorizonRival.classReward finder n :=
    hmore (always true) (always_keepsNothing true) 3
  have hRival : postHorizonRival.classReward (always true) 3 = 10 := by decide +kernel
  have hAgent : postHorizonRival.classReward finder n = base.classReward finder n := by
    show postHorizonRival.earned finder true n + (postHorizonRival.earned finder false n + 0) =
      base.earned finder true n + (base.earned finder false n + 0)
    rw [postHorizonRival_earned_before true finder n hn,
      postHorizonRival_earned_before false finder n hn]
  rw [hRival, hAgent] at hlt
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
    exact absurd hlt (by decide +kernel)

def driftTrueDoor : Member (Option Bool) Bool where
  State := Door × Bool
  start := (.ask, false)
  observe := fun s =>
    match s.1 with
    | .ask => none
    | .hit => some true
    | .miss => some false
  reward := fun s =>
    match s.1 with
    | .hit => 1
    | _ => 0
  step := fun s a =>
    match s.1 with
    | .ask => (bif a == true then .hit else .miss, s.2)
    | .hit => (.ask, s.2)
    | .miss => (.ask, true)
  goal := fun s =>
    match s.1 with
    | .hit => true
    | _ => false

def postHorizonDrift : Trial where
  Obs := Option Bool
  Act := Bool
  Index := Unit
  member := fun _ => driftTrueDoor
  counted := [()]
  length := 2
  total := List.sum
  horizon := 3
  lapses := 0
  agent := flash

theorem postHorizonDrift_escapes_learnsAgain :
    learnsAgain.holds postHorizonDrift ∧ ¬ learnsAgainBeforeHorizon.holds postHorizonDrift := by
  refine ⟨fun u n n' hle hroom hall _ => ?_, fun h => ?_⟩
  · have hlt : n' < 3 := by
      have hr : n' + 0 < 3 := hroom
      omega
    have hsame : (driftTrueDoor.run flash 6).1 = (driftTrueDoor.run flash (2 * n)).1 :=
      hall 3 (by omega)
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
    · have bad : (Door.ask, true) = (Door.ask, false) := hsame
      cases bad
    · have bad : (Door.ask, true) = (Door.ask, false) := hsame
      cases bad
    · have bad : (Door.ask, true) = (Door.ask, false) := hsame
      cases bad
  · obtain ⟨m, hm1, hm2, hsol⟩ := h () 1 2 (by decide) (by decide)
      (fun k hk1 hk2 => by
        have hk3 : k < 3 := hk2
        have hk : k = 2 := by omega
        subst hk
        rfl)
      (by decide)
    have hm2' : m ≤ 2 + 0 := hm2
    have hm : m = 2 := by omega
    subst hm
    exact absurd hsol (by decide)

def boundedLearnerKeepsSomething : Consequence Trial :=
  ⟨"the agent keeps something of its experience", .entailment, fun w => ¬ KeepsNothing w.agent⟩

theorem boundedLearnerKeepsSomething_holds :
    boundedLearnerKeepsSomething.HoldsOf boundedPostcondition :=
  fun _ hw hk => not_earnsMoreBefore_of_keepsNothing hk (boundedPostcondition_meets.mp hw).2.2.1

def boundedSolvesMoreBeforeHorizon : Consequence Trial :=
  ⟨"on some attempt that leaves more later attempts before the stated attempt than the stated \
    number of lapses, the agent solves more members than any agent that keeps nothing of its \
    experience solves on any attempt before that stated attempt", .entailment, fun w =>
    ∃ n, n + w.lapses + 1 < w.horizon ∧
      ∀ B, KeepsNothing B → ∀ k, k < w.horizon → w.solvedCount B k < w.solvedCount w.agent n⟩

theorem boundedSolvesMoreBeforeHorizon_holds :
    boundedSolvesMoreBeforeHorizon.HoldsOf boundedPostcondition :=
  fun w hw =>
    let ⟨_, h1, ⟨n, room, hn⟩, _, _⟩ := boundedPostcondition_meets.mp hw
    ⟨n, room, fun B hB k hk =>
      (h1 w.agent B (.inl rfl) (.inr hB) n k (by omega) hk).mp (hn B hB k hk)⟩

def boundedAdvantageSolvedAgain : Consequence Trial :=
  ⟨"each member the agent solves on the attempt of its advantage it solves again on a later \
    attempt before the stated attempt, where the member's later attempts before the horizon start \
    from the same state", .entailment, fun w =>
    ∃ n, (∀ B, KeepsNothing B → ∀ k, k < w.horizon → w.classReward B k < w.classReward w.agent n) ∧
      ∀ i, w.solves w.agent i n = true →
        (∀ k, n < k → k < w.horizon → w.SameProblem i n k) →
        ∃ n', n < n' ∧ n' < w.horizon ∧ w.solves w.agent i n' = true⟩

theorem boundedAdvantageSolvedAgain_holds :
    boundedAdvantageSolvedAgain.HoldsOf boundedPostcondition :=
  fun w hw =>
    let ⟨_, _, ⟨n, room, more⟩, _, again⟩ := boundedPostcondition_meets.mp hw
    ⟨n, more, fun i solved same =>
      let ⟨n', low, high, hs⟩ := again i n (n + 1) (Nat.le_succ n) (by omega)
        (fun k later before => same k later before) solved
      ⟨n', low, by omega, hs⟩⟩

theorem bounded_unmet_of_lapses (w : Trial) (covered : w.horizon ≤ w.lapses + 1) :
    ¬ boundedPostcondition.Meets w := fun h => by
  obtain ⟨n, room, -⟩ := (boundedPostcondition_meets.mp h).2.2.1
  omega

end AcornVerif.Intent.Postcondition
