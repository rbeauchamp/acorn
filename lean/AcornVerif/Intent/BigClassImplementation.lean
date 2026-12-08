module

public import AcornVerif.CurrentGridWorld
public import AcornVerif.MissionVisits
public import AcornVerif.Intent.Decisions
public import AcornVerif.Intent.BigClassGridTerrain

@[expose] public section

namespace AcornVerif.Intent.BigClassImplementation

open Acorn Acorn.Features Acorn.Handcrafted
open AcornVerif.Coverage AcornVerif.CurrentGridWorld AcornVerif.MissionVisits
open AcornVerif.CurrentStep AcornVerif.CurrentGoals AcornVerif.CurrentWorld
open AcornVerif.Intent AcornVerif.Intent.Decisions AcornVerif.Intent.BigClass
open AcornVerif.Intent.BigClassGridTerrain

abbrev WorldStepFn : Type :=
  {config : Acorn.Host.WorldConfig} → Acorn.Host.World config → Acorn.Host.Action →
    Except Acorn.Host.WorldError (Acorn.Host.World config × Acorn.Host.StepResult)

def advanceWith (worldStep : WorldStepFn) {config : Host.WorldConfig}
    (live : Live config) (action : Kernel.Act Grid.interface) : Option (Live config) :=
  match worldStep live.world (Host.Action.fromIndex action.val) with
  | .ok (next, result) => some ⟨next, result.raw⟩
  | .error _ => none

def gridWorldWith (worldStep : WorldStepFn) (config : Host.WorldConfig)
    (mode : TaskFeatureMode) : Kernel.World Grid.interface where
  State := Option (Live config)
  step := fun state action => state.bind (advanceWith worldStep · action)
  percept := percept mode

theorem gridWorldWith_worldStep_eq (config : Host.WorldConfig) (mode : TaskFeatureMode) :
    gridWorldWith (@Acorn.Host.World.step) config mode = gridWorld config mode :=
  rfl

private theorem world_observe_eq_of_physical_task {config : Host.WorldConfig}
    (w₁ w₂ : Host.World config) (hphys : physical w₁ = physical w₂)
    (htask : w₁.taskObservation = w₂.taskObservation) :
    w₁.observe = w₂.observe := by
  cases w₁ with
  | mk t1 b1 g1 gs1 h1 d1 f1 r1 =>
    cases w₂ with
    | mk t2 b2 g2 gs2 h2 d2 f2 r2 =>
      simp only [physical, Host.World.mk.injEq] at hphys
      obtain ⟨rfl, rfl, -, -, rfl, rfl, rfl, rfl⟩ := hphys
      unfold Host.World.observe
      dsimp only
      rw [htask]
      rfl

private theorem sensed_eq_of_physical_task {config : Host.WorldConfig}
    (w₁ w₂ : Host.World config) (hphys : physical w₁ = physical w₂)
    (htask : w₁.taskObservation = w₂.taskObservation) :
    sensed w₁ = sensed w₂ := by
  unfold sensed
  rw [world_observe_eq_of_physical_task w₁ w₂ hphys htask]

private theorem find_taskObservation_eq {config : Host.WorldConfig} (world : Host.World config)
    (target : Host.Position) (installed : world.goal = some (.find target)) :
    world.taskObservation = .find (Rng.hash3 5 0 0) world.goalSatisfied := by
  unfold Host.World.goalSatisfied Host.World.taskObservation
  rw [installed]
  exact find_observe target world.body.position.position world.body.inventory
    (world.time.toNat - world.goalStart.toNat).toUInt64

def bigClassMinDist : Nat := 7

def bigClassCap : Nat := 45

def InBigClassAnnulus (pos : Host.Position) : Prop :=
  bigClassMinDist ≤ (pos.x.val - 512).natAbs + (pos.y.val - 512).natAbs ∧
    (pos.x.val - 512).natAbs + (pos.y.val - 512).natAbs ≤ bigClassCap

abbrev BigClassTarget : Type :=
  { pos : Host.Position // InBigClassAnnulus pos }

def BigClassTarget.toBoxPosition (target : BigClassTarget) : Host.BoxPosition bigClassConfig :=
  have hmem : (target.val.x.val - 512).natAbs + (target.val.y.val - 512).natAbs ≤ 45 :=
    target.property.2
  ⟨⟨target.val.x.val.toNat, by rw [bigClassConfig_side]; omega⟩,
   ⟨target.val.y.val.toNat, by rw [bigClassConfig_side]; omega⟩⟩

theorem BigClassTarget.toBoxPosition_position (target : BigClassTarget) :
    target.toBoxPosition.position = target.val := by
  have hmem : (target.val.x.val - 512).natAbs + (target.val.y.val - 512).natAbs ≤ 45 :=
    target.property.2
  cases target with
  | mk pos prop =>
    cases pos with
    | mk px py =>
      simp only [toBoxPosition, Host.BoxPosition.position, Host.Position.mk.injEq]
      exact ⟨Subtype.ext (by dsimp at hmem ⊢; omega), Subtype.ext (by dsimp at hmem ⊢; omega)⟩

theorem BigClassTarget.boxDist_le (target : BigClassTarget) :
    boxDist (Host.BoxPosition.center bigClassConfig) target.toBoxPosition ≤ bigClassCap := by
  have hmem : (target.val.x.val - 512).natAbs + (target.val.y.val - 512).natAbs ≤ 45 :=
    target.property.2
  unfold boxDist toBoxPosition bigClassCap
  rw [bigClassConfig_center_x, bigClassConfig_center_y]
  dsimp only
  omega

theorem BigClassTarget.not_inGoalBox_center (target : BigClassTarget) :
    ¬ InGoalBox target.val (Host.BoxPosition.center bigClassConfig).position := by
  intro hin
  have hmem : 7 ≤ (target.val.x.val - 512).natAbs + (target.val.y.val - 512).natAbs :=
    target.property.1
  have hcx : (Host.BoxPosition.center bigClassConfig).position.x.val = 512 := by
    change ((Host.BoxPosition.center bigClassConfig).x.val : Int) = 512
    rw [bigClassConfig_center_x]
    rfl
  have hcy : (Host.BoxPosition.center bigClassConfig).position.y.val = 512 := by
    change ((Host.BoxPosition.center bigClassConfig).y.val : Int) = 512
    rw [bigClassConfig_center_y]
    rfl
  unfold InGoalBox FeatureConstants.reachRadius at hin
  rw [hcx, hcy] at hin
  omega

def ringNE (k : Nat) : List (Int × Int) :=
  (List.range (k + 1)).map fun (j : Nat) => ((j : Int), ((k + 1 - j : Nat) : Int))

def ringSE (k : Nat) : List (Int × Int) :=
  (List.range (k + 1)).map fun (j : Nat) => (((k + 1 - j : Nat) : Int), -(j : Int))

def ringSW (k : Nat) : List (Int × Int) :=
  (List.range (k + 1)).map fun (j : Nat) => (-(j : Int), -((k + 1 - j : Nat) : Int))

def ringNW (k : Nat) : List (Int × Int) :=
  (List.range (k + 1)).map fun (j : Nat) => (-((k + 1 - j : Nat) : Int), (j : Int))

def ringOffsets (k : Nat) : List (Int × Int) :=
  ringNE k ++ ringSE k ++ ringSW k ++ ringNW k

private theorem ringNE_mem (k : Nat) (p : Int × Int) (hp : p ∈ ringNE k) :
    0 ≤ p.1 ∧ 0 < p.2 ∧ p.1.natAbs + p.2.natAbs = k + 1 := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
  have hlt := List.mem_range.mp hj
  dsimp only
  omega

private theorem ringSE_mem (k : Nat) (p : Int × Int) (hp : p ∈ ringSE k) :
    0 < p.1 ∧ p.2 ≤ 0 ∧ p.1.natAbs + p.2.natAbs = k + 1 := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
  have hlt := List.mem_range.mp hj
  dsimp only
  omega

private theorem ringSW_mem (k : Nat) (p : Int × Int) (hp : p ∈ ringSW k) :
    p.1 ≤ 0 ∧ p.2 < 0 ∧ p.1.natAbs + p.2.natAbs = k + 1 := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
  have hlt := List.mem_range.mp hj
  dsimp only
  omega

private theorem ringNW_mem (k : Nat) (p : Int × Int) (hp : p ∈ ringNW k) :
    p.1 < 0 ∧ 0 ≤ p.2 ∧ p.1.natAbs + p.2.natAbs = k + 1 := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
  have hlt := List.mem_range.mp hj
  dsimp only
  omega

private theorem ringOffsets_norm (k : Nat) (p : Int × Int) (hp : p ∈ ringOffsets k) :
    p.1.natAbs + p.2.natAbs = k + 1 := by
  simp only [ringOffsets, List.mem_append] at hp
  rcases hp with ((h | h) | h) | h
  · exact (ringNE_mem k p h).2.2
  · exact (ringSE_mem k p h).2.2
  · exact (ringSW_mem k p h).2.2
  · exact (ringNW_mem k p h).2.2

private theorem ringOffsets_length (k : Nat) : (ringOffsets k).length = 4 * (k + 1) := by
  simp only [ringOffsets, ringNE, ringSE, ringSW, ringNW, List.length_append, List.length_map,
    List.length_range]
  omega

private theorem ringOffsets_nodup (k : Nat) : (ringOffsets k).Nodup := by
  have hNE : (ringNE k).Nodup :=
    (List.nodup_range (n := k + 1)).map fun a b h => by
      have := congrArg Prod.fst h; omega
  have hSE : (ringSE k).Nodup :=
    (List.nodup_range (n := k + 1)).map fun a b h => by
      have := congrArg Prod.snd h; omega
  have hSW : (ringSW k).Nodup :=
    (List.nodup_range (n := k + 1)).map fun a b h => by
      have := congrArg Prod.fst h; omega
  have hNW : (ringNW k).Nodup :=
    (List.nodup_range (n := k + 1)).map fun a b h => by
      have := congrArg Prod.snd h; omega
  unfold ringOffsets
  rw [List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨hNE, hSE, ?_⟩, hSW, ?_⟩, hNW, ?_⟩
  · intro a ha b hb hab
    subst hab
    have h1 := ringNE_mem k a ha
    have h2 := ringSE_mem k a hb
    omega
  · intro a ha b hb hab
    subst hab
    have h3 := ringSW_mem k a hb
    rcases List.mem_append.mp ha with h1 | h2
    · have := ringNE_mem k a h1; omega
    · have := ringSE_mem k a h2; omega
  · intro a ha b hb hab
    subst hab
    have h4 := ringNW_mem k a hb
    simp only [List.mem_append] at ha
    rcases ha with (h1 | h2) | h3
    · have := ringNE_mem k a h1; omega
    · have := ringSE_mem k a h2; omega
    · have := ringSW_mem k a h3; omega

def annulusOffsets (lo : Nat) : Nat → List (Int × Int)
  | 0 => []
  | n + 1 => annulusOffsets lo n ++ ringOffsets (lo + n)

theorem annulusOffsets_norm :
    ∀ (lo n : Nat) (p : Int × Int), p ∈ annulusOffsets lo n →
      lo + 1 ≤ p.1.natAbs + p.2.natAbs ∧ p.1.natAbs + p.2.natAbs ≤ lo + n
  | _, 0, _, hp => nomatch hp
  | lo, n + 1, p, hp => by
    rcases List.mem_append.mp hp with h1 | h2
    · have h := annulusOffsets_norm lo n p h1
      omega
    · have h := ringOffsets_norm (lo + n) p h2
      omega

theorem annulusOffsets_length :
    ∀ (lo n : Nat), (annulusOffsets lo n).length = 2 * n * (2 * lo + n + 1)
  | _, 0 => (Nat.zero_mul _).symm
  | lo, n + 1 => by
    simp only [annulusOffsets, List.length_append, annulusOffsets_length lo n,
      ringOffsets_length (lo + n)]
    simp only [Nat.mul_add, Nat.add_mul]
    omega

theorem annulusOffsets_nodup : ∀ (lo n : Nat), (annulusOffsets lo n).Nodup
  | _, 0 => List.nodup_nil
  | lo, n + 1 => by
    rw [annulusOffsets, List.nodup_append]
    refine ⟨annulusOffsets_nodup lo n, ringOffsets_nodup (lo + n), fun a ha b hb hab => ?_⟩
    subst hab
    have h1 := annulusOffsets_norm lo n a ha
    have h2 := ringOffsets_norm (lo + n) a hb
    omega

def offsetToTarget (p : Int × Int)
    (hp : bigClassMinDist ≤ p.1.natAbs + p.2.natAbs ∧ p.1.natAbs + p.2.natAbs ≤ bigClassCap) :
    BigClassTarget :=
  ⟨⟨⟨512 + p.1, by unfold bigClassCap at hp; omega⟩,
    ⟨512 + p.2, by unfold bigClassCap at hp; omega⟩⟩, by
    unfold InBigClassAnnulus
    dsimp only
    omega⟩

def bigClassCounted : List BigClassTarget :=
  (annulusOffsets 6 39).attach.map fun ⟨p, hp⟩ =>
    offsetToTarget p (annulusOffsets_norm 6 39 p hp)

theorem bigClassCounted_length : bigClassCounted.length = 4056 := by
  unfold bigClassCounted
  rw [List.length_map, List.length_attach, annulusOffsets_length 6 39]

theorem bigClassCounted_nodup : bigClassCounted.Nodup := by
  unfold bigClassCounted
  refine (annulusOffsets_nodup 6 39).attach.map ?_
  intro a b heq
  cases a with
  | mk p hp =>
    cases b with
    | mk q hq =>
      have hx : 512 + p.1 = 512 + q.1 :=
        congrArg (fun t : BigClassTarget => t.val.x.val) heq
      have hy : 512 + p.2 = 512 + q.2 :=
        congrArg (fun t : BigClassTarget => t.val.y.val) heq
      apply Subtype.ext
      apply Prod.ext
      · change p.1 = q.1; omega
      · change p.2 = q.2; omega

def bigClassStart (target : BigClassTarget) : Option (Live bigClassConfig) :=
  some ⟨(Host.World.empty bigClassConfig).setGoal (.find target.val), {}⟩

def bigClassFamily (worldStep : WorldStepFn) : Kernel.WorldClass Grid.interface where
  Index := BigClassTarget
  world := fun _ => gridWorldWith worldStep bigClassConfig .complete
  start := bigClassStart

def bigClassGoals (worldStep : WorldStepFn) : (bigClassFamily worldStep).Goals :=
  fun _ =>
    ⟨fun state => ∃ live, state = some live ∧ live.world.goalSatisfied = true, bigClassCap⟩

def bigClassMet : Option (Live bigClassConfig) → Bool
  | some live => live.world.goalSatisfied
  | none => false

def bigClassPay (percept : Percept Grid.interface) : ℚ :=
  if percept.frame.achieved then 1 else 0

def bigClassWaitAgent : Kernel.Agent Grid.interface where
  Memory := Unit
  initial := ()
  act := fun _ _ => (code .wait, ())

def bigClass10View (worldStep : WorldStepFn) : Postcondition.Trial :=
  visitsTrial (bigClassFamily worldStep) bigClassCap (bigClassCap + 2) 0
    bigClassPay (fun _ => bigClassMet) bigClassCounted bigClassWaitAgent

private theorem bigClass_pays_step (live : Live bigClassConfig)
    (action : Kernel.Act Grid.interface) :
    bigClassPay (CurrentGridWorld.percept .complete
        (advanceWith (@Acorn.Host.World.step) live action)) =
      if bigClassMet (advanceWith (@Acorn.Host.World.step) live action) then (1 : ℚ) else 0 := by
  unfold advanceWith
  cases hstep : live.world.step (Host.Action.fromIndex action.val) with
  | error e => rfl
  | ok pair =>
    obtain ⟨next, events⟩ := pair
    have hcomp := Host.World.step_completion live.world next _ events hstep
    dsimp only [bigClassPay, bigClassMet, CurrentGridWorld.percept, Host.StepResult.raw]
    rw [hcomp]
    rfl

private theorem bigClass_paysAtGoals :
    PaysAtGoals (bigClassFamily (@Acorn.Host.World.step))
      (bigClassGoals (@Acorn.Host.World.step)) bigClassPay (fun _ => bigClassMet) where
  reads := fun _ state => by
    cases state with
    | none => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h, _⟩ => nomatch h⟩
    | some live =>
      exact ⟨fun h => ⟨live, rfl, h⟩, fun ⟨_, heq, h⟩ => Option.some.inj heq ▸ h⟩
  pays := fun _ state action =>
    match state with
    | none => rfl
    | some live => bigClass_pays_step live action
  quiet := fun _ => rfl

private def nowhere : Host.Position :=
  ⟨⟨-4, by decide +kernel⟩, ⟨-4, by decide +kernel⟩⟩

private theorem nowhere_unsatisfied (world : Host.World bigClassConfig)
    (installed : world.goal = some (.find nowhere)) :
    world.goalSatisfied = false := by
  cases hg : world.goalSatisfied with
  | false => rfl
  | true =>
    have hin := (find_goal_iff world nowhere installed).mp hg
    unfold InGoalBox Host.BoxPosition.position FeatureConstants.reachRadius nowhere at hin
    dsimp only at hin
    omega

private theorem start_unsatisfied (target : BigClassTarget) :
    ((Host.World.empty bigClassConfig).setGoal (.find target.val)).goalSatisfied = false := by
  cases hg : ((Host.World.empty bigClassConfig).setGoal (.find target.val)).goalSatisfied with
  | false => rfl
  | true =>
    have hin := (find_goal_iff _ target.val rfl).mp hg
    exact False.elim (target.not_inGoalBox_center hin)

private def refWorld : Kernel.World Grid.interface :=
  gridWorldWith (@Acorn.Host.World.step) bigClassConfig .complete

private def refOrigin : Option (Live bigClassConfig) :=
  some ⟨(Host.World.empty bigClassConfig).setGoal (.find nowhere), {}⟩

private theorem ref_path_physical (target : BigClassTarget)
    (actions : ℕ → Kernel.Act Grid.interface) :
    ∀ t,
      match Kernel.path refWorld (bigClassStart target) actions t,
            Kernel.path refWorld refOrigin actions t with
      | none, none => True
      | some l₁, some l₂ =>
        physical l₁.world = physical l₂.world ∧
          l₁.world.goal = some (.find target.val) ∧
          l₂.world.goal = some (.find nowhere) ∧
          (1 ≤ t → l₁.world.goalSatisfied = false → l₁.carried = l₂.carried)
      | _, _ => False
  | 0 => ⟨rfl, rfl, rfl, fun h => absurd h (Nat.not_succ_le_zero 0)⟩
  | t + 1 => by
    have ih := ref_path_physical target actions t
    dsimp only [Kernel.path]
    cases h1 : Kernel.path refWorld (bigClassStart target) actions t with
    | none =>
      cases h2 : Kernel.path refWorld refOrigin actions t with
      | none => trivial
      | some l₂ => rw [h1, h2] at ih; exact False.elim ih
    | some l₁ =>
      cases h2 : Kernel.path refWorld refOrigin actions t with
      | none => rw [h1, h2] at ih; exact False.elim ih
      | some l₂ =>
        rw [h1, h2] at ih
        obtain ⟨hphys, hg₁, hg₂, _⟩ := ih
        dsimp only [refWorld, gridWorldWith, Option.bind_some, advanceWith]
        let act := Host.Action.fromIndex (actions t).val
        have hsp1 := step_physical l₁.world act
        have hsp2 := step_physical l₂.world act
        rw [hphys] at hsp1
        cases hstep1 : l₁.world.step act with
        | error e1 =>
          rw [hstep1] at hsp1
          cases hstep2 : l₂.world.step act with
          | error e2 => trivial
          | ok p2 =>
            rw [hstep2] at hsp2
            dsimp only at hsp1 hsp2
            have hcontra := hsp1.symm.trans hsp2
            cases hcontra
        | ok p1 =>
          obtain ⟨next1, ev1⟩ := p1
          rw [hstep1] at hsp1
          cases hstep2 : l₂.world.step act with
          | error e2 =>
            rw [hstep2] at hsp2
            dsimp only at hsp1 hsp2
            have hcontra := hsp1.symm.trans hsp2
            cases hcontra
          | ok p2 =>
            obtain ⟨next2, ev2⟩ := p2
            rw [hstep2] at hsp2
            have hpair := Except.ok.inj (hsp1.symm.trans hsp2)
            have hnp : physical next1 = physical next2 := (Prod.mk.inj hpair).1
            have hev0 : ({ ev1 with done := false } : Host.StepResult) =
                { ev2 with done := false } := (Prod.mk.inj hpair).2
            have hng1 : next1.goal = some (.find target.val) :=
              (Host.World.step_goal l₁.world next1 act ev1 hstep1).1.trans hg₁
            have hng2 : next2.goal = some (.find nowhere) :=
              (Host.World.step_goal l₂.world next2 act ev2 hstep2).1.trans hg₂
            refine ⟨hnp, hng1, hng2, fun _ hunsat1 => ?_⟩
            have hd1 : ev1.done = false :=
              (Host.World.step_completion l₁.world next1 act ev1 hstep1).trans hunsat1
            have hd2 : ev2.done = false :=
              (Host.World.step_completion l₂.world next2 act ev2 hstep2).trans
                (nowhere_unsatisfied next2 hng2)
            have heq1 : ev1 = { ev1 with done := false } := by
              cases ev1
              simp only [Host.StepResult.mk.injEq, and_true] at hd1 ⊢
              exact hd1
            have heq2 : ev2 = { ev2 with done := false } := by
              cases ev2
              simp only [Host.StepResult.mk.injEq, and_true] at hd2 ⊢
              exact hd2
            exact congrArg Host.StepResult.raw ((heq1.trans hev0).trans heq2.symm)

private theorem bigClass_conceals :
    Kernel.Conceals (bigClassFamily (@Acorn.Host.World.step))
      (bigClassGoals (@Acorn.Host.World.step)) refWorld refOrigin := by
  intro target actions time unmet
  change refWorld.percept (Kernel.path refWorld (bigClassStart target) actions time) =
    refWorld.percept (Kernel.path refWorld refOrigin actions time)
  have hpair := ref_path_physical target actions time
  cases h1 : Kernel.path refWorld (bigClassStart target) actions time with
  | none =>
    cases h2 : Kernel.path refWorld refOrigin actions time with
    | none => rfl
    | some l₂ => rw [h1, h2] at hpair; exact False.elim hpair
  | some l₁ =>
    cases h2 : Kernel.path refWorld refOrigin actions time with
    | none => rw [h1, h2] at hpair; exact False.elim hpair
    | some l₂ =>
      rw [h1, h2] at hpair
      obtain ⟨hphys, hg₁, hg₂, hcar⟩ := hpair
      change CurrentGridWorld.percept .complete (some l₁) =
        CurrentGridWorld.percept .complete (some l₂)
      have hunsat1 : l₁.world.goalSatisfied = false := by
        cases time with
        | zero =>
          cases Option.some.inj h1
          exact start_unsatisfied target
        | succ t =>
          cases hg : l₁.world.goalSatisfied with
          | false => rfl
          | true =>
            exact False.elim (unmet (t + 1) (Nat.succ_pos t) (Nat.le_refl _) ⟨l₁, h1, hg⟩)
      have hunsat2 : l₂.world.goalSatisfied = false := nowhere_unsatisfied l₂.world hg₂
      have htask : l₁.world.taskObservation = l₂.world.taskObservation := by
        rw [find_taskObservation_eq l₁.world target.val hg₁,
          find_taskObservation_eq l₂.world nowhere hg₂, hunsat1, hunsat2]
      have hobs : sensed l₁.world = sensed l₂.world :=
        sensed_eq_of_physical_task l₁.world l₂.world hphys htask
      have hcarried : l₁.carried = l₂.carried := by
        cases time with
        | zero =>
          cases Option.some.inj h1
          cases Option.some.inj h2
          rfl
        | succ t =>
          exact hcar (Nat.succ_pos t) hunsat1
      simp only [CurrentGridWorld.percept, hobs, hcarried]

private theorem path_gridWorldWith_eq_gridWorld (config : Host.WorldConfig)
    (mode : TaskFeatureMode) (start : Option (Live config))
    (actions : ℕ → Kernel.Act Grid.interface) :
    ∀ t, Kernel.path (gridWorldWith (@Acorn.Host.World.step) config mode) start actions t =
      Kernel.path (gridWorld config mode) start actions t
  | 0 => rfl
  | t + 1 => by
    change (Kernel.path (gridWorldWith (@Acorn.Host.World.step) config mode)
        start actions t).bind (advanceWith (@Acorn.Host.World.step) · (actions t)) =
      (Kernel.path (gridWorld config mode) start actions t).bind (advance · (actions t))
    rw [path_gridWorldWith_eq_gridWorld config mode start actions t]
    rfl

private def findClass (config : Host.WorldConfig) (mode : TaskFeatureMode) (live : Live config) :
    Kernel.WorldClass Grid.interface where
  Index := Host.Position
  world := fun _ => gridWorld config mode
  start := fun target => some ⟨live.world.setGoal (.find target), live.carried⟩

private theorem find_met_swept (config : Host.WorldConfig) (mode : TaskFeatureMode)
    (live : Live config) (cap : ℕ) (actions : ℕ → Kernel.Act Grid.interface)
    (target : Host.Position)
    (met : (completion config mode cap).MetBy
      (some ⟨live.world.setGoal (.find target), live.carried⟩) actions) :
    tile target ∈ swept 3 (walk (physical live.world) actions) cap := by
  obtain ⟨time, -, high, final, reached, done⟩ := met
  have installed : final.world.goal = some (.find target) :=
    path_goal mode ⟨live.world.setGoal (.find target), live.carried⟩ final actions time reached
  have inside : InGoalBox target final.world.body.position.position :=
    (find_goal_iff final.world target installed).mp done
  have track := path_physical mode ⟨live.world.setGoal (.find target), live.carried⟩ actions time
  rw [reached] at track
  have here : walk (physical live.world) actions time = tile final.world.body.position.position :=
    walk_live (physical live.world) (physical final.world) actions time track.symm
  have near : tile target ∈ box 3 (walk (physical live.world) actions time) := by
    rw [here]
    exact box_of_goalBox target _ inside
  exact box_subset_swept 3 _ cap time high near

private theorem find_covered (config : Host.WorldConfig) (mode : TaskFeatureMode)
    (live : Live config) (cap : ℕ) :
    Kernel.Covered (findClass config mode live) (fun _ => completion config mode cap)
      (49 + 7 * cap) := by
  intro actions solved each
  have inside : solved.image tile ⊆ swept 3 (walk (physical live.world) actions) cap := by
    intro point member
    obtain ⟨target, chosen, rfl⟩ := Finset.mem_image.mp member
    exact find_met_swept config mode live cap actions target (each target chosen)
  calc solved.card
      = (solved.image tile).card := (Finset.card_image_of_injective solved tile_injective).symm
    _ ≤ (swept 3 (walk (physical live.world) actions) cap).card := Finset.card_le_card inside
    _ ≤ (2 * 3 + 1) * (2 * 3 + 1) + (2 * 3 + 1) * cap :=
        card_swept 3 _ cap (fun index _ => walk_near _ actions index)
    _ = 49 + 7 * cap := rfl

private theorem bigClass_covered :
    Kernel.Covered (bigClassFamily (@Acorn.Host.World.step))
      (Kernel.visitGoals (bigClassGoals (@Acorn.Host.World.step)) bigClassCap)
      (49 + 7 * bigClassCap) := by
  intro actions solved each
  let imgs : Finset Host.Position := solved.image Subtype.val
  have heach : ∀ pos ∈ imgs,
      (completion bigClassConfig .complete bigClassCap).MetBy
        (some ⟨(Host.World.empty bigClassConfig).setGoal (.find pos), {}⟩) actions := by
    intro pos hpos
    obtain ⟨target, hmem, rfl⟩ := Finset.mem_image.mp hpos
    obtain ⟨time, low, high, live, hpath, hsat⟩ := each target hmem
    change Kernel.path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig .complete)
      (bigClassStart target) actions time = some live at hpath
    rw [path_gridWorldWith_eq_gridWorld] at hpath
    exact ⟨time, low, high, live, hpath, hsat⟩
  have hcov : imgs.card ≤ 49 + 7 * bigClassCap :=
    find_covered bigClassConfig .complete
      ⟨Host.World.empty bigClassConfig, {}⟩ bigClassCap actions imgs heach
  have hcard : imgs.card = solved.card :=
    Finset.card_image_of_injective solved Subtype.val_injective
  exact hcard ▸ hcov

private theorem bigClass_feasible :
    ∀ target : BigClassTarget,
      Kernel.Feasible
        (Kernel.visitGoals (bigClassGoals (@Acorn.Host.World.step)) bigClassCap target)
        (bigClassStart target) := by
  intro target
  have hfeas :
      Kernel.Feasible (completion bigClassConfig .complete bigClassCap)
        (some ⟨(Host.World.empty bigClassConfig).setGoal (.find target.val), {}⟩) := by
    rw [feasible_iff_replay]
    obtain ⟨actions, final, hlow, hhigh, hadv, hsat⟩ :=
      bigClass_find_feasible target.toBoxPosition target.boxDist_le
    rw [target.toBoxPosition_position] at hadv
    exact ⟨actions, final, hlow, hhigh, hadv, hsat⟩
  obtain ⟨actions, time, low, high, live, hpath, hsat⟩ := hfeas
  rw [← path_gridWorldWith_eq_gridWorld] at hpath
  exact ⟨actions, time, low, high, live, hpath, hsat⟩

theorem worldStep_meets_bigClass10 :
    bigClass10Deliverable.record.Meets (bigClass10View (@Acorn.Host.World.step)) := by
  refine visits_bigWithShare (bigClassFamily (@Acorn.Host.World.step))
    (bigClassGoals (@Acorn.Host.World.step)) bigClassCap (bigClassCap + 2) 0 10
    (49 + 7 * bigClassCap) bigClassPay (fun _ => bigClassMet) bigClassCounted bigClassWaitAgent
    bigClass_paysAtGoals bigClass_conceals bigClass_covered bigClass_feasible
    bigClassCounted_nodup ?_
  refine ⟨by decide +kernel, ?_, ?_⟩
  · change 0 < bigClassCounted.length
    rw [bigClassCounted_length]
    decide +kernel
  · change 10 * (49 + 7 * bigClassCap) ≤ bigClassCounted.length
    rw [bigClassCounted_length]
    decide +kernel

def targetA : BigClassTarget :=
  ⟨⟨⟨519, by decide +kernel⟩, ⟨512, by decide +kernel⟩⟩,
    by unfold InBigClassAnnulus bigClassMinDist bigClassCap; decide +kernel⟩

def targetB : BigClassTarget :=
  ⟨⟨⟨520, by decide +kernel⟩, ⟨512, by decide +kernel⟩⟩,
    by unfold InBigClassAnnulus bigClassMinDist bigClassCap; decide +kernel⟩

def constNoOpWorldStep : WorldStepFn :=
  fun world _ => .ok (world, {})

private theorem constNoOp_foldl_world (target : BigClassTarget) :
    ∀ (acts : List (Kernel.Act Grid.interface))
      (s : Option (Live bigClassConfig) × Fin (bigClassCap + 1)),
      (∃ carried, s.1 = some ⟨(Host.World.empty bigClassConfig).setGoal (.find target.val),
        carried⟩) →
      ∃ carried',
        (afterActions ((bigClass10View @constNoOpWorldStep).member target) s acts).1 =
          some ⟨(Host.World.empty bigClassConfig).setGoal (.find target.val), carried'⟩
  | [], s, hs => hs
  | act :: rest, s, ⟨carried, hs⟩ => by
    apply constNoOp_foldl_world target rest
    change ∃ c, ((Kernel.visits
        (gridWorldWith @constNoOpWorldStep bigClassConfig .complete)
        (bigClassStart target) bigClassCap).step s act).1 =
      some ⟨(Host.World.empty bigClassConfig).setGoal (.find target.val), c⟩
    unfold Kernel.visits
    dsimp only
    split
    · rw [hs]
      exact ⟨({} : Host.StepResult).raw, rfl⟩
    · exact ⟨{}, rfl⟩

theorem bigClass10View_refutes_const :
    ¬ bigClass10Deliverable.record.Meets (bigClass10View @constNoOpWorldStep) := by
  intro hMeets
  obtain ⟨hReach, -, -, -, -⟩ := bigClassWithShare_meets.mp hMeets
  obtain ⟨acts, _, hgoal⟩ :=
    hReach (WorldInterface.always (code .wait)) targetA 0
  have hstart : (bigClass10View @constNoOpWorldStep).stateAt
      (WorldInterface.always (code .wait)) targetA
      ((bigClass10View @constNoOpWorldStep).length * 0) =
      (bigClassStart targetA, ⟨0, Nat.succ_pos bigClassCap⟩) := by
    rw [Nat.mul_zero]
    rfl
  rw [hstart] at hgoal
  obtain ⟨carried', hworld⟩ := constNoOp_foldl_world targetA acts
    (bigClassStart targetA, ⟨0, Nat.succ_pos bigClassCap⟩) ⟨{}, rfl⟩
  have hfalse : ((Host.World.empty bigClassConfig).setGoal (.find targetA.val)).goalSatisfied =
      false := start_unsatisfied targetA
  have hg' : (decide (1 ≤ (afterActions ((bigClass10View @constNoOpWorldStep).member targetA)
      (bigClassStart targetA, ⟨0, Nat.succ_pos bigClassCap⟩) acts).2.val) &&
      bigClassMet (afterActions ((bigClass10View @constNoOpWorldStep).member targetA)
        (bigClassStart targetA, ⟨0, Nat.succ_pos bigClassCap⟩) acts).1) = true := hgoal
  have hmet : bigClassMet (afterActions ((bigClass10View @constNoOpWorldStep).member targetA)
      (bigClassStart targetA, ⟨0, Nat.succ_pos bigClassCap⟩) acts).1 = false :=
    (congrArg bigClassMet hworld).trans hfalse
  have hba : (decide (1 ≤ (afterActions ((bigClass10View @constNoOpWorldStep).member targetA)
      (bigClassStart targetA, ⟨0, Nat.succ_pos bigClassCap⟩) acts).2.val) && false) = true :=
    (congrArg (fun b => decide (1 ≤ (afterActions
      ((bigClass10View @constNoOpWorldStep).member targetA)
      (bigClassStart targetA, ⟨0, Nat.succ_pos bigClassCap⟩) acts).2.val) && b) hmet).symm.trans
      hg'
  rw [Bool.and_false] at hba
  exact Bool.noConfusion hba

theorem bigClass10View_no_const_impl :
    ¬ ∃ v : LeanIntent.ImplementationVia bigClass10Deliverable bigClass10View,
      @Eq WorldStepFn v.subject @constNoOpWorldStep :=
  LeanIntent.ImplementationVia.refutes bigClass10View_refutes_const

theorem bigClass10View_nonConstant :
    bigClass10View @constNoOpWorldStep ≠ bigClass10View (@Acorn.Host.World.step) :=
  fun h => bigClass10View_refutes_const
    ((congrArg bigClass10Deliverable.record.Meets h).mpr worldStep_meets_bigClass10)

def wrongDoneWorldStep : WorldStepFn :=
  fun world action =>
    match Acorn.Host.World.step world action with
    | .ok (next, result) =>
      let done :=
        match world.goal with
        | some (.find target) =>
          if target.x.val == targetA.val.x.val && target.y.val == targetA.val.y.val then
            true
          else
            result.done
        | _ => result.done
      .ok (next, { result with done := done })
    | .error refusal => .error refusal

private theorem wrongDone_wait_unsatisfied (target : BigClassTarget)
    (next : Host.World bigClassConfig) (res : Host.StepResult)
    (hstep : ((Host.World.empty bigClassConfig).setGoal (.find target.val)).step .wait =
      .ok (next, res)) :
    next.goalSatisfied = false := by
  have hpos : next.body.position = Host.BoxPosition.center bigClassConfig :=
    step_stays _ next .wait res hstep rfl
  have hgoal : next.goal = some (.find target.val) :=
    (Host.World.step_goal _ next .wait res hstep).1
  cases hg : next.goalSatisfied with
  | false => rfl
  | true =>
    have hin := (find_goal_iff next target.val hgoal).mp hg
    rw [hpos] at hin
    exact False.elim (target.not_inGoalBox_center hin)

private theorem bigClass10View_observe_achieved (worldStep : WorldStepFn)
    (target : BigClassTarget) (next : Host.World bigClassConfig) (res : Host.StepResult)
    (step : Fin (bigClassCap + 1)) :
    (((bigClass10View worldStep).member target).observe
      (some ⟨next, res.raw⟩, step)).frame.achieved = res.done :=
  rfl

private theorem wrongDone_step1 (target : BigClassTarget) :
    ∃ next res,
      ((Host.World.empty bigClassConfig).setGoal (.find target.val)).step .wait =
        .ok (next, res) ∧
      (bigClass10View @wrongDoneWorldStep).stateAt
        (WorldInterface.always (code .wait)) target 1 =
        (some ⟨next, ({ res with
          done :=
            if target.val.x.val == targetA.val.x.val && target.val.y.val == targetA.val.y.val then
              true
            else
              res.done }).raw⟩, ⟨1, by decide +kernel⟩) := by
  let w0 := (Host.World.empty bigClassConfig).setGoal (.find target.val)
  have hok := admissible_step_isOk bigClassConfig_admissible w0 .wait
  cases hstep : w0.step .wait with
  | error e => rw [hstep] at hok; cases hok
  | ok pair =>
    obtain ⟨next, res⟩ := pair
    refine ⟨next, res, rfl, ?_⟩
    change (Kernel.visits
      (gridWorldWith @wrongDoneWorldStep bigClassConfig .complete)
      (bigClassStart target) bigClassCap).step
      (bigClassStart target, ⟨0, Nat.succ_pos bigClassCap⟩) (code .wait) = _
    have hlt : (0 : Nat) < bigClassCap := by decide +kernel
    simp only [Kernel.visits, dite_eq_left hlt, gridWorldWith, bigClassStart, Option.bind_some,
      advanceWith, wrongDoneWorldStep]
    have hact : Host.Action.fromIndex (code .wait).val = .wait := rfl
    rw [hact, hstep]
    rfl

theorem bigClass10View_refutes_wrongDone :
    ¬ bigClass10Deliverable.record.Meets (bigClass10View @wrongDoneWorldStep) := by
  intro hMeets
  obtain ⟨-, ⟨R, hConc⟩, -, -, -⟩ := bigClassWithShare_meets.mp hMeets
  obtain ⟨nextA, resA, hstepA, hstA⟩ := wrongDone_step1 targetA
  obtain ⟨nextB, resB, hstepB, hstB⟩ := wrongDone_step1 targetB
  have hunsatA : nextA.goalSatisfied = false := wrongDone_wait_unsatisfied targetA nextA resA hstepA
  have hunsatB : nextB.goalSatisfied = false := wrongDone_wait_unsatisfied targetB nextB resB hstepB
  have hUnmetA : ∀ u, u ≤ 1 →
      ((bigClass10View @wrongDoneWorldStep).member targetA).goal
        ((bigClass10View @wrongDoneWorldStep).stateAt
          (WorldInterface.always (code .wait)) targetA u) = false := by
    intro u hu
    rcases Nat.eq_zero_or_pos u with rfl | hpos
    · rfl
    · have hu1 : u = 1 := Nat.le_antisymm hu hpos
      subst hu1
      rw [hstA]
      change (decide (1 ≤ 1) && nextA.goalSatisfied) = false
      rw [hunsatA, Bool.and_false]
  have hUnmetB : ∀ u, u ≤ 1 →
      ((bigClass10View @wrongDoneWorldStep).member targetB).goal
        ((bigClass10View @wrongDoneWorldStep).stateAt
          (WorldInterface.always (code .wait)) targetB u) = false := by
    intro u hu
    rcases Nat.eq_zero_or_pos u with rfl | hpos
    · rfl
    · have hu1 : u = 1 := Nat.le_antisymm hu hpos
      subst hu1
      rw [hstB]
      change (decide (1 ≤ 1) && nextB.goalSatisfied) = false
      rw [hunsatB, Bool.and_false]
  have hGivenEq :
      given ((bigClass10View @wrongDoneWorldStep).member targetA)
          (WorldInterface.always (code .wait)) 1 =
        given ((bigClass10View @wrongDoneWorldStep).member targetB)
          (WorldInterface.always (code .wait)) 1 :=
    (hConc (WorldInterface.always (code .wait)) targetA 1 hUnmetA).trans
      (hConc (WorldInterface.always (code .wait)) targetB 1 hUnmetB).symm
  have hAchEq :
      (given ((bigClass10View @wrongDoneWorldStep).member targetA)
        (WorldInterface.always (code .wait)) 1).1.frame.achieved =
      (given ((bigClass10View @wrongDoneWorldStep).member targetB)
        (WorldInterface.always (code .wait)) 1).1.frame.achieved :=
    congrArg (fun g => g.1.frame.achieved) hGivenEq
  have hAchA :
      (given ((bigClass10View @wrongDoneWorldStep).member targetA)
        (WorldInterface.always (code .wait)) 1).1.frame.achieved = true := by
    change (((bigClass10View @wrongDoneWorldStep).member targetA).observe
      ((bigClass10View @wrongDoneWorldStep).stateAt
        (WorldInterface.always (code .wait)) targetA 1)).frame.achieved = true
    rw [hstA]
    refine (bigClass10View_observe_achieved @wrongDoneWorldStep targetA nextA _ _).trans ?_
    have heqA : (targetA.val.x.val == targetA.val.x.val &&
        targetA.val.y.val == targetA.val.y.val) = true := by decide +kernel
    dsimp only
    rw [heqA]
    rfl
  have hAchB :
      (given ((bigClass10View @wrongDoneWorldStep).member targetB)
        (WorldInterface.always (code .wait)) 1).1.frame.achieved = false := by
    change (((bigClass10View @wrongDoneWorldStep).member targetB).observe
      ((bigClass10View @wrongDoneWorldStep).stateAt
        (WorldInterface.always (code .wait)) targetB 1)).frame.achieved = false
    rw [hstB]
    refine (bigClass10View_observe_achieved @wrongDoneWorldStep targetB nextB _ _).trans ?_
    have hdoneB : resB.done = false :=
      (Host.World.step_completion _ nextB .wait resB hstepB).trans hunsatB
    have hneq : (targetB.val.x.val == targetA.val.x.val &&
        targetB.val.y.val == targetA.val.y.val) = false := by decide +kernel
    dsimp only
    rw [hneq]
    exact hdoneB
  exact Bool.noConfusion ((hAchA.symm.trans hAchEq).trans hAchB)

theorem bigClass10View_no_wrongDone_impl :
    ¬ ∃ v : LeanIntent.ImplementationVia bigClass10Deliverable bigClass10View,
      @Eq WorldStepFn v.subject @wrongDoneWorldStep :=
  LeanIntent.ImplementationVia.refutes bigClass10View_refutes_wrongDone

theorem bigClass10View_nonConstant_wrongDone :
    bigClass10View @wrongDoneWorldStep ≠ bigClass10View (@Acorn.Host.World.step) :=
  fun h => bigClass10View_refutes_wrongDone
    ((congrArg bigClass10Deliverable.record.Meets h).mpr worldStep_meets_bigClass10)

end AcornVerif.Intent.BigClassImplementation
