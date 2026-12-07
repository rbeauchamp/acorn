module

public import AcornVerif.CurrentGridWorld
public import AcornVerif.MissionVisits
public import AcornVerif.Intent.Decisions
public import AcornVerif.Intent.BigClassGridTerrain

@[expose] public section

namespace AcornVerif.Intent.BigClassImplementation

open Acorn Acorn.Features Acorn.Handcrafted
open AcornVerif.CurrentGridWorld AcornVerif.MissionVisits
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

def blindObservation (obs : Host.Observation) : Host.Observation :=
  { obs with task := .none }

def blindSensed {config : Host.WorldConfig} (world : Host.World config) : Host.Observation :=
  blindObservation (sensed world)

def blindPercept {config : Host.WorldConfig} (mode : TaskFeatureMode) :
    Option (Live config) → Percept Grid.interface
  | some live =>
    Grid.percept mode (blindSensed live.world) live.carried.reward live.carried.events.done
  | none =>
    Grid.percept mode blank ⟨0⟩ false

def gridWorldWith (worldStep : WorldStepFn) (config : Host.WorldConfig)
    (mode : TaskFeatureMode) : Kernel.World Grid.interface where
  State := Option (Live config)
  step := fun state action => state.bind (advanceWith worldStep · action)
  percept := blindPercept mode

theorem blindSensed_physical {config : Host.WorldConfig} (world : Host.World config) :
    blindSensed world = blindSensed (physical world) := by
  unfold blindSensed sensed Host.World.observe
  dsimp only
  change blindObservation (match (do
        let tiles ← Vector.ofFnM fun row =>
          Vector.ofFnM (world.observeTile world.occupancy row)
        pure (Host.Observation.mk tiles (min (world.body.energy.val / 100) 10).toUInt8
          world.dayPhase.val.toUInt8 world.taskObservation world.body.inventory)) with
      | .ok observation => observation
      | .error _ => blank) =
    blindObservation (match (do
        let tiles ← Vector.ofFnM fun row =>
          Vector.ofFnM (world.observeTile world.occupancy row)
        pure (Host.Observation.mk tiles (min (world.body.energy.val / 100) 10).toUInt8
          world.dayPhase.val.toUInt8 (physical world).taskObservation world.body.inventory)) with
      | .ok observation => observation
      | .error _ => blank)
  cases Vector.ofFnM fun row => Vector.ofFnM (world.observeTile world.occupancy row) with
  | error e => rfl
  | ok tiles => rfl

def bigClassCap : Nat := 45

def InBigClassDiamond (pos : Host.Position) : Prop :=
  (pos.x.val - 512).natAbs + (pos.y.val - 512).natAbs ≤ bigClassCap

abbrev BigClassTarget : Type :=
  { pos : Host.Position // InBigClassDiamond pos }

def BigClassTarget.toBoxPosition (target : BigClassTarget) : Host.BoxPosition bigClassConfig :=
  have hmem : (target.val.x.val - 512).natAbs + (target.val.y.val - 512).natAbs ≤ 45 :=
    target.property
  ⟨⟨target.val.x.val.toNat, by rw [bigClassConfig_side]; omega⟩,
   ⟨target.val.y.val.toNat, by rw [bigClassConfig_side]; omega⟩⟩

theorem BigClassTarget.toBoxPosition_position (target : BigClassTarget) :
    target.toBoxPosition.position = target.val := by
  have hmem : (target.val.x.val - 512).natAbs + (target.val.y.val - 512).natAbs ≤ 45 :=
    target.property
  cases target with
  | mk pos prop =>
    cases pos with
    | mk px py =>
      simp only [toBoxPosition, Host.BoxPosition.position, Host.Position.mk.injEq]
      exact ⟨Subtype.ext (by dsimp at hmem ⊢; omega), Subtype.ext (by dsimp at hmem ⊢; omega)⟩

theorem BigClassTarget.boxDist_le (target : BigClassTarget) :
    boxDist (Host.BoxPosition.center bigClassConfig) target.toBoxPosition ≤ bigClassCap := by
  have hmem : (target.val.x.val - 512).natAbs + (target.val.y.val - 512).natAbs ≤ 45 :=
    target.property
  unfold boxDist toBoxPosition bigClassCap
  rw [bigClassConfig_center_x, bigClassConfig_center_y]
  dsimp only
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

def diamondOffsets : Nat → List (Int × Int)
  | 0 => [(0, 0)]
  | k + 1 => diamondOffsets k ++ ringOffsets k

theorem diamondOffsets_norm :
    ∀ (r : Nat) (p : Int × Int), p ∈ diamondOffsets r → p.1.natAbs + p.2.natAbs ≤ r
  | 0, p, hp => by
    have heq := List.mem_singleton.mp hp
    subst heq
    decide
  | k + 1, p, hp => by
    rcases List.mem_append.mp hp with h1 | h2
    · exact Nat.le_succ_of_le (diamondOffsets_norm k p h1)
    · exact Nat.le_of_eq (ringOffsets_norm k p h2)

theorem diamondOffsets_length :
    ∀ r : Nat, (diamondOffsets r).length = 2 * r * (r + 1) + 1
  | 0 => rfl
  | k + 1 => by
    simp only [diamondOffsets, List.length_append, diamondOffsets_length k, ringOffsets_length k]
    simp only [Nat.mul_add, Nat.add_mul]
    omega

theorem diamondOffsets_nodup : ∀ r : Nat, (diamondOffsets r).Nodup
  | 0 => List.nodup_singleton _
  | k + 1 => by
    rw [diamondOffsets, List.nodup_append]
    refine ⟨diamondOffsets_nodup k, ringOffsets_nodup k, fun a ha b hb hab => ?_⟩
    subst hab
    have h1 := diamondOffsets_norm k a ha
    have h2 := ringOffsets_norm k a hb
    omega

def offsetToTarget (p : Int × Int) (hp : p.1.natAbs + p.2.natAbs ≤ bigClassCap) :
    BigClassTarget :=
  ⟨⟨⟨512 + p.1, by unfold bigClassCap at hp; omega⟩,
    ⟨512 + p.2, by unfold bigClassCap at hp; omega⟩⟩, by
    unfold InBigClassDiamond
    dsimp only
    omega⟩

def bigClassCounted : List BigClassTarget :=
  (diamondOffsets bigClassCap).attach.map fun ⟨p, hp⟩ =>
    offsetToTarget p (diamondOffsets_norm bigClassCap p hp)

theorem bigClassCounted_length : bigClassCounted.length = 4141 := by
  unfold bigClassCounted
  rw [List.length_map, List.length_attach, diamondOffsets_length bigClassCap]
  rfl

theorem bigClassCounted_nodup : bigClassCounted.Nodup := by
  unfold bigClassCounted
  refine (diamondOffsets_nodup bigClassCap).attach.map ?_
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
  some ⟨(Host.World.empty bigClassConfig).setGoal (.reach target.val), {}⟩

def bigClassFamily (worldStep : WorldStepFn) : Kernel.WorldClass Grid.interface where
  Index := BigClassTarget
  world := fun _ => gridWorldWith worldStep bigClassConfig .withoutReachRelation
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

private theorem bigClass_paysAtGoals :
    PaysAtGoals (bigClassFamily (@Acorn.Host.World.step))
      (bigClassGoals (@Acorn.Host.World.step)) bigClassPay (fun _ => bigClassMet) where
  reads := fun _ state => by
    cases state with
    | none => simp [bigClassMet, bigClassGoals]
    | some live =>
      change live.world.goalSatisfied = true ↔
        ∃ live_1, some live = some live_1 ∧ live_1.world.goalSatisfied = true
      exact ⟨fun h => ⟨live, rfl, h⟩, fun ⟨_, heq, h⟩ => Option.some.inj heq ▸ h⟩
  pays := fun _ state action => by
    cases state with
    | none => rfl
    | some live =>
      change bigClassPay (blindPercept .withoutReachRelation
          (advanceWith (@Acorn.Host.World.step) live action)) =
        if bigClassMet (advanceWith (@Acorn.Host.World.step) live action) then 1 else 0
      unfold advanceWith
      cases hstep : live.world.step (Host.Action.fromIndex action.val) with
      | error e => rfl
      | ok pair =>
        obtain ⟨next, events⟩ := pair
        have hcomp := Host.World.step_completion live.world next _ events hstep
        change (if events.done = true then (1 : ℚ) else 0) =
          if next.goalSatisfied = true then (1 : ℚ) else 0
        rw [hcomp]
  quiet := fun _ => rfl

private def refWorld : Kernel.World Grid.interface :=
  gridWorldWith (@Acorn.Host.World.step) bigClassConfig .withoutReachRelation

private def refOrigin : Option (Live bigClassConfig) :=
  some ⟨Host.World.empty bigClassConfig, {}⟩

private theorem ref_path_physical (target : BigClassTarget)
    (actions : ℕ → Kernel.Act Grid.interface) :
    ∀ t,
      match Kernel.path refWorld (bigClassStart target) actions t,
            Kernel.path refWorld refOrigin actions t with
      | none, none => True
      | some l₁, some l₂ =>
        physical l₁.world = l₂.world ∧
          (1 ≤ t → l₁.world.goalSatisfied = false → l₁.carried = l₂.carried)
      | _, _ => False
  | 0 => by
    exact ⟨rfl, fun h => absurd h (by decide)⟩
  | t + 1 => by
    have ih := ref_path_physical target actions t
    change match (Kernel.path refWorld (bigClassStart target) actions t).bind
              (advanceWith (@Acorn.Host.World.step) · (actions t)),
            (Kernel.path refWorld refOrigin actions t).bind
              (advanceWith (@Acorn.Host.World.step) · (actions t)) with
      | none, none => True
      | some l₁, some l₂ =>
        physical l₁.world = l₂.world ∧
          (1 ≤ t + 1 → l₁.world.goalSatisfied = false → l₁.carried = l₂.carried)
      | _, _ => False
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
        obtain ⟨hphys, _⟩ := ih
        simp only [Option.bind_some, advanceWith]
        rw [← hphys, step_physical]
        cases hstep : l₁.world.step (Host.Action.fromIndex (actions t).val) with
        | error e => trivial
        | ok pair =>
          obtain ⟨next, events⟩ := pair
          refine ⟨rfl, fun _ hunsat => ?_⟩
          have hdone : events.done = false :=
            (Host.World.step_completion l₁.world next _ events hstep).trans hunsat
          have heq : events = { events with done := false } := by
            cases events
            simp only [Host.StepResult.mk.injEq, and_true] at hdone ⊢
            exact hdone
          exact congrArg Host.StepResult.raw heq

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
      obtain ⟨hphys, hcar⟩ := hpair
      change blindPercept .withoutReachRelation (some l₁) =
        blindPercept .withoutReachRelation (some l₂)
      have hobs : blindSensed l₁.world = blindSensed l₂.world := by
        rw [blindSensed_physical l₁.world, hphys]
      have hcarried : l₁.carried = l₂.carried := by
        cases time with
        | zero =>
          cases Option.some.inj h1
          cases Option.some.inj h2
          rfl
        | succ t =>
          have hunsat : l₁.world.goalSatisfied = false := by
            cases hg : l₁.world.goalSatisfied with
            | false => rfl
            | true =>
              exact False.elim (unmet (t + 1) (Nat.succ_pos t) (Nat.le_refl _)
                ⟨l₁, h1, hg⟩)
          exact hcar (Nat.succ_pos t) hunsat
      simp only [blindPercept, hobs, hcarried]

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

private theorem bigClass_covered :
    Kernel.Covered (bigClassFamily (@Acorn.Host.World.step))
      (Kernel.visitGoals (bigClassGoals (@Acorn.Host.World.step)) bigClassCap)
      (49 + 7 * bigClassCap) := by
  intro actions solved each
  let imgs : Finset Host.Position := solved.image Subtype.val
  have heach : ∀ pos ∈ imgs,
      (completion bigClassConfig .withoutReachRelation bigClassCap).MetBy
        (some ⟨(Host.World.empty bigClassConfig).setGoal (.reach pos), {}⟩) actions := by
    intro pos hpos
    obtain ⟨target, hmem, rfl⟩ := Finset.mem_image.mp hpos
    obtain ⟨time, low, high, live, hpath, hsat⟩ := each target hmem
    change Kernel.path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig .withoutReachRelation)
      (bigClassStart target) actions time = some live at hpath
    rw [path_gridWorldWith_eq_gridWorld] at hpath
    exact ⟨time, low, high, live, hpath, hsat⟩
  have hcov : imgs.card ≤ 49 + 7 * bigClassCap :=
    reach_covered bigClassConfig .withoutReachRelation
      ⟨Host.World.empty bigClassConfig, {}⟩ bigClassCap actions imgs heach
  have hcard : imgs.card = solved.card :=
    Finset.card_image_of_injective solved Subtype.val_injective
  omega

private theorem bigClass_feasible :
    ∀ target : BigClassTarget,
      Kernel.Feasible
        (Kernel.visitGoals (bigClassGoals (@Acorn.Host.World.step)) bigClassCap target)
        (bigClassStart target) := by
  intro target
  have hfeas :
      Kernel.Feasible (completion bigClassConfig .withoutReachRelation bigClassCap)
        (some ⟨(Host.World.empty bigClassConfig).setGoal (.reach target.val), {}⟩) := by
    rw [feasible_iff_replay]
    obtain ⟨actions, final, hlow, hhigh, hadv, hsat⟩ :=
      bigClass_reach_feasible target.toBoxPosition target.boxDist_le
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
  refine ⟨by decide, ?_, ?_⟩
  · change 0 < bigClassCounted.length
    rw [bigClassCounted_length]
    decide
  · change 10 * (49 + 7 * bigClassCap) ≤ bigClassCounted.length
    rw [bigClassCounted_length]
    decide

def centerTarget : BigClassTarget :=
  ⟨⟨⟨512, by decide⟩, ⟨512, by decide⟩⟩, by unfold InBigClassDiamond bigClassCap; decide⟩

def farTarget : BigClassTarget :=
  ⟨⟨⟨516, by decide⟩, ⟨512, by decide⟩⟩, by unfold InBigClassDiamond bigClassCap; decide⟩

def constNoOpWorldStep : WorldStepFn :=
  fun world _ => .ok (world, {})

private theorem constNoOp_foldl_world (target : BigClassTarget) :
    ∀ (acts : List (Kernel.Act Grid.interface))
      (s : Option (Live bigClassConfig) × Fin (bigClassCap + 1)),
      (∃ carried, s.1 = some ⟨(Host.World.empty bigClassConfig).setGoal (.reach target.val),
        carried⟩) →
      ∃ carried',
        (afterActions ((bigClass10View @constNoOpWorldStep).member target) s acts).1 =
          some ⟨(Host.World.empty bigClassConfig).setGoal (.reach target.val), carried'⟩
  | [], s, hs => hs
  | act :: rest, s, ⟨carried, hs⟩ => by
    apply constNoOp_foldl_world target rest
    change ∃ c, ((Kernel.visits
        (gridWorldWith @constNoOpWorldStep bigClassConfig .withoutReachRelation)
        (bigClassStart target) bigClassCap).step s act).1 =
      some ⟨(Host.World.empty bigClassConfig).setGoal (.reach target.val), c⟩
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
    hReach (WorldInterface.always (code .wait)) farTarget 0
  have hstart : (bigClass10View @constNoOpWorldStep).stateAt
      (WorldInterface.always (code .wait)) farTarget
      ((bigClass10View @constNoOpWorldStep).length * 0) =
      (bigClassStart farTarget, ⟨0, Nat.succ_pos bigClassCap⟩) := by
    rw [Nat.mul_zero]
    rfl
  rw [hstart] at hgoal
  obtain ⟨carried', hworld⟩ := constNoOp_foldl_world farTarget acts
    (bigClassStart farTarget, ⟨0, Nat.succ_pos bigClassCap⟩) ⟨{}, rfl⟩
  have hfalse : ((Host.World.empty bigClassConfig).setGoal (.reach farTarget.val)).goalSatisfied =
      false := by
    cases hg : ((Host.World.empty bigClassConfig).setGoal (.reach farTarget.val)).goalSatisfied with
    | false => rfl
    | true =>
      have hin := (reach_goal_iff _ farTarget.val rfl).mp hg
      unfold InGoalBox at hin
      have hcx :
          ((Host.World.empty bigClassConfig).setGoal
            (.reach farTarget.val)).body.position.position.x.val = 512 := by
        change ((Host.BoxPosition.center bigClassConfig).x.val : Int) = 512
        rw [bigClassConfig_center_x]
        rfl
      rw [hcx] at hin
      change (516 - 512 : Int).natAbs ≤ 3 ∧ _ at hin
      omega
  have hg' : (decide (1 ≤ (afterActions ((bigClass10View @constNoOpWorldStep).member farTarget)
      (bigClassStart farTarget, ⟨0, Nat.succ_pos bigClassCap⟩) acts).2.val) &&
      bigClassMet (afterActions ((bigClass10View @constNoOpWorldStep).member farTarget)
        (bigClassStart farTarget, ⟨0, Nat.succ_pos bigClassCap⟩) acts).1) = true := hgoal
  have hmet : bigClassMet (afterActions ((bigClass10View @constNoOpWorldStep).member farTarget)
      (bigClassStart farTarget, ⟨0, Nat.succ_pos bigClassCap⟩) acts).1 = false :=
    (congrArg bigClassMet hworld).trans hfalse
  have hba : (decide (1 ≤ (afterActions ((bigClass10View @constNoOpWorldStep).member farTarget)
      (bigClassStart farTarget, ⟨0, Nat.succ_pos bigClassCap⟩) acts).2.val) && false) = true :=
    (congrArg (fun b => decide (1 ≤ (afterActions
      ((bigClass10View @constNoOpWorldStep).member farTarget)
      (bigClassStart farTarget, ⟨0, Nat.succ_pos bigClassCap⟩) acts).2.val) && b) hmet).symm.trans
      hg'
  simp at hba

theorem bigClass10View_no_const_impl :
    ¬ ∃ v : LeanIntent.ImplementationVia bigClass10Deliverable bigClass10View,
      @Eq WorldStepFn v.subject @constNoOpWorldStep :=
  LeanIntent.ImplementationVia.refutes bigClass10View_refutes_const

theorem bigClass10View_nonConstant :
    bigClass10View @constNoOpWorldStep ≠ bigClass10View (@Acorn.Host.World.step) :=
  fun h => bigClass10View_refutes_const (h ▸ worldStep_meets_bigClass10)

def alwaysDoneWorldStep : WorldStepFn :=
  fun world action =>
    match Acorn.Host.World.step world action with
    | .ok (next, result) => .ok (next, { result with done := true })
    | .error refusal => .error refusal

private theorem alwaysDone_step1 (target : BigClassTarget) :
    ∃ next res,
      ((Host.World.empty bigClassConfig).setGoal (.reach target.val)).step .wait =
        .ok (next, res) ∧
      (bigClass10View @alwaysDoneWorldStep).stateAt
        (WorldInterface.always (code .wait)) target 1 =
        (some ⟨next, ({ res with done := true }).raw⟩, ⟨1, by decide⟩) := by
  let w0 := (Host.World.empty bigClassConfig).setGoal (.reach target.val)
  have hok := admissible_step_isOk bigClassConfig_admissible w0 .wait
  cases hstep : w0.step .wait with
  | error e => rw [hstep] at hok; cases hok
  | ok pair =>
    obtain ⟨next, res⟩ := pair
    refine ⟨next, res, rfl, ?_⟩
    change (Kernel.visits
      (gridWorldWith @alwaysDoneWorldStep bigClassConfig .withoutReachRelation)
      (bigClassStart target) bigClassCap).step
      (bigClassStart target, ⟨0, Nat.succ_pos bigClassCap⟩) (code .wait) = _
    have hlt : (0 : Nat) < bigClassCap := by decide
    simp only [Kernel.visits, dite_eq_left hlt, gridWorldWith, bigClassStart, Option.bind_some,
      advanceWith, alwaysDoneWorldStep]
    have hact : Host.Action.fromIndex (code .wait).val = .wait := rfl
    rw [hact, hstep]

theorem bigClass10View_refutes_alwaysDone :
    ¬ bigClass10Deliverable.record.Meets (bigClass10View @alwaysDoneWorldStep) := by
  intro hMeets
  obtain ⟨-, -, -, ⟨signal, hsig⟩, -⟩ := bigClassWithShare_meets.mp hMeets
  obtain ⟨next1, res1, hstep1, hst1⟩ := alwaysDone_step1 centerTarget
  obtain ⟨next2, res2, hstep2, hst2⟩ := alwaysDone_step1 farTarget
  have hphys : physical next1 = physical next2 := by
    have hp1 := step_physical
      ((Host.World.empty bigClassConfig).setGoal (.reach centerTarget.val)) .wait
    have hp2 := step_physical
      ((Host.World.empty bigClassConfig).setGoal (.reach farTarget.val)) .wait
    rw [hstep1] at hp1
    rw [hstep2] at hp2
    have hsame : physical ((Host.World.empty bigClassConfig).setGoal (.reach centerTarget.val)) =
        physical ((Host.World.empty bigClassConfig).setGoal (.reach farTarget.val)) := rfl
    rw [hsame, hp2] at hp1
    exact (Prod.mk.inj (Except.ok.inj hp1)).1.symm
  have hobs : blindSensed next1 = blindSensed next2 := by
    rw [blindSensed_physical next1, blindSensed_physical next2, hphys]
  have hpercept :
      blindPercept .withoutReachRelation (some ⟨next1, ({ res1 with done := true }).raw⟩) =
        blindPercept .withoutReachRelation (some ⟨next2, ({ res2 with done := true }).raw⟩) := by
    simp only [blindPercept, Host.StepResult.raw, Host.StepResult.reward, hobs, ↓reduceIte]
  have hgiven :
      given ((bigClass10View @alwaysDoneWorldStep).member centerTarget)
          (WorldInterface.always (code .wait)) 1 =
        given ((bigClass10View @alwaysDoneWorldStep).member farTarget)
          (WorldInterface.always (code .wait)) 1 := by
    unfold given
    change (((bigClass10View @alwaysDoneWorldStep).member centerTarget).observe
        ((bigClass10View @alwaysDoneWorldStep).stateAt
          (WorldInterface.always (code .wait)) centerTarget 1),
      ((bigClass10View @alwaysDoneWorldStep).member centerTarget).reward
        ((bigClass10View @alwaysDoneWorldStep).stateAt
          (WorldInterface.always (code .wait)) centerTarget 1)) =
      (((bigClass10View @alwaysDoneWorldStep).member farTarget).observe
        ((bigClass10View @alwaysDoneWorldStep).stateAt
          (WorldInterface.always (code .wait)) farTarget 1),
      ((bigClass10View @alwaysDoneWorldStep).member farTarget).reward
        ((bigClass10View @alwaysDoneWorldStep).stateAt
          (WorldInterface.always (code .wait)) farTarget 1))
    rw [hst1, hst2]
    change (blindPercept .withoutReachRelation (some ⟨next1, ({ res1 with done := true }).raw⟩),
        bigClassPay (blindPercept .withoutReachRelation
          (some ⟨next1, ({ res1 with done := true }).raw⟩))) =
      (blindPercept .withoutReachRelation (some ⟨next2, ({ res2 with done := true }).raw⟩),
        bigClassPay (blindPercept .withoutReachRelation
          (some ⟨next2, ({ res2 with done := true }).raw⟩)))
    rw [hpercept]
  have hgoal1 :
      ((bigClass10View @alwaysDoneWorldStep).member centerTarget).goal
        ((bigClass10View @alwaysDoneWorldStep).stateAt
          (WorldInterface.always (code .wait)) centerTarget 1) = true := by
    rw [hst1]
    change decide (1 ≤ 1) && next1.goalSatisfied = true
    have hpos1 : next1.body.position = Host.BoxPosition.center bigClassConfig :=
      step_stays _ next1 .wait res1 hstep1 rfl
    have hg1 : next1.goal = some (.reach centerTarget.val) :=
      (Host.World.step_goal _ next1 .wait res1 hstep1).1
    have hsat1 : next1.goalSatisfied = true := by
      apply (reach_goal_iff next1 centerTarget.val hg1).mpr
      rw [hpos1]
      unfold InGoalBox
      have hcx : (Host.BoxPosition.center bigClassConfig).position.x.val = 512 := by
        change ((Host.BoxPosition.center bigClassConfig).x.val : Int) = 512
        rw [bigClassConfig_center_x]
        rfl
      have hcy : (Host.BoxPosition.center bigClassConfig).position.y.val = 512 := by
        change ((Host.BoxPosition.center bigClassConfig).y.val : Int) = 512
        rw [bigClassConfig_center_y]
        rfl
      rw [hcx, hcy]
      change (512 - 512 : Int).natAbs ≤ 3 ∧ (512 - 512 : Int).natAbs ≤ 3
      decide
    simp [hsat1]
  have hgoal2 :
      ((bigClass10View @alwaysDoneWorldStep).member farTarget).goal
        ((bigClass10View @alwaysDoneWorldStep).stateAt
          (WorldInterface.always (code .wait)) farTarget 1) = false := by
    rw [hst2]
    change (decide (1 ≤ 1) && next2.goalSatisfied) = false
    have hpos2 : next2.body.position = Host.BoxPosition.center bigClassConfig :=
      step_stays _ next2 .wait res2 hstep2 rfl
    have hg2 : next2.goal = some (.reach farTarget.val) :=
      (Host.World.step_goal _ next2 .wait res2 hstep2).1
    have hsat2 : next2.goalSatisfied = false := by
      cases hs : next2.goalSatisfied with
      | false => rfl
      | true =>
        have hin := (reach_goal_iff next2 farTarget.val hg2).mp hs
        rw [hpos2] at hin
        unfold InGoalBox at hin
        have hcx : (Host.BoxPosition.center bigClassConfig).position.x.val = 512 := by
          change ((Host.BoxPosition.center bigClassConfig).x.val : Int) = 512
          rw [bigClassConfig_center_x]
          rfl
        rw [hcx] at hin
        change (516 - 512 : Int).natAbs ≤ 3 ∧ _ at hin
        omega
    simp [hsat2]
  have h1 := hsig (WorldInterface.always (code .wait)) centerTarget 1
  have h2 := hsig (WorldInterface.always (code .wait)) farTarget 1
  rw [hgoal1] at h1
  rw [hgoal2] at h2
  rw [hgiven] at h1
  exact Bool.noConfusion (h1.symm.trans h2)

theorem bigClass10View_no_alwaysDone_impl :
    ¬ ∃ v : LeanIntent.ImplementationVia bigClass10Deliverable bigClass10View,
      @Eq WorldStepFn v.subject @alwaysDoneWorldStep :=
  LeanIntent.ImplementationVia.refutes bigClass10View_refutes_alwaysDone

theorem bigClass10View_nonConstant_alwaysDone :
    bigClass10View @alwaysDoneWorldStep ≠ bigClass10View (@Acorn.Host.World.step) :=
  fun h => bigClass10View_refutes_alwaysDone (h ▸ worldStep_meets_bigClass10)

end AcornVerif.Intent.BigClassImplementation
