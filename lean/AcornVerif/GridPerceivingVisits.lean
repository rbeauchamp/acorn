module

public import AcornVerif.SituatedBigClass
public import AcornVerif.CurrentGridWorld
public import AcornVerif.Intent.BigClassGridTerrain

@[expose] public section

namespace AcornVerif.GridPerceivingVisits
open Acorn Acorn.Features Acorn.Handcrafted
open AcornVerif.CurrentGridWorld AcornVerif.CurrentStep AcornVerif.CurrentGoals
open AcornVerif.CurrentWorld AcornVerif.Intent.BigClassGridTerrain
open AcornVerif.Kernel AcornVerif.MissionVisits AcornVerif.SituatedBigClass
open AcornVerif.Intent

abbrev GridStepFn : Type :=
  {config : Host.WorldConfig} → Host.World config → Host.Action →
    Except Host.WorldError (Host.World config × Host.StepResult)

def gridAdvanceWith (worldStep : GridStepFn) {config : Host.WorldConfig}
    (live : Live config) (action : Act Grid.interface) : Option (Live config) :=
  match worldStep live.world (Host.Action.fromIndex action.val) with
  | .ok (next, result) => some ⟨next, result.raw⟩
  | .error _ => none

abbrev gridWorldWith (worldStep : GridStepFn) (config : Host.WorldConfig)
    (mode : TaskFeatureMode) : World Grid.interface where
  State := Option (Live config)
  step := fun state action => state.bind (gridAdvanceWith worldStep · action)
  percept := CurrentGridWorld.percept mode

theorem gridWorldWith_worldStep_eq (config : Host.WorldConfig) (mode : TaskFeatureMode) :
    gridWorldWith (@Acorn.Host.World.step) config mode = gridWorld config mode := rfl

def gridPerceivingLength : ℕ := 4

def gridTarget : Bool × Bool → Host.Position
  | (false, false) => ⟨⟨519, by decide +kernel⟩, ⟨512, by decide +kernel⟩⟩
  | (false, true) => ⟨⟨505, by decide +kernel⟩, ⟨512, by decide +kernel⟩⟩
  | (true, false) => ⟨⟨512, by decide +kernel⟩, ⟨505, by decide +kernel⟩⟩
  | (true, true) => ⟨⟨512, by decide +kernel⟩, ⟨519, by decide +kernel⟩⟩

def targetDirection : Bool → Bool → Host.Direction
  | false, false => .east
  | false, true => .west
  | true, false => .north
  | true, true => .south

def situationTime (night : Bool) : UInt64 :=
  if night then 1024 else 0

def situationWorld (night : Bool) : Host.World bigClassConfig :=
  { Host.World.empty bigClassConfig with time := situationTime night }

def gridPerceivingStart (index : Bool × Bool) : Option (Live bigClassConfig) :=
  some ⟨(situationWorld index.1).setGoal (.find (gridTarget index)), {}⟩

abbrev gridPerceivingFamily (worldStep : GridStepFn) (mode : TaskFeatureMode := .complete) :
    WorldClass Grid.interface where
  Index := Bool × Bool
  world := fun _ => gridWorldWith worldStep bigClassConfig mode
  start := gridPerceivingStart

def gridPerceivingGoals (worldStep : GridStepFn) (mode : TaskFeatureMode := .complete) :
    (gridPerceivingFamily worldStep mode).Goals :=
  fun _ =>
    ⟨fun state => ∃ live, state = some live ∧ live.world.goalSatisfied = true,
      gridPerceivingLength⟩

def gridPerceivingAll : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

theorem gridPerceivingAll_mem (index : Bool × Bool) : index ∈ gridPerceivingAll := by
  cases index with
  | mk night alt => cases night <;> cases alt <;> decide

theorem gridPerceivingAll_nodup : gridPerceivingAll.Nodup := by decide

def gridPerceivingMet : Option (Live bigClassConfig) → Bool
  | some live => live.world.goalSatisfied
  | none => false

def gridPerceivingPay (percept : Percept Grid.interface) : ℚ :=
  if percept.reward.bits = Binary32.one.bits then 1 else 0

def rewardNat (percept : Percept Grid.interface) : ℕ :=
  if percept.reward.bits = Binary32.one.bits then 1 else 0

def gridPerceivingStreamReward (worldStep : GridStepFn) (mode : TaskFeatureMode)
    (horizonVisits : ℕ) (agent : Agent Grid.interface) : ℕ :=
  ∑ index : Bool × Bool, ∑ time ∈ Finset.range (horizonVisits * (gridPerceivingLength + 1)),
    rewardNat (perceptAt
      (visitRuns (gridPerceivingFamily worldStep mode) gridPerceivingLength index).world
      agent
      (visitRuns (gridPerceivingFamily worldStep mode) gridPerceivingLength index).start
      time)

theorem gridPerceivingStreamReward_extensional (worldStep : GridStepFn) (mode : TaskFeatureMode)
    (horizonVisits : ℕ) (first second : Agent Grid.interface)
    (same : ∀ index time,
      stateAt (visitRuns (gridPerceivingFamily worldStep mode) gridPerceivingLength index).world
          first (visitRuns (gridPerceivingFamily worldStep mode) gridPerceivingLength index).start
          time =
        stateAt (visitRuns (gridPerceivingFamily worldStep mode) gridPerceivingLength index).world
          second (visitRuns (gridPerceivingFamily worldStep mode) gridPerceivingLength index).start
          time) :
    gridPerceivingStreamReward worldStep mode horizonVisits first =
      gridPerceivingStreamReward worldStep mode horizonVisits second := by
  unfold gridPerceivingStreamReward
  refine Finset.sum_congr rfl fun index _ => Finset.sum_congr rfl fun time _ => ?_
  simp only [perceptAt, same index time]

def isNightPercept (percept : Percept Grid.interface) : Bool :=
  percept.frame.words.any fun word => word.channel == 0x41 && word.value == 4

def gridPerceivingAgent : Agent Grid.interface where
  Memory := Fin 5 × Bool × Bool
  initial := (⟨0, by decide⟩, false, false)
  act := fun memory percept =>
    let (step, night, alt) := memory
    if h : step.val < 4 then
      let chosenNight := if step.val = 0 then isNightPercept percept else night
      (code (directionAction (targetDirection chosenNight alt)),
        (⟨step.val + 1, by omega⟩, chosenNight, alt))
    else
      let won := decide (percept.reward.bits = Binary32.one.bits)
      (code .wait, (⟨0, by decide⟩, night, if won then alt else !alt))

private theorem binary32_eq_iff_bits {a b : Binary32} : a = b ↔ a.bits = b.bits := by
  cases a
  cases b
  simp

private theorem world_observe_day {config : Host.WorldConfig} (world : Host.World config)
    (obs : Host.Observation) (h : world.observe = .ok obs) :
    obs.day = world.dayPhase.val.toUInt8 := by
  unfold Host.World.observe at h
  cases ht : Vector.ofFnM (fun row => Vector.ofFnM (world.observeTile world.occupancy row)) with
  | error e => simp [ht, bind, Except.bind] at h
  | ok tiles =>
    simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    cases h
    rfl

private theorem tileWords_ne_day (row col : Fin Host.patchSide) (t : Host.TileObservation) :
    ∀ word ∈ tileWords row col t, word.channel ≠ 0x41 := by
  intro word hw
  simp only [tileWords, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with (rfl | hw) | hw
  · change (0x10 : UInt64) ≠ 0x41; decide
  · split at hw
    · rw [List.mem_singleton.mp hw]; change (0x20 : UInt64) ≠ 0x41; decide
    · simp at hw
  · split at hw
    · rw [List.mem_singleton.mp hw]; change (0x30 : UInt64) ≠ 0x41; decide
    · simp at hw

private theorem taskWords_ne_day (task : Host.TaskObservation) (mode : TaskFeatureMode) :
    ∀ word ∈ taskWords task mode, word.channel ≠ 0x41 := by
  intro word hw
  cases task <;> cases mode <;>
    simp only [taskWords, List.mem_cons, List.not_mem_nil, or_false, beq_self_eq_true,
      reduceCtorEq, beq_iff_eq, ↓reduceIte] at hw <;>
    repeat (rcases hw with rfl | hw; · dsimp only; decide)

private theorem sensorWords_day_value (obs : Host.Observation) (mode : TaskFeatureMode)
    (word : SensorWord) (hw : word ∈ sensorWords obs mode) (hch : word.channel = 0x41) :
    word.value = obs.day.toUInt64 := by
  simp only [sensorWords, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at hw
  rcases hw with ((⟨row, _, col, _, cell⟩ | (rfl | rfl)) | htask) | hinv
  · exact absurd hch (tileWords_ne_day row col _ word cell)
  · exact absurd hch (show (0x40 : UInt64) ≠ 0x41 by decide)
  · rfl
  · exact absurd hch (taskWords_ne_day obs.task mode word htask)
  · rcases hinv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hch (show (0x43 : UInt64) ≠ 0x41 by decide)
    · exact absurd hch (show (0x44 : UInt64) ≠ 0x41 by decide)
    · exact absurd hch (show (0x45 : UInt64) ≠ 0x41 by decide)
    · exact absurd hch (show (0x46 : UInt64) ≠ 0x41 by decide)
    · exact absurd hch (show (0x47 : UInt64) ≠ 0x41 by decide)
    · exact absurd hch (show (0x48 : UInt64) ≠ 0x41 by decide)

private theorem isNightPercept_gridPercept (mode : TaskFeatureMode) (obs : Host.Observation)
    (r : Binary32) (a : Bool) :
    isNightPercept (Grid.percept mode obs r a) = decide (obs.day = 4) := by
  unfold isNightPercept Grid.percept Grid.frame
  dsimp only
  cases hday : decide (obs.day = 4) with
  | true =>
    have h4 : obs.day = 4 := of_decide_eq_true hday
    refine List.any_eq_true.mpr ⟨⟨0x41, obs.day.toUInt64⟩, ?_, ?_⟩
    · simp [sensorWords]
    · rw [h4]; decide
  | false =>
    have hne : obs.day ≠ 4 := of_decide_eq_false hday
    refine Bool.eq_false_iff.mpr fun hany => ?_
    obtain ⟨word, hmem, hcond⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    have hval := sensorWords_day_value obs mode word hmem hcond.1
    have h4 : obs.day.toUInt64 = (4 : UInt8).toUInt64 := hval.symm.trans hcond.2
    have hnat : obs.day.toNat = 4 := by
      have hn := congrArg UInt64.toNat h4
      simpa [UInt8.toNat_toUInt64] using hn
    exact hne (UInt8.toNat_inj.mp hnat)

private theorem situationWorld_dayPhase (night : Bool) (goal : Host.Goal) :
    ((situationWorld night).setGoal goal).dayPhase.val = if night then 4 else 0 := by
  have hday : bigClassConfig.raw.dayLength.toNat = 2048 := by
    rw [bigClassConfig_raw]
    decide
  have hdvd : 8 ∣ bigClassConfig.raw.dayLength.toNat := by
    rw [hday]
    decide
  rw [Host.World.dayPhase_of_dvd _ hdvd, hday]
  cases night <;> simp [situationWorld, situationTime, Host.World.setGoal]

private theorem isNightPercept_start (mode : TaskFeatureMode) (night : Bool) (goal : Host.Goal) :
    isNightPercept
        (CurrentGridWorld.percept mode (some ⟨(situationWorld night).setGoal goal, {}⟩)) =
      night := by
  have hok := admissible_observe_isOk bigClassConfig_admissible
    ((situationWorld night).setGoal goal)
  cases hobs : ((situationWorld night).setGoal goal).observe with
  | error e => rw [hobs] at hok; cases hok
  | ok obs =>
    have hday := world_observe_day _ obs hobs
    rw [situationWorld_dayPhase] at hday
    change isNightPercept
      (Grid.percept mode (sensed ((situationWorld night).setGoal goal)) _ _) = night
    rw [sensed_ok _ obs hobs, isNightPercept_gridPercept, hday]
    cases night <;> decide

private theorem step_position_dir {config : Host.WorldConfig} (world next : Host.World config)
    (action : Host.Action) (events : Host.StepResult)
    (h : world.step action = .ok (next, events)) :
    next.body.position = world.body.position ∨
      ∃ direction, action.direction = some direction ∧
        world.body.position.position.translate direction.delta.1 direction.delta.2 =
          some next.body.position.position := by
  obtain ⟨active, paid, body, -⟩ := step_active world next action events h
  rw [body]
  obtain ⟨night, outcome⟩ := payAndAct_outcome world action active paid
  rcases outcome with ⟨-, exhausted, -⟩ | ⟨energy, -, performed, -⟩
  · left; rw [exhausted]
  · cases performed with
    | unchanged same => left; rw [same]
    | moved direction candidate position picked heading translated admitted entered result =>
      right
      rw [result]
      change ∃ direction, action.direction = some direction ∧
        world.body.position.position.translate direction.delta.1 direction.delta.2 =
          some position.position
      rw [checked_position candidate position admitted]
      exact ⟨direction, heading, translated⟩
    | harvested item amount result => left; rw [result]
    | crafted tool inventory recipe result => left; rw [result]
    | ate meal result => left; rw [result]

private theorem step_coord_bounds {config : Host.WorldConfig} (world next : Host.World config)
    (action : Host.Action) (events : Host.StepResult)
    (h : world.step action = .ok (next, events)) :
    (next.body.position.x.val : Int) ≤
        (world.body.position.x.val : Int) + (if action = .east then 1 else 0) ∧
      (world.body.position.x.val : Int) ≤
        (next.body.position.x.val : Int) + (if action = .west then 1 else 0) ∧
      (world.body.position.y.val : Int) ≤
        (next.body.position.y.val : Int) + (if action = .north then 1 else 0) ∧
      (next.body.position.y.val : Int) ≤
        (world.body.position.y.val : Int) + (if action = .south then 1 else 0) := by
  rcases step_position_dir world next action events h with hsame | ⟨dir, hdir, htr⟩
  · rw [hsame]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> split <;> omega
  · obtain ⟨hx, hy⟩ := CurrentCertificates.translate_some _ _ _ _ htr
    change (next.body.position.x.val : Int) = (world.body.position.x.val : Int) + dir.delta.1 at hx
    change (next.body.position.y.val : Int) = (world.body.position.y.val : Int) + dir.delta.2 at hy
    cases action <;> simp only [Host.Action.direction] at hdir <;> cases hdir
    all_goals
      simp only [Host.Direction.delta] at hx hy
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega

private def actionCount (target : Host.Action) (actions : ℕ → Act Grid.interface) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    actionCount target actions t + if Host.Action.fromIndex (actions t).val = target then 1 else 0

private theorem actionCount_le (target : Host.Action) (actions : ℕ → Act Grid.interface) :
    ∀ t, actionCount target actions t ≤ t
  | 0 => Nat.le_refl 0
  | t + 1 => by
    have ih := actionCount_le target actions t
    unfold actionCount
    split <;> omega

private theorem actionCount_eq_implies_zero (target : Host.Action)
    (actions : ℕ → Act Grid.interface) :
    ∀ t, 1 ≤ t → actionCount target actions t = t →
      Host.Action.fromIndex (actions 0).val = target
  | 0, hpos, _ => absurd hpos (by decide)
  | 1, _, heq => by
    unfold actionCount at heq
    dsimp only [actionCount] at heq
    split at heq
    · assumption
    · omega
  | t + 2, _, heq => by
    have hle := actionCount_le target actions (t + 1)
    unfold actionCount at heq
    have hsub : actionCount target actions (t + 1) = t + 1 := by
      split at heq <;> omega
    exact actionCount_eq_implies_zero target actions (t + 1) (Nat.succ_pos t) hsub

private theorem path_coord_bounds (mode : TaskFeatureMode) (live0 : Live bigClassConfig)
    (actions : ℕ → Act Grid.interface) :
    ∀ t live,
      path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode) (some live0) actions t =
          some live →
        (live.world.body.position.x.val : Int) ≤
          (live0.world.body.position.x.val : Int) + (actionCount .east actions t : Int) ∧
        (live0.world.body.position.x.val : Int) ≤
          (live.world.body.position.x.val : Int) + (actionCount .west actions t : Int) ∧
        (live0.world.body.position.y.val : Int) ≤
          (live.world.body.position.y.val : Int) + (actionCount .north actions t : Int) ∧
        (live.world.body.position.y.val : Int) ≤
          (live0.world.body.position.y.val : Int) + (actionCount .south actions t : Int)
  | 0, live, hpath => by
    cases Option.some.inj hpath
    simp [actionCount]
  | t + 1, live, hpath => by
    cases hprev : path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode) (some live0)
        actions t with
    | none =>
      change (path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode) (some live0)
          actions t).bind (gridAdvanceWith (@Acorn.Host.World.step) · (actions t)) =
          some live at hpath
      rw [hprev] at hpath
      cases hpath
    | some mid =>
      have ih := path_coord_bounds mode live0 actions t mid hprev
      have hstep : gridAdvanceWith (@Acorn.Host.World.step) mid (actions t) = some live := by
        change (path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode) (some live0)
            actions t).bind (gridAdvanceWith (@Acorn.Host.World.step) · (actions t)) =
            some live at hpath
        rw [hprev] at hpath
        exact hpath
      obtain ⟨events, hok, -⟩ := advance_some mid live (actions t) hstep
      have hcb := step_coord_bounds mid.world live.world _ events hok
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h1 := ih.1; have h2 := hcb.1
        unfold actionCount
        split <;> simp_all <;> omega
      · have h1 := ih.2.1; have h2 := hcb.2.1
        unfold actionCount
        split <;> simp_all <;> omega
      · have h1 := ih.2.2.1; have h2 := hcb.2.2.1
        unfold actionCount
        split <;> simp_all <;> omega
      · have h1 := ih.2.2.2; have h2 := hcb.2.2.2
        unfold actionCount
        split <;> simp_all <;> omega

private theorem gridPerceiving_hit_step4 (mode : TaskFeatureMode) (index : Bool × Bool)
    (actions : ℕ → Act Grid.interface) (t : ℕ) (ht : t ≤ gridPerceivingLength)
    (hsat : (gridPerceivingGoals (@Acorn.Host.World.step) mode index).satisfied
      (path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
        (gridPerceivingStart index) actions t)) :
    t = 4 ∧
      Host.Action.fromIndex (actions 0).val =
        directionAction (targetDirection index.1 index.2) := by
  obtain ⟨live, hpath, hgoal⟩ := hsat
  have hinstalled : live.world.goal = some (.find (gridTarget index)) :=
    path_goal mode _ live actions t hpath
  have hin := (find_goal_iff live.world (gridTarget index) hinstalled).mp hgoal
  have hcb := path_coord_bounds mode
    ⟨(situationWorld index.1).setGoal (.find (gridTarget index)), {}⟩
    actions t live hpath
  have hcx : ((situationWorld index.1).setGoal (.find (gridTarget index))).body.position.x.val =
      512 :=
    bigClassConfig_center_x
  have hcy : ((situationWorld index.1).setGoal (.find (gridTarget index))).body.position.y.val =
      512 :=
    bigClassConfig_center_y
  rw [hcx, hcy] at hcb
  unfold InGoalBox FeatureConstants.reachRadius Host.BoxPosition.position at hin
  dsimp only at hin
  have hleE := actionCount_le .east actions t
  have hleW := actionCount_le .west actions t
  have hleN := actionCount_le .north actions t
  have hleS := actionCount_le .south actions t
  unfold gridPerceivingLength at ht
  cases index with
  | mk night alt =>
    cases night <;> cases alt
    · simp only [gridTarget] at hin
      have ht4 : t = 4 := by omega
      subst ht4
      have hcnt : actionCount .east actions 4 = 4 := by omega
      exact ⟨rfl, actionCount_eq_implies_zero .east actions 4 (by decide) hcnt⟩
    · simp only [gridTarget] at hin
      have ht4 : t = 4 := by omega
      subst ht4
      have hcnt : actionCount .west actions 4 = 4 := by omega
      exact ⟨rfl, actionCount_eq_implies_zero .west actions 4 (by decide) hcnt⟩
    · simp only [gridTarget] at hin
      have ht4 : t = 4 := by omega
      subst ht4
      have hcnt : actionCount .north actions 4 = 4 := by omega
      exact ⟨rfl, actionCount_eq_implies_zero .north actions 4 (by decide) hcnt⟩
    · simp only [gridTarget] at hin
      have ht4 : t = 4 := by omega
      subst ht4
      have hcnt : actionCount .south actions 4 = 4 := by omega
      exact ⟨rfl, actionCount_eq_implies_zero .south actions 4 (by decide) hcnt⟩

private theorem directionAction_targetDirection_inj {a b : Bool × Bool}
    (h : directionAction (targetDirection a.1 a.2) = directionAction (targetDirection b.1 b.2)) :
    a = b := by
  cases a with
  | mk a1 a2 =>
    cases b with
    | mk b1 b2 =>
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
        simp [targetDirection, directionAction] at h ⊢

theorem gridPerceiving_covered (mode : TaskFeatureMode) :
    Covered (gridPerceivingFamily (@Acorn.Host.World.step) mode)
      (visitGoals (gridPerceivingGoals (@Acorn.Host.World.step) mode) gridPerceivingLength) 1 := by
  intro actions solved each
  refine Finset.card_le_one.mpr fun first inFirst second inSecond => ?_
  obtain ⟨t1, _, h1, hsat1⟩ := each first inFirst
  obtain ⟨t2, _, h2, hsat2⟩ := each second inSecond
  have ha1 := (gridPerceiving_hit_step4 mode first actions t1 h1 hsat1).2
  have ha2 := (gridPerceiving_hit_step4 mode second actions t2 h2 hsat2).2
  exact directionAction_targetDirection_inj (ha1.symm.trans ha2)

private theorem gridPerceiving_start_unsatisfied (index : Bool × Bool) :
    ((situationWorld index.1).setGoal (.find (gridTarget index))).goalSatisfied = false := by
  cases hg : ((situationWorld index.1).setGoal (.find (gridTarget index))).goalSatisfied with
  | false => rfl
  | true =>
    have hin := (find_goal_iff _ (gridTarget index) rfl).mp hg
    have hcx : ((situationWorld index.1).setGoal (.find (gridTarget index))).body.position.x.val =
        512 := bigClassConfig_center_x
    have hcy : ((situationWorld index.1).setGoal (.find (gridTarget index))).body.position.y.val =
        512 := bigClassConfig_center_y
    unfold InGoalBox FeatureConstants.reachRadius Host.BoxPosition.position at hin
    dsimp only at hin
    rw [hcx, hcy] at hin
    cases index with
    | mk night alt => cases night <;> cases alt <;> simp [gridTarget] at hin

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

def nowherePos : Host.Position :=
  ⟨⟨-4, by decide +kernel⟩, ⟨-4, by decide +kernel⟩⟩

private theorem nowherePos_unsatisfied (world : Host.World bigClassConfig)
    (installed : world.goal = some (.find nowherePos)) :
    world.goalSatisfied = false := by
  cases hg : world.goalSatisfied with
  | false => rfl
  | true =>
    have hin := (find_goal_iff world nowherePos installed).mp hg
    unfold InGoalBox Host.BoxPosition.position FeatureConstants.reachRadius nowherePos at hin
    dsimp only at hin
    omega

def situationRefOrigin (night : Bool) : Option (Live bigClassConfig) :=
  some ⟨(situationWorld night).setGoal (.find nowherePos), {}⟩

private theorem situation_ref_path_physical (mode : TaskFeatureMode) (index : Bool × Bool)
    (actions : ℕ → Act Grid.interface) :
    ∀ t,
      match path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
              (gridPerceivingStart index) actions t,
            path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
              (situationRefOrigin index.1) actions t with
      | none, none => True
      | some l₁, some l₂ =>
        physical l₁.world = physical l₂.world ∧
          l₁.world.goal = some (.find (gridTarget index)) ∧
          l₂.world.goal = some (.find nowherePos) ∧
          (1 ≤ t → l₁.world.goalSatisfied = false → l₁.carried = l₂.carried)
      | _, _ => False
  | 0 => ⟨rfl, rfl, rfl, fun h => absurd h (Nat.not_succ_le_zero 0)⟩
  | t + 1 => by
    have ih := situation_ref_path_physical mode index actions t
    dsimp only [path]
    cases h1 : path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
        (gridPerceivingStart index) actions t with
    | none =>
      cases h2 : path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
          (situationRefOrigin index.1) actions t with
      | none => trivial
      | some l₂ => rw [h1, h2] at ih; exact False.elim ih
    | some l₁ =>
      cases h2 : path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
          (situationRefOrigin index.1) actions t with
      | none => rw [h1, h2] at ih; exact False.elim ih
      | some l₂ =>
        rw [h1, h2] at ih
        obtain ⟨hphys, hg₁, hg₂, _⟩ := ih
        dsimp only [gridWorldWith, Option.bind_some, gridAdvanceWith]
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
            have hcontra := hsp1.symm.trans hsp2
            cases hcontra
        | ok p1 =>
          obtain ⟨next1, ev1⟩ := p1
          rw [hstep1] at hsp1
          cases hstep2 : l₂.world.step act with
          | error e2 =>
            rw [hstep2] at hsp2
            have hcontra := hsp1.symm.trans hsp2
            cases hcontra
          | ok p2 =>
            obtain ⟨next2, ev2⟩ := p2
            rw [hstep2] at hsp2
            have hpair := Except.ok.inj (hsp1.symm.trans hsp2)
            have hnp : physical next1 = physical next2 := (Prod.mk.inj hpair).1
            have hev0 : ({ ev1 with done := false } : Host.StepResult) =
                { ev2 with done := false } := (Prod.mk.inj hpair).2
            have hng1 : next1.goal = some (.find (gridTarget index)) :=
              (Host.World.step_goal l₁.world next1 act ev1 hstep1).1.trans hg₁
            have hng2 : next2.goal = some (.find nowherePos) :=
              (Host.World.step_goal l₂.world next2 act ev2 hstep2).1.trans hg₂
            refine ⟨hnp, hng1, hng2, fun _ hunsat1 => ?_⟩
            have hd1 : ev1.done = false :=
              (Host.World.step_completion l₁.world next1 act ev1 hstep1).trans hunsat1
            have hd2 : ev2.done = false :=
              (Host.World.step_completion l₂.world next2 act ev2 hstep2).trans
                (nowherePos_unsatisfied next2 hng2)
            have heq1 : ev1 = { ev1 with done := false } := by
              cases ev1
              simp only [Host.StepResult.mk.injEq, and_true] at hd1 ⊢
              exact hd1
            have heq2 : ev2 = { ev2 with done := false } := by
              cases ev2
              simp only [Host.StepResult.mk.injEq, and_true] at hd2 ⊢
              exact hd2
            exact congrArg Host.StepResult.raw ((heq1.trans hev0).trans heq2.symm)

theorem gridPerceiving_conceals_situation (mode : TaskFeatureMode) (here : Bool) :
    Conceals ((gridPerceivingFamily (@Acorn.Host.World.step) mode).side Prod.fst here)
      (sideOf (gridPerceivingGoals (@Acorn.Host.World.step) mode) Prod.fst here)
      (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode) (situationRefOrigin here) := by
  rintro ⟨index, hHere⟩ actions time unmet
  have hsame : index.1 = here := hHere
  subst hsame
  have hpair := situation_ref_path_physical mode index actions time
  change CurrentGridWorld.percept mode
      (path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
        (gridPerceivingStart index) actions time) =
    CurrentGridWorld.percept mode
      (path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
        (situationRefOrigin index.1) actions time)
  cases h1 : path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
      (gridPerceivingStart index) actions time with
  | none =>
    cases h2 : path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
        (situationRefOrigin index.1) actions time with
    | none => rfl
    | some l₂ => rw [h1, h2] at hpair; exact False.elim hpair
  | some l₁ =>
    cases h2 : path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
        (situationRefOrigin index.1) actions time with
    | none => rw [h1, h2] at hpair; exact False.elim hpair
    | some l₂ =>
      rw [h1, h2] at hpair
      obtain ⟨hphys, hg₁, hg₂, hcar⟩ := hpair
      have hunsat1 : l₁.world.goalSatisfied = false := by
        cases time with
        | zero =>
          cases Option.some.inj h1
          exact gridPerceiving_start_unsatisfied index
        | succ t =>
          cases hg : l₁.world.goalSatisfied with
          | false => rfl
          | true =>
            exact False.elim (unmet (t + 1) (Nat.succ_pos t) (Nat.le_refl _) ⟨l₁, h1, hg⟩)
      have hunsat2 : l₂.world.goalSatisfied = false := nowherePos_unsatisfied l₂.world hg₂
      have htask : l₁.world.taskObservation = l₂.world.taskObservation := by
        unfold Host.World.taskObservation
        rw [hg₁, hg₂]
        dsimp only
        have hobs1 := find_observe (gridTarget index) l₁.world.body.position.position
          l₁.world.body.inventory (l₁.world.time.toNat - l₁.world.goalStart.toNat).toUInt64
        have hobs2 := find_observe nowherePos l₂.world.body.position.position
          l₂.world.body.inventory (l₂.world.time.toNat - l₂.world.goalStart.toNat).toUInt64
        have heq1 : ((Host.Goal.find (gridTarget index)).observe
            l₁.world.body.position.position l₁.world.body.inventory
            (l₁.world.time.toNat - l₁.world.goalStart.toNat).toUInt64).satisfied =
            l₁.world.goalSatisfied := by
          rw [goalSatisfied_eq l₁.world _ hg₁]
        have heq2 : ((Host.Goal.find nowherePos).observe
            l₂.world.body.position.position l₂.world.body.inventory
            (l₂.world.time.toNat - l₂.world.goalStart.toNat).toUInt64).satisfied =
            l₂.world.goalSatisfied := by
          rw [goalSatisfied_eq l₂.world _ hg₂]
        rw [hobs1, hobs2, heq1, heq2, hunsat1, hunsat2]
      have hobs : sensed l₁.world = sensed l₂.world := by
        unfold sensed
        rw [world_observe_eq_of_physical_task l₁.world l₂.world hphys htask]
      have hcarried : l₁.carried = l₂.carried := by
        cases time with
        | zero =>
          cases Option.some.inj h1
          cases Option.some.inj h2
          rfl
        | succ t => exact hcar (Nat.succ_pos t) hunsat1
      simp only [CurrentGridWorld.percept, hobs, hcarried]

private def stepBoxPos (dir : Host.Direction) (k : ℕ) (hk : k ≤ 4) :
    Host.BoxPosition bigClassConfig :=
  match dir with
  | .east => ⟨⟨512 + k, by rw [bigClassConfig_side]; omega⟩,
              ⟨512, by rw [bigClassConfig_side]; omega⟩⟩
  | .west => ⟨⟨512 - k, by rw [bigClassConfig_side]; omega⟩,
              ⟨512, by rw [bigClassConfig_side]; omega⟩⟩
  | .north => ⟨⟨512, by rw [bigClassConfig_side]; omega⟩,
               ⟨512 - k, by rw [bigClassConfig_side]; omega⟩⟩
  | .south => ⟨⟨512, by rw [bigClassConfig_side]; omega⟩,
               ⟨512 + k, by rw [bigClassConfig_side]; omega⟩⟩

private theorem boxPos_ext {config : Host.WorldConfig} {a b : Host.BoxPosition config}
    (hx : a.x.val = b.x.val) (hy : a.y.val = b.y.val) : a = b := by
  cases a
  cases b
  exact congrArg₂ Host.BoxPosition.mk (Fin.ext hx) (Fin.ext hy)

private theorem stepBoxPos_zero (dir : Host.Direction) :
    stepBoxPos dir 0 (Nat.zero_le 4) = Host.BoxPosition.center bigClassConfig := by
  cases dir <;>
    exact boxPos_ext
      (by simp [stepBoxPos, bigClassConfig_center_x])
      (by simp [stepBoxPos, bigClassConfig_center_y])

private theorem stepBoxPos_translate (dir : Host.Direction) (k : ℕ) (hk : k < 4) :
    (stepBoxPos dir k (Nat.le_of_lt hk)).position.translate dir.delta.1 dir.delta.2 =
      some (stepBoxPos dir (k + 1) hk).position := by
  cases dir with
  | east =>
    exact CurrentCertificates.translate_of_eq _ _ 1 0
      (by simp [stepBoxPos, Host.BoxPosition.position]; omega)
      (by simp [stepBoxPos, Host.BoxPosition.position])
  | west =>
    exact CurrentCertificates.translate_of_eq _ _ (-1) 0
      (by simp [stepBoxPos, Host.BoxPosition.position]; omega)
      (by simp [stepBoxPos, Host.BoxPosition.position])
  | north =>
    exact CurrentCertificates.translate_of_eq _ _ 0 (-1)
      (by simp [stepBoxPos, Host.BoxPosition.position])
      (by simp [stepBoxPos, Host.BoxPosition.position]; omega)
  | south =>
    exact CurrentCertificates.translate_of_eq _ _ 0 1
      (by simp [stepBoxPos, Host.BoxPosition.position])
      (by simp [stepBoxPos, Host.BoxPosition.position]; omega)

private theorem walk_four_steps (mode : TaskFeatureMode) (night alt curAlt : Bool) :
    ∀ k (hk : k ≤ 4),
      ∃ live,
        path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
            (gridPerceivingStart (night, alt))
            (fun _ => code (directionAction (targetDirection night curAlt))) k =
          some live ∧
        live.world.body.position = stepBoxPos (targetDirection night curAlt) k hk ∧
        2000 - 2 * k ≤ live.world.body.energy.val ∧
        live.world.goal = some (.find (gridTarget (night, alt))) ∧
        (1 ≤ k → live.carried.events.done = live.world.goalSatisfied ∧
          live.carried.reward = live.carried.events.reward)
  | 0, _ => by
    refine ⟨⟨(situationWorld night).setGoal (.find (gridTarget (night, alt))), {}⟩,
      rfl, (stepBoxPos_zero _).symm, ?_, rfl, fun h => absurd h (by decide)⟩
    change 2000 ≤ (Host.Energy.new FeatureConstants.energyMax).val
    decide
  | k + 1, hk => by
    have hlt : k < 4 := Nat.lt_of_succ_le hk
    obtain ⟨prev, hprev, hpos, henergy, hgoal, _⟩ :=
      walk_four_steps mode night alt curAlt k (Nat.le_of_lt hlt)
    have htr : prev.world.body.position.position.translate
        (targetDirection night curAlt).delta.1 (targetDirection night curAlt).delta.2 =
        some (stepBoxPos (targetDirection night curAlt) (k + 1) hk).position := by
      rw [hpos]
      exact stepBoxPos_translate (targetDirection night curAlt) k hlt
    have he2 : 2 ≤ prev.world.body.energy.val := by omega
    obtain ⟨next, events, hstep, hnpos, hnenergy⟩ :=
      bigClass_move_step prev.world (targetDirection night curAlt)
        (stepBoxPos (targetDirection night curAlt) (k + 1) hk) htr he2
    have hact : Host.Action.fromIndex (code (directionAction (targetDirection night curAlt))).val =
        directionAction (targetDirection night curAlt) :=
      Host.Action.index_roundtrip _
    have hnE : 2000 - 2 * (k + 1) ≤ next.body.energy.val := by omega
    refine ⟨⟨next, events.raw⟩, ?_, hnpos, hnE,
      (Host.World.step_goal prev.world next _ events hstep).1.trans hgoal, fun _ =>
        ⟨Host.World.step_completion prev.world next _ events hstep, rfl⟩⟩
    change (path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
        (gridPerceivingStart (night, alt))
        (fun _ => code (directionAction (targetDirection night curAlt))) k).bind
        (gridAdvanceWith (@Acorn.Host.World.step) ·
          (code (directionAction (targetDirection night curAlt)))) =
      some ⟨next, events.raw⟩
    rw [hprev]
    simp only [Option.bind_some, gridAdvanceWith, hact, hstep]

private theorem landing_goalSatisfied_iff (night alt curAlt : Bool)
    (world : Host.World bigClassConfig)
    (hpos : world.body.position = stepBoxPos (targetDirection night curAlt) 4 (Nat.le_refl 4))
    (hgoal : world.goal = some (.find (gridTarget (night, alt)))) :
    world.goalSatisfied = decide (curAlt = alt) := by
  rw [Bool.eq_iff_iff, find_goal_iff world (gridTarget (night, alt)) hgoal, decide_eq_true_iff]
  unfold InGoalBox FeatureConstants.reachRadius
  rw [hpos]
  cases night <;> cases alt <;> cases curAlt <;>
    simp [targetDirection, stepBoxPos, gridTarget, Host.BoxPosition.position]

theorem gridPerceiving_feasible (mode : TaskFeatureMode) (index : Bool × Bool) :
    Feasible (visitGoals (gridPerceivingGoals (@Acorn.Host.World.step) mode) gridPerceivingLength
      index) (gridPerceivingStart index) := by
  obtain ⟨live, hpath, hpos, _, hgoal, _⟩ :=
    walk_four_steps mode index.1 index.2 index.2 4 (Nat.le_refl 4)
  have hsat : live.world.goalSatisfied = true := by
    rw [landing_goalSatisfied_iff index.1 index.2 index.2 live.world hpos hgoal]
    simp
  exact ⟨fun _ => code (directionAction (targetDirection index.1 index.2)),
    4, by decide, Nat.le_refl 4, ⟨live, hpath, hsat⟩⟩

def gridPerceiving_observableSituated (mode : TaskFeatureMode) :
    ObservableSituatedClass (gridPerceivingFamily (@Acorn.Host.World.step) mode)
      (gridPerceivingGoals (@Acorn.Host.World.step) mode) gridPerceivingLength Bool where
  situation := Prod.fst
  reference := fun _ => gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode
  origin := situationRefOrigin
  conceals := gridPerceiving_conceals_situation mode
  cover := fun _ => 1
  covered := fun here actions solved each => by
    have hmap : solved.card = (solved.image Subtype.val).card :=
      (Finset.card_image_of_injective solved Subtype.val_injective).symm
    rw [hmap]
    refine gridPerceiving_covered mode actions (solved.image Subtype.val) fun idx hmem => ?_
    obtain ⟨sub, hsub, rfl⟩ := Finset.mem_image.mp hmem
    exact each sub hsub
  members := gridPerceivingAll.toFinset
  distinct := fun i _ j _ hne => by
    by_cases h1 : i.1 = j.1
    · have h2 : i.2 ≠ j.2 := fun h => hne (Prod.ext h1 h)
      refine ⟨fun _ => code (directionAction (targetDirection i.1 i.2)), 4,
        .inl ⟨by decide, Nat.le_refl 4, ?_⟩⟩
      obtain ⟨l₁, hp1, hpos1, _, hg1, _⟩ := walk_four_steps mode i.1 i.2 i.2 4 (Nat.le_refl 4)
      have hjEq : j = (i.1, j.2) := Prod.ext h1.symm rfl
      obtain ⟨l₂, hp2, hpos2, _, hg2, _⟩ := walk_four_steps mode i.1 j.2 i.2 4 (Nat.le_refl 4)
      have hsat1 : l₁.world.goalSatisfied = true := by
        rw [landing_goalSatisfied_iff i.1 i.2 i.2 l₁.world hpos1 hg1]; simp
      have hsat2 : l₂.world.goalSatisfied = false := by
        rw [landing_goalSatisfied_iff i.1 j.2 i.2 l₂.world hpos2 hg2]
        exact decide_eq_false h2
      change ¬ ((∃ live, path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
            (gridPerceivingStart i) _ 4 = some live ∧ live.world.goalSatisfied = true) ↔
          (∃ live, path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
            (gridPerceivingStart j) _ 4 = some live ∧ live.world.goalSatisfied = true))
      rw [hjEq]
      have hiEq : i = (i.1, i.2) := rfl
      rw [hiEq, hp1, hp2]
      intro hiff
      obtain ⟨l₂', heq, ht⟩ := hiff.mp ⟨l₁, rfl, hsat1⟩
      cases Option.some.inj heq
      exact Bool.noConfusion (hsat2.symm.trans ht)
    · refine ⟨fun _ => code .wait, 0, .inr ⟨Nat.zero_le 4,
        fun earlier low high => absurd (Nat.le_trans low high) (by decide), ?_⟩⟩
      intro heq
      have hnight := congrArg isNightPercept heq
      change isNightPercept (CurrentGridWorld.percept mode (gridPerceivingStart i)) =
        isNightPercept (CurrentGridWorld.percept mode (gridPerceivingStart j)) at hnight
      rw [gridPerceivingStart, gridPerceivingStart, isNightPercept_start, isNightPercept_start]
        at hnight
      exact h1 hnight
  eachConcealed := fun here _ =>
    ⟨{(here, false), (here, true)},
      by change ({(here, false), (here, true)} : Finset (Bool × Bool)) ⊆ gridPerceivingAll.toFinset
         cases here <;> decide,
      by change ∀ i ∈ ({(here, false), (here, true)} : Finset (Bool × Bool)), i.1 = here
         cases here <;> decide,
      by change 1 < ({(here, false), (here, true)} : Finset (Bool × Bool)).card
         cases here <;> decide⟩
  large := by
    change ∑ _ : Bool, 1 < gridPerceivingAll.toFinset.card
    decide
  feasible := fun index _ => gridPerceiving_feasible mode index
  distinguishable := fun first second hne => by
    refine ⟨fun _ => code .wait, 0, Nat.zero_le 4, fun heq => hne ?_⟩
    have hnight := congrArg isNightPercept heq
    change isNightPercept (CurrentGridWorld.percept mode (situationRefOrigin first)) =
      isNightPercept (CurrentGridWorld.percept mode (situationRefOrigin second)) at hnight
    rw [situationRefOrigin, situationRefOrigin, isNightPercept_start,
      isNightPercept_start] at hnight
    exact hnight

private theorem gridWorld_step_achieved_eq_reward (mode : TaskFeatureMode)
    (state : Option (Live bigClassConfig)) (action : Act Grid.interface) :
    ((gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode).percept
        ((gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode).step state
          action)).frame.achieved =
      decide (((gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode).percept
        ((gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode).step state action)).reward =
          Binary32.one) := by
  cases state with
  | none =>
    change false = decide ((⟨0⟩ : Binary32) = Binary32.one)
    decide
  | some live =>
    change (CurrentGridWorld.percept mode
        (gridAdvanceWith (@Acorn.Host.World.step) live action)).frame.achieved =
      decide ((CurrentGridWorld.percept mode
        (gridAdvanceWith (@Acorn.Host.World.step) live action)).reward = Binary32.one)
    unfold gridAdvanceWith
    cases hstep : live.world.step (Host.Action.fromIndex action.val) with
    | error e =>
      change false = decide ((⟨0⟩ : Binary32) = Binary32.one)
      decide
    | ok pair =>
      obtain ⟨next, events⟩ := pair
      change events.done = decide (events.reward = Binary32.one)
      unfold Host.StepResult.reward
      cases events.done <;>
        simp [binary32_eq_iff_bits, Binary32.one]

theorem gridPerceiving_achieved_eq_reward (mode : TaskFeatureMode) (index : Bool × Bool)
    (agent : Agent Grid.interface) (time : ℕ) :
    (perceptAt (visitRuns (gridPerceivingFamily (@Acorn.Host.World.step) mode)
        gridPerceivingLength index).world agent
      (visitRuns (gridPerceivingFamily (@Acorn.Host.World.step) mode)
        gridPerceivingLength index).start time).frame.achieved =
      decide ((perceptAt (visitRuns (gridPerceivingFamily (@Acorn.Host.World.step) mode)
          gridPerceivingLength index).world agent
        (visitRuns (gridPerceivingFamily (@Acorn.Host.World.step) mode)
          gridPerceivingLength index).start time).reward = Binary32.one) := by
  cases time with
  | zero =>
    change false = decide ((⟨0⟩ : Binary32) = Binary32.one)
    decide
  | succ t =>
    let w := (visitRuns (gridPerceivingFamily (@Acorn.Host.World.step) mode)
      gridPerceivingLength index).world
    let s0 := (visitRuns (gridPerceivingFamily (@Acorn.Host.World.step) mode)
      gridPerceivingLength index).start
    change (CurrentGridWorld.percept mode (w.step (stateAt w agent s0 t)
        (actionAt w agent s0 t)).1).frame.achieved =
      decide ((CurrentGridWorld.percept mode (w.step (stateAt w agent s0 t)
        (actionAt w agent s0 t)).1).reward = Binary32.one)
    dsimp only [w, visitRuns, gridPerceivingFamily, visits]
    split
    · exact gridWorld_step_achieved_eq_reward mode _ _
    · change false = decide ((⟨0⟩ : Binary32) = Binary32.one)
      decide

def liftGridReward (mode : TaskFeatureMode) (value : Binary32) : Percept Grid.interface :=
  Grid.percept mode blank value (decide (value = Binary32.one))

theorem gridPerceiving_runsAsDriven_iff (mode : TaskFeatureMode) (agent : Agent Grid.interface) :
    RunsAsDriven (fun percept : Percept Grid.interface => (percept.reward, percept.frame.achieved))
        (visitRuns (gridPerceivingFamily (@Acorn.Host.World.step) mode) gridPerceivingLength)
        agent ↔
      RunsAsDriven (fun percept : Percept Grid.interface => percept.reward)
        (visitRuns (gridPerceivingFamily (@Acorn.Host.World.step) mode) gridPerceivingLength)
        agent :=
  ⟨fun driven => driven.of_reachable_factor (liftGridReward mode) (fun index runner time =>
      Prod.ext rfl (gridPerceiving_achieved_eq_reward mode index runner time).symm),
    fun driven => driven.of_comp Prod.fst (fun _ => rfl)⟩

def rewardOnlyCanon (mode : TaskFeatureMode) (percept : Percept Grid.interface) :
    Percept Grid.interface :=
  Grid.percept mode blank percept.reward false

def quietRewardWorld (mode : TaskFeatureMode) : World Grid.interface where
  State := Unit
  step := fun _ _ => ()
  percept := fun _ => Grid.percept mode blank ⟨0⟩ false

theorem gridPerceiving_masked_conceals (mode : TaskFeatureMode) :
    Conceals ((gridPerceivingFamily (@Acorn.Host.World.step) mode).masked (rewardOnlyCanon mode))
      (maskedGoals (gridPerceivingGoals (@Acorn.Host.World.step) mode) (rewardOnlyCanon mode))
      (quietRewardWorld mode) () := by
  intro index actions time unmet
  dsimp only [WorldClass.masked, gridPerceivingFamily]
  rw [path_masked]
  change rewardOnlyCanon mode (CurrentGridWorld.percept mode
      (path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
        (gridPerceivingStart index) actions time)) =
    Grid.percept mode blank ⟨0⟩ false
  cases time with
  | zero => rfl
  | succ t =>
    cases hprev : path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
        (gridPerceivingStart index) actions t with
    | none =>
      change rewardOnlyCanon mode (CurrentGridWorld.percept mode
          ((path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
            (gridPerceivingStart index) actions t).bind
              (gridAdvanceWith (@Acorn.Host.World.step) · (actions t)))) = _
      rw [hprev]
      rfl
    | some prev =>
      change rewardOnlyCanon mode (CurrentGridWorld.percept mode
          ((path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
            (gridPerceivingStart index) actions t).bind
              (gridAdvanceWith (@Acorn.Host.World.step) · (actions t)))) = _
      rw [hprev]
      dsimp only [Option.bind_some, gridAdvanceWith]
      cases hstep : prev.world.step (Host.Action.fromIndex (actions t).val) with
      | error e => rfl
      | ok pair =>
        obtain ⟨next, events⟩ := pair
        have hnotSat : ¬ (gridPerceivingGoals (@Acorn.Host.World.step) mode index).satisfied
            (some ⟨next, events.raw⟩) := by
          have hun := unmet (t + 1) (Nat.succ_pos t) (Nat.le_refl _)
          have hpath : path ((gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode).masked
              (rewardOnlyCanon mode)) (gridPerceivingStart index) actions (t + 1) =
              some ⟨next, events.raw⟩ := by
            rw [path_masked]
            change (path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
                (gridPerceivingStart index) actions t).bind
                  (gridAdvanceWith (@Acorn.Host.World.step) · (actions t)) = _
            rw [hprev]
            simp only [Option.bind_some, gridAdvanceWith, hstep]
          rw [hpath] at hun
          exact hun
        have hfalse : next.goalSatisfied = false :=
          Bool.eq_false_iff.mpr fun htrue => hnotSat ⟨⟨next, events.raw⟩, rfl, htrue⟩
        have hdone : events.done = false :=
          (Host.World.step_completion prev.world next _ events hstep).trans hfalse
        have hrew : events.raw.reward = ⟨0⟩ := by
          simp [Host.StepResult.raw, Host.StepResult.reward, hdone]
        simp only [rewardOnlyCanon, CurrentGridWorld.percept, Grid.percept, hrew]

def gridPerceiving_perceptNeeded (mode : TaskFeatureMode) :
    PerceptNeeded (fun percept : Percept Grid.interface => percept.reward)
      (gridPerceivingFamily (@Acorn.Host.World.step) mode)
      (gridPerceivingGoals (@Acorn.Host.World.step) mode) gridPerceivingLength 3 2 where
  canon := rewardOnlyCanon mode
  keeps := fun _ => rfl
  reference := quietRewardWorld mode
  origin := ()
  conceals := gridPerceiving_masked_conceals mode
  cover := 1
  covered := gridPerceiving_covered mode
  short := by decide

theorem gridPerceiving_perceivingNeeded_separates (mode : TaskFeatureMode) :
    PerceivingNeeded (fun percept : Percept Grid.interface => percept.reward)
      (visitRuns (gridPerceivingFamily (@Acorn.Host.World.step) mode) gridPerceivingLength)
      (SeparatesBy (gridPerceivingFamily (@Acorn.Host.World.step) mode)
        (gridPerceivingGoals (@Acorn.Host.World.step) mode) gridPerceivingLength 3
        gridPerceivingAll 2) :=
  (gridPerceiving_perceptNeeded mode).perceivingNeeded gridPerceivingAll

open Classical in
private theorem rewardNat_visit_step (mode : TaskFeatureMode) (agent : Agent Grid.interface)
    (index : Bool × Bool) (visit step : ℕ) (hstep : step ≤ 4) :
    rewardNat (perceptAt
        (visitRuns (gridPerceivingFamily (@Acorn.Host.World.step) mode) gridPerceivingLength
          index).world
        agent
        (visitRuns (gridPerceivingFamily (@Acorn.Host.World.step) mode) gridPerceivingLength
          index).start
        (visit * (4 + 1) + step)) =
      if step = 4 ∧ SolvesOnVisit (gridPerceivingFamily (@Acorn.Host.World.step) mode)
          (gridPerceivingGoals (@Acorn.Host.World.step) mode) gridPerceivingLength
          agent visit index then 1 else 0 := by
  have hst := visits_state (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
    (gridPerceivingStart index) 4 agent visit step hstep
  cases step with
  | zero =>
    simp only [Nat.add_zero]
    change rewardNat (CurrentGridWorld.percept mode
      (stateAt (visits (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
          (gridPerceivingStart index) 4) agent
        (visitStart (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
          (gridPerceivingStart index) 4) (visit * (4 + 1))).1) = 0
    rw [visits_period]
    simp [rewardNat, visitStart, CurrentGridWorld.percept, Grid.percept, gridPerceivingStart,
      Binary32.one]
  | succ s =>
    let resumed := agent.resume
      (memoryAt (visits (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
          (gridPerceivingStart index) 4) agent
        (visitStart (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
          (gridPerceivingStart index) 4) (visit * (4 + 1)))
    let acts := actionAt (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
      resumed (gridPerceivingStart index)
    have hpathEq :
        (stateAt (visits (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
            (gridPerceivingStart index) 4) agent
          (visitStart (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
            (gridPerceivingStart index) 4) (visit * (4 + 1) + (s + 1))).1 =
          path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
            (gridPerceivingStart index) acts (s + 1) := by
      rw [hst, stateAt_eq_path]
    have hrewEq :
        rewardNat (perceptAt
          (visitRuns (gridPerceivingFamily (@Acorn.Host.World.step) mode) gridPerceivingLength
            index).world
          agent
          (visitRuns (gridPerceivingFamily (@Acorn.Host.World.step) mode) gridPerceivingLength
            index).start
          (visit * (4 + 1) + (s + 1))) =
        if (gridPerceivingGoals (@Acorn.Host.World.step) mode index).satisfied
            (path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
              (gridPerceivingStart index) acts (s + 1)) then 1 else 0 := by
      change rewardNat (CurrentGridWorld.percept mode
          (stateAt (visits (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
              (gridPerceivingStart index) 4) agent
            (visitStart (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
              (gridPerceivingStart index) 4) (visit * (4 + 1) + (s + 1))).1) = _
      rw [hpathEq]
      change rewardNat (CurrentGridWorld.percept mode
          ((path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
              (gridPerceivingStart index) acts s).bind
            (gridAdvanceWith (@Acorn.Host.World.step) · (acts s)))) =
        if (gridPerceivingGoals (@Acorn.Host.World.step) mode index).satisfied
            ((path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
              (gridPerceivingStart index) acts s).bind
              (gridAdvanceWith (@Acorn.Host.World.step) · (acts s))) then 1 else 0
      cases hprev : path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
          (gridPerceivingStart index) acts s with
      | none =>
        simp [rewardNat, CurrentGridWorld.percept, Grid.percept, Binary32.one,
          gridPerceivingGoals]
      | some prev =>
        dsimp only [Option.bind_some]
        have hstepRes : ∀ res, prev.world.step (Host.Action.fromIndex (acts s).val) = res →
            rewardNat (CurrentGridWorld.percept mode
                (gridAdvanceWith (@Acorn.Host.World.step) prev (acts s))) =
              if (gridPerceivingGoals (@Acorn.Host.World.step) mode index).satisfied
                  (gridAdvanceWith (@Acorn.Host.World.step) prev (acts s)) then 1 else 0 := by
          intro res hok
          unfold gridAdvanceWith
          simp only [hok]
          cases res with
          | error e =>
            simp [rewardNat, CurrentGridWorld.percept, Grid.percept, Binary32.one,
              gridPerceivingGoals]
          | ok pair =>
            obtain ⟨next, events⟩ := pair
            have hcomp := Host.World.step_completion prev.world next _ events hok
            cases hg : next.goalSatisfied with
            | false =>
              have hd : events.done = false := hcomp.trans hg
              have hnot : ¬ (gridPerceivingGoals (@Acorn.Host.World.step) mode index).satisfied
                  (some ⟨next, events.raw⟩) := by
                rintro ⟨live, heq, htrue⟩
                cases Option.some.inj heq
                rw [hg] at htrue
                exact Bool.noConfusion htrue
              rw [ite_eq_right hnot]
              simp [rewardNat, CurrentGridWorld.percept, Grid.percept, Host.StepResult.raw,
                Host.StepResult.reward, hd, Binary32.one]
            | true =>
              have hd : events.done = true := hcomp.trans hg
              have hyes : (gridPerceivingGoals (@Acorn.Host.World.step) mode index).satisfied
                  (some ⟨next, events.raw⟩) := ⟨⟨next, events.raw⟩, rfl, hg⟩
              rw [ite_eq_left hyes]
              simp [rewardNat, CurrentGridWorld.percept, Grid.percept, Host.StepResult.raw,
                Host.StepResult.reward, hd, Binary32.one]
        exact hstepRes _ rfl
    rw [hrewEq]
    by_cases hs4 : s + 1 = 4
    · have hiff :
          (gridPerceivingGoals (@Acorn.Host.World.step) mode index).satisfied
              (path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
                (gridPerceivingStart index) acts (s + 1)) ↔
            SolvesOnVisit (gridPerceivingFamily (@Acorn.Host.World.step) mode)
              (gridPerceivingGoals (@Acorn.Host.World.step) mode) gridPerceivingLength
              agent visit index := by
        constructor
        · intro hsat
          refine ⟨s + 1, Nat.succ_pos s, hstep, ?_⟩
          dsimp only [gridPerceivingFamily, gridPerceivingLength]
          rw [hpathEq]
          exact hsat
        · rintro ⟨step', low', high', hsat'⟩
          dsimp only [gridPerceivingFamily, gridPerceivingLength] at hsat'
          have hst' := visits_state (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
            (gridPerceivingStart index) 4 agent visit step' high'
          rw [hst', stateAt_eq_path] at hsat'
          have h4' := (gridPerceiving_hit_step4 mode index acts step' high' hsat').1
          have heqStep : step' = s + 1 := h4'.trans hs4.symm
          exact heqStep ▸ hsat'
      rw [if_congr hiff rfl rfl]
      simp [hs4]
    · have hnot : ¬ (gridPerceivingGoals (@Acorn.Host.World.step) mode index).satisfied
          (path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
            (gridPerceivingStart index) acts (s + 1)) := fun hsat =>
        hs4 (gridPerceiving_hit_step4 mode index acts (s + 1) hstep hsat).1
      simp [hs4, hnot]

private theorem sum_range_mul_five (f : ℕ → ℕ) :
    ∀ h, ∑ t ∈ Finset.range (h * (4 + 1)), f t =
      ∑ v ∈ Finset.range h,
        (f (v * (4 + 1)) + f (v * (4 + 1) + 1) + f (v * (4 + 1) + 2) +
          f (v * (4 + 1) + 3) + f (v * (4 + 1) + 4))
  | 0 => by simp
  | h + 1 => by
    have hmul : (h + 1) * (4 + 1) = h * (4 + 1) + 5 := by omega
    rw [hmul, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, sum_range_mul_five f h,
      Finset.sum_range_succ]
    omega

open Classical in
theorem gridPerceivingStreamReward_eq_solved (mode : TaskFeatureMode) (horizonVisits : ℕ)
    (agent : Agent Grid.interface) :
    gridPerceivingStreamReward (@Acorn.Host.World.step) mode horizonVisits agent =
      ∑ visit ∈ Finset.range horizonVisits,
        (Finset.univ.filter fun index : Bool × Bool =>
          SolvesOnVisit (gridPerceivingFamily (@Acorn.Host.World.step) mode)
            (gridPerceivingGoals (@Acorn.Host.World.step) mode) gridPerceivingLength
            agent visit index).card := by
  unfold gridPerceivingStreamReward
  change ∑ index : Bool × Bool, ∑ t ∈ Finset.range (horizonVisits * (4 + 1)),
      rewardNat (perceptAt
        (visitRuns (gridPerceivingFamily (@Acorn.Host.World.step) mode) gridPerceivingLength
          index).world
        agent
        (visitRuns (gridPerceivingFamily (@Acorn.Host.World.step) mode) gridPerceivingLength
          index).start t) = _
  have hinner : ∀ index : Bool × Bool,
      ∑ t ∈ Finset.range (horizonVisits * (4 + 1)),
        rewardNat (perceptAt
          (visitRuns (gridPerceivingFamily (@Acorn.Host.World.step) mode) gridPerceivingLength
            index).world
          agent
          (visitRuns (gridPerceivingFamily (@Acorn.Host.World.step) mode) gridPerceivingLength
            index).start t) =
      ∑ visit ∈ Finset.range horizonVisits,
        if SolvesOnVisit (gridPerceivingFamily (@Acorn.Host.World.step) mode)
            (gridPerceivingGoals (@Acorn.Host.World.step) mode) gridPerceivingLength
            agent visit index then 1 else 0 := by
    intro index
    rw [sum_range_mul_five]
    refine Finset.sum_congr rfl fun visit _ => ?_
    have h0 := rewardNat_visit_step mode agent index visit 0 (by decide)
    have h1 := rewardNat_visit_step mode agent index visit 1 (by decide)
    have h2 := rewardNat_visit_step mode agent index visit 2 (by decide)
    have h3 := rewardNat_visit_step mode agent index visit 3 (by decide)
    have h4 := rewardNat_visit_step mode agent index visit 4 (by decide)
    simp only [Nat.add_zero] at h0
    rw [h0, h1, h2, h3, h4]
    simp
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun visit _ => ?_
  have hsumCard : ∀ (s : Finset (Bool × Bool)) (p : Bool × Bool → Prop) [DecidablePred p],
      (∑ x ∈ s, if p x then 1 else 0) = (s.filter p).card := by
    intro s p _
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.filter_insert]
      by_cases hp : p a
      · rw [ite_eq_left hp, ite_eq_left hp, Finset.card_insert_of_notMem (by simp [ha]), ih]
        omega
      · rw [ite_eq_right hp, ite_eq_right hp, Nat.zero_add, ih]
  exact hsumCard Finset.univ _

theorem gridPerceiving_streamReward_le_of_runsAsDriven (mode : TaskFeatureMode)
    (horizonVisits : ℕ) {rival : Agent Grid.interface}
    (driven : RunsAsDriven (fun percept : Percept Grid.interface => percept.reward)
      (visitRuns (gridPerceivingFamily (@Acorn.Host.World.step) mode) gridPerceivingLength) rival) :
    gridPerceivingStreamReward (@Acorn.Host.World.step) mode horizonVisits rival ≤
      ∑ visit ∈ Finset.range horizonVisits, (visit + 1) := by
  classical
  rw [gridPerceivingStreamReward_eq_solved]
  obtain ⟨shadow, blind, same⟩ := driven
  refine Finset.sum_le_sum fun visit _ => ?_
  have hcov := visits_ever (gridPerceiving_masked_conceals mode)
    (covered_masked (rewardOnlyCanon mode) (gridPerceiving_covered mode)) shadow (visit + 1)
    (Finset.univ.filter fun index : Bool × Bool =>
      SolvesOnVisit (gridPerceivingFamily (@Acorn.Host.World.step) mode)
        (gridPerceivingGoals (@Acorn.Host.World.step) mode) gridPerceivingLength
        rival visit index)
    (fun index hmem => by
      have hsol : SolvesOnVisit (gridPerceivingFamily (@Acorn.Host.World.step) mode)
          (gridPerceivingGoals (@Acorn.Host.World.step) mode) gridPerceivingLength
          rival visit index := (Finset.mem_filter.mp hmem).2
      refine ⟨visit, Nat.lt_succ_self visit,
        (blind.masked_solves (rewardOnlyCanon mode) (fun _ => rfl)
          (gridPerceivingFamily (@Acorn.Host.World.step) mode)
          (gridPerceivingGoals (@Acorn.Host.World.step) mode) gridPerceivingLength visit index).mpr
          ?_⟩
      obtain ⟨step, low, high, met⟩ := hsol
      exact ⟨step, low, high, Eq.mp (congrArg
        (fun state : Option (Live bigClassConfig) × Fin (gridPerceivingLength + 1) =>
          (gridPerceivingGoals (@Acorn.Host.World.step) mode index).satisfied state.1)
        (same index _)) met⟩)
  simpa using hcov

theorem gridPerceiving_streamReward_le_of_experienceFree (mode : TaskFeatureMode)
    (horizonVisits : ℕ) {rival : Agent Grid.interface} (free : ExperienceFree rival) :
    gridPerceivingStreamReward (@Acorn.Host.World.step) mode horizonVisits rival ≤
      2 * horizonVisits := by
  classical
  rw [gridPerceivingStreamReward_eq_solved]
  have hle : ∑ visit ∈ Finset.range horizonVisits,
      (Finset.univ.filter fun index : Bool × Bool =>
        SolvesOnVisit (gridPerceivingFamily (@Acorn.Host.World.step) mode)
          (gridPerceivingGoals (@Acorn.Host.World.step) mode) gridPerceivingLength
          rival visit index).card ≤
      ∑ _visit ∈ Finset.range horizonVisits, 2 := by
    refine Finset.sum_le_sum fun visit _ => ?_
    have hneed := (gridPerceiving_observableSituated mode).need free visit
      (Finset.univ.filter fun index : Bool × Bool =>
        SolvesOnVisit (gridPerceivingFamily (@Acorn.Host.World.step) mode)
          (gridPerceivingGoals (@Acorn.Host.World.step) mode) gridPerceivingLength
          rival visit index)
      (fun index hmem => (Finset.mem_filter.mp hmem).2)
    simpa [gridPerceiving_observableSituated] using hneed
  calc _ ≤ ∑ _visit ∈ Finset.range horizonVisits, 2 := hle
    _ = 2 * horizonVisits := by simp [Nat.mul_comm]

private theorem agent_visit_trace (mode : TaskFeatureMode) (night alt memNight curAlt : Bool) :
    let w := visits (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
      (gridPerceivingStart (night, alt)) 4
    let s0 := visitStart (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
      (gridPerceivingStart (night, alt)) 4
    let a := gridPerceivingAgent.resume (⟨0, by decide⟩, memNight, curAlt)
    (∀ k (hk : k ≤ 4),
      (loop w a s0 k).2 =
        (⟨k, Nat.lt_succ_of_le hk⟩, if k = 0 then memNight else night, curAlt) ∧
      (loop w a s0 k).1.2 = ⟨k, Nat.lt_succ_of_le hk⟩ ∧
      (loop w a s0 k).1.1 =
        path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
          (gridPerceivingStart (night, alt))
          (fun _ => code (directionAction (targetDirection night curAlt))) k) ∧
    (loop w a s0 5 = (s0, (⟨0, by decide⟩, night, alt))) ∧
    (SolvesOnVisit (gridPerceivingFamily (@Acorn.Host.World.step) mode)
      (gridPerceivingGoals (@Acorn.Host.World.step) mode) gridPerceivingLength
      a 0 (night, alt) ↔ curAlt = alt) := by
  intro w s0 a
  have hwalk : ∀ k (hk : k ≤ 4),
      (loop w a s0 k).2 =
        (⟨k, Nat.lt_succ_of_le hk⟩, if k = 0 then memNight else night, curAlt) ∧
      (loop w a s0 k).1.2 = ⟨k, Nat.lt_succ_of_le hk⟩ ∧
      (loop w a s0 k).1.1 =
        path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
          (gridPerceivingStart (night, alt))
          (fun _ => code (directionAction (targetDirection night curAlt))) k := by
    intro k
    induction k with
    | zero => intro _; exact ⟨rfl, rfl, rfl⟩
    | succ k ih =>
      intro hk
      have hlt : k < 4 := Nat.lt_of_succ_le hk
      obtain ⟨ihM, ihC, ihS⟩ := ih (Nat.le_of_lt hlt)
      change (interact w a (loop w a s0 k)).2 = _ ∧
        (interact w a (loop w a s0 k)).1.2 = _ ∧
        (interact w a (loop w a s0 k)).1.1 = _
      unfold interact
      have hact : a.act (loop w a s0 k).2 (w.percept (loop w a s0 k).1) =
          (code (directionAction (targetDirection night curAlt)),
            (⟨k + 1, Nat.lt_succ_of_le hk⟩, night, curAlt)) := by
        rw [ihM]
        generalize hpv : w.percept (loop w a s0 k).1 = p
        dsimp only [a, Agent.resume, gridPerceivingAgent]
        rw [dite_eq_left hlt]
        cases k with
        | zero =>
          have hp : p = CurrentGridWorld.percept mode (gridPerceivingStart (night, alt)) :=
            hpv.symm
          rw [hp]
          simp only [↓reduceIte, gridPerceivingStart, isNightPercept_start]
        | succ k' =>
          simp only [Nat.add_one_ne_zero, ↓reduceIte]
      rw [hact]
      have hwstep : w.step (loop w a s0 k).1
          (code (directionAction (targetDirection night curAlt))) =
          ((gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode).step (loop w a s0 k).1.1
              (code (directionAction (targetDirection night curAlt))),
            ⟨k + 1, Nat.lt_succ_of_le hk⟩) := by
        have hlt' : (loop w a s0 k).1.2.val < 4 := by rw [ihC]; exact hlt
        generalize hst : (loop w a s0 k).1 = st at hlt' ihC ⊢
        dsimp only [w, visits]
        rw [dite_eq_left hlt']
        exact Prod.ext rfl (Fin.ext (congrArg (· + 1) (congrArg Fin.val ihC)))
      rw [hwstep, ihS]
      exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hM4, hC4, hS4⟩ := hwalk 4 (Nat.le_refl 4)
  obtain ⟨live4, hpath4, hpos4, _, hgoal4, hcar4⟩ :=
    walk_four_steps mode night alt curAlt 4 (Nat.le_refl 4)
  have hdone4 := (hcar4 (by decide)).1
  have hrew4 := (hcar4 (by decide)).2
  have hsat4 := landing_goalSatisfied_iff night alt curAlt live4.world hpos4 hgoal4
  have hstep5 : loop w a s0 5 = (s0, (⟨0, by decide⟩, night, alt)) := by
    change interact w a (loop w a s0 4) = _
    unfold interact
    have hper4 : (w.percept (loop w a s0 4).1).reward = live4.carried.reward := by
      change (CurrentGridWorld.percept mode (loop w a s0 4).1.1).reward = live4.carried.reward
      rw [hS4, hpath4]
      rfl
    have hwon : decide ((w.percept (loop w a s0 4).1).reward.bits = Binary32.one.bits) =
        decide (curAlt = alt) := by
      rw [hper4, hrew4]
      have hd : live4.carried.events.done = decide (curAlt = alt) := hdone4.trans hsat4
      cases hc : decide (curAlt = alt) <;>
        simp [Host.StepResult.reward, hd, hc, Binary32.one]
    have hact4 : a.act (loop w a s0 4).2 (w.percept (loop w a s0 4).1) =
        (code .wait, (⟨0, by decide⟩, night, alt)) := by
      rw [hM4]
      generalize hp4 : w.percept (loop w a s0 4).1 = p4 at hwon ⊢
      dsimp only [a, Agent.resume, gridPerceivingAgent]
      rw [dite_eq_right (Nat.lt_irrefl 4), hwon]
      cases curAlt <;> cases alt <;> rfl
    rw [hact4]
    have hreset : w.step (loop w a s0 4).1 (code .wait) = s0 := by
      have hnot : ¬ (loop w a s0 4).1.2.val < 4 := by rw [hC4]; exact Nat.lt_irrefl 4
      generalize hst4 : (loop w a s0 4).1 = st4 at hnot ⊢
      dsimp only [w, visits]
      rw [dite_eq_right hnot]
      rfl
    rw [hreset]
    rfl
  refine ⟨hwalk, hstep5, ?_⟩
  constructor
  · rintro ⟨step, low, high, hmet⟩
    simp only [Nat.zero_mul, Nat.zero_add] at hmet
    dsimp only [gridPerceivingFamily, gridPerceivingLength] at hmet
    have hstep4 : step = 4 := by
      have hst := (hwalk step high).2.2
      change (gridPerceivingGoals (@Acorn.Host.World.step) mode (night, alt)).satisfied
        (loop w a s0 step).1.1 at hmet
      rw [hst] at hmet
      exact (gridPerceiving_hit_step4 mode (night, alt) _ step high hmet).1
    subst hstep4
    change (gridPerceivingGoals (@Acorn.Host.World.step) mode (night, alt)).satisfied
      (loop w a s0 4).1.1 at hmet
    rw [hS4, hpath4] at hmet
    obtain ⟨live', heq, htrue⟩ := hmet
    cases Option.some.inj heq
    rw [hsat4] at htrue
    exact of_decide_eq_true htrue
  · intro heq
    refine ⟨4, by decide, Nat.le_refl 4, ?_⟩
    simp only [Nat.zero_mul, Nat.zero_add]
    dsimp only [gridPerceivingFamily, gridPerceivingLength]
    change (gridPerceivingGoals (@Acorn.Host.World.step) mode (night, alt)).satisfied
      (loop w a s0 4).1.1
    rw [hS4, hpath4]
    exact ⟨live4, rfl, hsat4.trans (decide_eq_true heq)⟩

private theorem gridPerceivingAgent_memory_at_visit (mode : TaskFeatureMode)
    (index : Bool × Bool) :
    ∀ visit, 1 ≤ visit →
      memoryAt (visits (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
          (gridPerceivingStart index) 4) gridPerceivingAgent
        (visitStart (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
          (gridPerceivingStart index) 4) (visit * (4 + 1)) =
        (⟨0, by decide⟩, index.1, index.2)
  | 0, hpos => absurd hpos (by decide)
  | 1, _ => by
    have h5 := (agent_visit_trace mode index.1 index.2 false false).2.1
    exact congrArg Prod.snd h5
  | v + 2, _ => by
    have ih := gridPerceivingAgent_memory_at_visit mode index (v + 1) (Nat.succ_pos v)
    have hadd := memoryAt_add (visits (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
        (gridPerceivingStart index) 4) gridPerceivingAgent
      (visitStart (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
        (gridPerceivingStart index) 4) ((v + 1) * (4 + 1)) 5
    rw [visits_period, ih] at hadd
    have hmul : (v + 2) * (4 + 1) = (v + 1) * (4 + 1) + 5 := by omega
    rw [hmul, hadd]
    exact congrArg Prod.snd (agent_visit_trace mode index.1 index.2 index.1 index.2).2.1

theorem gridPerceivingAgent_solves_visit0_iff (mode : TaskFeatureMode) (index : Bool × Bool) :
    SolvesOnVisit (gridPerceivingFamily (@Acorn.Host.World.step) mode)
      (gridPerceivingGoals (@Acorn.Host.World.step) mode) gridPerceivingLength
      gridPerceivingAgent 0 index ↔ index.2 = false := by
  have h := (agent_visit_trace mode index.1 index.2 false false).2.2
  exact h.trans eq_comm

theorem gridPerceivingAgent_solves_visit_ge1 (mode : TaskFeatureMode) (index : Bool × Bool)
    (visit : ℕ) (hpos : 1 ≤ visit) :
    SolvesOnVisit (gridPerceivingFamily (@Acorn.Host.World.step) mode)
      (gridPerceivingGoals (@Acorn.Host.World.step) mode) gridPerceivingLength
      gridPerceivingAgent visit index := by
  rw [solvesOnVisit_iff]
  have hmem := gridPerceivingAgent_memory_at_visit mode index visit hpos
  dsimp only [gridPerceivingFamily, gridPerceivingLength]
  change Solves (gridPerceivingFamily (@Acorn.Host.World.step) mode)
      (visitGoals (gridPerceivingGoals (@Acorn.Host.World.step) mode) 4)
      (gridPerceivingAgent.resume (memoryAt
        (visits (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
          (gridPerceivingStart index) 4) gridPerceivingAgent
        (visitStart (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
          (gridPerceivingStart index) 4) (visit * (4 + 1)))) index
  rw [hmem]
  have hsol := (agent_visit_trace mode index.1 index.2 index.1 index.2).2.2.mpr rfl
  exact (solvesOnVisit_iff (gridPerceivingFamily (@Acorn.Host.World.step) mode)
    (gridPerceivingGoals (@Acorn.Host.World.step) mode) 4
    (gridPerceivingAgent.resume (⟨0, by decide⟩, index.1, index.2)) 0 index).mp hsol

theorem gridPerceivingAgent_streamReward_two (mode : TaskFeatureMode) :
    gridPerceivingStreamReward (@Acorn.Host.World.step) mode 2 gridPerceivingAgent = 6 := by
  classical
  rw [gridPerceivingStreamReward_eq_solved]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : (Finset.univ.filter fun index : Bool × Bool =>
      SolvesOnVisit (gridPerceivingFamily (@Acorn.Host.World.step) mode)
        (gridPerceivingGoals (@Acorn.Host.World.step) mode) gridPerceivingLength
        gridPerceivingAgent 0 index).card = 2 := by
    have heq : (Finset.univ.filter fun index : Bool × Bool =>
        SolvesOnVisit (gridPerceivingFamily (@Acorn.Host.World.step) mode)
          (gridPerceivingGoals (@Acorn.Host.World.step) mode) gridPerceivingLength
          gridPerceivingAgent 0 index) = {(false, false), (true, false)} := by
      ext index
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, gridPerceivingAgent_solves_visit0_iff]
      cases index with
      | mk a b => cases a <;> cases b <;> decide
    rw [heq]
    decide
  have h1 : (Finset.univ.filter fun index : Bool × Bool =>
      SolvesOnVisit (gridPerceivingFamily (@Acorn.Host.World.step) mode)
        (gridPerceivingGoals (@Acorn.Host.World.step) mode) gridPerceivingLength
        gridPerceivingAgent 1 index).card = 4 := by
    have heq : (Finset.univ.filter fun index : Bool × Bool =>
        SolvesOnVisit (gridPerceivingFamily (@Acorn.Host.World.step) mode)
          (gridPerceivingGoals (@Acorn.Host.World.step) mode) gridPerceivingLength
          gridPerceivingAgent 1 index) = Finset.univ := by
      ext index
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact gridPerceivingAgent_solves_visit_ge1 mode index 1 (Nat.le_refl 1)
    rw [heq]
    decide
  omega

theorem gridPerceiving_perceivingDecidesReward (mode : TaskFeatureMode) :
    PerceivingDecidesReward (fun percept : Percept Grid.interface => percept.reward)
      (visitRuns (gridPerceivingFamily (@Acorn.Host.World.step) mode) gridPerceivingLength)
      (gridPerceivingStreamReward (@Acorn.Host.World.step) mode 2) := by
  refine ⟨gridPerceivingAgent, fun rival driven => ?_⟩
  have hbound := gridPerceiving_streamReward_le_of_runsAsDriven mode 2 driven
  have hsum : ∑ visit ∈ Finset.range 2, (visit + 1) = 3 := by decide
  rw [hsum] at hbound
  rw [gridPerceivingAgent_streamReward_two]
  omega

theorem gridPerceiving_perceivingDecides (mode : TaskFeatureMode) :
    PerceivingDecides (fun percept : Percept Grid.interface => percept.reward)
      (visitRuns (gridPerceivingFamily (@Acorn.Host.World.step) mode) gridPerceivingLength)
      (fun agent => ∀ rival : Agent Grid.interface,
        RunsAsDriven (fun percept : Percept Grid.interface => percept.reward)
          (visitRuns (gridPerceivingFamily (@Acorn.Host.World.step) mode) gridPerceivingLength)
          rival →
        gridPerceivingStreamReward (@Acorn.Host.World.step) mode 2 rival <
          gridPerceivingStreamReward (@Acorn.Host.World.step) mode 2 agent) :=
  (gridPerceiving_perceivingDecidesReward mode).perceivingDecides Nat.lt_irrefl

theorem gridPerceiving_actions_differ (mode : TaskFeatureMode) :
    ∃ agent : Agent Grid.interface, ∀ rival : Agent Grid.interface,
      RunsAsDriven (fun percept : Percept Grid.interface => percept.reward)
          (visitRuns (gridPerceivingFamily (@Acorn.Host.World.step) mode) gridPerceivingLength)
          rival →
        gridPerceivingStreamReward (@Acorn.Host.World.step) mode 2 rival <
            gridPerceivingStreamReward (@Acorn.Host.World.step) mode 2 agent ∧
          ∃ index time,
            actionAt (visitRuns (gridPerceivingFamily (@Acorn.Host.World.step) mode)
                gridPerceivingLength index).world agent
              (visitRuns (gridPerceivingFamily (@Acorn.Host.World.step) mode)
                gridPerceivingLength index).start time ≠
            actionAt (visitRuns (gridPerceivingFamily (@Acorn.Host.World.step) mode)
                gridPerceivingLength index).world rival
              (visitRuns (gridPerceivingFamily (@Acorn.Host.World.step) mode)
                gridPerceivingLength index).start time :=
  (gridPerceiving_perceivingDecidesReward mode).actions_differ Nat.lt_irrefl
    (gridPerceivingStreamReward_extensional (@Acorn.Host.World.step) mode 2)

theorem gridPerceiving_beats_experienceFree (mode : TaskFeatureMode) :
    ∀ rival : Agent Grid.interface, ExperienceFree rival →
      gridPerceivingStreamReward (@Acorn.Host.World.step) mode 2 rival <
        gridPerceivingStreamReward (@Acorn.Host.World.step) mode 2 gridPerceivingAgent := by
  intro rival free
  have hbound := gridPerceiving_streamReward_le_of_experienceFree mode 2 free
  rw [gridPerceivingAgent_streamReward_two]
  omega

theorem gridPerceiving_separates_and_retains (mode : TaskFeatureMode) :
    SeparatesBy (gridPerceivingFamily (@Acorn.Host.World.step) mode)
        (gridPerceivingGoals (@Acorn.Host.World.step) mode) gridPerceivingLength 3
        gridPerceivingAll 2 gridPerceivingAgent ∧
      RetainsBut (gridPerceivingFamily (@Acorn.Host.World.step) mode)
        (gridPerceivingGoals (@Acorn.Host.World.step) mode) gridPerceivingLength 3 0
        gridPerceivingAgent := by
  refine ⟨⟨1, gridPerceivingAll.toFinset, by decide,
      by change 3 < gridPerceivingAll.toFinset.card; decide, fun index _ =>
      ⟨gridPerceivingAll_mem index,
        gridPerceivingAgent_solves_visit_ge1 mode index 1 (Nat.le_refl 1)⟩⟩,
    fun index => ⟨∅, Nat.le_of_eq Finset.card_empty, fun visit later after before _ _ =>
      gridPerceivingAgent_solves_visit_ge1 mode index later (by omega)⟩⟩

private theorem gridPerceiving_paysAtGoals (mode : TaskFeatureMode) :
    PaysAtGoals (gridPerceivingFamily (@Acorn.Host.World.step) mode)
      (gridPerceivingGoals (@Acorn.Host.World.step) mode)
      gridPerceivingPay (fun _ => gridPerceivingMet) where
  reads := fun _ state => by
    cases state with
    | none => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h, _⟩ => nomatch h⟩
    | some live =>
      exact ⟨fun h => ⟨live, rfl, h⟩, fun ⟨_, heq, h⟩ => Option.some.inj heq ▸ h⟩
  pays := fun _ state action => by
    cases state with
    | none =>
      change (if (⟨0⟩ : Binary32).bits = Binary32.one.bits then (1 : ℚ) else 0) = 0
      simp [Binary32.one]
    | some live =>
      change gridPerceivingPay (CurrentGridWorld.percept mode
          (gridAdvanceWith (@Acorn.Host.World.step) live action)) =
        if gridPerceivingMet (gridAdvanceWith (@Acorn.Host.World.step) live action) then 1 else 0
      unfold gridAdvanceWith
      cases hstep : live.world.step (Host.Action.fromIndex action.val) with
      | error e =>
        change (if (⟨0⟩ : Binary32).bits = Binary32.one.bits then (1 : ℚ) else 0) = 0
        simp [Binary32.one]
      | ok pair =>
        obtain ⟨next, events⟩ := pair
        have hcomp := Host.World.step_completion live.world next _ events hstep
        cases hg : next.goalSatisfied with
        | false =>
          have hd : events.done = false := hcomp.trans hg
          simp [gridPerceivingPay, gridPerceivingMet, CurrentGridWorld.percept, Grid.percept,
            Host.StepResult.raw, Host.StepResult.reward, hd, hg, Binary32.one]
        | true =>
          have hd : events.done = true := hcomp.trans hg
          simp [gridPerceivingPay, gridPerceivingMet, CurrentGridWorld.percept, Grid.percept,
            Host.StepResult.raw, Host.StepResult.reward, hd, hg, Binary32.one]
  quiet := fun _ => by
    change (if (⟨0⟩ : Binary32).bits = Binary32.one.bits then (1 : ℚ) else 0) = 0
    simp [Binary32.one]

theorem gridPerceiving_not_concealed (mode : TaskFeatureMode) (reference : World Grid.interface)
    (origin : reference.State) :
    ¬ Conceals (gridPerceivingFamily (@Acorn.Host.World.step) mode)
        (gridPerceivingGoals (@Acorn.Host.World.step) mode) reference origin := by
  intro hidden
  have h1 := hidden (false, false) (fun _ => code .wait) 0
    (fun earlier low high => absurd (Nat.le_trans low high) (by decide))
  have h2 := hidden (true, false) (fun _ => code .wait) 0
    (fun earlier low high => absurd (Nat.le_trans low high) (by decide))
  have heq := congrArg isNightPercept (h1.trans h2.symm)
  change isNightPercept (CurrentGridWorld.percept mode (gridPerceivingStart (false, false))) =
    isNightPercept (CurrentGridWorld.percept mode (gridPerceivingStart (true, false))) at heq
  rw [gridPerceivingStart, gridPerceivingStart, isNightPercept_start, isNightPercept_start] at heq
  exact Bool.noConfusion heq

def gridPerceiving_smallShare2 (mode : TaskFeatureMode) :
    SmallShareSituatedClass (gridPerceivingFamily (@Acorn.Host.World.step) mode)
      (gridPerceivingGoals (@Acorn.Host.World.step) mode) gridPerceivingLength 2 Bool where
  toObservableSituatedClass := gridPerceiving_observableSituated mode
  smallShare := by
    change 2 ≤ 2 ∧ 0 < gridPerceivingAll.toFinset.card ∧
      2 * (∑ _ : Bool, 1) ≤ gridPerceivingAll.toFinset.card
    decide

theorem gridPerceiving_not_goalsConcealed (mode : TaskFeatureMode) :
    ¬ BigClass.goalsConcealed.holds
      (visitsTrial (gridPerceivingFamily (@Acorn.Host.World.step) mode) gridPerceivingLength 3 0
        gridPerceivingPay (fun _ => gridPerceivingMet) gridPerceivingAll gridPerceivingAgent) :=
  situated_not_goalsConcealed_of_distinguishable_zero
    (gridPerceiving_observableSituated mode).toSituatedClass
    (gridPerceiving_paysAtGoals mode)
    (first := false) (second := true) (indexFirst := (false, false)) (indexSecond := (true, false))
    rfl rfl (code .wait) (fun heq => by
      dsimp only [gridPerceiving_observableSituated] at heq
      have hnight := congrArg isNightPercept heq
      change isNightPercept (CurrentGridWorld.percept mode (situationRefOrigin false)) =
        isNightPercept (CurrentGridWorld.percept mode (situationRefOrigin true)) at hnight
      rw [situationRefOrigin, situationRefOrigin, isNightPercept_start,
        isNightPercept_start] at hnight
      exact Bool.noConfusion hnight)

theorem gridPerceiving_meets_bigClass (mode : TaskFeatureMode) :
    BigClass.bigClass.Meets
      (visitsTrial (gridPerceivingFamily (@Acorn.Host.World.step) mode) gridPerceivingLength 3 0
        gridPerceivingPay (fun _ => gridPerceivingMet) gridPerceivingAll gridPerceivingAgent) :=
  situated_visits_meets_bigClass (gridPerceiving_observableSituated mode).toSituatedClass
    (gridPerceiving_paysAtGoals mode) (gridPerceiving_feasible mode) gridPerceivingAll_nodup
    (fun _ hi => List.mem_toFinset.mpr hi)
    (by change gridPerceivingAll.toFinset.card ≤ gridPerceivingAll.length; decide)

theorem gridPerceiving_meets_bigClassWithShare2 (mode : TaskFeatureMode) :
    (BigClass.bigClassWithShare 2).Meets
      (visitsTrial (gridPerceivingFamily (@Acorn.Host.World.step) mode) gridPerceivingLength 3 0
        gridPerceivingPay (fun _ => gridPerceivingMet) gridPerceivingAll gridPerceivingAgent) :=
  smallShareSituated_visits_meets_bigClassWithShare (gridPerceiving_smallShare2 mode)
    (gridPerceiving_paysAtGoals mode) (gridPerceiving_feasible mode) gridPerceivingAll_nodup
    (fun _ hi => List.mem_toFinset.mpr hi)
    (by change gridPerceivingAll.toFinset.card ≤ gridPerceivingAll.length; decide)

private theorem always_path_eq (world : World Grid.interface) (start : world.State)
    (action : Act Grid.interface) :
    ∀ t, stateAt world (kernelAgent gridPerceivingPay (WorldInterface.always action)) start t =
      path world start (fun _ => action) t
  | 0 => rfl
  | t + 1 => congrArg (fun st => world.step st action) (always_path_eq world start action t)

private theorem visits_always_path (world : World Grid.interface) (start : world.State)
    (len : ℕ) (action : Act Grid.interface) (t : ℕ) (ht : t ≤ len) :
    (stateAt (visits world start len)
        (kernelAgent gridPerceivingPay (WorldInterface.always action))
        (visitStart world start len) t).1 =
      path world start (fun _ => action) t :=
  (congrArg Prod.fst (congrArg Prod.fst
    (visits_loop world start len
      (kernelAgent gridPerceivingPay (WorldInterface.always action)) t ht))).trans
    (always_path_eq world start action t)

theorem gridPerceiving_not_bigClass10 (mode : TaskFeatureMode) :
    ¬ BigClass.bigClass10.Meets
      (visitsTrial (gridPerceivingFamily (@Acorn.Host.World.step) mode) gridPerceivingLength 3 0
        gridPerceivingPay (fun _ => gridPerceivingMet) gridPerceivingAll gridPerceivingAgent) := by
  intro hMeets
  let eastAct := code (directionAction (targetDirection false false))
  let eastAgent : WorldInterface.Agent (Percept Grid.interface) (Act Grid.interface) :=
    WorldInterface.always eastAct
  have hBound := BigClass.noFrozenSolvesMoreThanTenth_holds _ hMeets eastAgent
    (Postcondition.always_keepsNothing eastAct) 0
  have hSol : (visitsTrial (gridPerceivingFamily (@Acorn.Host.World.step) mode)
      gridPerceivingLength 3 0 gridPerceivingPay (fun _ => gridPerceivingMet) gridPerceivingAll
      gridPerceivingAgent).solves eastAgent (false, false) 0 = true := by
    rw [solves_iff _ _ _ _ _ _ _ _ _ (gridPerceiving_paysAtGoals mode)]
    refine ⟨4, by decide, Nat.le_refl 4, ?_⟩
    have hst := visits_always_path (gridWorldWith (@Acorn.Host.World.step) bigClassConfig mode)
      (gridPerceivingStart (false, false)) 4 eastAct 4 (Nat.le_refl 4)
    obtain ⟨live, hpath, hpos, _, hgoal, _⟩ :=
      walk_four_steps mode false false false 4 (Nat.le_refl 4)
    have hsat : live.world.goalSatisfied = true := by
      rw [landing_goalSatisfied_iff false false false live.world hpos hgoal]; simp
    exact ⟨live, hst.trans hpath, hsat⟩
  have hMem : (false, false) ∈
      (gridPerceivingAll.filter fun i =>
        (visitsTrial (gridPerceivingFamily (@Acorn.Host.World.step) mode) gridPerceivingLength 3 0
          gridPerceivingPay (fun _ => gridPerceivingMet) gridPerceivingAll
          gridPerceivingAgent).solves eastAgent i 0) :=
    List.mem_filter.mpr ⟨gridPerceivingAll_mem (false, false), hSol⟩
  have hPos : 1 ≤ (visitsTrial (gridPerceivingFamily (@Acorn.Host.World.step) mode)
      gridPerceivingLength 3 0 gridPerceivingPay (fun _ => gridPerceivingMet) gridPerceivingAll
      gridPerceivingAgent).solvedCount eastAgent 0 :=
    List.length_pos_of_mem hMem
  change 10 * (visitsTrial (gridPerceivingFamily (@Acorn.Host.World.step) mode)
      gridPerceivingLength 3 0 gridPerceivingPay (fun _ => gridPerceivingMet) gridPerceivingAll
      gridPerceivingAgent).solvedCount eastAgent 0 ≤ 4 at hBound
  omega

end AcornVerif.GridPerceivingVisits
