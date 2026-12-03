module

public import AcornPrimitives.Planning
public import AcornVerif.CurrentFeatureConsumers
public import AcornVerif.Options
public import AcornVerif.CurrentModelArithmetic

@[expose] public section

namespace AcornVerif.CurrentModels
open Acorn Acorn.Features CurrentLearner CurrentFeatureConsumers

variable {actions : Word.Count} {criterion : Criterion} {dimension : Dimension}
  {config : Features.Config}
  {discounts : List Discount}

theorem discounted_target_bound (model : Model dimension .discounted)
    (value : ValueFunction .discounted dimension)
    (features : SwiftTd.ActiveSet dimension) (age : ModelAge) (gain : RewardRate) :
    Discount.g99.predictionRange.Contains ((model.predict value features age).target gain) :=
  (Prediction.project .g99 _).legal

theorem terminal_clears (model : Model dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (reward : Binary32) (reader : PackedLearner dimension)
    (member : reader ∈ (model.terminal value features reward).stored) :
    reader.2.state.transient = TransientState.zero dimension := by
  cases model <;>
    simp only [Model.terminal_def, Model.stored, List.mem_cons, List.not_mem_nil,
      or_false] at member
  · rcases member with rfl | rfl <;>
      simp only [Managed.apply_state, SwiftTd.Entry.apply_def, terminal_transient]
  · rcases member with rfl | rfl | rfl <;>
      simp only [Managed.apply_state, SwiftTd.Entry.apply_def, terminal_transient]

theorem stop_trajectory_empty {learnerConfig : Acorn.Config}
    (learner : Managed learnerConfig dimension) (target : Binary32) :
    (learner.stopTrajectory target).state.eligibleCount = 0 := by
  rw [Managed.stopTrajectory_def, Managed.apply_state, SwiftTd.Entry.apply_def]
  exact release_empty _

theorem restart_trajectory_first {learnerConfig : Acorn.Config}
    (learner : Managed learnerConfig dimension) (delta vDelta decay : Binary32) :
    (learner.apply .release trivial).state.learnFirstLoop learnerConfig delta vDelta decay =
      (learner.apply .release trivial).state := by
  rw [Managed.apply_state, SwiftTd.Entry.apply_def]
  exact release_idle learner.state delta vDelta decay

theorem terminal_clears_rows (model : Model dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (reward : Binary32) (position : RankIdx dimension) (feature : FeatIdx dimension)
    (occupied : model.transition.ranked.slots[position.val] = some feature) :
    ((model.terminal value features reward).transition.rows[position.val]).state.transient =
      TransientState.zero (rankDimension dimension) := by
  cases model <;>
    simp [Model.terminal_def, Model.transition, Transition.terminal_def,
      Transition.updateRows] at occupied ⊢ <;>
    simp [occupied, Managed.apply_state, SwiftTd.Entry.apply_def, terminal_transient]

theorem model_schedule (model : Model dimension criterion)
    (reader : PackedLearner dimension) (_member : reader ∈ model.stored) :
    ScheduleInv reader.2.state reader.2.phase ∧ reader.2.state.eligibleCount ≤ dimension.capacity :=
  ⟨managed_schedule _, managed_capacity _⟩

def modelSlots (model : Model dimension criterion) : Nat :=
  (model.stored.map (fun reader => retainedSlots reader.2.state)).sum

theorem model_storage (model : Model dimension criterion) :
    modelSlots model ≤ model.stored.length * (13 * dimension.capacity + 2) := by
  have bound (readers : List (PackedLearner dimension)) :
      (readers.map (fun reader => retainedSlots reader.2.state)).sum ≤
        readers.length * (13 * dimension.capacity + 2) := by
    induction readers with
    | nil => simp
    | cons reader rest ih =>
      have h := retained_slots_unique reader.2.state (managed_schedule reader.2).2.1
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  exact bound model.stored

theorem plan_other {cfg : Acorn.Config} {actions : Nat}
    (controller : Controller cfg dimension actions) (action other : Action actions)
    (different : other ≠ action) (features : SwiftTd.ActiveSet dimension) (target : Binary32) :
    ((controller.plan action features target).1.learners.get other) =
      controller.learners.get other := by
  have h : action.val ≠ other.val := fun h => different (Fin.ext h.symm)
  rw [Controller.plan_def]
  change (controller.learners.set action.val _ action.isLt)[other.val] =
    controller.learners[other.val]
  exact Vector.getElem_set_ne action.isLt other.isLt h

theorem plan_traces {cfg : Acorn.Config} {actions : Nat}
    (controller : Controller cfg dimension actions) (action row : Action actions)
    (features : SwiftTd.ActiveSet dimension) (target : Binary32) :
    ((controller.plan action features target).1.learners.get row).state.transient =
      (controller.learners.get row).state.transient := by
  by_cases same : row = action
  · subst row
    rw [Controller.plan_def]
    change (controller.learners.set action.val _ action.isLt)[action.val].state.transient = _
    rw [Vector.getElem_set_self]
    exact plan_transient _ _ _
  · rw [plan_other controller action row same]

theorem plan_lags {cfg : Acorn.Config} {actions : Nat}
    (controller : Controller cfg dimension actions) (action : Action actions)
    (features : SwiftTd.ActiveSet dimension) (target : Binary32) :
    (controller.plan action features target).1.vOld = controller.vOld ∧
    (controller.plan action features target).1.vDelta = controller.vDelta ∧
    (controller.plan action features target).1.restartPending = controller.restartPending := by
  rw [Controller.plan_def]
  exact ⟨rfl, rfl, rfl⟩

theorem lookAhead_primitive (state : PlanningResult criterion dimension)
    (skills : Vector (Skill actions config criterion dimension discounts)
      Acorn.FeatureConstants.skillCount)
    (features : SwiftTd.ActiveSet dimension) (gain : RewardRate) (rate : SwiftTd.ExploreRate)
    (slot : Fin Acorn.FeatureConstants.skillCount) :
    ((state.lookAhead skills features gain rate slot).1.controller.learners.get ⟨0, by decide⟩) =
      state.controller.learners.get ⟨0, by decide⟩ := by
  apply plan_other
  intro same
  have := congrArg Fin.val same
  simp [metaOfSkill] at this

theorem lookAhead_traces (state : PlanningResult criterion dimension)
    (skills : Vector (Skill actions config criterion dimension discounts)
      Acorn.FeatureConstants.skillCount)
    (features : SwiftTd.ActiveSet dimension) (gain : RewardRate) (rate : SwiftTd.ExploreRate)
    (slot : Fin Acorn.FeatureConstants.skillCount) (row : Action metaCount.word.toNat) :
    ((state.lookAhead skills features gain rate slot).1.controller.learners.get
        row).state.transient =
      (state.controller.learners.get row).state.transient := plan_traces _ _ _ _ _

theorem lookAhead_frame (state : PlanningResult criterion dimension)
    (skills : Vector (Skill actions config criterion dimension discounts)
      Acorn.FeatureConstants.skillCount)
    (features : SwiftTd.ActiveSet dimension) (gain : RewardRate) (rate : SwiftTd.ExploreRate)
    (slot : Fin Acorn.FeatureConstants.skillCount) :
    (state.lookAhead skills features gain rate slot).1.recent = state.recent ∧
      (state.lookAhead skills features gain rate slot).1.steps = state.steps ∧
      (state.lookAhead skills features gain rate slot).1.predictions = state.predictions ∧
      (state.lookAhead skills features gain rate slot).1.errors = state.errors :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem planning_clock_exact (clock : UInt64) :
    (planningClock clock).toNat =
      min (clock.toNat + planningFrames * planningSlots.length) (2^64 - 1) := by
  apply Nat.mod_eq_of_lt
  have := Nat.min_le_right (clock.toNat + planningFrames * planningSlots.length) (2^64 - 1)
  omega

theorem planning_clock_bounds (clock : UInt64) :
    clock.toNat ≤ (planningClock clock).toNat ∧
    (planningClock clock).toNat ≤ clock.toNat + planningFrames * planningSlots.length := by
  rw [planning_clock_exact]
  have := clock.toNat_lt
  omega

theorem fold_controller (keeps : Controller (criterion.config .control) dimension
      metaCount.word.toNat → Prop)
    (skills : Vector (Skill actions config criterion dimension discounts)
      Acorn.FeatureConstants.skillCount)
    (features : SwiftTd.ActiveSet dimension) (gain : RewardRate) (rate : SwiftTd.ExploreRate)
    (step : ∀ (state : PlanningResult criterion dimension)
      (slot : Fin Acorn.FeatureConstants.skillCount), keeps state.controller →
        keeps (state.lookAhead skills features gain rate slot).1.controller)
    (slots : List (Fin Acorn.FeatureConstants.skillCount))
    (state : PlanningResult criterion dimension) (holds : keeps state.controller) :
    keeps (slots.foldl (fun s slot => s.backup skills features gain rate slot)
        state).controller ∧
      keeps (slots.foldl (fun s slot => s.sweep skills features gain rate slot)
        state).controller := by
  induction slots generalizing state with
  | nil => exact ⟨holds, holds⟩
  | cons slot rest ih =>
    exact ⟨(ih (state.backup skills features gain rate slot) (step state slot holds)).1,
      (ih (state.sweep skills features gain rate slot) (step state slot holds)).2⟩

theorem result_controller
    (controller : Controller (criterion.config .control) dimension metaCount.word.toNat)
    (predictions : Vector ModelCache Acorn.FeatureConstants.skillCount) (steps : UInt64)
    (errors : Vector Binary32 Acorn.FeatureConstants.skillCount)
    (recent : RecentFeatures dimension) :
    (PlanningResult.mk controller predictions steps errors recent).controller = controller := rfl

theorem boundary_controller (state : PlanningResult criterion dimension)
    (skills : Vector (Skill actions config criterion dimension discounts)
      Acorn.FeatureConstants.skillCount)
    (features : SwiftTd.ActiveSet dimension) (gain : RewardRate) (rate : SwiftTd.ExploreRate) :
    (planningBoundary .expectation state skills features gain rate).controller =
      ((state.backupAll skills features gain rate).sweepAll skills
        (state.backupAll skills features gain rate).recent.selected gain rate).controller :=
  (congrArg PlanningResult.controller
    (planning_expectation state skills features gain rate)).trans (result_controller _ _ _ _ _)

theorem planning_controller (keeps : Controller (criterion.config .control) dimension
      metaCount.word.toNat → Prop)
    (selection : PlanningSelection) (state : PlanningResult criterion dimension)
    (skills : Vector (Skill actions config criterion dimension discounts)
      Acorn.FeatureConstants.skillCount)
    (features : SwiftTd.ActiveSet dimension) (gain : RewardRate) (rate : SwiftTd.ExploreRate)
    (step : ∀ (frame : SwiftTd.ActiveSet dimension) (state : PlanningResult criterion dimension)
      (slot : Fin Acorn.FeatureConstants.skillCount), keeps state.controller →
        keeps (state.lookAhead skills frame gain rate slot).1.controller)
    (holds : keeps state.controller) :
    keeps (planningBoundary selection state skills features gain rate).controller := by
  cases selection with
  | none => exact holds
  | expectation =>
    rw [boundary_controller]
    have current := (fold_controller keeps skills features gain rate (step features)
      planningSlots state holds).1
    exact (fold_controller keeps skills
      (state.backupAll skills features gain rate).recent.selected gain rate (step _)
      planningSlots (state.backupAll skills features gain rate) current).2

theorem planning_primitive (selection : PlanningSelection)
    (state : PlanningResult criterion dimension)
    (skills : Vector (Skill actions config criterion dimension discounts)
      Acorn.FeatureConstants.skillCount)
    (features : SwiftTd.ActiveSet dimension) (gain : RewardRate) (rate : SwiftTd.ExploreRate) :
    ((planningBoundary selection state skills features gain rate).controller.learners.get
      ⟨0, by decide⟩) = state.controller.learners.get ⟨0, by decide⟩ :=
  planning_controller
    (fun controller => controller.learners.get ⟨0, by decide⟩ =
      state.controller.learners.get ⟨0, by decide⟩)
    selection state skills features gain rate
    (fun frame current slot kept =>
      (lookAhead_primitive current skills frame gain rate slot).trans kept) rfl

theorem planning_traces (selection : PlanningSelection)
    (state : PlanningResult criterion dimension)
    (skills : Vector (Skill actions config criterion dimension discounts)
      Acorn.FeatureConstants.skillCount)
    (features : SwiftTd.ActiveSet dimension) (gain : RewardRate) (rate : SwiftTd.ExploreRate)
    (row : Action metaCount.word.toNat) :
    ((planningBoundary selection state skills features gain rate).controller.learners.get
      row).state.transient = (state.controller.learners.get row).state.transient :=
  planning_controller
    (fun controller => (controller.learners.get row).state.transient =
      (state.controller.learners.get row).state.transient)
    selection state skills features gain rate
    (fun frame current slot kept =>
      (lookAhead_traces current skills frame gain rate slot row).trans kept) rfl

theorem planning_lags (selection : PlanningSelection)
    (state : PlanningResult criterion dimension)
    (skills : Vector (Skill actions config criterion dimension discounts)
      Acorn.FeatureConstants.skillCount)
    (features : SwiftTd.ActiveSet dimension) (gain : RewardRate) (rate : SwiftTd.ExploreRate) :
    (planningBoundary selection state skills features gain rate).controller.vOld =
        state.controller.vOld ∧
      (planningBoundary selection state skills features gain rate).controller.vDelta =
        state.controller.vDelta :=
  planning_controller
    (fun controller => controller.vOld = state.controller.vOld ∧
      controller.vDelta = state.controller.vDelta)
    selection state skills features gain rate
    (fun frame current slot kept => by
      have h := plan_lags current.controller (metaOfSkill slot) frame
        (((skills.get slot).model.predict ⟨current.controller, rate⟩ frame ⟨0, by decide⟩).target
          gain)
      exact ⟨h.1.trans kept.1, h.2.1.trans kept.2⟩) ⟨rfl, rfl⟩

theorem planning_complete : planningSlots.Nodup ∧
    ∀ slot : Fin Acorn.FeatureConstants.skillCount, slot ∈ planningSlots := by
  simp [planningSlots, List.nodup_ofFn, Function.Injective]

theorem interval_numeric (range : Interval32) (value : Bounded32 range) :
    CurrentArithmetic.numerical32 range.lower ≤ CurrentArithmetic.numerical32 value.value ∧
    CurrentArithmetic.numerical32 value.value ≤ CurrentArithmetic.numerical32 range.upper :=
  ⟨(CurrentOrder.numerical32_order _ _ range.lowerFinite value.legal.1).mpr value.legal.2.1,
    (CurrentOrder.numerical32_order _ _ value.legal.1 range.upperFinite).mpr value.legal.2.2⟩

theorem first_model_omitted {mode : Bool}
    (skill : Skill actions config criterion dimension discounts)
    (activation : OptionActivation mode) (next : OptionContinuation actions dimension activation)
    (reward : Binary32) (gain : RewardRate) (rng : Rng.Xoshiro256)
    (first : activation.age.val = 0) :
    (skill.stepTemporal (modelOperations criterion dimension) activation next reward gain
      rng).1.model =
      skill.model := by
  simp [Skill.stepTemporal_eq, first, Skill.optionStep_def]
  split <;> rfl

theorem continuing_model_owner {mode : Bool}
    (skill : Skill actions config criterion dimension discounts)
    (activation : OptionActivation mode) (next : OptionContinuation actions dimension activation)
    (reward : Binary32) (gain : RewardRate) (rng : Rng.Xoshiro256)
    (learning : activation.learning = true) (continuing : 0 < activation.age.val) :
    (skill.stepTemporal (modelOperations criterion dimension) activation next reward gain
      rng).1.model =
      skill.model.step next.features activation.age reward := by
  simp [Skill.stepTemporal_eq, Skill.optionStep_def, learning, continuing, modelOperations,
    Model.stepCosted_val]

theorem model_assignment {mode : Bool} (skill : Skill actions config criterion dimension discounts)
    (activation : OptionActivation mode) (next : OptionContinuation actions dimension activation)
    (reward : Binary32) (gain : RewardRate) (rng : Rng.Xoshiro256) :
    (skill.stepTemporal (modelOperations criterion dimension) activation next reward gain
      rng).1.interest =
      skill.interest := by
  rw [Skill.stepTemporal_eq]
  split <;> (dsimp only; rw [Skill.optionStep_def]; split <;> rfl)

theorem changed_assignment_model {shape : PatchShape} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload)
    (slot : Fin Acorn.FeatureConstants.skillCount) (target : Assignment config)
    (changed : (state.lifecycle.consumers.skills[slot.val]).interest.sameAssignment target =
      false) :
    ((state.install slot target).lifecycle.consumers.skills[slot.val]).model =
      Model.initial dimension criterion := by
  exact state.install_model slot target changed

theorem model_retirement (model : Model dimension criterion) (feature : FeatIdx dimension)
    (reader : PackedLearner dimension) (member : reader ∈ (model.retire feature).readers) :
    registers reader.2.state feature = Vector.replicate 9 Binary32.zero ∧
      (reader.2.state.weights.get feature).value = Binary32.zero ∧
      feature ∉ reader.2.state.transient.eligible := by
  rw [Model.retire_readers] at member
  obtain ⟨before, _, same⟩ := List.mem_map.mp member
  subst reader
  have absent := managed_retire_absent before.2 feature
  simp only [PackedLearner.retire, Managed.retire_def, Managed.apply_state,
    SwiftTd.Entry.apply_def] at absent ⊢
  exact ⟨(retire_registers before.2.state feature).1,
    (retire_registers before.2.state feature).2.1, absent⟩

end AcornVerif.CurrentModels
