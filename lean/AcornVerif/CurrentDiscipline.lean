module

public import AcornVerif.ExperienceConsumption
public import AcornVerif.CurrentKernelMemory
public import AcornVerif.CurrentExplorer
public import AcornVerif.CurrentMemoryFinite

@[expose] public section

namespace AcornVerif.CurrentDiscipline
open Acorn Acorn.Features Acorn.Handcrafted Acorn.SwiftTd
open AcornVerif.CurrentAccounting
open AcornVerif.CurrentExplorer AcornVerif.CurrentGridWorld AcornVerif.CurrentHostLoop
open AcornVerif.CurrentKernelMemory AcornVerif.CurrentMemoryFinite
open AcornVerif.CurrentPreReward AcornVerif.ExperienceConsumption
open AcornVerif.Intent AcornVerif.Intent.MissionTheorem AcornVerif.Intent.OneStream
open AcornVerif.MissionVisits

section TurnoverAndLearning

variable {config : Acorn.Config} {dimension : Dimension} {actions : Nat}

def SameNumericBeta (first second : NumericState config dimension) : Prop :=
  first.rails = second.rails ∧
    ∀ i : FeatIdx dimension, (first.beta.get i).value = (second.beta.get i).value

theorem SameNumericBeta.refl (state : NumericState config dimension) :
    SameNumericBeta state state :=
  ⟨rfl, fun _ => rfl⟩

theorem SameNumericBeta.trans {first middle second : NumericState config dimension}
    (h1 : SameNumericBeta first middle) (h2 : SameNumericBeta middle second) :
    SameNumericBeta first second :=
  ⟨h1.1.trans h2.1, fun i => (h1.2 i).trans (h2.2 i)⟩

def PreservesBetaOff (indices : List (FeatIdx dimension))
    (first second : NumericState config dimension) : Prop :=
  first.rails = second.rails ∧
    (∀ i : FeatIdx dimension, i ∉ indices →
      (first.beta.get i).value = (second.beta.get i).value) ∧
    (config.eta.less
        (Binary32.sumFrom .zero (indices.map fun idx => (second.beta.get idx).alpha)) = false →
      ∀ i : FeatIdx dimension, (first.beta.get i).value = (second.beta.get i).value)

theorem PreservesBetaOff.refl (indices : List (FeatIdx dimension))
    (state : NumericState config dimension) :
    PreservesBetaOff indices state state :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem logStepSize_alpha_of_value {r1 r2 : StepSizeRails config}
    {a : LogStepSize r1} {b : LogStepSize r2} (h : a.value = b.value) :
    a.alpha = b.alpha := by
  unfold LogStepSize.alpha
  rw [h]

theorem PreservesBetaOff.trans_same {indices : List (FeatIdx dimension)}
    {first middle second : NumericState config dimension}
    (h1 : PreservesBetaOff indices first middle) (h2 : SameNumericBeta middle second) :
    PreservesBetaOff indices first second := by
  have hMap : (indices.map fun idx => (middle.beta.get idx).alpha) =
      indices.map fun idx => (second.beta.get idx).alpha :=
    List.map_congr_left fun idx _ => logStepSize_alpha_of_value (h2.2 idx)
  refine ⟨h1.1.trans h2.1, fun i hi => (h1.2.1 i hi).trans (h2.2 i), fun hNo i => ?_⟩
  rw [← hMap] at hNo
  exact (h1.2.2 hNo i).trans (h2.2 i)

private theorem secondLoopElementAt_rails_beta (overshoot : Bool)
    (scale oneSubT alpha : Binary32) (state : NumericState config dimension)
    (vDelta : Binary32) (idx : FeatIdx dimension) :
    (NumericState.secondLoopElementAt overshoot scale oneSubT alpha state vDelta idx).1.rails =
        state.rails ∧
      (∀ other : FeatIdx dimension, other ≠ idx →
        ((NumericState.secondLoopElementAt overshoot scale oneSubT alpha state vDelta
            idx).1.beta.get other).value = (state.beta.get other).value) ∧
      (overshoot = false →
        ∀ other : FeatIdx dimension,
          ((NumericState.secondLoopElementAt overshoot scale oneSubT alpha state vDelta
              idx).1.beta.get other).value = (state.beta.get other).value) := by
  cases overshoot with
  | false =>
    exact ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | true =>
    refine ⟨rfl, fun other hNe => ?_, fun h => by cases h⟩
    have neVal : idx.val ≠ other.val := fun eq => hNe (Fin.ext eq.symm)
    change ((state.beta.set idx.val _ idx.isLt)[other.val]).value = (state.beta[other.val]).value
    rw [Vector.getElem_set_ne idx.isLt other.isLt neVal]

private theorem swiftTd_secondLoopFold_preserves_beta (overshoot : Bool) (e t : Binary32)
    (indices : List (FeatIdx dimension)) (st : NumericState config dimension) (vd : Binary32) :
    let res := (indices.foldl
      (fun (s, v) idx => NumericState.secondLoopElement config overshoot e t s v idx) (st, vd)).1
    res.rails = st.rails ∧
      (∀ other : FeatIdx dimension, other ∉ indices →
        (res.beta.get other).value = (st.beta.get other).value) ∧
      (overshoot = false →
        ∀ other : FeatIdx dimension, (res.beta.get other).value = (st.beta.get other).value) := by
  induction indices generalizing st vd with
  | nil => exact ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | cons idx rest ih =>
    dsimp only [List.foldl]
    have hOne := secondLoopElementAt_rails_beta overshoot (config.eta.div e)
      (Binary32.one.sub t) (st.beta.get idx).alpha st vd idx
    have hRest := ih
      (NumericState.secondLoopElement config overshoot e t st vd idx).1
      (NumericState.secondLoopElement config overshoot e t st vd idx).2
    refine ⟨hRest.1.trans hOne.1, fun other hNot => ?_, fun hFalse other => ?_⟩
    · have hNe : other ≠ idx := fun eq => hNot (eq ▸ List.mem_cons_self)
      have hNotRest : other ∉ rest := fun mem => hNot (List.mem_cons_of_mem idx mem)
      exact (hRest.2.1 other hNotRest).trans (hOne.2.1 other hNe)
    · exact (hRest.2.2 hFalse other).trans (hOne.2.2 hFalse other)

private theorem swiftTd_learnSecondLoop_preserves_beta (state : NumericState config dimension)
    (features : SwiftTd.ActiveSet dimension) (vd : Binary32) :
    PreservesBetaOff features.indices (state.learnSecondLoop config features vd).1 state := by
  rw [NumericState.learnSecondLoop_eq_sumFrom]
  exact swiftTd_secondLoopFold_preserves_beta _ _ _ features.indices state vd

private theorem swiftTd_learnFirstLoop_empty_eq (state : NumericState config dimension)
    (delta vDelta decay : Binary32) (empty : state.transient.eligible = #[]) :
    state.learnFirstLoop config delta vDelta decay = state := by
  rw [NumericState.learnFirstLoop_def]
  dsimp only
  rw [empty, NumericState.learnFirstLoopGo_def]
  simp only [Array.size_empty, Nat.not_lt_zero, ↓reduceDIte]
  cases state with
  | mk rails weights beta alpha evaluated transient =>
    cases transient
    simp only at empty
    subst empty
    rfl

theorem swiftTd_step_cold_lays_traces (state : NumericState config dimension)
    (features : SwiftTd.ActiveSet dimension) (reward : Binary32)
    (empty : state.transient.eligible = #[]) :
    let stepped := (state.step config features reward).1
    let laid := state.learnSecondLoop config features .zero
    stepped.weights = state.weights ∧
      PreservesBetaOff features.indices stepped state ∧
      stepped.transient =
        { laid.1.transient with vDelta := laid.2, vOld := state.linearPrediction features } := by
  have hFirst := swiftTd_learnFirstLoop_empty_eq state
    ((reward.add (config.rule.gamma.mul (state.linearPrediction features))).sub
      state.transient.vOld)
    state.transient.vDelta (config.rule.gamma.mul config.lambda) empty
  dsimp only
  rw [NumericState.step_def]
  dsimp only
  rw [hFirst]
  exact ⟨swiftTd_learnSecondLoop_preserves_weights state features .zero,
    swiftTd_learnSecondLoop_preserves_beta state features .zero, rfl⟩

theorem swiftTd_clearTransient_preserves_beta (state : NumericState config dimension) :
    SameNumericBeta state.clearTransient state := by
  rw [NumericState.clearTransient_def]
  exact SameNumericBeta.refl state

theorem swiftTd_beginTrajectory_preserves_beta (state : NumericState config dimension)
    (features : SwiftTd.ActiveSet dimension) :
    PreservesBetaOff features.indices (state.beginTrajectory config features) state := by
  rw [NumericState.beginTrajectory_def]
  dsimp only
  exact (swiftTd_learnSecondLoop_preserves_beta state.clearTransient features .zero).trans_same
    (swiftTd_clearTransient_preserves_beta state)

private theorem clearFeatureRegisters_preserves_beta (state : NumericState config dimension)
    (idx : FeatIdx dimension) :
    SameNumericBeta (state.clearFeatureRegisters idx) state := by
  simp only [SameNumericBeta, NumericState.clearFeatureRegisters, NumericState.writeLastAlpha,
    NumericState.writeHTemp, NumericState.writeHOld, NumericState.writeH,
    NumericState.writeDeltaWeight, NumericState.writeZDelta, NumericState.writeZBar,
    NumericState.writeP, NumericState.writeZ, implies_true, and_self]

theorem swiftTd_releaseEligible_preserves_beta (state : NumericState config dimension) :
    SameNumericBeta state.releaseEligible state := by
  have hFold : ∀ (indices : List (FeatIdx dimension)) (st : NumericState config dimension),
      SameNumericBeta (indices.foldl (fun next idx => next.clearFeatureRegisters idx) st) st := by
    intro indices
    induction indices with
    | nil => intro st; exact SameNumericBeta.refl st
    | cons idx rest ih =>
      intro st
      rw [List.foldl_cons]
      exact (ih (st.clearFeatureRegisters idx)).trans
        (clearFeatureRegisters_preserves_beta st idx)
  rw [NumericState.releaseEligible_def]
  dsimp only
  rw [← Array.foldl_toList]
  exact hFold state.transient.eligible.toList state

theorem managed_restartTrajectory_preserves_beta (learner : Managed config dimension)
    (features : SwiftTd.ActiveSet dimension) :
    PreservesBetaOff features.indices (learner.restartTrajectory features).state learner.state := by
  rw [Managed.restartTrajectory_def, Managed.apply_state, SwiftTd.Entry.apply_def,
    Managed.apply_state, SwiftTd.Entry.apply_def]
  dsimp only
  have hRel := swiftTd_releaseEligible_preserves_weights_and_empty learner.state
  have hStep := swiftTd_step_cold_lays_traces learner.state.releaseEligible features .zero hRel.2
  exact hStep.2.1.trans_same (swiftTd_releaseEligible_preserves_beta learner.state)

def SameControllerWeightsBeta (first second : Controller config dimension actions) : Prop :=
  SameControllerWeights first second ∧
    ∀ a : Action actions, SameNumericBeta first.learners[a.val].state second.learners[a.val].state

def PreservesTransitionBetaOff {criterion : Criterion}
    (indices : List (FeatIdx (rankDimension dimension)))
    (first second : Transition dimension criterion) : Prop :=
  SameTransitionWeights first second ∧
    (∀ i : RankIdx dimension,
      PreservesBetaOff indices first.rows[i.val].state second.rows[i.val].state) ∧
    (∀ a : Action metaCount.word.toNat,
      PreservesBetaOff indices first.deviations[a.val].state second.deviations[a.val].state)

def modelTransition : {criterion : Criterion} →
    Model dimension criterion → Transition dimension criterion
  | .discounted, .discounted _ _ t => t
  | .differential, .differential _ _ _ t => t

def PreservesModelBetaOff : {criterion : Criterion} →
    List (FeatIdx dimension) → List (FeatIdx (rankDimension dimension)) →
    Model dimension criterion → Model dimension criterion → Prop
  | .discounted, scalarIdx, transIdx, .discounted r₁ c₁ t₁, .discounted r₂ c₂ t₂ =>
    r₁.state.weights = r₂.state.weights ∧ PreservesBetaOff scalarIdx r₁.state r₂.state ∧
      c₁.state.weights = c₂.state.weights ∧
      PreservesBetaOff scalarIdx c₁.state c₂.state ∧
      PreservesTransitionBetaOff transIdx t₁ t₂
  | .differential, scalarIdx, transIdx, .differential r₁ c₁ d₁ t₁,
      .differential r₂ c₂ d₂ t₂ =>
    r₁.state.weights = r₂.state.weights ∧ PreservesBetaOff scalarIdx r₁.state r₂.state ∧
      c₁.state.weights = c₂.state.weights ∧
      PreservesBetaOff scalarIdx c₁.state c₂.state ∧
      d₁.state.weights = d₂.state.weights ∧
      PreservesBetaOff scalarIdx d₁.state d₂.state ∧
      PreservesTransitionBetaOff transIdx t₁ t₂

theorem controller_clear_preserves_learned_state
    (controller : Controller config dimension actions) :
    SameControllerWeightsBeta controller.clear controller := by
  refine ⟨(controller_clear_preserves_weights_and_empty controller).1, fun a => ?_⟩
  rw [Controller.clear_def, Vector.getElem_map, Managed.apply_state, SwiftTd.Entry.apply_def]
  exact swiftTd_clearTransient_preserves_beta _

theorem transition_begin_preserves_learned_state {criterion : Criterion}
    (transition : Transition dimension criterion) (features : SwiftTd.ActiveSet dimension) :
    PreservesTransitionBetaOff (transition.ranked.input features).indices
      (transition.begin features) transition := by
  refine ⟨transition_begin_preserves_weights transition features, ?_, ?_⟩
  · intro i
    rw [Transition.begin_def]
    cases transition
    dsimp only [Transition.updateRows]
    rw [Vector.getElem_mapFinIdx]
    split
    · rw [Managed.apply_state, SwiftTd.Entry.apply_def]
      exact swiftTd_beginTrajectory_preserves_beta _ _
    · exact PreservesBetaOff.refl _ _
  · intro a
    rw [Transition.begin_def]
    cases transition
    dsimp only [Transition.updateRows]
    rw [Vector.getElem_mapFinIdx, Managed.apply_state, SwiftTd.Entry.apply_def]
    exact swiftTd_beginTrajectory_preserves_beta _ _

theorem transition_restart_preserves_learned_state {criterion : Criterion}
    (transition : Transition dimension criterion) (features : SwiftTd.ActiveSet dimension) :
    PreservesTransitionBetaOff (transition.ranked.input features).indices
      (transition.restart features) transition := by
  refine ⟨transition_restart_preserves_weights transition features, ?_, ?_⟩
  · intro i
    rw [Transition.restart_def]
    cases transition
    dsimp only [Transition.updateRows]
    rw [Vector.getElem_mapFinIdx]
    split
    · exact managed_restartTrajectory_preserves_beta _ _
    · exact PreservesBetaOff.refl _ _
  · intro a
    rw [Transition.restart_def]
    cases transition
    dsimp only [Transition.updateRows]
    rw [Vector.getElem_mapFinIdx]
    exact managed_restartTrajectory_preserves_beta _ _

theorem model_begin_preserves_learned_state {criterion : Criterion}
    (model : Model dimension criterion) (base : SwiftTd.ActiveSet dimension) :
    PreservesModelBetaOff (modelInput criterion base ⟨0, by decide⟩).indices
      ((modelTransition model).ranked.input base).indices (model.begin base) model := by
  rw [Model.begin_def]
  cases model with
  | discounted r c t =>
    refine ⟨?_, ?_, ?_, ?_, transition_begin_preserves_learned_state t base⟩
    · rw [Managed.apply_state, SwiftTd.Entry.apply_def]
      exact swiftTd_beginTrajectory_preserves_weights _ _
    · rw [Managed.apply_state, SwiftTd.Entry.apply_def]
      exact swiftTd_beginTrajectory_preserves_beta _ _
    · rw [Managed.apply_state, SwiftTd.Entry.apply_def]
      exact swiftTd_beginTrajectory_preserves_weights _ _
    · rw [Managed.apply_state, SwiftTd.Entry.apply_def]
      exact swiftTd_beginTrajectory_preserves_beta _ _
  | differential r c d t =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, transition_begin_preserves_learned_state t base⟩
    · rw [Managed.apply_state, SwiftTd.Entry.apply_def]
      exact swiftTd_beginTrajectory_preserves_weights _ _
    · rw [Managed.apply_state, SwiftTd.Entry.apply_def]
      exact swiftTd_beginTrajectory_preserves_beta _ _
    · rw [Managed.apply_state, SwiftTd.Entry.apply_def]
      exact swiftTd_beginTrajectory_preserves_weights _ _
    · rw [Managed.apply_state, SwiftTd.Entry.apply_def]
      exact swiftTd_beginTrajectory_preserves_beta _ _
    · rw [Managed.apply_state, SwiftTd.Entry.apply_def]
      exact swiftTd_beginTrajectory_preserves_weights _ _
    · rw [Managed.apply_state, SwiftTd.Entry.apply_def]
      exact swiftTd_beginTrajectory_preserves_beta _ _

theorem model_restart_preserves_learned_state {criterion : Criterion}
    (model : Model dimension criterion) (base : SwiftTd.ActiveSet dimension) (age : ModelAge) :
    PreservesModelBetaOff (modelInput criterion base age).indices
      ((modelTransition model).ranked.input base).indices (model.restart base age) model := by
  rw [Model.restart_def]
  cases model with
  | discounted r c t =>
    exact ⟨managed_restartTrajectory_preserves_weights r _,
      managed_restartTrajectory_preserves_beta r _,
      managed_restartTrajectory_preserves_weights c _,
      managed_restartTrajectory_preserves_beta c _,
      transition_restart_preserves_learned_state t base⟩
  | differential r c d t =>
    exact ⟨managed_restartTrajectory_preserves_weights r _,
      managed_restartTrajectory_preserves_beta r _,
      managed_restartTrajectory_preserves_weights c _,
      managed_restartTrajectory_preserves_beta c _,
      managed_restartTrajectory_preserves_weights d _,
      managed_restartTrajectory_preserves_beta d _,
      transition_restart_preserves_learned_state t base⟩

private theorem clearFeatureRegisters_other (state : NumericState config dimension)
    (idx other : FeatIdx dimension) (different : other ≠ idx) :
    (state.clearFeatureRegisters idx).rails = state.rails ∧
      (state.clearFeatureRegisters idx).weights = state.weights ∧
      ((state.clearFeatureRegisters idx).beta.get other).value = (state.beta.get other).value ∧
      (state.clearFeatureRegisters idx).transient.z.get other = state.transient.z.get other := by
  have neVal : idx.val ≠ other.val := fun eq => different (Fin.ext eq.symm)
  simp only [NumericState.clearFeatureRegisters, NumericState.writeLastAlpha,
    NumericState.writeHTemp, NumericState.writeHOld, NumericState.writeH,
    NumericState.writeDeltaWeight, NumericState.writeZDelta, NumericState.writeZBar,
    NumericState.writeP, NumericState.writeZ]
  refine ⟨trivial, trivial, trivial, ?_⟩
  change (state.transient.z.set idx.val ⟨.zero⟩ idx.isLt)[other.val] =
    state.transient.z[other.val]
  exact Vector.getElem_set_ne idx.isLt other.isLt neVal

private theorem writeWeight_other (state : NumericState config dimension)
    (idx other : FeatIdx dimension) (word : Binary32) (different : other ≠ idx) :
    (state.writeWeight idx word).rails = state.rails ∧
      (state.writeWeight idx word).weights.get other = state.weights.get other ∧
      ((state.writeWeight idx word).beta.get other).value = (state.beta.get other).value ∧
      (state.writeWeight idx word).transient = state.transient := by
  have neVal : idx.val ≠ other.val := fun eq => different (Fin.ext eq.symm)
  refine ⟨rfl, ?_, rfl, rfl⟩
  change (state.weights.set idx.val _ idx.isLt)[other.val] = state.weights[other.val]
  exact Vector.getElem_set_ne idx.isLt other.isLt neVal

private theorem writeBetaValue_other (state : NumericState config dimension)
    (idx other : FeatIdx dimension) (value : LogStepSize state.rails) (different : other ≠ idx) :
    (state.writeBetaValue idx value).rails = state.rails ∧
      (state.writeBetaValue idx value).weights = state.weights ∧
      ((state.writeBetaValue idx value).beta.get other).value = (state.beta.get other).value ∧
      (state.writeBetaValue idx value).transient = state.transient := by
  have neVal : idx.val ≠ other.val := fun eq => different (Fin.ext eq.symm)
  refine ⟨rfl, rfl, ?_, rfl⟩
  change ((state.beta.set idx.val value idx.isLt)[other.val]).value = (state.beta[other.val]).value
  rw [Vector.getElem_set_ne idx.isLt other.isLt neVal]

theorem swiftTd_retireIndex_preserves_other (state : NumericState config dimension)
    (idx other : FeatIdx dimension) (different : other ≠ idx) :
    (state.retireIndex idx).rails = state.rails ∧
      (state.retireIndex idx).weights.get other = state.weights.get other ∧
      ((state.retireIndex idx).beta.get other).value = (state.beta.get other).value ∧
      (state.retireIndex idx).transient.z.get other = state.transient.z.get other := by
  rw [NumericState.retireIndex_def]
  have hStep : ∀ st : NumericState config dimension,
      st.rails = state.rails → st.weights = state.weights →
      (st.beta.get other).value = (state.beta.get other).value →
      st.transient.z = state.transient.z →
      let s1 := st.clearFeatureRegisters idx
      let s2 := s1.writeWeight idx .zero
      let s3 := s2.writeBetaValue idx s2.rails.initial
      s3.rails = state.rails ∧
      s3.weights.get other = state.weights.get other ∧
      (s3.beta.get other).value = (state.beta.get other).value ∧
      s3.transient.z.get other = state.transient.z.get other := by
    intro st hr hw hb hz
    have h1 := clearFeatureRegisters_other st idx other different
    have h2 := writeWeight_other (st.clearFeatureRegisters idx) idx other .zero different
    have h3 := writeBetaValue_other ((st.clearFeatureRegisters idx).writeWeight idx .zero)
      idx other ((st.clearFeatureRegisters idx).writeWeight idx .zero).rails.initial different
    refine ⟨h3.1.trans (h2.1.trans (h1.1.trans hr)), ?_, ?_, ?_⟩
    · rw [h3.2.1, h2.2.1, h1.2.1, hw]
    · exact h3.2.2.1.trans (h2.2.2.1.trans (h1.2.2.1.trans hb))
    · rw [h3.2.2.2, h2.2.2.2, h1.2.2.2, hz]
  split
  · exact hStep _ rfl rfl rfl rfl
  · exact hStep _ rfl rfl rfl rfl

theorem managed_retire_preserves_other (learner : Managed config dimension)
    (idx other : FeatIdx dimension) (different : other ≠ idx) :
    (learner.retire idx).state.rails = learner.state.rails ∧
      (learner.retire idx).state.weights.get other = learner.state.weights.get other ∧
      ((learner.retire idx).state.beta.get other).value = (learner.state.beta.get other).value := by
  rw [Managed.retire_def, Managed.apply_state, SwiftTd.Entry.apply_def]
  have h := swiftTd_retireIndex_preserves_other learner.state idx other different
  exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem controller_retire_preserves_other (controller : Controller config dimension actions)
    (idx other : FeatIdx dimension) (different : other ≠ idx) (a : Action actions) :
    ((controller.retire idx).learners.get a).state.rails =
        (controller.learners.get a).state.rails ∧
      ((controller.retire idx).learners.get a).state.weights.get other =
        (controller.learners.get a).state.weights.get other ∧
      (((controller.retire idx).learners.get a).state.beta.get other).value =
        ((controller.learners.get a).state.beta.get other).value := by
  rw [Controller.retire_def]
  cases controller with
  | mk learners _ _ _ =>
    change ((learners.map (fun l : Managed config dimension => l.retire idx))[a.val]).state.rails =
        _ ∧
      ((learners.map (fun l : Managed config dimension => l.retire idx))[a.val]).state.weights.get
          other = _ ∧
      (((learners.map (fun l : Managed config dimension => l.retire idx))[a.val]).state.beta.get
          other).value = _
    rw [Vector.getElem_map]
    exact managed_retire_preserves_other _ idx other different

theorem demonBank_retire_preserves_other : {discounts : List Discount} →
    (demons : DemonBank dimension discounts) →
    (idx other : FeatIdx dimension) → other ≠ idx →
    (i : Fin discounts.length) →
    (demonSlotState (demons.retire idx) i).rails = (demonSlotState demons i).rails ∧
      (demonSlotState (demons.retire idx) i).weights.get other =
        (demonSlotState demons i).weights.get other ∧
      ((demonSlotState (demons.retire idx) i).beta.get other).value =
        ((demonSlotState demons i).beta.get other).value
  | [], .nil, _, _, _, i => nomatch i
  | _ :: _, .cons learner _, idx, other, different, ⟨0, _⟩ => by
    rw [DemonBank.retire_cons]
    exact managed_retire_preserves_other learner idx other different
  | _ :: _, .cons _ tail, idx, other, different, ⟨k + 1, hk⟩ => by
    rw [DemonBank.retire_cons]
    exact demonBank_retire_preserves_other tail idx other different ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private theorem resetAction_preserves_other (controller : Controller config dimension actions)
    (target other : Fin actions) (different : other ≠ target) :
    (controller.resetAction target).learners.get other = controller.learners.get other := by
  have neVal : target.val ≠ other.val := fun eq => different (Fin.ext eq.symm)
  rw [Controller.resetAction_def]
  change (controller.learners.set target.val _ target.isLt)[other.val] =
    controller.learners[other.val]
  exact Vector.getElem_set_ne target.isLt other.isLt neVal

private theorem foldl_release_preserves_primitive {wordActions : Word.Count}
    {fConfig : Features.Config} {criterion : Criterion} {discounts : List Discount}
    (ensemble : Ensemble wordActions fConfig criterion dimension discounts)
    (unit : Fin fConfig.units.count) :
    ∀ (slots : List (Fin Acorn.FeatureConstants.skillCount))
      (ctrl : Controller (criterion.config .control) dimension metaCount.word.toNat),
      (slots.foldl (fun controller slot =>
        if ensemble.skills[slot.val].interest.held.holds unit then
          controller.resetAction (metaOfSkill slot)
        else controller) ctrl).learners.get ⟨0, by decide⟩ =
          ctrl.learners.get ⟨0, by decide⟩
  | [], _ => rfl
  | slot :: rest, ctrl => by
    simp only [List.foldl_cons]
    refine (foldl_release_preserves_primitive ensemble unit rest _).trans ?_
    split
    · exact resetAction_preserves_other ctrl (metaOfSkill slot) ⟨0, by decide⟩ (by
        intro eq
        have h := congrArg Fin.val eq
        simp only [metaOfSkill] at h
        omega)
    · rfl

private theorem foldl_release_preserves_unheld_slot {wordActions : Word.Count}
    {fConfig : Features.Config} {criterion : Criterion} {discounts : List Discount}
    (ensemble : Ensemble wordActions fConfig criterion dimension discounts)
    (unit : Fin fConfig.units.count) (keep : Fin Acorn.FeatureConstants.skillCount)
    (unheld : ensemble.skills[keep.val].interest.held.holds unit = false) :
    ∀ (slots : List (Fin Acorn.FeatureConstants.skillCount))
      (ctrl : Controller (criterion.config .control) dimension metaCount.word.toNat),
      (slots.foldl (fun controller slot =>
        if ensemble.skills[slot.val].interest.held.holds unit then
          controller.resetAction (metaOfSkill slot)
        else controller) ctrl).learners.get (metaOfSkill keep) =
        ctrl.learners.get (metaOfSkill keep)
  | [], _ => rfl
  | slot :: rest, ctrl => by
    simp only [List.foldl_cons]
    refine (foldl_release_preserves_unheld_slot ensemble unit keep unheld rest _).trans ?_
    by_cases same : slot = keep
    · subst same
      simp only [unheld, Bool.false_eq_true, ↓reduceIte]
    · split
      · exact resetAction_preserves_other ctrl (metaOfSkill slot) (metaOfSkill keep) (by
          intro eq
          exact same (Fin.ext (by
            have h := congrArg Fin.val eq
            simp only [metaOfSkill] at h
            omega)))
      · rfl

theorem ensemble_release_localized {wordActions : Word.Count} {fConfig : Features.Config}
    {criterion : Criterion} {discounts : List Discount}
    (ensemble : Ensemble wordActions fConfig criterion dimension discounts)
    (unit : Fin fConfig.units.count) :
    (ensemble.release unit).control = ensemble.control ∧
      (ensemble.release unit).demons = ensemble.demons ∧
      (ensemble.release unit).metaController.learners.get ⟨0, by decide⟩ =
        ensemble.metaController.learners.get ⟨0, by decide⟩ ∧
      ∀ slot : Fin Acorn.FeatureConstants.skillCount,
        ensemble.skills[slot.val].interest.held.holds unit = false →
          (ensemble.release unit).skills[slot.val] = ensemble.skills[slot.val] ∧
            (ensemble.release unit).metaController.learners.get (metaOfSkill slot) =
              ensemble.metaController.learners.get (metaOfSkill slot) := by
  rw [Ensemble.release_def]
  refine ⟨rfl, rfl, foldl_release_preserves_primitive ensemble unit _ _, fun slot unheld => ?_⟩
  refine ⟨by simp [unheld],
    foldl_release_preserves_unheld_slot ensemble unit slot unheld _ _⟩

theorem ensemble_releaseAll_localized {wordActions : Word.Count} {fConfig : Features.Config}
    {criterion : Criterion} {discounts : List Discount}
    (units : List (Fin fConfig.units.count))
    (ensemble : Ensemble wordActions fConfig criterion dimension discounts) :
    (ensemble.releaseAll units).control = ensemble.control ∧
      (ensemble.releaseAll units).demons = ensemble.demons ∧
      (ensemble.releaseAll units).metaController.learners.get ⟨0, by decide⟩ =
        ensemble.metaController.learners.get ⟨0, by decide⟩ := by
  induction units generalizing ensemble with
  | nil => rw [Ensemble.releaseAll_nil]; exact ⟨rfl, rfl, rfl⟩
  | cons unit rest ih =>
    rw [Ensemble.releaseAll_cons]
    have hOne := ensemble_release_localized ensemble unit
    have hRest := ih (ensemble.release unit)
    exact ⟨hRest.1.trans hOne.1, hRest.2.1.trans hOne.2.1, hRest.2.2.trans hOne.2.2.1⟩

theorem freeDispatch_install_localized {shape : PatchShape} {wordActions : Word.Count}
    {fConfig : Features.Config} {criterion : Criterion} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape wordActions fConfig criterion dimension discounts payload)
    (slot : Fin Acorn.FeatureConstants.skillCount) (target : Assignment fConfig) :
    (state.install slot target).lifecycle.consumers.control = state.lifecycle.consumers.control ∧
      (state.install slot target).lifecycle.consumers.demons = state.lifecycle.consumers.demons ∧
      (state.install slot target).lifecycle.consumers.metaController.learners.get
          ⟨0, by decide⟩ =
        state.lifecycle.consumers.metaController.learners.get ⟨0, by decide⟩ ∧
      ∀ other : Fin Acorn.FeatureConstants.skillCount, other ≠ slot →
        (state.install slot target).lifecycle.consumers.skills[other.val] =
            state.lifecycle.consumers.skills[other.val] ∧
          (state.install slot target).lifecycle.consumers.metaController.learners.get
              (metaOfSkill other) =
            state.lifecycle.consumers.metaController.learners.get (metaOfSkill other) := by
  refine ⟨(state.install_preserves slot target).2, (state.install_preserves slot target).1, ?_,
    fun other diff => ⟨(state.install_other slot other target diff).1,
      state.install_meta_other slot other target diff⟩⟩
  rw [FreeDispatch.install_def]
  dsimp only
  split
  · rfl
  · exact resetAction_preserves_other _ (metaOfSkill slot) ⟨0, by decide⟩ (by
      intro eq
      have h := congrArg Fin.val eq
      simp only [metaOfSkill] at h
      omega)

private theorem foldl_retire_preserves_other {c : Acorn.Config} {d : Dimension} :
    ∀ (positions : List (FeatIdx d)) (learner : Managed c d) (col : FeatIdx d),
      col ∉ positions →
      (positions.foldl (fun cur pos => cur.retire pos) learner).state.rails =
          learner.state.rails ∧
        (positions.foldl (fun cur pos => cur.retire pos) learner).state.weights.get col =
          learner.state.weights.get col ∧
        ((positions.foldl (fun cur pos => cur.retire pos) learner).state.beta.get col).value =
          (learner.state.beta.get col).value
  | [], _, _, _ => ⟨rfl, rfl, rfl⟩
  | pos :: rest, learner, col, absent => by
    have hNe : col ≠ pos := fun eq => absent (eq ▸ List.mem_cons_self)
    have hRest : col ∉ rest := fun mem => absent (List.mem_cons_of_mem pos mem)
    have hOne := managed_retire_preserves_other learner pos col hNe
    have hTail := foldl_retire_preserves_other rest (learner.retire pos) col hRest
    simp only [List.foldl_cons]
    exact ⟨hTail.1.trans hOne.1, hTail.2.1.trans hOne.2.1, hTail.2.2.trans hOne.2.2⟩

theorem transition_rerank_localized {criterion : Criterion}
    (transition : Transition dimension criterion) (order : List (FeatIdx dimension))
    (fresh : order.Nodup) :
    let changed := transition.ranked.changed (transition.ranked.rerank order fresh)
    let updated := transition.rerank order fresh
    (∀ row col : RankIdx dimension, row ∉ changed → col ∉ changed →
      (updated.rows.get row).state.weights.get col =
          (transition.rows.get row).state.weights.get col ∧
        ((updated.rows.get row).state.beta.get col).value =
          ((transition.rows.get row).state.beta.get col).value) ∧
    (∀ (a : Fin Acorn.FeatureConstants.metaActionCount) (col : RankIdx dimension),
      col ∉ changed →
        (updated.deviations.get a).state.weights.get col =
            (transition.deviations.get a).state.weights.get col ∧
          ((updated.deviations.get a).state.beta.get col).value =
            ((transition.deviations.get a).state.beta.get col).value) := by
  dsimp only
  set changed := transition.ranked.changed (transition.ranked.rerank order fresh)
  refine ⟨fun row col hRow hCol => ?_, fun a col hCol => ?_⟩
  · have hNotContains : changed.contains row = false := by
      cases hC : changed.contains row with
      | false => rfl
      | true => exact absurd (List.mem_of_elem_eq_true hC) hRow
    have hRowEq : (Transition.forget transition.rows changed).get row =
        changed.foldl (fun learner position => learner.retire position)
          (transition.rows.get row) := by
      change (Transition.forget transition.rows changed)[row.val] = _
      unfold Transition.forget
      rw [Vector.getElem_mapFinIdx]
      have hEq : (⟨row.val, row.isLt⟩ : RankIdx dimension) = row := Fin.eta row row.isLt
      simp only [hEq, hNotContains, Bool.false_eq_true, ↓reduceIte]
      rfl
    change ((Transition.forget transition.rows changed).get row).state.weights.get col = _ ∧
      (((Transition.forget transition.rows changed).get row).state.beta.get col).value = _
    rw [hRowEq]
    have hPres := foldl_retire_preserves_other changed (transition.rows.get row) col hCol
    exact ⟨hPres.2.1, hPres.2.2⟩
  · change ((Transition.forgetColumns transition.deviations changed)[a.val]).state.weights.get
        col = _ ∧
      (((Transition.forgetColumns transition.deviations changed)[a.val]).state.beta.get
        col).value = _
    unfold Transition.forgetColumns
    rw [Vector.getElem_map]
    have hPres := foldl_retire_preserves_other changed (transition.deviations.get a) col hCol
    exact ⟨hPres.2.1, hPres.2.2⟩

theorem model_rerank_localized {criterion : Criterion}
    (model : Model dimension criterion) (order : List (FeatIdx dimension)) (fresh : order.Nodup) :
    match model, model.rerank order fresh with
    | .discounted r₁ c₁ t₁, .discounted r₂ c₂ t₂ =>
      r₂ = r₁ ∧ c₂ = c₁ ∧ t₂ = t₁.rerank order fresh
    | .differential r₁ c₁ d₁ t₁, .differential r₂ c₂ d₂ t₂ =>
      r₂ = r₁ ∧ c₂ = c₁ ∧ d₂ = d₁ ∧ t₂ = t₁.rerank order fresh := by
  cases model
  · rw [Model.rerank_discounted]; exact ⟨rfl, rfl, rfl⟩
  · rw [Model.rerank_differential]; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem replaceDue_preserves_other_features {shape : PatchShape} {wordActions : Word.Count}
    {fConfig : Features.Config} {criterion : Criterion} {discounts : List Discount}
    (free : Bool) :
    ∀ (due : Nat) (state : Lifecycle shape wordActions fConfig criterion dimension discounts)
      (idx : FeatIdx dimension),
      (∀ u ∈ (Lifecycle.replaceDue free due state).2,
        idx ≠ unitFeature dimension fConfig u) →
      (∀ a : Action wordActions.word.toNat,
        ((Lifecycle.replaceDue free due state).1.consumers.control.learners.get
            a).state.weights.get idx =
          (state.consumers.control.learners.get a).state.weights.get idx ∧
        (((Lifecycle.replaceDue free due state).1.consumers.control.learners.get
            a).state.beta.get idx).value =
          ((state.consumers.control.learners.get a).state.beta.get idx).value) ∧
      (∀ i : Fin discounts.length,
        (demonSlotState (Lifecycle.replaceDue free due state).1.consumers.demons i).weights.get
            idx = (demonSlotState state.consumers.demons i).weights.get idx ∧
        ((demonSlotState (Lifecycle.replaceDue free due state).1.consumers.demons i).beta.get
            idx).value = ((demonSlotState state.consumers.demons i).beta.get idx).value) ∧
      ((((Lifecycle.replaceDue free due state).1.consumers.metaController.learners.get
          ⟨0, by decide⟩).state.weights.get idx) =
        ((state.consumers.metaController.learners.get ⟨0, by decide⟩).state.weights.get idx) ∧
       ((((Lifecycle.replaceDue free due state).1.consumers.metaController.learners.get
          ⟨0, by decide⟩).state.beta.get idx).value) =
        (((state.consumers.metaController.learners.get ⟨0, by decide⟩).state.beta.get
          idx).value))
  | 0, state, idx, _ => by
    rw [Lifecycle.replaceDue_zero]
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  | due + 1, state, idx, hNot => by
    cases hCand : state.candidate free with
    | none =>
      rw [Lifecycle.replaceDue_succ, hCand]
      exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    | some unit =>
      rw [Lifecycle.replaceDue_succ, hCand] at hNot ⊢
      dsimp only at hNot ⊢
      have hNe : idx ≠ unitFeature dimension fConfig unit := hNot unit List.mem_cons_self
      have hRestNot : ∀ u ∈ (Lifecycle.replaceDue free due (state.replace unit)).2,
          idx ≠ unitFeature dimension fConfig u := fun u hu =>
        hNot u (List.mem_cons_of_mem _ hu)
      have hRest := replaceDue_preserves_other_features free due (state.replace unit) idx hRestNot
      have hCons : (state.replace unit).consumers =
          ⟨state.consumers.control.retire (unitFeature dimension fConfig unit),
            state.consumers.metaController.retire (unitFeature dimension fConfig unit),
            state.consumers.skills.map (·.retire (unitFeature dimension fConfig unit)),
            state.consumers.demons.retire (unitFeature dimension fConfig unit)⟩ := by
        rw [Lifecycle.replace_def, Ensemble.retire_def]
      generalize hNext : state.replace unit = next at hRest hCons ⊢
      rcases next with ⟨nrep, ncons⟩
      dsimp only at hCons
      rw [hCons] at hRest ⊢
      refine ⟨fun a => ?_, fun i => ?_, ?_⟩
      · have hOne := controller_retire_preserves_other state.consumers.control
          (unitFeature dimension fConfig unit) idx hNe a
        exact ⟨(hRest.1 a).1.trans hOne.2.1, (hRest.1 a).2.trans hOne.2.2⟩
      · have hOne := demonBank_retire_preserves_other state.consumers.demons
          (unitFeature dimension fConfig unit) idx hNe i
        exact ⟨(hRest.2.1 i).1.trans hOne.2.1, (hRest.2.1 i).2.trans hOne.2.2⟩
      · have hOne := controller_retire_preserves_other state.consumers.metaController
          (unitFeature dimension fConfig unit) idx hNe ⟨0, by decide⟩
        exact ⟨hRest.2.2.1.trans hOne.2.1, hRest.2.2.2.trans hOne.2.2⟩

theorem agent_retire_preserves_other_features {interface : Interface} {profile : FeatureProfile}
    {fConfig : Features.Config} {criterion : Criterion} {planning : PlanningSelection}
    (state : Agent interface profile fConfig criterion dimension planning)
    (active : Vector Bool fConfig.units.count) (idx : FeatIdx dimension)
    (notRetired : ∀ u ∈
      (state.control.runtime.lifecycle.test state.control.runtime.references.phase.free active).2,
      idx ≠ unitFeature dimension fConfig u) :
    (∀ a : Action interface.actions.word.toNat,
      (((state.retire active).control.runtime.lifecycle.consumers.control.learners.get
          a).state.weights.get idx) =
        ((state.control.runtime.lifecycle.consumers.control.learners.get a).state.weights.get
          idx) ∧
      ((((state.retire active).control.runtime.lifecycle.consumers.control.learners.get
          a).state.beta.get idx).value) =
        (((state.control.runtime.lifecycle.consumers.control.learners.get a).state.beta.get
          idx).value)) ∧
    (∀ i : Fin interface.layout.length,
      (demonSlotState (state.retire active).control.runtime.lifecycle.consumers.demons
          i).weights.get idx =
        (demonSlotState state.control.runtime.lifecycle.consumers.demons i).weights.get idx ∧
      ((demonSlotState (state.retire active).control.runtime.lifecycle.consumers.demons
          i).beta.get idx).value =
        ((demonSlotState state.control.runtime.lifecycle.consumers.demons i).beta.get
          idx).value) ∧
    ((((state.retire active).control.runtime.lifecycle.consumers.metaController.learners.get
        ⟨0, by decide⟩).state.weights.get idx) =
      ((state.control.runtime.lifecycle.consumers.metaController.learners.get
        ⟨0, by decide⟩).state.weights.get idx) ∧
     ((((state.retire active).control.runtime.lifecycle.consumers.metaController.learners.get
        ⟨0, by decide⟩).state.beta.get idx).value) =
      (((state.control.runtime.lifecycle.consumers.metaController.learners.get
        ⟨0, by decide⟩).state.beta.get idx).value)) := by
  by_cases hF : profile.mode = .frozen
  · rw [frozen_retire_preserves_agent state active hF]
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  · have hRet := (agent_retire_structure state active).2 hF
    let free := state.control.runtime.references.phase.free
    let tested := state.control.runtime.lifecycle.test free active
    have hRel := ensemble_releaseAll_localized tested.2 tested.1.consumers
    have hTestedEq : tested = Lifecycle.replaceDue free
        (fConfig.tester.due ((state.control.runtime.lifecycle.score active).accrued free))
        ((state.control.runtime.lifecycle.score active).withCredit
          (fConfig.tester.remainder
            ((state.control.runtime.lifecycle.score active).accrued free))) :=
      Lifecycle.test_def _ _ _
    have hTest := replaceDue_preserves_other_features free
      (fConfig.tester.due ((state.control.runtime.lifecycle.score active).accrued free))
      ((state.control.runtime.lifecycle.score active).withCredit
        (fConfig.tester.remainder ((state.control.runtime.lifecycle.score active).accrued free)))
      idx (hTestedEq ▸ notRetired)
    have hConsScore : ((state.control.runtime.lifecycle.score active).withCredit
        (fConfig.tester.remainder
          ((state.control.runtime.lifecycle.score active).accrued free))).consumers =
        state.control.runtime.lifecycle.consumers :=
      (Lifecycle.withCredit_consumers _ _).trans (Lifecycle.score_consumers _ _)
    rw [hConsScore] at hTest
    rw [← hTestedEq] at hTest
    rw [hRet.1, FeatureRuntime.retire_consumers]
    change (∀ a,
        ((tested.1.consumers.releaseAll tested.2).control.learners.get a).state.weights.get idx =
          _ ∧
        (((tested.1.consumers.releaseAll tested.2).control.learners.get a).state.beta.get
          idx).value = _) ∧
      (∀ i, (demonSlotState (tested.1.consumers.releaseAll tested.2).demons i).weights.get idx =
          _ ∧
        ((demonSlotState (tested.1.consumers.releaseAll tested.2).demons i).beta.get idx).value =
          _) ∧
      (((tested.1.consumers.releaseAll tested.2).metaController.learners.get
          ⟨0, by decide⟩).state.weights.get idx = _ ∧
        (((tested.1.consumers.releaseAll tested.2).metaController.learners.get
          ⟨0, by decide⟩).state.beta.get idx).value = _)
    rw [hRel.1, hRel.2.1, hRel.2.2]
    exact hTest

end TurnoverAndLearning

section UnconditionalCoupling

variable {interface : Interface} {profile : FeatureProfile} {config : Features.Config}
  {criterion : Criterion} {dimension : Dimension} {planning : PlanningSelection}

private def KeepsStepCore
    (next origin : TemporalControl interface profile config criterion dimension) : Prop :=
  next.runtime.lifecycle.consumers.control = origin.runtime.lifecycle.consumers.control ∧
    next.runtime.lifecycle.consumers.demons = origin.runtime.lifecycle.consumers.demons ∧
    next.credit = origin.credit ∧
    next.average = origin.average ∧
    next.runtime.lifecycle.representation = origin.runtime.lifecycle.representation

private theorem KeepsStepCore.refl
    (s : TemporalControl interface profile config criterion dimension) : KeepsStepCore s s :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem KeepsStepCore.trans
    {a b c : TemporalControl interface profile config criterion dimension}
    (h1 : KeepsStepCore a b) (h2 : KeepsStepCore b c) : KeepsStepCore a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
    h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.trans h2.2.2.2.2⟩

private theorem refreshFree_keepsStepCore
    (s : TemporalControl interface profile config criterion dimension)
    (closing : Option (Closing interface.actions config criterion dimension interface.layout
      (EndingPayload (profile.mode != .frozen)))) :
    KeepsStepCore (s.refreshFree closing).1 s := by
  have hCr := FreeDispatch.refreshModels_critics
    (⟨s.runtime.lifecycle, s.runtime.references.modelPredictions, closing⟩ :
      FreeDispatch interface.symbols interface.actions config criterion dimension interface.signals
        (EndingPayload (profile.mode != .frozen))) profile.ranksSubtasks
  have hRep : ((⟨s.runtime.lifecycle, s.runtime.references.modelPredictions, closing⟩ :
      FreeDispatch interface.symbols interface.actions config criterion dimension interface.signals
        (EndingPayload (profile.mode != .frozen))).refreshModels
      profile.ranksSubtasks).lifecycle.representation = s.runtime.lifecycle.representation := by
    cases hR : profile.ranksSubtasks with
    | false =>
      rw [FreeDispatch.refreshModels_keep]
      exact (FreeDispatch.rerankModels_preserves _).2.2.1
    | true =>
      rw [FreeDispatch.refreshModels_assign]
      exact ((FreeDispatch.rerankModels_preserves _).2.2.1).trans (FreeDispatch.refresh_conserves _)
  exact ⟨hCr.1, hCr.2, rfl, rfl, hRep⟩

private theorem skipMeta_keepsStepCore
    (s : TemporalControl interface profile config criterion dimension) :
    KeepsStepCore s.skipMeta s := by
  unfold TemporalControl.skipMeta
  split <;> exact KeepsStepCore.refl _

private theorem prepareSelection_keepsStepCore
    (s : TemporalControl interface profile config criterion dimension)
    (models : OptionModelOps criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (reward : Binary32) :
    KeepsStepCore (s.prepareSelection models features reward) s := by
  unfold TemporalControl.prepareSelection
  dsimp only
  split <;> split <;> exact KeepsStepCore.refl _

private theorem prepareDraw_keepsStepCore
    (s : TemporalControl interface profile config criterion dimension)
    (models : OptionModelOps criterion dimension) (features : SwiftTd.ActiveSet dimension) :
    KeepsStepCore (s.prepareDraw models features) s := by
  unfold TemporalControl.prepareDraw
  dsimp only
  split <;> exact KeepsStepCore.refl _

private theorem oweReward_keepsStepCore
    (s : TemporalControl interface profile config criterion dimension) (reward : Binary32) :
    KeepsStepCore (s.oweReward reward) s := by
  unfold TemporalControl.oweReward
  split <;> exact KeepsStepCore.refl _

private theorem interrupt_keepsStepCore
    (s : TemporalControl interface profile config criterion dimension)
    (origin : Option (Fin Acorn.FeatureConstants.skillCount ×
      OptionActivation (profile.mode != .frozen))) :
    KeepsStepCore (s.interrupt origin).1 s := by
  cases origin with
  | none => exact KeepsStepCore.refl _
  | some held =>
    unfold TemporalControl.interrupt
    dsimp only
    split <;> exact KeepsStepCore.refl _

private theorem serve_keepsStepCore
    (s next : TemporalControl interface profile config criterion dimension)
    (features : SwiftTd.ActiveSet dimension) (decision : TemporalDecision interface.actions)
    (served : s.serve features = some (next, decision)) :
    KeepsStepCore next s := by
  unfold TemporalControl.serve at served
  cases hPh : s.runtime.references.phase with
  | idle => simp [hPh] at served
  | option _ _ => simp [hPh] at served
  | exploring committed =>
    simp only [hPh] at served
    cases hs : committed.run.serve with
    | none => simp [hs] at served
    | some pair =>
      simp only [hs, bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at served
      rw [← served.1]
      have hBase := interrupt_keepsStepCore s committed.origin
      repeat' split
      all_goals first
        | exact hBase
        | exact (skipMeta_keepsStepCore _).trans hBase

private theorem serveDraw_keepsStepCore
    (s next : TemporalControl interface profile config criterion dimension)
    (features : SwiftTd.ActiveSet dimension) (skip : Bool)
    (decision : TemporalDecision interface.actions)
    (served : s.serveDraw features = some (next, skip, decision)) :
    KeepsStepCore next s := by
  unfold TemporalControl.serveDraw at served
  cases hPh : s.runtime.references.phase with
  | idle => simp [hPh] at served
  | option _ _ => simp [hPh] at served
  | exploring committed =>
    simp only [hPh] at served
    cases hs : committed.run.serve with
    | none => simp [hs] at served
    | some pair =>
      simp only [hs, bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at served
      rw [← served.1]
      have hBase := interrupt_keepsStepCore s committed.origin
      split <;> exact hBase

private theorem closeOption_keepsStepCore
    (s : TemporalControl interface profile config criterion dimension)
    (models : OptionModelOps criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (closing : Closing interface.actions config criterion dimension interface.layout
      (EndingPayload (profile.mode != .frozen))) (reward terminal : Binary32) :
    KeepsStepCore (s.closeOption models features closing reward terminal).1 s := by
  rw [TemporalControl.closeOption_eq]
  cases closing.oldOwner <;> exact KeepsStepCore.refl _

private theorem learnMeta_keepsStepCore
    (s : TemporalControl interface profile config criterion dimension)
    (features : SwiftTd.ActiveSet dimension) (decision : PolicyDecision metaCount) :
    KeepsStepCore (s.learnMeta features decision) s := by
  rw [TemporalControl.learnMeta_eq]
  split <;> exact KeepsStepCore.refl _

private theorem stepOption_keepsStepCore
    (s : TemporalControl interface profile config criterion dimension)
    (models : OptionModelOps criterion dimension) (slot : Fin Acorn.FeatureConstants.skillCount)
    (act : OptionActivation (profile.mode != .frozen))
    (next : OptionContinuation interface.actions dimension act) (reward : Binary32)
    (vals : Vector Binary32 metaCount.word.toNat) (md : Option (PolicyDecision metaCount))
    (started : Bool) (ended : Option EndEvent) :
    KeepsStepCore (s.stepOption models slot act next reward vals md started ended).1 s := by
  rw [TemporalControl.stepOption_eq]
  exact KeepsStepCore.refl _

private theorem dispatchMeta_keepsStepCore
    (s next : TemporalControl interface profile config criterion dimension)
    (models : OptionModelOps criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (declared : DeclaredPotentials) (reward : Binary32) (goal : Bool)
    (decision : PolicyDecision metaCount) (ended : Option EndEvent)
    (dec : TemporalDecision interface.actions)
    (h : s.dispatchMeta models features declared reward goal decision ended = some (next, dec)) :
    KeepsStepCore next s := by
  rw [TemporalControl.dispatchMeta_eq] at h
  have hL := learnMeta_keepsStepCore s features decision
  generalize s.learnMeta features decision = learned at h hL
  dsimp only at h
  cases hSk : skillOfMeta decision.action with
  | none =>
    simp only [hSk, pure, Option.some.injEq] at h
    have h1 := congrArg Prod.fst h
    dsimp only at h1
    rw [← h1]
    exact hL
  | some slot =>
    simp only [hSk] at h
    cases hPot : (learned.runtime.lifecycle.consumers.skills.get slot).interest.potential features
        declared with
    | none => simp [hPot] at h
    | some pot =>
      simp only [hPot, bind, Option.bind, pure, Option.some.injEq] at h
      have h1 := congrArg Prod.fst h
      dsimp only at h1
      rw [← h1]
      exact (stepOption_keepsStepCore _ _ _ _ _ _ _ _ _ _).trans hL

private theorem atBoundary_keepsStepCore
    (s next : TemporalControl interface profile config criterion dimension)
    (models : OptionModelOps criterion dimension)
    (plan : PlanBoundary interface.actions config criterion dimension interface.layout)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials) (reward : Binary32)
    (goal : Bool)
    (closing : Option (Closing interface.actions config criterion dimension interface.layout
      (EndingPayload (profile.mode != .frozen)))) (ended : Option EndEvent)
    (dec : TemporalDecision interface.actions)
    (h : s.atBoundary models plan features declared reward goal closing ended = some (next, dec)) :
    KeepsStepCore next s := by
  unfold TemporalControl.atBoundary at h
  have hRef := refreshFree_keepsStepCore s closing
  generalize s.refreshFree closing = ref at h hRef
  dsimp only at h
  have hDraw : KeepsStepCore ((ref.1.planFree plan features).drawMeta features).1 s := hRef
  generalize (ref.1.planFree plan features).drawMeta features = drawn at h hDraw
  cases hCl : ref.2 with
  | none =>
    simp only [hCl] at h
    exact (dispatchMeta_keepsStepCore _ _ _ _ _ _ _ _ _ _ h).trans hDraw
  | some cl =>
    simp only [hCl] at h
    exact (dispatchMeta_keepsStepCore _ _ _ _ _ _ _ _ _ _ h).trans
      ((closeOption_keepsStepCore _ _ _ _ _ _).trans hDraw)

private theorem select_keepsStepCore
    (s next : TemporalControl interface profile config criterion dimension)
    (models : OptionModelOps criterion dimension)
    (plan : PlanBoundary interface.actions config criterion dimension interface.layout)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials) (reward : Binary32)
    (goal : Bool) (dec : TemporalDecision interface.actions)
    (h : s.selectWithOperations models plan features declared reward goal = some (next, dec)) :
    KeepsStepCore next s := by
  unfold TemporalControl.selectWithOperations at h
  have hPrep := prepareSelection_keepsStepCore s models features reward
  generalize s.prepareSelection models features reward = prep at h hPrep
  dsimp only at h
  cases hS : prep.serve features with
  | some res =>
    simp only [hS, pure, Option.some.injEq] at h
    obtain ⟨r1, r2⟩ := res
    have h1 : r1 = next := congrArg Prod.fst h
    rw [← h1]
    exact (serve_keepsStepCore _ _ _ _ hS).trans hPrep
  | none =>
    simp only [hS] at h
    split at h
    · simp only [pure, Option.some.injEq] at h
      have h1 := congrArg Prod.fst h
      dsimp only at h1
      rw [← h1]
      exact hPrep
    · cases hPh : prep.runtime.references.phase with
      | idle =>
        simp only [hPh] at h
        exact (atBoundary_keepsStepCore _ _ _ _ _ _ _ _ _ _ _ h).trans hPrep
      | exploring _ =>
        simp only [hPh] at h
        exact (atBoundary_keepsStepCore _ _ _ _ _ _ _ _ _ _ _ h).trans hPrep
      | option slot act =>
        simp only [hPh] at h
        cases hPot : ((prep.withPhase .idle).runtime.lifecycle.consumers.skills.get
            slot).interest.potential features declared with
        | none => simp [hPot] at h
        | some pot =>
          simp only [hPot, bind, Option.bind] at h
          split at h
          · simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
            rw [← h.1]
            exact ((skipMeta_keepsStepCore _).trans
              (stepOption_keepsStepCore _ _ _ _ _ _ _ _ _ _)).trans hPrep
          · cases criterion with
            | differential =>
              exact (atBoundary_keepsStepCore _ _ _ _ _ _ _ _ _ _ _ h).trans hPrep
            | discounted =>
              exact (atBoundary_keepsStepCore _ _ _ _ _ _ _ _ _ _ _ h).trans
                ((closeOption_keepsStepCore _ _ _ _ _ _).trans hPrep)

private theorem drawBoundary_keepsStepCore
    (s next : TemporalControl interface profile config criterion dimension)
    (plan : PlanBoundary interface.actions config criterion dimension interface.layout)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials)
    (closing : Option (Closing interface.actions config criterion dimension interface.layout
      (EndingPayload (profile.mode != .frozen)))) (est : Binary32)
    (owed : Owed interface profile config criterion dimension)
    (dec : TemporalDecision interface.actions)
    (h : s.drawBoundary plan features declared closing est = some (next, owed, dec)) :
    KeepsStepCore next s := by
  unfold TemporalControl.drawBoundary at h
  have hRef := refreshFree_keepsStepCore s closing
  generalize s.refreshFree closing = ref at h hRef
  dsimp only at h
  have hDraw : KeepsStepCore ((ref.1.planFree plan features).drawMeta features).1 s := hRef
  generalize (ref.1.planFree plan features).drawMeta features = drawn at h hDraw
  cases hSk : skillOfMeta drawn.2.action with
  | none =>
    simp only [hSk, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    exact hDraw
  | some slot =>
    simp only [hSk] at h
    cases hPot : (drawn.1.runtime.lifecycle.consumers.skills.get slot).interest.potential features
        declared with
    | none => simp [hPot] at h
    | some pot =>
      simp only [hPot, bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact hDraw

private theorem drawFirst_keepsStepCore
    (s next : TemporalControl interface profile config criterion dimension)
    (models : OptionModelOps criterion dimension)
    (plan : PlanBoundary interface.actions config criterion dimension interface.layout)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials) (goal : Bool)
    (owed : Owed interface profile config criterion dimension)
    (dec : TemporalDecision interface.actions)
    (h : s.drawFirst models plan features declared goal = some (next, owed, dec)) :
    KeepsStepCore next s := by
  unfold TemporalControl.drawFirst at h
  have hPrep := prepareDraw_keepsStepCore s models features
  generalize s.prepareDraw models features = prep at h hPrep
  dsimp only at h
  cases hS : prep.serveDraw features with
  | some res =>
    simp only [hS, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨r1, r2, r3⟩ := res
    rw [← h.1]
    exact (serveDraw_keepsStepCore _ _ _ _ _ hS).trans hPrep
  | none =>
    simp only [hS] at h
    split at h
    · simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact hPrep
    · cases hPh : prep.runtime.references.phase with
      | idle =>
        simp only [hPh] at h
        exact (drawBoundary_keepsStepCore _ _ _ _ _ _ _ _ _ h).trans hPrep
      | exploring _ =>
        simp only [hPh] at h
        exact (drawBoundary_keepsStepCore _ _ _ _ _ _ _ _ _ h).trans hPrep
      | option slot act =>
        simp only [hPh] at h
        cases hPot : ((prep.withPhase .idle).runtime.lifecycle.consumers.skills.get
            slot).interest.potential features declared with
        | none => simp [hPot] at h
        | some pot =>
          simp only [hPot, bind, Option.bind] at h
          split at h
          · simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
            rw [← h.1]
            exact hPrep
          · exact (drawBoundary_keepsStepCore _ _ _ _ _ _ _ _ _ h).trans hPrep

private theorem settle_keepsStepCore
    (s : TemporalControl interface profile config criterion dimension)
    (owed : Owed interface profile config criterion dimension)
    (models : OptionModelOps criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (reward : Binary32) (goal : Bool) :
    KeepsStepCore (s.settle owed models features reward goal) s := by
  cases owed with
  | settled => exact KeepsStepCore.refl _
  | served skip =>
    cases skip
    · exact oweReward_keepsStepCore s reward
    · exact (skipMeta_keepsStepCore _).trans (oweReward_keepsStepCore s reward)
  | continuing slot act next drawn =>
    have hCr : KeepsStepCore ((s.oweReward reward).creditOption models slot act next drawn reward)
        (s.oweReward reward) := by
      rw [TemporalControl.creditOption_eq]
      exact KeepsStepCore.refl _
    exact ((skipMeta_keepsStepCore _).trans hCr).trans (oweReward_keepsStepCore s reward)
  | boundary closing decision start =>
    have hOwe := oweReward_keepsStepCore s reward
    have hCl : KeepsStepCore (match closing with
        | none => s.oweReward reward
        | some cl => ((s.oweReward reward).closeOption models features cl.1 reward cl.2).1) s := by
      cases closing with
      | none => exact hOwe
      | some cl => exact (closeOption_keepsStepCore _ _ _ _ _ _).trans hOwe
    have hLm := (learnMeta_keepsStepCore _ features decision).trans hCl
    cases start with
    | none => exact hLm
    | some st =>
      have hSt : ∀ held : TemporalControl interface profile config criterion dimension,
          KeepsStepCore (held.startOption models features st goal
            (comparisonValue criterion decision.snapshot) reward) held := by
        intro held
        rw [TemporalControl.startOption_eq]
        exact KeepsStepCore.refl _
      exact (hSt _).trans hLm

private theorem deferred_keepsStepCore
    (s : TemporalControl interface profile config criterion dimension) (order : StepOrder)
    (planSel : PlanningSelection) (features : SwiftTd.ActiveSet dimension)
    (owed : Owed interface profile config criterion dimension) (reward : Binary32) (goal : Bool)
    (dec : TemporalDecision interface.actions) :
    KeepsStepCore (s.deferred order planSel features owed reward goal dec) s := by
  have hAfter : ∀ held : TemporalControl interface profile config criterion dimension,
      KeepsStepCore (held.planAfter planSel features dec) held := by
    intro held
    unfold TemporalControl.planAfter
    split <;> exact KeepsStepCore.refl _
  cases order with
  | learnThenAct => exact KeepsStepCore.refl _
  | planAfterAct => exact hAfter s
  | actThenLearn => exact (hAfter _).trans (settle_keepsStepCore s owed _ features reward goal)

private theorem postDeferredControl_keepsStepCore (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    KeepsStepCore (postDeferredControl order state percept) state.advanceClock.control := by
  unfold postDeferredControl
  cases order with
  | learnThenAct =>
    obtain ⟨hSel, hOrd, hPerc, hFeat, _, hOwed⟩ :=
      state.choose_selected .learnThenAct (by decide) percept
    exact (deferred_keepsStepCore _ _ _ _ _ _ _ _).trans
      (select_keepsStepCore _ _ _ _ _ _ _ _ _ hSel)
  | planAfterAct =>
    obtain ⟨hSel, hOrd, hPerc, hFeat, _, hOwed⟩ :=
      state.choose_selected .planAfterAct (by decide) percept
    exact (deferred_keepsStepCore _ _ _ _ _ _ _ _).trans
      (select_keepsStepCore _ _ _ _ _ _ _ _ _ hSel)
  | actThenLearn =>
    obtain ⟨hDraw, hOrd, hPerc, hFeat, _⟩ := state.choose_drawn percept
    exact (deferred_keepsStepCore _ _ _ _ _ _ _ _).trans
      (drawFirst_keepsStepCore _ _ _ _ _ _ _ _ _ hDraw)

private theorem learned_spanned_keepsStepCore (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    let chosen := state.choose order percept
    let features := (state.advanceClock.frame percept.frame).active
    let mid := postDeferredControl order state percept
    let followed := mid.followOptions (modelOperations criterion dimension) features
      percept.frame.declared percept.reward percept.frame.achieved chosen.decision
    let spanned := followed.closeSpan
      (mid.takeoverValue features percept.frame.declared percept.frame.achieved chosen.decision)
    chosen.learned.control =
        spanned.finish features percept.frame percept.reward chosen.decision ∧
      KeepsStepCore spanned state.advanceClock.control := by
  have hMidEq : (state.choose order percept).learned.control =
      (postDeferredControl order state percept).learn
        (state.advanceClock.frame percept.frame).active percept.frame percept.reward
        percept.frame.achieved (state.choose order percept).decision := by
    cases order with
    | learnThenAct =>
      obtain ⟨_, hOrd, hPerc, hFeat, _, _⟩ :=
        state.choose_selected .learnThenAct (by decide) percept
      simp only [Chosen.learned, postDeferredControl, hOrd, hPerc, hFeat]
    | planAfterAct =>
      obtain ⟨_, hOrd, hPerc, hFeat, _, _⟩ :=
        state.choose_selected .planAfterAct (by decide) percept
      simp only [Chosen.learned, postDeferredControl, hOrd, hPerc, hFeat]
    | actThenLearn =>
      obtain ⟨_, hOrd, hPerc, hFeat, _⟩ := state.choose_drawn percept
      simp only [Chosen.learned, postDeferredControl, hOrd, hPerc, hFeat]
  have hFol : KeepsStepCore ((postDeferredControl order state percept).followOptions
      (modelOperations criterion dimension) (state.advanceClock.frame percept.frame).active
      percept.frame.declared percept.reward percept.frame.achieved
      (state.choose order percept).decision) (postDeferredControl order state percept) := by
    rw [TemporalControl.followOptions_eq]
    split <;> exact KeepsStepCore.refl _
  have hSpan : ∀ (st : TemporalControl interface profile config criterion dimension)
      (c : Option Binary32), KeepsStepCore (st.closeSpan c) st := by
    intro st c
    cases c with
    | none => exact KeepsStepCore.refl _
    | some _ => rw [TemporalControl.closeSpan_eq]; exact KeepsStepCore.refl _
  exact ⟨hMidEq, (hSpan _ _).trans (hFol.trans (postDeferredControl_keepsStepCore order state
    percept))⟩

theorem actOrdered_control_coupled (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    ControlStepCoupled order state percept := by
  obtain ⟨hLearned, hCore⟩ := learned_spanned_keepsStepCore order state percept
  have hCtrl : _ = state.control.runtime.lifecycle.consumers.control :=
    hCore.1.trans (congrArg Ensemble.control (Lifecycle.advance_consumers _))
  have hCred : _ = state.control.credit := hCore.2.2.1
  have hAvg : _ = state.control.average := hCore.2.2.2.1
  unfold ControlStepCoupled
  dsimp only
  rw [hLearned, TemporalControl.finish_eq, control_direct_mem_iff]
  dsimp only [TemporalControl.predictionView, TemporalControl.recordEpisodes,
    PredictionControl.advanceWith, PrimitiveControl.finish]
  unfold controlDirectFires
  by_cases hF : profile.mode = .frozen
  · simp only [hF, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, not_false_eq_true,
      beq_self_eq_true, ↓reduceIte]
    exact ⟨fun _ => hCtrl, fun h => by cases h⟩
  · have nf : (profile.mode == .frozen) = false := by simp [hF]
    have nfb : (profile.mode != .frozen) = true := by simp [hF]
    simp only [nf, nfb, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    rw [hCtrl, hCred, hAvg]
    cases hCr : state.control.credit with
    | perStep =>
      have hKind : profile.credit = .perStep := by rw [← state.control.creditMatches, hCr]; rfl
      simp [hKind, PrimitiveControl.creditStep_def]
    | noSpan =>
      have hKind : profile.credit = .noSpanCredit := by
        rw [← state.control.creditMatches, hCr]; rfl
      cases hOwn : (state.choose order percept).decision.own <;>
        simp [hKind, PrimitiveControl.creditStep_def]
    | catchUp gap =>
      have hKind : profile.credit = .smdpCatchUp := by
        rw [← state.control.creditMatches, hCr]; rfl
      cases hOwn : (state.choose order percept).decision.own <;>
        simp [hKind, PrimitiveControl.creditStep_def]

theorem actOrdered_demon_coupled (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    DemonStepCoupled order state percept := by
  obtain ⟨hLearned, hCore⟩ := learned_spanned_keepsStepCore order state percept
  have hDem : _ = state.control.runtime.lifecycle.consumers.demons :=
    hCore.2.1.trans (congrArg Ensemble.demons (Lifecycle.advance_consumers _))
  unfold DemonStepCoupled
  dsimp only
  intro i
  rw [hLearned, TemporalControl.finish_eq, demon_direct_mem_iff]
  dsimp only [TemporalControl.predictionView, TemporalControl.recordEpisodes,
    PredictionControl.advanceWith]
  rw [hDem]
  by_cases hF : profile.mode = .frozen
  · simp [hF]
  · have nf : (profile.mode == .frozen) = false := by simp [hF]
    simp only [nf, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h => absurd hF h, fun _ =>
      demonBank_step_slot_exact state.control.runtime.lifecycle.consumers.demons
        (state.advanceClock.frame percept.frame).active
        (signalValues percept.frame percept.reward) i⟩

theorem interface_layout_pos (iface : Interface) : 0 < iface.layout.length := by
  simp [Interface.layout]

theorem actOrdered_demon0_executes (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) (r : Rat) (active : profile.mode ≠ .frozen) :
    let d0 : Fin interface.layout.length := ⟨0, interface_layout_pos interface⟩
    let features := (state.advanceClock.frame percept.frame).active
    let cumulants := signalValues percept.frame percept.reward
    OneStream.Update.learn (.stream 0) ∈ executedUpdates order state (percept, r) ∧
      ConsumptionEvent.direct (.demon d0) .arriving ∈ executedStepEvents order state percept ∧
      demonSlotState (state.choose order percept).learned.control.runtime.lifecycle.consumers.demons
          d0 =
        ((demonSlotState state.control.runtime.lifecycle.consumers.demons d0).step
          ⟨.demon, .discounted (interface.layout[d0.val])⟩ features
          (cumulantSlotVal cumulants d0)).1 := by
  let d0 : Fin interface.layout.length := ⟨0, interface_layout_pos interface⟩
  have hMem : ConsumptionEvent.direct (.demon d0) .arriving ∈
      executedStepEvents order state percept :=
    (demon_direct_mem_iff order state percept d0).mpr active
  have hUpd : OneStream.Update.learn (.stream 0) ∈ executedUpdates order state (percept, r) :=
    List.mem_map.mpr ⟨.direct (.demon d0) .arriving, hMem, rfl⟩
  have hStep := (actOrdered_demon_coupled order state percept d0).2 hMem
  exact ⟨hUpd, hMem, hStep⟩

theorem actOrdered_nonOwn_demon0_executes (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) (r : Rat) (active : profile.mode ≠ .frozen)
    (notPerStep : profile.credit ≠ .perStep)
    (notOwn : (state.choose order percept).decision.own = false) :
    let d0 : Fin interface.layout.length := ⟨0, interface_layout_pos interface⟩
    (state.choose order percept).learned.control.runtime.lifecycle.consumers.control =
        state.control.runtime.lifecycle.consumers.control ∧
      OneStream.Update.learn (.stream 0) ∈ executedUpdates order state (percept, r) ∧
      demonSlotState (state.choose order percept).learned.control.runtime.lifecycle.consumers.demons
          d0 =
        ((demonSlotState state.control.runtime.lifecycle.consumers.demons d0).step
          ⟨.demon, .discounted (interface.layout[d0.val])⟩
          (state.advanceClock.frame percept.frame).active
          (cumulantSlotVal (signalValues percept.frame percept.reward) d0)).1 := by
  have hNoCtrl : ConsumptionEvent.direct .control .arriving ∉
      executedStepEvents order state percept := by
    rw [control_direct_mem_iff]
    unfold controlDirectFires
    simp [notPerStep, notOwn]
  have hCtrlEq := (actOrdered_control_coupled order state percept).1 hNoCtrl
  have hD0 := actOrdered_demon0_executes order state percept r active
  exact ⟨hCtrlEq, hD0.1, hD0.2.2⟩

theorem actOrdered_clock_advances (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    (state.actOrdered order percept).1.clock = Acorn.Features.advanceClock state.clock ∧
      0 < (state.actOrdered order percept).1.clock.toNat := by
  obtain ⟨hLearned, hCore⟩ := learned_spanned_keepsStepCore order state percept
  have hFinClock : (state.choose order percept).learned.clock =
      Acorn.Features.advanceClock state.clock := by
    unfold Agent.clock
    rw [hLearned, TemporalControl.finish_eq]
    dsimp only
    rw [hCore.2.2.2.2]
    change state.advanceClock.control.runtime.lifecycle.progress.clock = _
    rw [Agent.advanceClock, Lifecycle.advance_progress, (Progress.advance_fields _).2.2]
  have hClock : (state.actOrdered order percept).1.clock =
      Acorn.Features.advanceClock state.clock := by
    unfold Agent.actOrdered Chosen.learn
    by_cases hF : profile.mode = .frozen
    · rw [frozen_retire_preserves_agent _ _ hF]
      exact hFinClock
    · have hRet := (agent_retire_structure (state.choose order percept).learned
        (state.choose order percept).units).2 hF
      unfold Agent.clock
      rw [hRet.1, FeatureRuntime.retire_representation]
      exact (Lifecycle.test_clock _ _ _).trans hFinClock
  refine ⟨hClock, ?_⟩
  rw [hClock, Acorn.Features.advanceClock_exact, Acorn.Features.maxClock_def]
  omega

theorem actOrdered_ne_clear (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    (state.actOrdered order percept).1 ≠ state.clear := by
  intro eq
  have hPos := (actOrdered_clock_advances order state percept).2
  rw [eq] at hPos
  have hZero : state.clear.clock.toNat = 0 := by
    simp only [Agent.clear, Agent.clock, Agent.initial, TemporalControl.initial,
      Representation.initial_progress, Progress.initial_clock]
    rfl
  omega

def LocalizedTurnoverStep (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) : Prop :=
  let learned := (state.choose order percept).learned
  let units := (state.advanceClock.frame percept.frame).units
  let final := (state.actOrdered order percept).1
  let retiredUnits :=
    (learned.control.runtime.lifecycle.test learned.control.runtime.references.phase.free units).2
  RetireStepCoupled order state percept ∧
    final ≠ state.clear ∧
    final.clock = Acorn.Features.advanceClock state.clock ∧
    ∀ idx : FeatIdx dimension,
      (∀ u ∈ retiredUnits, idx ≠ unitFeature dimension config u) →
      (∀ a : Action interface.actions.word.toNat,
        ((final.control.runtime.lifecycle.consumers.control.learners.get a).state.weights.get
            idx) =
          ((learned.control.runtime.lifecycle.consumers.control.learners.get a).state.weights.get
            idx) ∧
        (((final.control.runtime.lifecycle.consumers.control.learners.get a).state.beta.get
            idx).value) =
          (((learned.control.runtime.lifecycle.consumers.control.learners.get a).state.beta.get
            idx).value)) ∧
      (∀ i : Fin interface.layout.length,
        (demonSlotState final.control.runtime.lifecycle.consumers.demons i).weights.get idx =
          (demonSlotState learned.control.runtime.lifecycle.consumers.demons i).weights.get idx ∧
        ((demonSlotState final.control.runtime.lifecycle.consumers.demons i).beta.get idx).value =
          ((demonSlotState learned.control.runtime.lifecycle.consumers.demons i).beta.get
            idx).value) ∧
      (((final.control.runtime.lifecycle.consumers.metaController.learners.get
          ⟨0, by decide⟩).state.weights.get idx) =
        ((learned.control.runtime.lifecycle.consumers.metaController.learners.get
          ⟨0, by decide⟩).state.weights.get idx) ∧
       (((final.control.runtime.lifecycle.consumers.metaController.learners.get
          ⟨0, by decide⟩).state.beta.get idx).value) =
        (((learned.control.runtime.lifecycle.consumers.metaController.learners.get
          ⟨0, by decide⟩).state.beta.get idx).value))

theorem actOrdered_localized_turnover (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    LocalizedTurnoverStep order state percept := by
  have hUnits : (state.choose order percept).units =
      (state.advanceClock.frame percept.frame).units := by
    cases order with
    | learnThenAct => exact (state.choose_selected .learnThenAct (by decide) percept).2.2.2.2.1
    | planAfterAct => exact (state.choose_selected .planAfterAct (by decide) percept).2.2.2.2.1
    | actThenLearn => exact (state.choose_drawn percept).2.2.2.2
  have hFinal : (state.actOrdered order percept).1 =
      (state.choose order percept).learned.retire
        (state.advanceClock.frame percept.frame).units := by
    unfold Agent.actOrdered Chosen.learn
    rw [hUnits]
  have hRetCoupled : RetireStepCoupled order state percept := by
    unfold RetireStepCoupled
    dsimp only
    refine ⟨hFinal, ?_, ?_⟩
    · intro hF
      rw [hFinal]
      exact (agent_retire_structure (state.choose order percept).learned
        (state.advanceClock.frame percept.frame).units).1 hF
    · intro hNf
      rw [hFinal]
      exact (agent_retire_structure (state.choose order percept).learned
        (state.advanceClock.frame percept.frame).units).2 hNf
  unfold LocalizedTurnoverStep
  dsimp only
  refine ⟨hRetCoupled, actOrdered_ne_clear order state percept,
    (actOrdered_clock_advances order state percept).1, fun idx notRet => ?_⟩
  rw [hFinal]
  exact agent_retire_preserves_other_features (state.choose order percept).learned
    (state.advanceClock.frame percept.frame).units idx notRet

private theorem select_primitive_preserves_hierarchy
    (state : Agent interface profile config criterion dimension planning)
    (order : StepOrder) (selects : order ≠ .actThenLearn) (percept : Percept interface)
    (noHier : profile.usesHierarchy = false) :
    (state.choose order percept).control.runtime.lifecycle.consumers.metaController =
        state.control.runtime.lifecycle.consumers.metaController ∧
      (state.choose order percept).control.runtime.lifecycle.consumers.skills =
        state.control.runtime.lifecycle.consumers.skills ∧
      (state.choose order percept).decision.metaDecision = none := by
  obtain ⟨hSel, -, -, -, -, -⟩ := state.choose_selected order selects percept
  unfold TemporalControl.select TemporalControl.selectWithOperations at hSel
  let prep := state.advanceClock.control.prepareSelection (modelOperations criterion dimension)
    (state.advanceClock.frame percept.frame).active percept.reward
  have hPrepMeta : prep.runtime.lifecycle.consumers.metaController =
      state.control.runtime.lifecycle.consumers.metaController := by
    simp [prep, TemporalControl.prepareSelection, noHier, Agent.advanceClock,
      Lifecycle.advance_consumers]
  have hPrepSkills : prep.runtime.lifecycle.consumers.skills =
      state.control.runtime.lifecycle.consumers.skills := by
    simp [prep, TemporalControl.prepareSelection, noHier, Agent.advanceClock,
      Lifecycle.advance_consumers]
  have hPrepPhase : prep.runtime.references.phase = state.control.runtime.references.phase := by
    simp [prep, TemporalControl.prepareSelection, noHier, Agent.advanceClock]
  change (if let some result := prep.serve (state.advanceClock.frame percept.frame).active then
      return result
    else if !profile.usesHierarchy then
      return (prep.withPhase .idle).choosePrimitive
        (state.advanceClock.frame percept.frame).active (Vector.replicate _ .zero) none none
    else _) = some ((state.choose order percept).control,
      (state.choose order percept).decision) at hSel
  cases hS : prep.serve (state.advanceClock.frame percept.frame).active with
  | some res =>
    simp only [hS, pure, Option.some.injEq] at hSel
    obtain ⟨r1, r2⟩ := res
    have h1 : r1 = (state.choose order percept).control := congrArg Prod.fst hSel
    have h2 : r2 = (state.choose order percept).decision := congrArg Prod.snd hSel
    rw [← h1, ← h2]
    unfold TemporalControl.serve at hS
    cases hPh : prep.runtime.references.phase with
    | idle => simp [hPh] at hS
    | option _ _ => simp [hPh] at hS
    | exploring comm =>
      simp only [hPh] at hS
      cases hRs : comm.run.serve with
      | none => simp [hRs] at hS
      | some pair =>
        simp only [hRs, bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at hS
        have hOriginNone : comm.origin = none := by
          have hEp := state.episodes.2.1 noHier
          unfold TemporalControl.activeSlot at hEp
          rw [← hPrepPhase, hPh] at hEp
          cases hOr : comm.origin with
          | none => rfl
          | some p => simp [Occupancy.executing, hOr] at hEp
        rw [← hS.1, ← hS.2]
        refine ⟨?_, ?_, rfl⟩
        · simp only [hOriginNone, TemporalControl.interrupt, Option.isSome_none,
            Bool.false_eq_true, ↓reduceIte, TemporalControl.skipMeta, noHier, Bool.false_and]
          exact hPrepMeta
        · simp only [hOriginNone, TemporalControl.interrupt, Option.isSome_none,
            Bool.false_eq_true, ↓reduceIte, TemporalControl.skipMeta, noHier, Bool.false_and]
          exact hPrepSkills
  | none =>
    simp only [hS, noHier, Bool.not_false, ↓reduceIte, pure, Option.some.injEq] at hSel
    have h1 := congrArg Prod.fst hSel
    have h2 := congrArg Prod.snd hSel
    dsimp only at h1 h2
    rw [← h1, ← h2]
    exact ⟨hPrepMeta, hPrepSkills, rfl⟩

theorem actOrdered_primitive_preserves_hierarchy (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) (noHier : profile.usesHierarchy = false) :
    (state.choose order percept).learned.control.runtime.lifecycle.consumers.metaController =
        state.control.runtime.lifecycle.consumers.metaController ∧
      (state.choose order percept).learned.control.runtime.lifecycle.consumers.skills =
        state.control.runtime.lifecycle.consumers.skills := by
  obtain ⟨hLearned, _⟩ := learned_spanned_keepsStepCore order state percept
  have hMid :
      (postDeferredControl order state percept).runtime.lifecycle.consumers.metaController =
          state.control.runtime.lifecycle.consumers.metaController ∧
        (postDeferredControl order state percept).runtime.lifecycle.consumers.skills =
          state.control.runtime.lifecycle.consumers.skills := by
    cases order with
    | learnThenAct =>
      have hCh :=
        select_primitive_preserves_hierarchy state .learnThenAct (by decide) percept noHier
      simp only [postDeferredControl, TemporalControl.deferred]
      exact ⟨hCh.1, hCh.2.1⟩
    | planAfterAct =>
      have hCh :=
        select_primitive_preserves_hierarchy state .planAfterAct (by decide) percept noHier
      simp only [postDeferredControl, TemporalControl.deferred, TemporalControl.planAfter,
        hCh.2.2, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hCh.1, hCh.2.1⟩
    | actThenLearn =>
      obtain ⟨hDraw, _, hPerc, hFeat, _⟩ := state.choose_drawn percept
      unfold TemporalControl.drawFirst at hDraw
      let prep := state.advanceClock.control.prepareDraw (modelOperations criterion dimension)
        (state.advanceClock.frame percept.frame).active
      have hPrepMeta : prep.runtime.lifecycle.consumers.metaController =
          state.control.runtime.lifecycle.consumers.metaController := by
        simp [prep, TemporalControl.prepareDraw, noHier, Agent.advanceClock,
          Lifecycle.advance_consumers]
      have hPrepSkills : prep.runtime.lifecycle.consumers.skills =
          state.control.runtime.lifecycle.consumers.skills := by
        simp [prep, TemporalControl.prepareDraw, noHier, Agent.advanceClock,
          Lifecycle.advance_consumers]
      have hPrepPhase : prep.runtime.references.phase = state.control.runtime.references.phase := by
        simp [prep, TemporalControl.prepareDraw, noHier, Agent.advanceClock]
      change (if let some result := prep.serveDraw (state.advanceClock.frame percept.frame).active
        then return (result.1, .served result.2.1, result.2.2)
        else if !profile.usesHierarchy then
          let result := (prep.withPhase .idle).choosePrimitive
            (state.advanceClock.frame percept.frame).active (Vector.replicate _ .zero) none none
          return (result.1, .settled, result.2)
        else _) = some ((state.choose .actThenLearn percept).control,
          (state.choose .actThenLearn percept).owed,
          (state.choose .actThenLearn percept).decision) at hDraw
      have hCh :
          (state.choose .actThenLearn percept).control.runtime.lifecycle.consumers.metaController =
            state.control.runtime.lifecycle.consumers.metaController ∧
          (state.choose .actThenLearn percept).control.runtime.lifecycle.consumers.skills =
            state.control.runtime.lifecycle.consumers.skills ∧
          (state.choose .actThenLearn percept).decision.metaDecision = none ∧
          ∀ r g,
            ((state.choose .actThenLearn percept).control.settle
              (state.choose .actThenLearn percept).owed (modelOperations criterion dimension)
              (state.advanceClock.frame percept.frame).active r
              g).runtime.lifecycle.consumers.metaController =
            (state.choose .actThenLearn percept).control.runtime.lifecycle.consumers.metaController
            ∧
            ((state.choose .actThenLearn percept).control.settle
              (state.choose .actThenLearn percept).owed (modelOperations criterion dimension)
              (state.advanceClock.frame percept.frame).active r
              g).runtime.lifecycle.consumers.skills =
              (state.choose .actThenLearn percept).control.runtime.lifecycle.consumers.skills := by
        cases hS : prep.serveDraw (state.advanceClock.frame percept.frame).active with
        | some res =>
          obtain ⟨r1, r2, r3⟩ := res
          simp only [hS, pure, Option.some.injEq, Prod.mk.injEq] at hDraw
          rw [← hDraw.1, ← hDraw.2.1, ← hDraw.2.2]
          unfold TemporalControl.serveDraw at hS
          cases hPh : prep.runtime.references.phase with
          | idle => simp [hPh] at hS
          | option _ _ => simp [hPh] at hS
          | exploring comm =>
            simp only [hPh] at hS
            cases hRs : comm.run.serve with
            | none => simp [hRs] at hS
            | some pair =>
              simp only [hRs, bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at hS
              have hOriginNone : comm.origin = none := by
                have hEp := state.episodes.2.1 noHier
                unfold TemporalControl.activeSlot at hEp
                rw [← hPrepPhase, hPh] at hEp
                cases hOr : comm.origin with
                | none => rfl
                | some p => simp [Occupancy.executing, hOr] at hEp
              rw [← hS.1, ← hS.2.1, ← hS.2.2]
              refine ⟨?_, ?_, rfl, fun _ _ => ?_⟩
              · simp only [hOriginNone, TemporalControl.interrupt, noHier,
                  Bool.false_eq_true, ↓reduceIte]
                exact hPrepMeta
              · simp only [hOriginNone, TemporalControl.interrupt, noHier,
                  Bool.false_eq_true, ↓reduceIte]
                exact hPrepSkills
              · simp [hOriginNone, TemporalControl.interrupt, TemporalControl.settle,
                  TemporalControl.oweReward, TemporalControl.skipMeta, noHier]
        | none =>
          simp only [hS, noHier, Bool.not_false, ↓reduceIte, pure, Option.some.injEq,
            Prod.mk.injEq] at hDraw
          rw [← hDraw.1, ← hDraw.2.1, ← hDraw.2.2]
          exact ⟨hPrepMeta, hPrepSkills, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
      simp only [postDeferredControl, hPerc, hFeat, TemporalControl.deferred,
        TemporalControl.planAfter, hCh.2.2.1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      have hSet := hCh.2.2.2 percept.reward percept.frame.achieved
      exact ⟨hSet.1.trans hCh.1, hSet.2.trans hCh.2.1⟩
  rw [hLearned, TemporalControl.finish_eq]
  dsimp only
  have hTake : (postDeferredControl order state percept).takeoverValue
      (state.advanceClock.frame percept.frame).active percept.frame.declared
      percept.frame.achieved (state.choose order percept).decision = none := by
    simp [TemporalControl.takeoverValue, noHier]
  have hFol : (postDeferredControl order state percept).followOptions
      (modelOperations criterion dimension) (state.advanceClock.frame percept.frame).active
      percept.frame.declared percept.reward percept.frame.achieved
      (state.choose order percept).decision = postDeferredControl order state percept := by
    rw [TemporalControl.followOptions_eq]
    simp [noHier]
  rw [hTake, hFol]
  exact hMid

end UnconditionalCoupling

section ExactPlanning

variable {interface : Interface} {profile : FeatureProfile} {config : Features.Config}
  {criterion : Criterion} {dimension : Dimension} {planning : PlanningSelection}

def MetaPlanStepExact {wordActions : Word.Count} {fConfig : Features.Config} {criterion : Criterion}
    {dimension : Dimension} {discounts : List Discount}
    (skills : Vector (Skill wordActions fConfig criterion dimension discounts)
      Acorn.FeatureConstants.skillCount)
    (features query : SwiftTd.ActiveSet dimension) (gain : RewardRate)
    (rate : SwiftTd.ExploreRate)
    (cBefore cAfter : Controller (criterion.config .control) dimension metaCount.word.toNat) :
    Prop :=
  let c1 := planOneSlot skills features gain rate ⟨0, by decide⟩ cBefore
  let c2 := planOneSlot skills features gain rate ⟨1, by decide⟩ c1
  let c3 := planOneSlot skills features gain rate ⟨2, by decide⟩ c2
  let c4 := planOneSlot skills query gain rate ⟨0, by decide⟩ c3
  let c5 := planOneSlot skills query gain rate ⟨1, by decide⟩ c4
  cAfter = planOneSlot skills query gain rate ⟨2, by decide⟩ c5

theorem metaPlanStepExact_implies_metaPlanStep {wordActions : Word.Count}
    {fConfig : Features.Config} {criterion : Criterion} {dimension : Dimension}
    {discounts : List Discount}
    {skills : Vector (Skill wordActions fConfig criterion dimension discounts)
      Acorn.FeatureConstants.skillCount}
    {features query : SwiftTd.ActiveSet dimension} {gain : RewardRate} {rate : SwiftTd.ExploreRate}
    {cBefore cAfter : Controller (criterion.config .control) dimension metaCount.word.toNat}
    (h : MetaPlanStepExact skills features query gain rate cBefore cAfter) :
    MetaPlanStep (wordActions := wordActions) (fConfig := fConfig) (discounts := discounts)
      features query gain cBefore cAfter :=
  ⟨skills, rate, h⟩

theorem metaPlanStepExact_preserves_transient_beta {wordActions : Word.Count}
    {fConfig : Features.Config} {criterion : Criterion} {dimension : Dimension}
    {discounts : List Discount}
    {skills : Vector (Skill wordActions fConfig criterion dimension discounts)
      Acorn.FeatureConstants.skillCount}
    {features query : SwiftTd.ActiveSet dimension} {gain : RewardRate} {rate : SwiftTd.ExploreRate}
    {cBefore cAfter : Controller (criterion.config .control) dimension metaCount.word.toNat}
    (h : MetaPlanStepExact skills features query gain rate cBefore cAfter) :
    SameControllerTransientBeta cAfter cBefore :=
  metaPlanStep_preserves_transient_beta (metaPlanStepExact_implies_metaPlanStep h)

theorem planFree_expectation_exact
    (state : TemporalControl interface profile config criterion dimension)
    (features : SwiftTd.ActiveSet dimension) (active : profile.mode ≠ .frozen) :
    let planned := state.planFree (planningBoundary .expectation) features
    MetaPlanStepExact state.runtime.lifecycle.consumers.skills features
        state.runtime.references.recent.selected state.average.rate state.metaRate
        state.runtime.lifecycle.consumers.metaController
        planned.runtime.lifecycle.consumers.metaController ∧
      planned.runtime.references.planningSteps =
        planningClock state.runtime.references.planningSteps ∧
      planned.runtime.references.recent.cursor =
        RecentFeatures.before state.runtime.references.recent.cursor ∧
      SameControllerTransientBeta planned.runtime.lifecycle.consumers.metaController
        state.runtime.lifecycle.consumers.metaController := by
  have nf : (profile.mode == .frozen) = false := by simp [active]
  have hSix := planningBoundary_expectation_six_calls
    ⟨state.runtime.lifecycle.consumers.metaController,
      state.runtime.references.modelPredictions,
      state.runtime.references.planningSteps,
      state.runtime.references.planningErrors,
      state.runtime.references.recent⟩
    state.runtime.lifecycle.consumers.skills features state.average.rate state.metaRate
  have hExact : MetaPlanStepExact state.runtime.lifecycle.consumers.skills features
      state.runtime.references.recent.selected state.average.rate state.metaRate
      state.runtime.lifecycle.consumers.metaController
      (state.planFree (planningBoundary .expectation)
        features).runtime.lifecycle.consumers.metaController := by
    unfold TemporalControl.planFree MetaPlanStepExact
    simp only [nf, Bool.false_eq_true, ↓reduceIte]
    exact hSix
  have hSteps :
      (state.planFree (planningBoundary .expectation) features).runtime.references.planningSteps =
        planningClock state.runtime.references.planningSteps := by
    unfold TemporalControl.planFree
    simp only [nf, Bool.false_eq_true, ↓reduceIte, planning_expectation]
  have hCur :
      (state.planFree (planningBoundary .expectation) features).runtime.references.recent.cursor =
        RecentFeatures.before state.runtime.references.recent.cursor := by
    unfold TemporalControl.planFree
    simp only [nf, Bool.false_eq_true, ↓reduceIte, planning_expectation]
    have hBackupRec :
        (({ controller := state.runtime.lifecycle.consumers.metaController,
            predictions := state.runtime.references.modelPredictions,
            steps := state.runtime.references.planningSteps,
            errors := state.runtime.references.planningErrors,
            recent := state.runtime.references.recent } :
            PlanningResult criterion dimension).backupAll
          state.runtime.lifecycle.consumers.skills features state.average.rate
          state.metaRate).recent = state.runtime.references.recent := by
      have hFold : ∀ (slots : List (Fin Acorn.FeatureConstants.skillCount))
          (st : PlanningResult criterion dimension),
          (slots.foldl (fun p s => p.backup state.runtime.lifecycle.consumers.skills features
            state.average.rate state.metaRate s) st).recent = st.recent := by
        intro slots
        induction slots with
        | nil => intro _; rfl
        | cons _ rest ih => intro st; exact (ih _).trans rfl
      exact hFold planningSlots _
    have hSweepRec : ∀ (st : PlanningResult criterion dimension)
        (q : SwiftTd.ActiveSet dimension),
        (st.sweepAll state.runtime.lifecycle.consumers.skills q state.average.rate
          state.metaRate).recent = st.recent := by
      intro st q
      have hFold : ∀ (slots : List (Fin Acorn.FeatureConstants.skillCount))
          (cur : PlanningResult criterion dimension),
          (slots.foldl (fun p s => p.sweep state.runtime.lifecycle.consumers.skills q
            state.average.rate state.metaRate s) cur).recent = cur.recent := by
        intro slots
        induction slots with
        | nil => intro _; rfl
        | cons _ rest ih => intro cur; exact (ih _).trans rfl
      exact hFold planningSlots st
    rw [RecentFeatures.advance_cursor, hSweepRec, hBackupRec]
  exact ⟨hExact, hSteps, hCur, metaPlanStepExact_preserves_transient_beta hExact⟩

def prePlanEnding : {criterion : Criterion} →
    TemporalControl interface profile config criterion dimension →
    SwiftTd.ActiveSet dimension →
    Closing interface.actions config criterion dimension interface.layout
      (EndingPayload (profile.mode != .frozen)) →
    Binary32 → Binary32 →
    TemporalControl interface profile config criterion dimension
  | .differential, free, _, closing, _, _ => (free.refreshFree (some closing)).1
  | .discounted, free, features, closing, reward, est =>
    ((free.closeOption (modelOperations .discounted dimension) features closing
      reward est).1.refreshFree none).1

def prePlanControl (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    TemporalControl interface profile config criterion dimension :=
  let features := (state.advanceClock.frame percept.frame).active
  match order with
  | .planAfterAct => (state.choose .planAfterAct percept).control
  | .actThenLearn =>
    (state.choose .actThenLearn percept).control.settle
      (state.choose .actThenLearn percept).owed (modelOperations criterion dimension)
      features percept.reward percept.frame.achieved
  | .learnThenAct =>
    let prep := state.advanceClock.control.prepareSelection
      (modelOperations criterion dimension) features percept.reward
    let free := prep.withPhase .idle
    match prep.runtime.references.phase with
    | .idle | .exploring _ => (free.refreshFree none).1
    | .option slot act =>
      let sk := free.runtime.lifecycle.consumers.skills.get slot
      match sk.interest.potential features percept.frame.declared with
      | none => free
      | some pot =>
        let metaPol := free.runtime.lifecycle.consumers.metaController.snapshot
          (count := metaCount) features free.metaRate
        let est := comparisonValue criterion metaPol
        match sk.decideOption act features pot percept.frame.achieved est free.skillRate with
        | .continuing _ => free
        | .ending reason =>
          prePlanEnding free features ⟨slot, ⟨act, pot, reason⟩, none⟩ percept.reward est

private def KeepsPlanRefs
    (next origin : TemporalControl interface profile config criterion dimension) : Prop :=
  next.runtime.references.planningSteps = origin.runtime.references.planningSteps ∧
    next.runtime.references.recent = origin.runtime.references.recent

private theorem KeepsPlanRefs.refl
    (s : TemporalControl interface profile config criterion dimension) : KeepsPlanRefs s s :=
  ⟨rfl, rfl⟩

private theorem KeepsPlanRefs.trans
    {a b c : TemporalControl interface profile config criterion dimension}
    (h1 : KeepsPlanRefs a b) (h2 : KeepsPlanRefs b c) : KeepsPlanRefs a c :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

private theorem planFree_inactive_keepsPlanRefs
    (s : TemporalControl interface profile config criterion dimension)
    (planSel : PlanningSelection) (features : SwiftTd.ActiveSet dimension)
    (inactive : profile.mode = .frozen ∨ planSel = .none) :
    KeepsPlanRefs (s.planFree (planningBoundary planSel) features) s := by
  unfold TemporalControl.planFree
  dsimp only
  rcases inactive with hF | hN
  · simp [hF, KeepsPlanRefs]
  · subst hN
    split <;> exact KeepsPlanRefs.refl _

private theorem skipMeta_keepsPlanRefs
    (s : TemporalControl interface profile config criterion dimension) :
    KeepsPlanRefs s.skipMeta s := by
  unfold TemporalControl.skipMeta
  split <;> exact KeepsPlanRefs.refl _

private theorem prepareSelection_keepsPlanRefs
    (s : TemporalControl interface profile config criterion dimension)
    (models : OptionModelOps criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (reward : Binary32) :
    KeepsPlanRefs (s.prepareSelection models features reward) s := by
  unfold TemporalControl.prepareSelection
  dsimp only
  split <;> split <;> exact KeepsPlanRefs.refl _

private theorem prepareDraw_keepsPlanRefs
    (s : TemporalControl interface profile config criterion dimension)
    (models : OptionModelOps criterion dimension) (features : SwiftTd.ActiveSet dimension) :
    KeepsPlanRefs (s.prepareDraw models features) s := by
  unfold TemporalControl.prepareDraw
  dsimp only
  split <;> exact KeepsPlanRefs.refl _

private theorem oweReward_keepsPlanRefs
    (s : TemporalControl interface profile config criterion dimension) (reward : Binary32) :
    KeepsPlanRefs (s.oweReward reward) s := by
  unfold TemporalControl.oweReward
  split <;> exact KeepsPlanRefs.refl _

private theorem interrupt_keepsPlanRefs
    (s : TemporalControl interface profile config criterion dimension)
    (origin : Option (Fin Acorn.FeatureConstants.skillCount ×
      OptionActivation (profile.mode != .frozen))) :
    KeepsPlanRefs (s.interrupt origin).1 s := by
  cases origin with
  | none => exact KeepsPlanRefs.refl _
  | some held =>
    unfold TemporalControl.interrupt
    dsimp only
    split <;> exact KeepsPlanRefs.refl _

private theorem serve_keepsPlanRefs
    (s next : TemporalControl interface profile config criterion dimension)
    (features : SwiftTd.ActiveSet dimension) (dec : TemporalDecision interface.actions)
    (h : s.serve features = some (next, dec)) :
    KeepsPlanRefs next s ∧ dec.metaDecision = none := by
  unfold TemporalControl.serve at h
  cases hPh : s.runtime.references.phase with
  | idle => simp [hPh] at h
  | option _ _ => simp [hPh] at h
  | exploring comm =>
    simp only [hPh] at h
    cases hs : comm.run.serve with
    | none => simp [hs] at h
    | some pair =>
      simp only [hs, bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2]
      refine ⟨?_, rfl⟩
      have hBase := interrupt_keepsPlanRefs s comm.origin
      repeat' split
      all_goals first
        | exact hBase
        | exact (skipMeta_keepsPlanRefs _).trans hBase

private theorem serveDraw_keepsPlanRefs
    (s next : TemporalControl interface profile config criterion dimension)
    (features : SwiftTd.ActiveSet dimension) (skip : Bool)
    (dec : TemporalDecision interface.actions)
    (h : s.serveDraw features = some (next, skip, dec)) :
    KeepsPlanRefs next s ∧ dec.metaDecision = none := by
  unfold TemporalControl.serveDraw at h
  cases hPh : s.runtime.references.phase with
  | idle => simp [hPh] at h
  | option _ _ => simp [hPh] at h
  | exploring comm =>
    simp only [hPh] at h
    cases hs : comm.run.serve with
    | none => simp [hs] at h
    | some pair =>
      simp only [hs, bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2.2]
      refine ⟨?_, rfl⟩
      have hBase := interrupt_keepsPlanRefs s comm.origin
      split <;> exact hBase

private theorem closeOption_keepsPlanRefs
    (s : TemporalControl interface profile config criterion dimension)
    (models : OptionModelOps criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (closing : Closing interface.actions config criterion dimension interface.layout
      (EndingPayload (profile.mode != .frozen))) (reward terminal : Binary32) :
    KeepsPlanRefs (s.closeOption models features closing reward terminal).1 s := by
  rw [TemporalControl.closeOption_eq]
  cases closing.oldOwner <;> exact KeepsPlanRefs.refl _

private theorem learnMeta_keepsPlanRefs
    (s : TemporalControl interface profile config criterion dimension)
    (features : SwiftTd.ActiveSet dimension) (dec : PolicyDecision metaCount) :
    KeepsPlanRefs (s.learnMeta features dec) s := by
  rw [TemporalControl.learnMeta_eq]
  split <;> exact KeepsPlanRefs.refl _

private theorem stepOption_keepsPlanRefs
    (s : TemporalControl interface profile config criterion dimension)
    (models : OptionModelOps criterion dimension) (slot : Fin Acorn.FeatureConstants.skillCount)
    (act : OptionActivation (profile.mode != .frozen))
    (next : OptionContinuation interface.actions dimension act) (reward : Binary32)
    (vals : Vector Binary32 metaCount.word.toNat) (md : Option (PolicyDecision metaCount))
    (started : Bool) (ended : Option EndEvent) :
    KeepsPlanRefs (s.stepOption models slot act next reward vals md started ended).1 s := by
  rw [TemporalControl.stepOption_eq]
  exact KeepsPlanRefs.refl _

private theorem dispatchMeta_keepsPlanRefs
    (s next : TemporalControl interface profile config criterion dimension)
    (models : OptionModelOps criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (declared : DeclaredPotentials) (reward : Binary32) (goal : Bool)
    (decision : PolicyDecision metaCount) (ended : Option EndEvent)
    (dec : TemporalDecision interface.actions)
    (h : s.dispatchMeta models features declared reward goal decision ended = some (next, dec)) :
    KeepsPlanRefs next s ∧
      dec.metaDecision = some decision ∧
      dec.source ≠ .explorationContinuation ∧
      (profile.mode = .frozen →
        next.runtime.lifecycle.consumers.metaController =
          s.runtime.lifecycle.consumers.metaController) ∧
      (profile.mode ≠ .frozen →
        next.runtime.lifecycle.consumers.metaController =
          s.runtime.lifecycle.consumers.metaController.policyStep features decision
            (criterion.center s.gap.close.1 s.gap.close.2 s.average.rate) s.gap.close.2) := by
  rw [TemporalControl.dispatchMeta_eq] at h
  have hL := learnMeta_keepsPlanRefs s features decision
  have hMetaEq :
      (profile.mode = .frozen →
        (s.learnMeta features decision).runtime.lifecycle.consumers.metaController =
          s.runtime.lifecycle.consumers.metaController) ∧
      (profile.mode ≠ .frozen →
        (s.learnMeta features decision).runtime.lifecycle.consumers.metaController =
          s.runtime.lifecycle.consumers.metaController.policyStep features decision
            (criterion.center s.gap.close.1 s.gap.close.2 s.average.rate) s.gap.close.2) := by
    rw [TemporalControl.learnMeta_eq]
    constructor
    · intro hF; simp [hF]
    · intro hNf
      have nf : (profile.mode == .frozen) = false := by simp [hNf]
      simp only [nf, Bool.false_eq_true, ↓reduceIte]
      rfl
  generalize s.learnMeta features decision = learned at h hL hMetaEq
  dsimp only at h
  cases hSk : skillOfMeta decision.action with
  | none =>
    simp only [hSk, pure, Option.some.injEq] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only at h1 h2
    rw [← h1, ← h2]
    refine ⟨hL, rfl, ?_, hMetaEq.1, hMetaEq.2⟩
    unfold TemporalControl.choosePrimitive
    dsimp only
    split <;> intro eq <;> cases eq
  | some slot =>
    simp only [hSk] at h
    cases hPot : (learned.runtime.lifecycle.consumers.skills.get slot).interest.potential features
        declared with
    | none => simp [hPot] at h
    | some pot =>
      simp only [hPot, bind, Option.bind, pure, Option.some.injEq] at h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      rw [← h1, ← h2]
      refine ⟨(stepOption_keepsPlanRefs _ _ _ _ _ _ _ _ _ _).trans hL, rfl, ?_, ?_, ?_⟩
      · rw [TemporalControl.stepOption_eq]; intro eq; cases eq
      · intro hF
        rw [TemporalControl.stepOption_eq]
        exact hMetaEq.1 hF
      · intro hNf
        rw [TemporalControl.stepOption_eq]
        exact hMetaEq.2 hNf

private theorem settle_keepsPlanRefs
    (s : TemporalControl interface profile config criterion dimension)
    (owed : Owed interface profile config criterion dimension)
    (models : OptionModelOps criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (reward : Binary32) (goal : Bool) :
    KeepsPlanRefs (s.settle owed models features reward goal) s := by
  cases owed with
  | settled => exact KeepsPlanRefs.refl _
  | served skip =>
    cases skip
    · exact oweReward_keepsPlanRefs s reward
    · exact (skipMeta_keepsPlanRefs _).trans (oweReward_keepsPlanRefs s reward)
  | continuing slot act next drawn =>
    have hCr : KeepsPlanRefs ((s.oweReward reward).creditOption models slot act next drawn reward)
        (s.oweReward reward) := by
      rw [TemporalControl.creditOption_eq]
      exact KeepsPlanRefs.refl _
    exact ((skipMeta_keepsPlanRefs _).trans hCr).trans (oweReward_keepsPlanRefs s reward)
  | boundary closing decision start =>
    have hOwe := oweReward_keepsPlanRefs s reward
    have hCl : KeepsPlanRefs (match closing with
        | none => s.oweReward reward
        | some cl => ((s.oweReward reward).closeOption models features cl.1 reward cl.2).1) s := by
      cases closing with
      | none => exact hOwe
      | some cl => exact (closeOption_keepsPlanRefs _ _ _ _ _ _).trans hOwe
    have hLm := (learnMeta_keepsPlanRefs _ features decision).trans hCl
    cases start with
    | none => exact hLm
    | some st =>
      have hSt : ∀ held : TemporalControl interface profile config criterion dimension,
          KeepsPlanRefs (held.startOption models features st goal
            (comparisonValue criterion decision.snapshot) reward) held := by
        intro held
        rw [TemporalControl.startOption_eq]
        exact KeepsPlanRefs.refl _
      exact (hSt _).trans hLm

private theorem drawBoundary_keepsPlanRefs_none
    (s next : TemporalControl interface profile config criterion dimension)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials)
    (closing : Option (Closing interface.actions config criterion dimension interface.layout
      (EndingPayload (profile.mode != .frozen)))) (est : Binary32)
    (owed : Owed interface profile config criterion dimension)
    (dec : TemporalDecision interface.actions)
    (h : s.drawBoundary (planningBoundary .none) features declared closing est =
      some (next, owed, dec)) :
    KeepsPlanRefs next s ∧ dec.metaDecision.isSome = true ∧
      dec.source ≠ .explorationContinuation := by
  unfold TemporalControl.drawBoundary at h
  have hRef : KeepsPlanRefs (s.refreshFree closing).1 s := KeepsPlanRefs.refl _
  generalize s.refreshFree closing = ref at h hRef
  dsimp only at h
  have hPlan := planFree_inactive_keepsPlanRefs ref.1 .none features (Or.inr rfl)
  have hDraw : KeepsPlanRefs ((ref.1.planFree (planningBoundary .none) features).drawMeta
      features).1 s := hPlan.trans hRef
  generalize (ref.1.planFree (planningBoundary .none) features).drawMeta features = drawn at h hDraw
  cases hSk : skillOfMeta drawn.2.action with
  | none =>
    simp only [hSk, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2.2]
    refine ⟨hDraw, rfl, ?_⟩
    unfold TemporalControl.choosePrimitive
    dsimp only
    split <;> intro eq <;> cases eq
  | some slot =>
    simp only [hSk] at h
    cases hPot : (drawn.1.runtime.lifecycle.consumers.skills.get slot).interest.potential features
        declared with
    | none => simp [hPot] at h
    | some pot =>
      simp only [hPot, bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2.2]
      exact ⟨hDraw, rfl, fun eq => by cases eq⟩

private theorem drawFirst_keepsPlanRefs_none
    (s next : TemporalControl interface profile config criterion dimension)
    (models : OptionModelOps criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (declared : DeclaredPotentials) (goal : Bool)
    (owed : Owed interface profile config criterion dimension)
    (dec : TemporalDecision interface.actions)
    (h : s.drawFirst models (planningBoundary .none) features declared goal =
      some (next, owed, dec)) :
    KeepsPlanRefs next s ∧
      (dec.metaDecision.isSome = true →
        profile.usesHierarchy = true ∧ dec.source ≠ .explorationContinuation) := by
  unfold TemporalControl.drawFirst at h
  have hPrep := prepareDraw_keepsPlanRefs s models features
  generalize s.prepareDraw models features = prep at h hPrep
  dsimp only at h
  cases hS : prep.serveDraw features with
  | some res =>
    simp only [hS, pure, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2.2]
    have hSv := serveDraw_keepsPlanRefs _ _ _ _ _ hS
    exact ⟨hSv.1.trans hPrep, fun hMd => by rw [hSv.2] at hMd; cases hMd⟩
  | none =>
    simp only [hS] at h
    split at h
    · simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2.2]
      exact ⟨hPrep, fun hMd => by cases hMd⟩
    · rename_i hHier
      have hH : profile.usesHierarchy = true := by simpa using hHier
      cases hPh : prep.runtime.references.phase with
      | idle =>
        simp only [hPh] at h
        have hB := drawBoundary_keepsPlanRefs_none _ _ _ _ _ _ _ _ h
        exact ⟨hB.1.trans hPrep, fun _ => ⟨hH, hB.2.2⟩⟩
      | exploring _ =>
        simp only [hPh] at h
        have hB := drawBoundary_keepsPlanRefs_none _ _ _ _ _ _ _ _ h
        exact ⟨hB.1.trans hPrep, fun _ => ⟨hH, hB.2.2⟩⟩
      | option slot act =>
        simp only [hPh] at h
        cases hPot : ((prep.withPhase .idle).runtime.lifecycle.consumers.skills.get
            slot).interest.potential features declared with
        | none => simp [hPot] at h
        | some pot =>
          simp only [hPot, bind, Option.bind] at h
          split at h
          · simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
            rw [← h.1, ← h.2.2]
            exact ⟨hPrep, fun hMd => by cases hMd⟩
          · have hB := drawBoundary_keepsPlanRefs_none _ _ _ _ _ _ _ _ h
            exact ⟨hB.1.trans hPrep, fun _ => ⟨hH, hB.2.2⟩⟩

private theorem atBoundary_plan_spec
    (s next : TemporalControl interface profile config criterion dimension)
    (models : OptionModelOps criterion dimension) (planSel : PlanningSelection)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials) (reward : Binary32)
    (goal : Bool)
    (closing : Option (Closing interface.actions config criterion dimension interface.layout
      (EndingPayload (profile.mode != .frozen)))) (ended : Option EndEvent)
    (dec : TemporalDecision interface.actions)
    (h : s.atBoundary models (planningBoundary planSel) features declared reward goal closing
      ended = some (next, dec)) :
    let ref := (s.refreshFree closing).1
    let planned := ref.planFree (planningBoundary planSel) features
    dec.metaDecision.isSome = true ∧
      dec.source ≠ .explorationContinuation ∧
      KeepsPlanRefs next planned ∧
      KeepsPlanRefs ref s ∧
      ref.average.rate = s.average.rate ∧
      MetaRefreshStep s.runtime.lifecycle.consumers.metaController
        ref.runtime.lifecycle.consumers.metaController ∧
      (profile.mode ≠ .frozen →
        ∃ md, dec.metaDecision = some md ∧
          next.runtime.lifecycle.consumers.metaController =
            planned.runtime.lifecycle.consumers.metaController.policyStep features md
              (criterion.center s.gap.close.1 s.gap.close.2 s.average.rate) s.gap.close.2) := by
  unfold TemporalControl.atBoundary at h
  have hRefCore := refreshFree_keepsStepCore s closing
  have hRefRefs : KeepsPlanRefs (s.refreshFree closing).1 s := KeepsPlanRefs.refl _
  have hRefMeta : MetaRefreshStep s.runtime.lifecycle.consumers.metaController
      (s.refreshFree closing).1.runtime.lifecycle.consumers.metaController := by
    have hFr := freeDispatch_refreshModels_structure
      (⟨s.runtime.lifecycle, s.runtime.references.modelPredictions, closing⟩ :
        FreeDispatch interface.symbols interface.actions config criterion dimension
          interface.signals
          (EndingPayload (profile.mode != .frozen))) profile.ranksSubtasks
    exact hFr.2
  have hRefGap : (s.refreshFree closing).1.gap = s.gap := rfl
  generalize s.refreshFree closing = ref at h hRefCore hRefRefs hRefMeta hRefGap
  dsimp only at h
  let planned := ref.1.planFree (planningBoundary planSel) features
  have hDrawGap : (planned.drawMeta features).1.gap = s.gap := hRefGap
  have hDrawAvg : (planned.drawMeta features).1.average.rate = s.average.rate := by
    change ref.1.average.rate = s.average.rate
    exact congrArg AverageRewardTracker.rate hRefCore.2.2.2.1
  have hDrawMeta : (planned.drawMeta features).1.runtime.lifecycle.consumers.metaController =
      planned.runtime.lifecycle.consumers.metaController := rfl
  have hDrawRefs : KeepsPlanRefs (planned.drawMeta features).1 planned := KeepsPlanRefs.refl _
  generalize planned.drawMeta features = drawn at h hDrawGap hDrawAvg hDrawMeta hDrawRefs
  cases hCl : ref.2 with
  | none =>
    simp only [hCl] at h
    have hDisp := dispatchMeta_keepsPlanRefs _ _ _ _ _ _ _ _ _ _ h
    refine ⟨by rw [hDisp.2.1]; rfl, hDisp.2.2.1, hDisp.1.trans hDrawRefs, hRefRefs,
      congrArg AverageRewardTracker.rate hRefCore.2.2.2.1, hRefMeta, fun hNf => ?_⟩
    refine ⟨drawn.2, hDisp.2.1, ?_⟩
    rw [hDisp.2.2.2.2 hNf, hDrawMeta, hDrawGap, hDrawAvg]
  | some cl =>
    simp only [hCl] at h
    have hCloseRefs := closeOption_keepsPlanRefs drawn.1 models features cl reward
      drawn.2.continuation
    have hCloseGap : (drawn.1.closeOption models features cl reward drawn.2.continuation).1.gap =
        drawn.1.gap := by
      rw [TemporalControl.closeOption_eq]; cases cl.oldOwner <;> rfl
    have hCloseAvg :
        (drawn.1.closeOption models features cl reward drawn.2.continuation).1.average.rate =
          drawn.1.average.rate := by
      rw [TemporalControl.closeOption_eq]; cases cl.oldOwner <;> rfl
    have hCloseMeta :
        (drawn.1.closeOption models features cl reward
          drawn.2.continuation).1.runtime.lifecycle.consumers.metaController =
          drawn.1.runtime.lifecycle.consumers.metaController := by
      rw [TemporalControl.closeOption_eq]; cases cl.oldOwner <;> rfl
    have hDisp := dispatchMeta_keepsPlanRefs _ _ _ _ _ _ _ _ _ _ h
    refine ⟨by rw [hDisp.2.1]; rfl, hDisp.2.2.1,
      (hDisp.1.trans hCloseRefs).trans hDrawRefs, hRefRefs,
      congrArg AverageRewardTracker.rate hRefCore.2.2.2.1, hRefMeta, fun hNf => ?_⟩
    refine ⟨drawn.2, hDisp.2.1, ?_⟩
    rw [hDisp.2.2.2.2 hNf, hCloseMeta, hDrawMeta, hCloseGap, hDrawGap, hCloseAvg, hDrawAvg]

private theorem learn_retire_planRefs (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    let mid := postDeferredControl order state percept
    let final := (state.actOrdered order percept).1
    final.control.runtime.references.planningSteps = mid.runtime.references.planningSteps ∧
      final.control.runtime.references.recent.cursor = mid.runtime.references.recent.cursor := by
  obtain ⟨hLearned, _⟩ := learned_spanned_keepsStepCore order state percept
  have hUnits : (state.choose order percept).units =
      (state.advanceClock.frame percept.frame).units := by
    cases order with
    | learnThenAct => exact (state.choose_selected .learnThenAct (by decide) percept).2.2.2.2.1
    | planAfterAct => exact (state.choose_selected .planAfterAct (by decide) percept).2.2.2.2.1
    | actThenLearn => exact (state.choose_drawn percept).2.2.2.2
  have hRet : ∀ (ag : Agent interface profile config criterion dimension planning)
      (u : Vector Bool config.units.count),
      (ag.retire u).control.runtime.references.planningSteps =
          ag.control.runtime.references.planningSteps ∧
        (ag.retire u).control.runtime.references.recent.cursor =
          ag.control.runtime.references.recent.cursor := by
    intro ag u
    by_cases hF : profile.mode = .frozen
    · rw [frozen_retire_preserves_agent ag u hF]; exact ⟨rfl, rfl⟩
    · have hS := (agent_retire_structure ag u).2 hF
      rw [hS.1, FeatureRuntime.retire_references]
      exact ⟨rfl, RecentFeatures.retireAll_cursor _ _⟩
  have hMidRefs :
      (state.choose order percept).learned.control.runtime.references.planningSteps =
          (postDeferredControl order state percept).runtime.references.planningSteps ∧
        (state.choose order percept).learned.control.runtime.references.recent.cursor =
          (postDeferredControl order state percept).runtime.references.recent.cursor := by
    rw [hLearned, TemporalControl.finish_eq]
    have hFol : KeepsPlanRefs ((postDeferredControl order state percept).followOptions
        (modelOperations criterion dimension) (state.advanceClock.frame percept.frame).active
        percept.frame.declared percept.reward percept.frame.achieved
        (state.choose order percept).decision) (postDeferredControl order state percept) := by
      rw [TemporalControl.followOptions_eq]
      split <;> exact KeepsPlanRefs.refl _
    have hSpan : ∀ (st : TemporalControl interface profile config criterion dimension)
        (c : Option Binary32), KeepsPlanRefs (st.closeSpan c) st := by
      intro st c
      cases c with
      | none => exact KeepsPlanRefs.refl _
      | some _ => rw [TemporalControl.closeSpan_eq]; exact KeepsPlanRefs.refl _
    have hAll : KeepsPlanRefs
        (((postDeferredControl order state percept).followOptions
          (modelOperations criterion dimension) (state.advanceClock.frame percept.frame).active
          percept.frame.declared percept.reward percept.frame.achieved
          (state.choose order percept).decision).closeSpan
            ((postDeferredControl order state percept).takeoverValue
              (state.advanceClock.frame percept.frame).active percept.frame.declared
              percept.frame.achieved (state.choose order percept).decision))
        (postDeferredControl order state percept) := (hSpan _ _).trans hFol
    exact ⟨hAll.1, (RecentFeatures.record_cursor _ _).trans (congrArg RecentFeatures.cursor hAll.2)⟩
  unfold Agent.actOrdered Chosen.learn
  exact ⟨(hRet _ _).1.trans hMidRefs.1, (hRet _ _).2.trans hMidRefs.2⟩

def PlanStepCoupled (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) : Prop :=
  let features := (state.advanceClock.frame percept.frame).active
  let prePlan := prePlanControl order state percept
  let planned := prePlan.planFree (planningBoundary .expectation) features
  let final := (state.actOrdered order percept).1
  let planReported :=
    ∃ site origin,
      ConsumptionEvent.modelPlan site origin ∈ executedStepEvents order state percept
  (planReported ↔
    profile.mode ≠ .frozen ∧ profile.usesHierarchy = true ∧ planning = .expectation ∧
      (state.choose order percept).decision.metaDecision.isSome = true) ∧
  (planReported →
    (executedPlanEvents order state percept).length = planningFrames * planningSlots.length ∧
    prePlan.runtime.references.recent.selected =
      state.control.runtime.references.recent.selected ∧
    prePlan.average.rate = state.control.average.rate ∧
    MetaPlanStepExact prePlan.runtime.lifecycle.consumers.skills features
      state.control.runtime.references.recent.selected state.control.average.rate prePlan.metaRate
      prePlan.runtime.lifecycle.consumers.metaController
      planned.runtime.lifecycle.consumers.metaController ∧
    SameControllerTransientBeta planned.runtime.lifecycle.consumers.metaController
      prePlan.runtime.lifecycle.consumers.metaController ∧
    final.control.runtime.references.planningSteps =
      planningClock state.control.runtime.references.planningSteps ∧
    final.control.runtime.references.recent.cursor =
      RecentFeatures.before state.control.runtime.references.recent.cursor ∧
    match order with
    | .learnThenAct =>
      MetaRefreshStep state.control.runtime.lifecycle.consumers.metaController
        prePlan.runtime.lifecycle.consumers.metaController ∧
      DirectMetaOp features state.control.gap percept.reward state.control.average.rate
        planned.runtime.lifecycle.consumers.metaController
        (state.choose order percept).learned.control.runtime.lifecycle.consumers.metaController
    | .planAfterAct | .actThenLearn =>
      postDeferredControl order state percept = planned ∧
      (state.choose order percept).learned.control.runtime.lifecycle.consumers.metaController =
        planned.runtime.lifecycle.consumers.metaController) ∧
  (¬ planReported →
    (executedPlanEvents order state percept).length = 0 ∧
    final.control.runtime.references.planningSteps =
      state.control.runtime.references.planningSteps ∧
    final.control.runtime.references.recent.cursor =
      state.control.runtime.references.recent.cursor)

private theorem select_plan_refs_and_prePlan
    (state : Agent interface profile config criterion dimension planning)
    (order : StepOrder) (selects : order ≠ .actThenLearn) (percept : Percept interface) :
    let chosen := state.choose order percept
    let features := (state.advanceClock.frame percept.frame).active
    (firstPlanning order planning = .none ∨ profile.mode = .frozen →
      KeepsPlanRefs chosen.control state.control ∧
        (chosen.decision.metaDecision.isSome = true →
          profile.usesHierarchy = true ∧ chosen.decision.source ≠ .explorationContinuation)) ∧
    (order = .learnThenAct → profile.mode ≠ .frozen → planning = .expectation →
      chosen.decision.metaDecision.isSome = true →
      let prePlan := prePlanControl .learnThenAct state percept
      let planned := prePlan.planFree (planningBoundary .expectation) features
      KeepsPlanRefs prePlan state.control ∧
        prePlan.average.rate = state.control.average.rate ∧
        KeepsPlanRefs chosen.control planned ∧
        chosen.decision.source ≠ .explorationContinuation ∧
        MetaRefreshStep state.control.runtime.lifecycle.consumers.metaController
          prePlan.runtime.lifecycle.consumers.metaController ∧
        DirectMetaOp features state.control.gap percept.reward state.control.average.rate
          planned.runtime.lifecycle.consumers.metaController
          chosen.control.runtime.lifecycle.consumers.metaController) ∧
    (order = .learnThenAct → chosen.decision.metaDecision = none →
      KeepsPlanRefs chosen.control state.control) := by
  obtain ⟨hSel, -, -, -, -, -⟩ := state.choose_selected order selects percept
  unfold TemporalControl.select TemporalControl.selectWithOperations at hSel
  let features := (state.advanceClock.frame percept.frame).active
  have hPrepRefs := prepareSelection_keepsPlanRefs state.advanceClock.control
    (modelOperations criterion dimension) features percept.reward
  have hPrepCore := prepareSelection_keepsStepCore state.advanceClock.control
    (modelOperations criterion dimension) features percept.reward
  have hPrepMeta :
      (state.advanceClock.control.prepareSelection (modelOperations criterion dimension) features
        percept.reward).runtime.lifecycle.consumers.metaController =
        state.control.runtime.lifecycle.consumers.metaController := by
    unfold TemporalControl.prepareSelection; dsimp only
    split <;> split <;> exact congrArg Ensemble.metaController (Lifecycle.advance_consumers _)
  have hPrepGap : profile.usesHierarchy = true → profile.mode ≠ .frozen →
      (state.advanceClock.control.prepareSelection (modelOperations criterion dimension) features
        percept.reward).gap = state.control.gap.accumulate percept.reward criterion.rule.gamma := by
    intro hH hNf
    have cond : (profile.usesHierarchy && profile.mode != .frozen) = true := by simp [hH, hNf]
    unfold TemporalControl.prepareSelection
    simp only [cond, ↓reduceIte]
    split <;> rfl
  have hPrepAvg :
      (state.advanceClock.control.prepareSelection (modelOperations criterion dimension) features
        percept.reward).average.rate = state.control.average.rate :=
    congrArg AverageRewardTracker.rate hPrepCore.2.2.2.1
  have hAdvRefs : KeepsPlanRefs state.advanceClock.control state.control := KeepsPlanRefs.refl _
  have hPrepState : KeepsPlanRefs
      (state.advanceClock.control.prepareSelection (modelOperations criterion dimension) features
        percept.reward) state.control := hPrepRefs.trans hAdvRefs
  obtain ⟨prep, hPrep⟩ : ∃ prep,
      state.advanceClock.control.prepareSelection (modelOperations criterion dimension) features
        percept.reward = prep := ⟨_, rfl⟩
  rw [hPrep] at hSel hPrepState hPrepMeta hPrepGap hPrepAvg
  dsimp only [features] at hSel hPrep hPrepState hPrepMeta hPrepGap hPrepAvg
  cases hS : prep.serve (state.advanceClock.frame percept.frame).active with
  | some res =>
    obtain ⟨r1, r2⟩ := res
    simp only [hS, pure, Option.some.injEq, Prod.mk.injEq] at hSel
    have hSv := serve_keepsPlanRefs _ _ _ _ hS
    dsimp only
    rw [← hSel.1, ← hSel.2]
    refine ⟨fun _ => ⟨hSv.1.trans hPrepState, fun hMd => (by rw [hSv.2] at hMd; cases hMd)⟩,
      fun _ _ _ hMd => (by rw [hSv.2] at hMd; cases hMd), fun _ _ => hSv.1.trans hPrepState⟩
  | none =>
    simp only [hS] at hSel
    split at hSel
    · simp only [pure, Option.some.injEq] at hSel
      have h1 := congrArg Prod.fst hSel
      have h2 := congrArg Prod.snd hSel
      dsimp only at h1 h2 ⊢
      rw [← h1, ← h2]
      exact ⟨fun _ => ⟨hPrepState, fun hMd => (by cases hMd)⟩,
        fun _ _ _ hMd => (by cases hMd), fun _ _ => hPrepState⟩
    · rename_i hHier
      have hH : profile.usesHierarchy = true := by simpa using hHier
      have hAvgIdle : (prep.withPhase .idle).average.rate = state.control.average.rate := hPrepAvg
      cases hPh : prep.runtime.references.phase with
      | idle =>
        simp only [hPh] at hSel
        have hB := atBoundary_plan_spec _ _ _ _ _ _ _ _ _ _ _ hSel
        refine ⟨fun hInact => ?_, fun hOrd hNf hPl _ => ?_, fun _ hNone => by
          rw [hNone] at hB; cases hB.1⟩
        · have hPlInact : KeepsPlanRefs
              (((prep.withPhase .idle).refreshFree none).1.planFree
                (planningBoundary (firstPlanning order planning)) features)
              ((prep.withPhase .idle).refreshFree none).1 :=
            planFree_inactive_keepsPlanRefs _ _ _ (hInact.symm)
          exact ⟨(hB.2.2.1.trans hPlInact).trans (hB.2.2.2.1.trans hPrepState),
            fun _ => ⟨hH, hB.2.1⟩⟩
        · subst hOrd; subst hPl
          obtain ⟨md, _, hMetaPol⟩ := hB.2.2.2.2.2.2 hNf
          have hPreEq : prePlanControl .learnThenAct state percept =
              ((prep.withPhase .idle).refreshFree none).1 := by
            unfold prePlanControl; dsimp only; rw [hPrep, hPh]
          rw [hPreEq]
          have hGapEq : (prep.withPhase .idle).gap =
              state.control.gap.accumulate percept.reward criterion.rule.gamma := hPrepGap hH hNf
          rw [hGapEq, hAvgIdle] at hMetaPol
          refine ⟨hB.2.2.2.1.trans hPrepState, hB.2.2.2.2.1.trans hPrepAvg, hB.2.2.1, hB.2.1,
            hPrepMeta ▸ hB.2.2.2.2.2.1, ?_⟩
          rw [hMetaPol]
          exact DirectMetaOp.policyStep _ md
      | exploring _ =>
        simp only [hPh] at hSel
        have hB := atBoundary_plan_spec _ _ _ _ _ _ _ _ _ _ _ hSel
        refine ⟨fun hInact => ?_, fun hOrd hNf hPl _ => ?_, fun _ hNone => by
          rw [hNone] at hB; cases hB.1⟩
        · have hPlInact : KeepsPlanRefs
              (((prep.withPhase .idle).refreshFree none).1.planFree
                (planningBoundary (firstPlanning order planning)) features)
              ((prep.withPhase .idle).refreshFree none).1 :=
            planFree_inactive_keepsPlanRefs _ _ _ (hInact.symm)
          exact ⟨(hB.2.2.1.trans hPlInact).trans (hB.2.2.2.1.trans hPrepState),
            fun _ => ⟨hH, hB.2.1⟩⟩
        · subst hOrd; subst hPl
          obtain ⟨md, _, hMetaPol⟩ := hB.2.2.2.2.2.2 hNf
          have hPreEq : prePlanControl .learnThenAct state percept =
              ((prep.withPhase .idle).refreshFree none).1 := by
            unfold prePlanControl; dsimp only; rw [hPrep, hPh]
          rw [hPreEq]
          have hGapEq : (prep.withPhase .idle).gap =
              state.control.gap.accumulate percept.reward criterion.rule.gamma := hPrepGap hH hNf
          rw [hGapEq, hAvgIdle] at hMetaPol
          refine ⟨hB.2.2.2.1.trans hPrepState, hB.2.2.2.2.1.trans hPrepAvg, hB.2.2.1, hB.2.1,
            hPrepMeta ▸ hB.2.2.2.2.2.1, ?_⟩
          rw [hMetaPol]
          exact DirectMetaOp.policyStep _ md
      | option slot act =>
        simp only [hPh] at hSel
        cases hPot : ((prep.withPhase .idle).runtime.lifecycle.consumers.skills.get
            slot).interest.potential (state.advanceClock.frame percept.frame).active
            percept.frame.declared with
        | none => simp [hPot] at hSel
        | some pot =>
          simp only [hPot, bind, Option.bind] at hSel
          cases hDec : ((prep.withPhase .idle).runtime.lifecycle.consumers.skills.get
              slot).decideOption act (state.advanceClock.frame percept.frame).active pot
              percept.frame.achieved (comparisonValue criterion
                ((prep.withPhase .idle).runtime.lifecycle.consumers.metaController.snapshot
                  (count := metaCount) (state.advanceClock.frame percept.frame).active
                  (prep.withPhase .idle).metaRate))
              (prep.withPhase .idle).skillRate with
          | continuing nxt =>
            simp only [hDec, pure, Option.some.injEq, Prod.mk.injEq] at hSel
            dsimp only
            rw [← hSel.1, ← hSel.2]
            have hNoMd :
                (((prep.withPhase .idle).withoutPlanning.stepOption
                  (modelOperations criterion dimension) slot act nxt percept.reward
                  ((prep.withPhase .idle).runtime.lifecycle.consumers.metaController.snapshot
                    (count := metaCount) (state.advanceClock.frame percept.frame).active
                    (prep.withPhase .idle).metaRate).values
                  none false none).2).metaDecision = none := by
              rw [TemporalControl.stepOption_eq]
            refine ⟨fun _ => ⟨(skipMeta_keepsPlanRefs _).trans
                  ((stepOption_keepsPlanRefs _ _ _ _ _ _ _ _ _ _).trans hPrepState),
                fun hMd => (by rw [hNoMd] at hMd; cases hMd)⟩,
              fun _ _ _ hMd => (by rw [hNoMd] at hMd; cases hMd),
              fun _ _ => (skipMeta_keepsPlanRefs _).trans
                ((stepOption_keepsPlanRefs _ _ _ _ _ _ _ _ _ _).trans hPrepState)⟩
          | ending reason =>
            simp only [hDec] at hSel
            cases criterion with
            | differential =>
              have hB := atBoundary_plan_spec _ _ _ _ _ _ _ _ _ _ _ hSel
              refine ⟨fun hInact => ?_, fun hOrd hNf hPl _ => ?_, fun _ hNone => by
                rw [hNone] at hB; cases hB.1⟩
              · let cl : Closing interface.actions config .differential dimension interface.layout
                    (EndingPayload (profile.mode != .frozen)) :=
                  ⟨slot, ⟨act, pot, reason⟩, none⟩
                have hPlInact : KeepsPlanRefs
                    (((prep.withPhase .idle).refreshFree (some cl)).1.planFree
                      (planningBoundary (firstPlanning order planning)) features)
                    ((prep.withPhase .idle).refreshFree (some cl)).1 :=
                  planFree_inactive_keepsPlanRefs _ _ _ (hInact.symm)
                exact ⟨(hB.2.2.1.trans hPlInact).trans (hB.2.2.2.1.trans hPrepState),
                  fun _ => ⟨hH, hB.2.1⟩⟩
              · subst hOrd; subst hPl
                obtain ⟨md, _, hMetaPol⟩ := hB.2.2.2.2.2.2 hNf
                have hPreEq : prePlanControl .learnThenAct state percept =
                    ((prep.withPhase .idle).refreshFree
                      (some ⟨slot, ⟨act, pot, reason⟩, none⟩)).1 := by
                  unfold prePlanControl
                  dsimp only
                  rw [hPrep, hPh]
                  dsimp only
                  rw [hPot]
                  dsimp only
                  rw [hDec]
                  rfl
                rw [hPreEq]
                have hGapEq : (prep.withPhase .idle).gap =
                    state.control.gap.accumulate percept.reward
                      Criterion.differential.rule.gamma :=
                  hPrepGap hH hNf
                rw [hGapEq, hAvgIdle] at hMetaPol
                refine ⟨hB.2.2.2.1.trans hPrepState, hB.2.2.2.2.1.trans hPrepAvg, hB.2.2.1,
                  hB.2.1, hPrepMeta ▸ hB.2.2.2.2.2.1, ?_⟩
                rw [hMetaPol]
                exact DirectMetaOp.policyStep _ md
            | discounted =>
              let cl : Closing interface.actions config .discounted dimension interface.layout
                  (EndingPayload (profile.mode != .frozen)) :=
                ⟨slot, ⟨act, pot, reason⟩, none⟩
              let est := comparisonValue .discounted
                ((prep.withPhase .idle).runtime.lifecycle.consumers.metaController.snapshot
                  (count := metaCount) features (prep.withPhase .idle).metaRate)
              have hCloseRefs := closeOption_keepsPlanRefs (prep.withPhase .idle)
                (modelOperations .discounted dimension) features cl percept.reward est
              have hCloseGap : ((prep.withPhase .idle).closeOption
                  (modelOperations .discounted dimension) features cl percept.reward est).1.gap =
                  (prep.withPhase .idle).gap := by
                rw [TemporalControl.closeOption_eq]; rfl
              have hCloseAvg : ((prep.withPhase .idle).closeOption
                  (modelOperations .discounted dimension) features cl percept.reward
                  est).1.average.rate = (prep.withPhase .idle).average.rate := by
                rw [TemporalControl.closeOption_eq]; rfl
              have hCloseMeta : ((prep.withPhase .idle).closeOption
                  (modelOperations .discounted dimension) features cl percept.reward
                  est).1.runtime.lifecycle.consumers.metaController =
                  (prep.withPhase .idle).runtime.lifecycle.consumers.metaController := by
                rw [TemporalControl.closeOption_eq]; rfl
              have hB := atBoundary_plan_spec _ _ _ _ _ _ _ _ _ _ _ hSel
              refine ⟨fun hInact => ?_, fun hOrd hNf hPl _ => ?_, fun _ hNone => by
                rw [hNone] at hB; cases hB.1⟩
              · have hPlInact : KeepsPlanRefs
                    ((((prep.withPhase .idle).closeOption (modelOperations .discounted dimension)
                      features cl percept.reward est).1.refreshFree none).1.planFree
                      (planningBoundary (firstPlanning order planning)) features)
                    (((prep.withPhase .idle).closeOption (modelOperations .discounted dimension)
                      features cl percept.reward est).1.refreshFree none).1 :=
                  planFree_inactive_keepsPlanRefs _ _ _ (hInact.symm)
                exact ⟨(hB.2.2.1.trans hPlInact).trans
                    (hB.2.2.2.1.trans (hCloseRefs.trans hPrepState)),
                  fun _ => ⟨hH, hB.2.1⟩⟩
              · subst hOrd; subst hPl
                obtain ⟨md, _, hMetaPol⟩ := hB.2.2.2.2.2.2 hNf
                have hPreEq : prePlanControl .learnThenAct state percept =
                    (((prep.withPhase .idle).closeOption (modelOperations .discounted dimension)
                      features cl percept.reward est).1.refreshFree none).1 := by
                  unfold prePlanControl
                  dsimp only
                  rw [hPrep, hPh]
                  dsimp only
                  rw [hPot]
                  dsimp only
                  rw [hDec]
                  rfl
                rw [hPreEq]
                have hGapEq : ((prep.withPhase .idle).closeOption
                    (modelOperations .discounted dimension) features cl percept.reward est).1.gap =
                    state.control.gap.accumulate percept.reward Criterion.discounted.rule.gamma :=
                  hCloseGap.trans (hPrepGap hH hNf)
                rw [hGapEq, hCloseAvg, hAvgIdle] at hMetaPol
                refine ⟨hB.2.2.2.1.trans (hCloseRefs.trans hPrepState),
                  hB.2.2.2.2.1.trans (hCloseAvg.trans hPrepAvg), hB.2.2.1, hB.2.1,
                  (hCloseMeta.trans hPrepMeta) ▸ hB.2.2.2.2.2.1, ?_⟩
                rw [hMetaPol]
                exact DirectMetaOp.policyStep _ md

private theorem learned_meta_of_no_takeover (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface)
    (notCont : (state.choose order percept).decision.source ≠ .explorationContinuation) :
    (state.choose order percept).learned.control.runtime.lifecycle.consumers.metaController =
      (postDeferredControl order state percept).runtime.lifecycle.consumers.metaController := by
  obtain ⟨hLearned, _⟩ := learned_spanned_keepsStepCore order state percept
  rw [hLearned, TemporalControl.finish_eq]
  dsimp only
  have hTake : (postDeferredControl order state percept).takeoverValue
      (state.advanceClock.frame percept.frame).active percept.frame.declared
      percept.frame.achieved (state.choose order percept).decision = none := by
    unfold TemporalControl.takeoverValue
    have hBeq :
        ((state.choose order percept).decision.source == .explorationContinuation) = false :=
      Bool.eq_false_iff.mpr fun h => notCont (beq_iff_eq.mp h)
    simp [hBeq]
  have hFolMeta : ((postDeferredControl order state percept).followOptions
      (modelOperations criterion dimension) (state.advanceClock.frame percept.frame).active
      percept.frame.declared percept.reward percept.frame.achieved
      (state.choose order percept).decision).runtime.lifecycle.consumers.metaController =
      (postDeferredControl order state percept).runtime.lifecycle.consumers.metaController := by
    rw [TemporalControl.followOptions_eq]
    split <;> rfl
  rw [hTake]
  exact hFolMeta

theorem actOrdered_plan_exact (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    PlanStepCoupled order state percept := by
  have hIff := executedStepEvents_plan_iff order state percept
  have hLen := executedPlanEvents_length_eq order state percept
  have hFinRefs := learn_retire_planRefs order state percept
  refine ⟨hIff, fun hRep => ?_, fun hNoRep => ?_⟩
  · obtain ⟨hNf, hH, hPl, hMd⟩ := hIff.mp hRep
    have hMdCh : (state.choose order percept).decision.metaDecision.isSome = true := hMd
    have hLenEq : (executedPlanEvents order state percept).length =
        planningFrames * planningSlots.length := by
      rw [hLen]
      have cond : (profile.mode != .frozen && profile.usesHierarchy && planning == .expectation &&
          (state.actOrdered order percept).2.metaDecision.isSome) = true := by
        simp [hNf, hH, hPl, hMd]
      simp [cond]
    cases order with
    | learnThenAct =>
      obtain ⟨_, hLta, _⟩ :=
        select_plan_refs_and_prePlan state .learnThenAct (by decide) percept
      obtain ⟨hPreRefs, hPreAvg, hChRefs, hNotCont, hMetaRef, hMetaOp⟩ := hLta rfl hNf hPl hMdCh
      have hEx := planFree_expectation_exact (prePlanControl .learnThenAct state percept)
        (state.advanceClock.frame percept.frame).active hNf
      have hMidEq : postDeferredControl .learnThenAct state percept =
          (state.choose .learnThenAct percept).control := by
        simp [postDeferredControl, TemporalControl.deferred]
      have hLearnedMeta := learned_meta_of_no_takeover .learnThenAct state percept hNotCont
      rw [hMidEq] at hLearnedMeta hFinRefs
      refine ⟨hLenEq, congrArg RecentFeatures.selected hPreRefs.2, hPreAvg, ?_, hEx.2.2.2, ?_, ?_,
        hMetaRef, ?_⟩
      · rw [← congrArg RecentFeatures.selected hPreRefs.2, ← hPreAvg]
        exact hEx.1
      · rw [hFinRefs.1, hChRefs.1, hEx.2.1, hPreRefs.1]
      · rw [hFinRefs.2, congrArg RecentFeatures.cursor hChRefs.2, hEx.2.2.1,
          congrArg RecentFeatures.cursor hPreRefs.2]
      · rw [hLearnedMeta]
        exact hMetaOp
    | planAfterAct =>
      obtain ⟨hSel, _, _, hFeat, _, _⟩ :=
        state.choose_selected .planAfterAct (by decide) percept
      obtain ⟨hPaa, _, _⟩ :=
        select_plan_refs_and_prePlan state .planAfterAct (by decide) percept
      obtain ⟨hPreRefs, hHierCont⟩ := hPaa (Or.inl rfl)
      change KeepsPlanRefs (prePlanControl .planAfterAct state percept) state.control at hPreRefs
      have hPreCore := select_keepsStepCore _ _ _ _ _ _ _ _ _ hSel
      have hPreAvg : (prePlanControl .planAfterAct state percept).average.rate =
          state.control.average.rate := congrArg AverageRewardTracker.rate hPreCore.2.2.2.1
      have hEx := planFree_expectation_exact (prePlanControl .planAfterAct state percept)
        (state.advanceClock.frame percept.frame).active hNf
      have hMidEq : postDeferredControl .planAfterAct state percept =
          (prePlanControl .planAfterAct state percept).planFree (planningBoundary .expectation)
            (state.advanceClock.frame percept.frame).active := by
        simp [postDeferredControl, prePlanControl, hFeat, hPl, TemporalControl.deferred,
          TemporalControl.planAfter, hMdCh]
      have hLearnedMeta := learned_meta_of_no_takeover .planAfterAct state percept
        (hHierCont hMdCh).2
      rw [hMidEq] at hLearnedMeta hFinRefs
      refine ⟨hLenEq, congrArg RecentFeatures.selected hPreRefs.2, hPreAvg, ?_, hEx.2.2.2, ?_, ?_,
        hMidEq, hLearnedMeta⟩
      · rw [← congrArg RecentFeatures.selected hPreRefs.2, ← hPreAvg]
        exact hEx.1
      · rw [hFinRefs.1, hEx.2.1, hPreRefs.1]
      · rw [hFinRefs.2, hEx.2.2.1, congrArg RecentFeatures.cursor hPreRefs.2]
    | actThenLearn =>
      obtain ⟨hDraw, _, hPerc, hFeat, _⟩ := state.choose_drawn percept
      obtain ⟨hDrawRefs, hHierCont⟩ := drawFirst_keepsPlanRefs_none _ _ _ _ _ _ _ _ hDraw
      have hSetRefs := settle_keepsPlanRefs (state.choose .actThenLearn percept).control
        (state.choose .actThenLearn percept).owed (modelOperations criterion dimension)
        (state.advanceClock.frame percept.frame).active percept.reward percept.frame.achieved
      have hPreRefs : KeepsPlanRefs (prePlanControl .actThenLearn state percept) state.control :=
        hSetRefs.trans hDrawRefs
      have hPreCore : KeepsStepCore (prePlanControl .actThenLearn state percept)
          state.advanceClock.control :=
        (settle_keepsStepCore _ _ _ _ _ _).trans (drawFirst_keepsStepCore _ _ _ _ _ _ _ _ _ hDraw)
      have hPreAvg : (prePlanControl .actThenLearn state percept).average.rate =
          state.control.average.rate := congrArg AverageRewardTracker.rate hPreCore.2.2.2.1
      have hEx := planFree_expectation_exact (prePlanControl .actThenLearn state percept)
        (state.advanceClock.frame percept.frame).active hNf
      have hMidEq : postDeferredControl .actThenLearn state percept =
          (prePlanControl .actThenLearn state percept).planFree (planningBoundary .expectation)
            (state.advanceClock.frame percept.frame).active := by
        simp [postDeferredControl, prePlanControl, hPerc, hFeat, hPl, TemporalControl.deferred,
          TemporalControl.planAfter, hMdCh]
      have hLearnedMeta := learned_meta_of_no_takeover .actThenLearn state percept
        (hHierCont hMdCh).2
      rw [hMidEq] at hLearnedMeta hFinRefs
      refine ⟨hLenEq, congrArg RecentFeatures.selected hPreRefs.2, hPreAvg, ?_, hEx.2.2.2, ?_, ?_,
        hMidEq, hLearnedMeta⟩
      · rw [← congrArg RecentFeatures.selected hPreRefs.2, ← hPreAvg]
        exact hEx.1
      · rw [hFinRefs.1, hEx.2.1, hPreRefs.1]
      · rw [hFinRefs.2, hEx.2.2.1, congrArg RecentFeatures.cursor hPreRefs.2]
  · have hLenZero : (executedPlanEvents order state percept).length = 0 := by
      rw [hLen]
      split
      · rename_i cond
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at cond
        exact absurd (hIff.mpr ⟨cond.1.1.1, cond.1.1.2, cond.1.2, cond.2⟩) hNoRep
      · rfl
    have hMidRefs : KeepsPlanRefs (postDeferredControl order state percept) state.control := by
      have hNotAll :
          profile.mode = .frozen ∨ profile.usesHierarchy = false ∨ planning = .none ∨
          (state.choose order percept).decision.metaDecision = none := by
        by_cases hF : profile.mode = .frozen
        · exact Or.inl hF
        · by_cases hH : profile.usesHierarchy = true
          · by_cases hPl : planning = .expectation
            · by_cases hMd : (state.choose order percept).decision.metaDecision.isSome = true
              · exact absurd (hIff.mpr ⟨hF, hH, hPl, hMd⟩) hNoRep
              · exact Or.inr (Or.inr (Or.inr (Option.not_isSome_iff_eq_none.mp hMd)))
            · exact Or.inr (Or.inr (Or.inl (by cases planning <;> simp_all)))
          · exact Or.inr (Or.inl (Bool.eq_false_iff.mpr hH))
      cases order with
      | learnThenAct =>
        obtain ⟨hInact, _, hNone⟩ :=
          select_plan_refs_and_prePlan state .learnThenAct (by decide) percept
        have hMidEq : postDeferredControl .learnThenAct state percept =
            (state.choose .learnThenAct percept).control := by
          simp [postDeferredControl, TemporalControl.deferred]
        rw [hMidEq]
        rcases hNotAll with hF | hNoH | hPl | hMd
        · exact (hInact (Or.inr hF)).1
        · have hMdNone : (state.choose .learnThenAct percept).decision.metaDecision = none :=
            (select_primitive_preserves_hierarchy state .learnThenAct (by decide) percept hNoH).2.2
          exact hNone rfl hMdNone
        · exact (hInact (Or.inl (by simp [firstPlanning, hPl]))).1
        · exact hNone rfl hMd
      | planAfterAct =>
        obtain ⟨hPaa, _, _⟩ :=
        select_plan_refs_and_prePlan state .planAfterAct (by decide) percept
        obtain ⟨_, _, _, hFeat, _, _⟩ := state.choose_selected .planAfterAct (by decide) percept
        obtain ⟨hPreRefs, hHierCont⟩ := hPaa (Or.inl rfl)
        simp only [postDeferredControl, hFeat, TemporalControl.deferred,
          TemporalControl.planAfter]
        split
        · rename_i hMd
          have hH : profile.usesHierarchy = true := (hHierCont hMd).1
          have hPlOrF : profile.mode = .frozen ∨ planning = .none := by
            rcases hNotAll with hF | hNoH | hPl | hNone
            · exact Or.inl hF
            · rw [hNoH] at hH; cases hH
            · exact Or.inr hPl
            · rw [hNone] at hMd; cases hMd
          exact (planFree_inactive_keepsPlanRefs _ _ _ hPlOrF).trans hPreRefs
        · exact hPreRefs
      | actThenLearn =>
        obtain ⟨hDraw, _, hPerc, hFeat, _⟩ := state.choose_drawn percept
        obtain ⟨hDrawRefs, hHierCont⟩ := drawFirst_keepsPlanRefs_none _ _ _ _ _ _ _ _ hDraw
        have hSetRefs := settle_keepsPlanRefs (state.choose .actThenLearn percept).control
          (state.choose .actThenLearn percept).owed (modelOperations criterion dimension)
          (state.advanceClock.frame percept.frame).active percept.reward percept.frame.achieved
        have hPreRefs := hSetRefs.trans hDrawRefs
        simp only [postDeferredControl, hPerc, hFeat, TemporalControl.deferred,
          TemporalControl.planAfter]
        split
        · rename_i hMd
          have hH : profile.usesHierarchy = true := (hHierCont hMd).1
          have hPlOrF : profile.mode = .frozen ∨ planning = .none := by
            rcases hNotAll with hF | hNoH | hPl | hNone
            · exact Or.inl hF
            · rw [hNoH] at hH; cases hH
            · exact Or.inr hPl
            · rw [hNone] at hMd; cases hMd
          exact (planFree_inactive_keepsPlanRefs _ _ _ hPlOrF).trans hPreRefs
        · exact hPreRefs
    exact ⟨hLenZero, hFinRefs.1.trans hMidRefs.1,
      hFinRefs.2.trans (congrArg RecentFeatures.cursor hMidRefs.2)⟩

theorem actOrdered_frozen_no_learn_or_plan (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) (r : Rat) (frozen : profile.mode = .frozen) :
    (∀ d, OneStream.Update.learn d ∉ executedUpdates order state (percept, r)) ∧
      OneStream.Update.plan ∉ executedUpdates order state (percept, r) ∧
      OneStream.Update.reset ∉ executedUpdates order state (percept, r) ∧
      (state.actOrdered order percept).1 = (state.choose order percept).learned ∧
      (state.actOrdered order percept).1.control.runtime.lifecycle.consumers.control =
        state.control.runtime.lifecycle.consumers.control ∧
      (state.actOrdered order percept).1.control.runtime.lifecycle.consumers.demons =
        state.control.runtime.lifecycle.consumers.demons ∧
      (state.actOrdered order percept).1.control.runtime.references.planningSteps =
        state.control.runtime.references.planningSteps ∧
      (state.actOrdered order percept).1.control.runtime.references.recent.cursor =
        state.control.runtime.references.recent.cursor := by
  have hNoLearn : ∀ d, OneStream.Update.learn d ∉ executedUpdates order state (percept, r) := by
    intro d hd
    obtain ⟨site, source, held⟩ := (direct_mem_toUpdate_iff _).mp ⟨d, hd⟩
    exact executedStepEvents_frozen_no_direct order state percept frozen site source held
  have hNoPlanEv : ¬ (∃ site origin,
      ConsumptionEvent.modelPlan site origin ∈ executedStepEvents order state percept) := by
    intro h
    exact ((executedStepEvents_plan_iff order state percept).mp h).1 frozen
  have hNoPlan : OneStream.Update.plan ∉ executedUpdates order state (percept, r) := fun h =>
    hNoPlanEv ((plan_mem_toUpdate_iff _).mp h)
  have hNoReset : OneStream.Update.reset ∉ executedUpdates order state (percept, r) :=
    (reset_not_mem_toUpdate_iff _).mpr (executedStepEvents_no_reset order state percept)
  have hPlan := actOrdered_plan_exact order state percept
  have hTurn := actOrdered_localized_turnover order state percept
  have hFinEq : (state.actOrdered order percept).1 = (state.choose order percept).learned :=
    hTurn.1.2.1 frozen
  have hNoCtrl : ConsumptionEvent.direct .control .arriving ∉
      executedStepEvents order state percept :=
    executedStepEvents_frozen_no_direct order state percept frozen .control .arriving
  have hCtrlEq := (actOrdered_control_coupled order state percept).1 hNoCtrl
  obtain ⟨hLearned, hCore⟩ := learned_spanned_keepsStepCore order state percept
  have hDemEq : (state.choose order percept).learned.control.runtime.lifecycle.consumers.demons =
      state.control.runtime.lifecycle.consumers.demons := by
    rw [hLearned, TemporalControl.finish_eq]
    dsimp only [TemporalControl.predictionView, TemporalControl.recordEpisodes,
      PredictionControl.advanceWith]
    simp only [frozen, beq_self_eq_true, ↓reduceIte, hCore.2.1]
    exact congrArg Ensemble.demons (Lifecycle.advance_consumers _)
  refine ⟨hNoLearn, hNoPlan, hNoReset, hFinEq, hFinEq ▸ hCtrlEq, hFinEq ▸ hDemEq,
    (hPlan.2.2 hNoPlanEv).2.1, (hPlan.2.2 hNoPlanEv).2.2⟩

structure DisciplineStepCoupled (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) : Prop where
  control : ControlStepCoupled order state percept
  demons : DemonStepCoupled order state percept
  nonfrozenLearns : profile.mode ≠ .frozen →
    ∃ site, ConsumptionEvent.direct site .arriving ∈ executedStepEvents order state percept
  frozenSilent : profile.mode = .frozen →
    (∀ site source,
        ConsumptionEvent.direct site source ∉ executedStepEvents order state percept) ∧
      (∀ site origin,
        ConsumptionEvent.modelPlan site origin ∉ executedStepEvents order state percept)
  planning : PlanStepCoupled order state percept
  turnover : LocalizedTurnoverStep order state percept
  noResetReported : ∀ r, OneStream.Update.reset ∉ executedUpdates order state (percept, r)
  onArrival : OnArrival (executedStepEvents order state percept)
  onceOnly : OnceOnlyNoReplay (executedStepEvents order state percept)
  eventBound :
    (executedStepEvents order state percept).length ≤
      executedEventBound interface.layout.length

theorem actOrdered_discipline_coupled (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    DisciplineStepCoupled order state percept where
  control := actOrdered_control_coupled order state percept
  demons := actOrdered_demon_coupled order state percept
  nonfrozenLearns active :=
    executedStepEvents_nonfrozen_learns order state percept active (interface_layout_pos interface)
  frozenSilent frozen :=
    ⟨executedStepEvents_frozen_no_direct order state percept frozen,
     fun site origin held =>
       ((executedStepEvents_plan_iff order state percept).mp ⟨site, origin, held⟩).1 frozen⟩
  planning := actOrdered_plan_exact order state percept
  turnover := actOrdered_localized_turnover order state percept
  noResetReported _ :=
    (reset_not_mem_toUpdate_iff _).mpr (executedStepEvents_no_reset order state percept)
  onArrival := executedStepEvents_onArrival order state percept
  onceOnly := executedStepEvents_onceOnlyNoReplay order state percept
  eventBound := executedStepEvents_length_le order state percept

theorem actOrdered_discipline_and_onceOnly (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    DisciplineStepCoupled order state percept ∧ StepCoupled order state percept :=
  ⟨actOrdered_discipline_coupled order state percept,
   actOrdered_step_coupled order state percept⟩

theorem reached_discipline_and_onceOnly (construction : AgentConstruction)
    (state : Agent Grid.interface construction.profile construction.config construction.criterion
      construction.dimension construction.planning)
    (_ : construction.Reached state) (percept : Percept Grid.interface) :
    DisciplineStepCoupled construction.order state percept ∧
      StepCoupled construction.order state percept :=
  actOrdered_discipline_and_onceOnly construction.order state percept

theorem coldReached_discipline_and_onceOnly (construction : AgentConstruction)
    (state : Agent Grid.interface construction.profile construction.config construction.criterion
      construction.dimension construction.planning)
    (_ : ColdReached construction state) (percept : Percept Grid.interface) :
    DisciplineStepCoupled construction.order state percept ∧
      StepCoupled construction.order state percept :=
  actOrdered_discipline_and_onceOnly construction.order state percept

end ExactPlanning

section QuotientMemory

variable {interface : Interface} {profile : FeatureProfile} {config : Features.Config}
  {criterion : Criterion} {dimension : Dimension} {planning : PlanningSelection}

private theorem boundaryPhase1Split_relabel
    (s : TemporalControl interface profile config criterion dimension)
    (lifetime : Lifetime.Stats interface.layout)
    (plan : PlanBoundary interface.actions config criterion dimension interface.layout)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials)
    (closing : Option (Closing interface.actions config criterion dimension interface.layout
      (EndingPayload (profile.mode != .frozen))))
    (preClosedSlot : Option (Fin Acorn.FeatureConstants.skillCount))
    (slot : Fin Acorn.FeatureConstants.skillCount) :
    boundaryPhase1Split (relabel s lifetime) plan features declared closing preClosedSlot slot =
      boundaryPhase1Split s plan features declared closing preClosedSlot slot := by
  unfold boundaryPhase1Split
  simp only [refreshFree_relabel, planFree_relabel, drawMeta_relabel, relabel_runtime]

private theorem selectPhase1EndingSplit_relabel
    (s : TemporalControl interface profile config criterion dimension)
    (lifetime : Lifetime.Stats interface.layout) (models : OptionModelOps criterion dimension)
    (plan : PlanBoundary interface.actions config criterion dimension interface.layout)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials)
    (reward est : Binary32)
    (closing : Closing interface.actions config criterion dimension interface.layout
      (EndingPayload (profile.mode != .frozen)))
    (slot : Fin Acorn.FeatureConstants.skillCount) :
    selectPhase1EndingSplit (relabel s lifetime) models plan features declared reward est closing
        slot =
      selectPhase1EndingSplit s models plan features declared reward est closing slot := by
  cases criterion with
  | differential =>
    exact boundaryPhase1Split_relabel s lifetime plan features declared (some closing) none slot
  | discounted =>
    unfold selectPhase1EndingSplit
    simp only [closeOption_relabel]
    exact boundaryPhase1Split_relabel _ lifetime plan features declared none
      (some closing.slot) slot

private theorem selectPhase1Split_relabel
    (s : TemporalControl interface profile config criterion dimension)
    (lifetime : Lifetime.Stats interface.layout) (models : OptionModelOps criterion dimension)
    (plan : PlanBoundary interface.actions config criterion dimension interface.layout)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials)
    (reward : Binary32) (goal : Bool) (slot : Fin Acorn.FeatureConstants.skillCount) :
    selectPhase1Split (relabel s lifetime) models plan features declared reward goal slot =
      selectPhase1Split s models plan features declared reward goal slot := by
  unfold selectPhase1Split
  split
  · rfl
  · simp only [prepare_relabel, serve_relabel]
    cases (s.prepareSelection models features reward).serve features with
    | some _ => rfl
    | none =>
      simp only [Option.map_none, withPhase_relabel, relabel_runtime]
      cases (s.prepareSelection models features reward).runtime.references.phase with
      | idle => exact boundaryPhase1Split_relabel _ lifetime plan features declared none none slot
      | exploring _ =>
        exact boundaryPhase1Split_relabel _ lifetime plan features declared none none slot
      | option optSlot act =>
        dsimp only [relabel_runtime, relabel_metaRate, relabel_skillRate]
        cases ((s.prepareSelection models features reward).withPhase
            .idle).runtime.lifecycle.consumers.skills.get optSlot |>.interest.potential features
            declared with
        | none => rfl
        | some pot =>
          dsimp only
          cases ((s.prepareSelection models features reward).withPhase
              .idle).runtime.lifecycle.consumers.skills.get optSlot |>.decideOption act features
              pot goal _ _ with
          | continuing _ => rfl
          | ending reason =>
            exact selectPhase1EndingSplit_relabel _ lifetime models plan features declared reward _
              _ slot

private theorem drawPhase1Split_relabel
    (s : TemporalControl interface profile config criterion dimension)
    (lifetime : Lifetime.Stats interface.layout) (models : OptionModelOps criterion dimension)
    (plan : PlanBoundary interface.actions config criterion dimension interface.layout)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials) (goal : Bool)
    (slot : Fin Acorn.FeatureConstants.skillCount) :
    drawPhase1Split (relabel s lifetime) models plan features declared goal slot =
      drawPhase1Split s models plan features declared goal slot := by
  unfold drawPhase1Split
  split
  · rfl
  · simp only [prepareDraw_relabel, serveDraw_relabel]
    cases (s.prepareDraw models features).serveDraw features with
    | some _ => rfl
    | none =>
      simp only [Option.map_none, withPhase_relabel, relabel_runtime]
      cases (s.prepareDraw models features).runtime.references.phase with
      | idle => exact boundaryPhase1Split_relabel _ lifetime plan features declared none none slot
      | exploring _ =>
        exact boundaryPhase1Split_relabel _ lifetime plan features declared none none slot
      | option optSlot act =>
        dsimp only [relabel_runtime, relabel_metaRate, relabel_skillRate]
        cases ((s.prepareDraw models features).withPhase
            .idle).runtime.lifecycle.consumers.skills.get optSlot |>.interest.potential features
            declared with
        | none => rfl
        | some pot =>
          dsimp only
          cases ((s.prepareDraw models features).withPhase
              .idle).runtime.lifecycle.consumers.skills.get optSlot |>.decideOption act features
              pot goal _ _ with
          | continuing _ => rfl
          | ending reason =>
            exact boundaryPhase1Split_relabel _ lifetime plan features declared _ none slot

private theorem postDeferredControl_relabel (order : StepOrder)
    (first second : Agent interface profile config criterion dimension planning)
    (same : CurrentAccounting.learners first.control = CurrentAccounting.learners second.control)
    (percept : Percept interface) :
    postDeferredControl order second percept =
      relabel (postDeferredControl order first percept) second.advanceClock.control.lifetime := by
  have advanced := advance_learners first second same
  have encoded := frame_learners first.advanceClock second.advanceClock advanced percept.frame
  have relabeled : second.advanceClock.control =
      relabel first.advanceClock.control second.advanceClock.control.lifetime :=
    relabel_of_learners _ _ advanced
  unfold postDeferredControl
  cases order with
  | learnThenAct =>
    obtain ⟨leftSel, _, leftPerc, leftFeat, _, leftOwed⟩ :=
      first.choose_selected .learnThenAct (by decide) percept
    obtain ⟨rightSel, _, rightPerc, rightFeat, _, rightOwed⟩ :=
      second.choose_selected .learnThenAct (by decide) percept
    unfold TemporalControl.select at leftSel rightSel
    have moved := select_relabel first.advanceClock.control second.advanceClock.control.lifetime
      (modelOperations criterion dimension)
      (planningBoundary (firstPlanning .learnThenAct planning))
      (first.advanceClock.frame percept.frame).active percept.frame.declared percept.reward
      percept.frame.achieved
    have rightSel' : (relabel first.advanceClock.control
        second.advanceClock.control.lifetime).selectWithOperations
        (modelOperations criterion dimension)
        (planningBoundary (firstPlanning .learnThenAct planning))
        (first.advanceClock.frame percept.frame).active percept.frame.declared percept.reward
        percept.frame.achieved = some ((second.choose .learnThenAct percept).control,
          (second.choose .learnThenAct percept).decision) := by
      rw [← relabeled, encoded.1]; exact rightSel
    rw [leftSel, rightSel', Option.map_some, Option.some.injEq] at moved
    have hCtrl := congrArg Prod.fst moved
    have hDec := congrArg Prod.snd moved
    dsimp only [relabelResult] at hCtrl hDec
    dsimp only
    rw [leftPerc, rightPerc, leftFeat, rightFeat, leftOwed, rightOwed, ← encoded.1, ← hDec,
      hCtrl]
    exact deferred_relabel _ _ _ _ _ _ _ _ _
  | planAfterAct =>
    obtain ⟨leftSel, _, leftPerc, leftFeat, _, leftOwed⟩ :=
      first.choose_selected .planAfterAct (by decide) percept
    obtain ⟨rightSel, _, rightPerc, rightFeat, _, rightOwed⟩ :=
      second.choose_selected .planAfterAct (by decide) percept
    unfold TemporalControl.select at leftSel rightSel
    have moved := select_relabel first.advanceClock.control second.advanceClock.control.lifetime
      (modelOperations criterion dimension)
      (planningBoundary (firstPlanning .planAfterAct planning))
      (first.advanceClock.frame percept.frame).active percept.frame.declared percept.reward
      percept.frame.achieved
    have rightSel' : (relabel first.advanceClock.control
        second.advanceClock.control.lifetime).selectWithOperations
        (modelOperations criterion dimension)
        (planningBoundary (firstPlanning .planAfterAct planning))
        (first.advanceClock.frame percept.frame).active percept.frame.declared percept.reward
        percept.frame.achieved = some ((second.choose .planAfterAct percept).control,
          (second.choose .planAfterAct percept).decision) := by
      rw [← relabeled, encoded.1]; exact rightSel
    rw [leftSel, rightSel', Option.map_some, Option.some.injEq] at moved
    have hCtrl := congrArg Prod.fst moved
    have hDec := congrArg Prod.snd moved
    dsimp only [relabelResult] at hCtrl hDec
    dsimp only
    rw [leftPerc, rightPerc, leftFeat, rightFeat, leftOwed, rightOwed, ← encoded.1, ← hDec,
      hCtrl]
    exact deferred_relabel _ _ _ _ _ _ _ _ _
  | actThenLearn =>
    obtain ⟨leftDraw, _, leftPerc, leftFeat, _⟩ := first.choose_drawn percept
    obtain ⟨rightDraw, _, rightPerc, rightFeat, _⟩ := second.choose_drawn percept
    have moved := drawFirst_relabel first.advanceClock.control second.advanceClock.control.lifetime
      (modelOperations criterion dimension) (planningBoundary .none)
      (first.advanceClock.frame percept.frame).active percept.frame.declared percept.frame.achieved
    rw [leftDraw, ← relabeled, encoded.1, rightDraw, Option.map_some, Option.some.injEq] at moved
    have hCtrl := congrArg Prod.fst moved
    have hRest := congrArg Prod.snd moved
    have hOwed := congrArg Prod.fst hRest
    have hDec := congrArg Prod.snd hRest
    dsimp only at hCtrl hOwed hDec
    dsimp only
    rw [leftPerc, rightPerc, leftFeat, rightFeat, ← encoded.1, ← hOwed, ← hDec, hCtrl]
    exact deferred_relabel _ _ _ _ _ _ _ _ _

theorem executedStepEvents_of_sameLearners (order : StepOrder)
    (first second : Agent interface profile config criterion dimension planning)
    (same : CurrentAccounting.learners first.control = CurrentAccounting.learners second.control)
    (percept : Percept interface) :
    executedStepEvents order first percept = executedStepEvents order second percept := by
  have advanced := advance_learners first second same
  have encoded := frame_learners first.advanceClock second.advanceClock advanced percept.frame
  have relabeled : second.advanceClock.control =
      relabel first.advanceClock.control second.advanceClock.control.lifetime :=
    relabel_of_learners _ _ advanced
  have hDec : (first.choose order percept).decision = (second.choose order percept).decision :=
    (actOrdered_learners first second same order percept).1
  have hPhase1 : ∀ slot,
      phase1SkillSplit order first percept slot = phase1SkillSplit order second percept slot := by
    intro slot
    unfold phase1SkillSplit
    rw [← encoded.1, relabeled]
    cases order with
    | learnThenAct => exact (selectPhase1Split_relabel _ _ _ _ _ _ _ _ slot).symm
    | planAfterAct => exact (selectPhase1Split_relabel _ _ _ _ _ _ _ _ slot).symm
    | actThenLearn => exact (drawPhase1Split_relabel _ _ _ _ _ _ _ slot).symm
  have hPost := postDeferredControl_relabel order first second same percept
  have hPhase2 : ∀ slot,
      phase2SkillFlags (postDeferredControl order first percept)
          (first.advanceClock.frame percept.frame).active percept.frame.declared slot =
        phase2SkillFlags (postDeferredControl order second percept)
          (second.advanceClock.frame percept.frame).active percept.frame.declared slot := by
    intro slot
    rw [← encoded.1, hPost]
    rfl
  have hSlot : ∀ slot,
      skillSlotEvents order first percept slot = skillSlotEvents order second percept slot := by
    intro slot
    unfold skillSlotEvents
    rw [hPhase1 slot, hPhase2 slot]
  have hSkill : skillDirectEvents order first percept = skillDirectEvents order second percept := by
    unfold skillDirectEvents
    exact congrArg (List.flatMap · _) (funext hSlot)
  have hCtrlFires : controlDirectFires order first percept =
      controlDirectFires order second percept := by
    unfold controlDirectFires
    rw [hDec]
  have hMetaFires : metaDirectFires order first percept =
      metaDirectFires order second percept := by
    unfold metaDirectFires
    rw [hDec]
  have hPlanFires : metaPlanFires order first percept = metaPlanFires order second percept := by
    unfold metaPlanFires
    rw [hDec]
  unfold executedStepEvents executedDirectEvents hierDirectEvents executedPlanEvents
  rw [hCtrlFires, hMetaFires, hSkill, hPlanFires]

theorem executedUpdates_of_sameLearners (order : StepOrder)
    (first second : Agent interface profile config criterion dimension planning)
    (same : CurrentAccounting.learners first.control = CurrentAccounting.learners second.control)
    (input : Percept interface × Rat) :
    executedUpdates order first input = executedUpdates order second input := by
  unfold executedUpdates
  rw [executedStepEvents_of_sameLearners order first second same input.1]

def hostQuotientPerceptEvents (construction : AgentConstruction) :
    CurrentMemoryFinite.Memory construction → Percept Grid.interface →
    List (ConsumptionEvent (ExecutedSite Grid.interface.layout.length)) :=
  Quotient.lift
    (fun state percept => executedStepEvents construction.order state.agent percept)
    (fun first second same => funext fun percept =>
      executedStepEvents_of_sameLearners construction.order first.agent second.agent same percept)

def hostQuotientPerceptUpdates (construction : AgentConstruction)
    (memory : CurrentMemoryFinite.Memory construction) (input : Percept Grid.interface × Rat) :
    List OneStream.Update :=
  (hostQuotientPerceptEvents construction memory input.1).map ConsumptionEvent.toUpdate

def hostQuotientStepEvents (construction : AgentConstruction)
    (memory : CurrentMemoryFinite.Memory construction)
    (input : Host.Observation × Host.RawStepResult) :
    List (ConsumptionEvent (ExecutedSite Grid.interface.layout.length)) :=
  hostQuotientPerceptEvents construction memory
    (Grid.percept construction.profile.taskMode input.1 input.2.reward input.2.events.done)

def hostQuotientUpdates (construction : AgentConstruction)
    (memory : CurrentMemoryFinite.Memory construction)
    (input : (Host.Observation × Host.RawStepResult) × Rat) :
    List OneStream.Update :=
  hostQuotientPerceptUpdates construction memory
    (Grid.percept construction.profile.taskMode input.1.1 input.1.2.reward input.1.2.events.done,
      input.2)

def sameAgentLearners (interface : Interface) (profile : FeatureProfile)
    (config : Features.Config) (criterion : Criterion) (dimension : Dimension)
    (planning : PlanningSelection) :
    Setoid (Agent interface profile config criterion dimension planning) where
  r first second :=
    CurrentAccounting.learners first.control = CurrentAccounting.learners second.control
  iseqv := ⟨fun _ => rfl, fun same => same.symm, fun h1 h2 => h1.trans h2⟩

abbrev KernelQuotientMemory (interface : Interface) (profile : FeatureProfile)
    (config : Features.Config) (criterion : Criterion) (dimension : Dimension)
    (planning : PlanningSelection) : Type :=
  Quotient (sameAgentLearners interface profile config criterion dimension planning)

def kernelQuotientAct (order : StepOrder)
    (memory : KernelQuotientMemory interface profile config criterion dimension planning)
    (percept : Percept interface) :
    Kernel.Act interface ×
      KernelQuotientMemory interface profile config criterion dimension planning :=
  Quotient.liftOn memory
    (fun agent =>
      ((agent.actOrdered order percept).2.action,
        Quotient.mk (sameAgentLearners interface profile config criterion dimension planning)
          (agent.actOrdered order percept).1))
    (fun first second same => by
      have kept := CurrentAccounting.actOrdered_learners first second same order percept
      exact Prod.ext (congrArg TemporalDecision.action kept.1) (Quotient.sound kept.2))

def kernelQuotientAgent (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning) :
    Kernel.Agent interface where
  Memory := KernelQuotientMemory interface profile config criterion dimension planning
  initial := Quotient.mk (sameAgentLearners interface profile config criterion dimension planning)
    state
  act := kernelQuotientAct order

def kernelQuotientStepEvents (order : StepOrder)
    (memory : KernelQuotientMemory interface profile config criterion dimension planning)
    (percept : Percept interface) :
    List (ConsumptionEvent (ExecutedSite interface.layout.length)) :=
  Quotient.liftOn memory
    (fun agent => executedStepEvents order agent percept)
    (fun first second same =>
      executedStepEvents_of_sameLearners order first second same percept)

def kernelQuotientUpdates (order : StepOrder)
    (memory : KernelQuotientMemory interface profile config criterion dimension planning)
    (input : Percept interface × Rat) :
    List OneStream.Update :=
  (kernelQuotientStepEvents order memory input.1).map ConsumptionEvent.toUpdate

theorem kernelQuotientAgent_actsAsExecuted
    (state : Agent Grid.interface profile config criterion dimension planning) :
    ActsAsExecuted state (kernelQuotientAgent .learnThenAct state) :=
  projected_actsAs state (kernelQuotientAgent .learnThenAct state)
    (Quotient.mk (sameAgentLearners Grid.interface profile config criterion dimension planning))
    rfl
    (fun memory percept => by
      change (memory.actOrdered .learnThenAct percept).2.action = (memory.act percept).2.action
      rw [Agent.act_parts])
    (fun memory percept => by
      change Quotient.mk _ (memory.actOrdered .learnThenAct percept).1 =
        Quotient.mk _ (memory.act percept).1
      rw [Agent.act_parts])

theorem kernelQuotient_visits_memory_bounded (construction : AgentConstruction)
    (default : construction.order = .learnThenAct)
    {origin : construction.State} (running : CurrentRunningMemory.Running construction origin)
    (family : Kernel.WorldClass Grid.interface)
    (shows : ∀ index, ShowsGrid construction.profile.taskMode (family.world index))
    (length horizon lapses : ℕ) (pay : Percept Grid.interface → ℚ)
    (met : (index : family.Index) → (family.world index).State → Bool)
    (counted : List family.Index)
    (updates : (kernelQuotientAgent .learnThenAct origin.agent).Memory →
      Percept Grid.interface × ℚ → List OneStream.Update)
    (work : (kernelQuotientAgent .learnThenAct origin.agent).Memory →
      Percept Grid.interface × ℚ → ℕ)
    (resume : (kernelQuotientAgent .learnThenAct origin.agent).Memory →
      (kernelQuotientAgent .learnThenAct origin.agent).Memory) :
    MemoryBounded (visitsRung family length horizon lapses pay met counted
      (kernelQuotientAgent .learnThenAct origin.agent) updates work resume) :=
  projected_memory_bounded construction default running family shows length horizon lapses pay met
    counted (kernelQuotientAgent .learnThenAct origin.agent)
    (Quotient.mk (sameAgentLearners Grid.interface construction.profile construction.config
      construction.criterion construction.dimension construction.planning))
    rfl
    (fun memory percept => by
      change Quotient.mk _ (memory.actOrdered .learnThenAct percept).1 =
        Quotient.mk _ (memory.act percept).1
      rw [Agent.act_parts])
    updates work resume

theorem checkpoint_resume_preserves_quotient_memory (construction : AgentConstruction)
    (receiver state : construction.State) (bytes : List UInt8)
    (saved : Checkpoint.saveBytes construction state = .ok bytes) :
    ∃ resumed, Checkpoint.resume construction receiver bytes = .ok resumed ∧
      Quotient.mk (CurrentMemoryFinite.sameLearners construction) resumed =
        Quotient.mk (CurrentMemoryFinite.sameLearners construction) state ∧
      Quotient.mk (sameAgentLearners Grid.interface construction.profile construction.config
        construction.criterion construction.dimension construction.planning) resumed.agent =
        Quotient.mk (sameAgentLearners Grid.interface construction.profile construction.config
          construction.criterion construction.dimension construction.planning) state.agent := by
  obtain ⟨_, resumed, hRes, hSame⟩ :=
    checkpoint_load_resume_preserves_learners construction receiver state bytes saved
  exact ⟨resumed, hRes, Quotient.sound hSame, Quotient.sound hSame⟩

end QuotientMemory

section OneStreamDiscipline

variable {interface : Interface} {profile : FeatureProfile} {config : Features.Config}
  {criterion : Criterion} {dimension : Dimension} {planning : PlanningSelection}

theorem executedVisitsRung_learnsEveryStep (family : Kernel.WorldClass interface)
    (length horizon lapses : ℕ) (pay : Percept interface → ℚ)
    (met : (index : family.Index) → (family.world index).State → Bool)
    (counted : List family.Index) (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (work : Agent interface profile config criterion dimension planning →
      Percept interface × Rat → Nat)
    (resume : Agent interface profile config criterion dimension planning →
      Agent interface profile config criterion dimension planning) :
    ∀ i, OneStream.learnsEveryStep.holds
      ((visitsRung family length horizon lapses pay met counted
        (orderedAgent order state) (executedUpdates order) work resume).learner i) := by
  intro i ⟨ins₀, t₀, s₀, m₀, d₀, _, hd₀⟩ ins t s m _
  by_cases hF : profile.mode = .frozen
  · exact absurd hd₀ ((actOrdered_frozen_no_learn_or_plan order m₀ _ _ hF).1 d₀)
  · exact ⟨.stream 0, (actOrdered_demon0_executes order m _ _ hF).1⟩

theorem executedVisitsRung_step_discipline (family : Kernel.WorldClass interface)
    (length horizon lapses : ℕ) (pay : Percept interface → ℚ)
    (met : (index : family.Index) → (family.world index).State → Bool)
    (counted : List family.Index) (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (work : Agent interface profile config criterion dimension planning →
      Percept interface × Rat → Nat)
    (resume : Agent interface profile config criterion dimension planning →
      Agent interface profile config criterion dimension planning) :
    let r := visitsRung family length horizon lapses pay met counted
      (orderedAgent order state) (executedUpdates order) work resume
    LearnsOnArrival r ∧
      (∀ i, OneStream.learnsEveryStep.holds (r.learner i)) ∧
      (∀ i, OneStream.neverResetsItself.holds (r.learner i)) ∧
      (∀ i, OneStream.keepsItsMemory.holds (r.learner i)) ∧
      ((profile.mode = .frozen ∨ profile.usesHierarchy = false ∨ planning = .none) →
        ∀ i, OneStream.plansEveryStep.holds (r.learner i)) :=
  ⟨executedVisitsRung_learnsOnArrival family length horizon lapses pay met counted order state
      work resume,
   executedVisitsRung_learnsEveryStep family length horizon lapses pay met counted order state
      work resume,
   executedVisitsRung_neverResets family length horizon lapses pay met counted order state
      work resume,
   fun _ _ _ _ _ _ => rfl,
   fun noPlan => executedVisitsRung_plansEveryStep_of_noPlan family length horizon lapses pay met
      counted order state work resume noPlan⟩

theorem kernelQuotientVisitsRung_learnsOnArrival (family : Kernel.WorldClass interface)
    (length horizon lapses : ℕ) (pay : Percept interface → ℚ)
    (met : (index : family.Index) → (family.world index).State → Bool)
    (counted : List family.Index) (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (work : KernelQuotientMemory interface profile config criterion dimension planning →
      Percept interface × Rat → Nat)
    (resume : KernelQuotientMemory interface profile config criterion dimension planning →
      KernelQuotientMemory interface profile config criterion dimension planning) :
    LearnsOnArrival
      (visitsRung family length horizon lapses pay met counted
        (kernelQuotientAgent order state) (kernelQuotientUpdates order) work resume) := by
  intro i ins t s m _ datum listed
  refine Quotient.inductionOn m (fun agent listed => ?_) listed
  exact (onArrival_iff_toUpdate (executedStepEvents order agent _)).mp
    (executedStepEvents_onArrival order agent _) datum listed

theorem kernelQuotientVisitsRung_learnsEveryStep (family : Kernel.WorldClass interface)
    (length horizon lapses : ℕ) (pay : Percept interface → ℚ)
    (met : (index : family.Index) → (family.world index).State → Bool)
    (counted : List family.Index) (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (work : KernelQuotientMemory interface profile config criterion dimension planning →
      Percept interface × Rat → Nat)
    (resume : KernelQuotientMemory interface profile config criterion dimension planning →
      KernelQuotientMemory interface profile config criterion dimension planning) :
    ∀ i, OneStream.learnsEveryStep.holds
      ((visitsRung family length horizon lapses pay met counted
        (kernelQuotientAgent order state) (kernelQuotientUpdates order) work
        resume).learner i) := by
  intro i ⟨ins₀, t₀, s₀, m₀, d₀, _, hd₀⟩ ins t s m _
  refine Quotient.inductionOn₂ m₀ m (fun agent₀ agent hd₀ => ?_) hd₀
  by_cases hF : profile.mode = .frozen
  · exact absurd hd₀ ((actOrdered_frozen_no_learn_or_plan order agent₀ _ _ hF).1 d₀)
  · exact ⟨.stream 0, (actOrdered_demon0_executes order agent _ _ hF).1⟩

theorem kernelQuotientVisitsRung_neverResets (family : Kernel.WorldClass interface)
    (length horizon lapses : ℕ) (pay : Percept interface → ℚ)
    (met : (index : family.Index) → (family.world index).State → Bool)
    (counted : List family.Index) (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (work : KernelQuotientMemory interface profile config criterion dimension planning →
      Percept interface × Rat → Nat)
    (resume : KernelQuotientMemory interface profile config criterion dimension planning →
      KernelQuotientMemory interface profile config criterion dimension planning) :
    ∀ i, OneStream.neverResetsItself.holds
      ((visitsRung family length horizon lapses pay met counted
        (kernelQuotientAgent order state) (kernelQuotientUpdates order) work
        resume).learner i) := by
  intro i ins t s m _
  refine Quotient.inductionOn m fun agent => ?_
  exact (reset_not_mem_toUpdate_iff _).mpr (executedStepEvents_no_reset order agent _)

theorem kernelQuotientVisitsRung_plansEveryStep_of_noPlan (family : Kernel.WorldClass interface)
    (length horizon lapses : ℕ) (pay : Percept interface → ℚ)
    (met : (index : family.Index) → (family.world index).State → Bool)
    (counted : List family.Index) (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (work : KernelQuotientMemory interface profile config criterion dimension planning →
      Percept interface × Rat → Nat)
    (resume : KernelQuotientMemory interface profile config criterion dimension planning →
      KernelQuotientMemory interface profile config criterion dimension planning)
    (noPlan : profile.mode = .frozen ∨ profile.usesHierarchy = false ∨ planning = .none) :
    ∀ i, OneStream.plansEveryStep.holds
      ((visitsRung family length horizon lapses pay met counted
        (kernelQuotientAgent order state) (kernelQuotientUpdates order) work
        resume).learner i) := by
  intro i ⟨ins, t, s, m, _, listed⟩
  refine Quotient.inductionOn m (fun agent listed => ?_) listed
  have hPlan := (plan_mem_toUpdate_iff _).mp listed
  have hCond := (executedStepEvents_plan_iff order agent _).mp hPlan
  rcases noPlan with hF | hH | hP
  · exact absurd hF hCond.1
  · rw [hH] at hCond; cases hCond.2.1
  · exact absurd (hP.symm.trans hCond.2.2.1) (by decide)

theorem kernelQuotientVisitsRung_plansAtFreeBoundaries (family : Kernel.WorldClass interface)
    (length horizon lapses : ℕ) (pay : Percept interface → ℚ)
    (met : (index : family.Index) → (family.world index).State → Bool)
    (counted : List family.Index) (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (work : KernelQuotientMemory interface profile config criterion dimension planning →
      Percept interface × Rat → Nat)
    (resume : KernelQuotientMemory interface profile config criterion dimension planning →
      KernelQuotientMemory interface profile config criterion dimension planning) :
    ∀ i,
      let w := (visitsRung family length horizon lapses pay met counted
        (kernelQuotientAgent order state) (kernelQuotientUpdates order) work resume).learner i
      ∀ (ins : ℕ → w.Input) t s (agent : Agent interface profile config criterion dimension
          planning),
        OneStream.Update.plan ∈
            w.stepUpdates s (Quotient.mk (sameAgentLearners _ _ _ _ _ _) agent) (ins t) ↔
          profile.mode ≠ .frozen ∧ profile.usesHierarchy = true ∧ planning = .expectation ∧
            (agent.actOrdered order (w.given s
              (Quotient.mk (sameAgentLearners _ _ _ _ _ _) agent)
              (ins t)).1).2.metaDecision.isSome = true := by
  intro i
  dsimp only
  intro ins t s agent
  change OneStream.Update.plan ∈
    (executedStepEvents order agent _).map ConsumptionEvent.toUpdate ↔ _
  rw [plan_mem_toUpdate_iff]
  exact executedStepEvents_plan_iff order agent _

theorem hostPerceptLearner_step_discipline (construction : AgentConstruction)
    (W : WorldInterface.World) (hObs : W.Obs = Percept Grid.interface)
    (A : WorldInterface.Agent W.Obs W.Act)
    (hMem : A.Memory = CurrentMemoryFinite.Memory construction)
    (work : A.Memory → W.Obs × Rat → Nat) (resume : A.Memory → A.Memory) :
    let ups : A.Memory → W.Obs × Rat → List OneStream.Update :=
      fun m o => hostQuotientPerceptUpdates construction (hMem ▸ m) (hObs ▸ o.1, o.2)
    let w := OneStream.learner W A ups work resume
    OneStream.learnsOnArrival.holds w ∧
      OneStream.learnsEveryStep.holds w ∧
      OneStream.neverResetsItself.holds w ∧
      OneStream.keepsItsMemory.holds w ∧
      ((construction.profile.mode = .frozen ∨ construction.profile.usesHierarchy = false ∨
          construction.planning = .none) →
        OneStream.plansEveryStep.holds w) ∧
      (∀ (ins : ℕ → w.Input) t s (st : construction.State),
        let m : A.Memory :=
          hMem.symm ▸ Quotient.mk (CurrentMemoryFinite.sameLearners construction) st
        OneStream.Update.plan ∈ w.stepUpdates s m (ins t) ↔
          construction.profile.mode ≠ .frozen ∧ construction.profile.usesHierarchy = true ∧
            construction.planning = .expectation ∧
            (st.agent.actOrdered construction.order
              (hObs ▸ (w.given s m (ins t)).1)).2.metaDecision.isSome = true) := by
  cases W with
  | mk State Obs Act start observe reward available step =>
    dsimp only at hObs
    subst hObs
    cases A with
    | mk Memory initial act =>
      dsimp only at hMem
      subst hMem
      dsimp only
      refine ⟨?_, ?_, ?_, fun _ _ _ _ _ => rfl, ?_, ?_⟩
      · intro ins t s m _ d hd
        refine Quotient.inductionOn m (fun st hd => ?_) hd
        exact (onArrival_iff_toUpdate (executedStepEvents construction.order st.agent _)).mp
          (executedStepEvents_onArrival construction.order st.agent _) d hd
      · intro ⟨ins₀, t₀, s₀, m₀, d₀, _, hd₀⟩ ins t s m _
        refine Quotient.inductionOn₂ m₀ m (fun st₀ st hd₀ => ?_) hd₀
        by_cases hF : construction.profile.mode = .frozen
        · exact absurd hd₀
            ((actOrdered_frozen_no_learn_or_plan construction.order st₀.agent _ _ hF).1 d₀)
        · exact ⟨.stream 0, (actOrdered_demon0_executes construction.order st.agent _ _ hF).1⟩
      · intro ins t s m _
        refine Quotient.inductionOn m fun st => ?_
        exact (reset_not_mem_toUpdate_iff _).mpr
          (executedStepEvents_no_reset construction.order st.agent _)
      · intro noPlan ⟨ins, t, s, m, _, listed⟩
        refine Quotient.inductionOn m (fun st listed => ?_) listed
        have hPlan := (plan_mem_toUpdate_iff _).mp listed
        have hCond := (executedStepEvents_plan_iff construction.order st.agent _).mp hPlan
        rcases noPlan with hF | hH | hP
        · exact absurd hF hCond.1
        · rw [hH] at hCond; cases hCond.2.1
        · exact absurd (hP.symm.trans hCond.2.2.1) (by decide)
      · intro ins t s st
        change OneStream.Update.plan ∈
          (executedStepEvents construction.order st.agent _).map ConsumptionEvent.toUpdate ↔ _
        rw [plan_mem_toUpdate_iff]
        exact executedStepEvents_plan_iff construction.order st.agent _

theorem hostLearner_step_discipline (construction : AgentConstruction)
    (W : WorldInterface.World) (hObs : W.Obs = (Host.Observation × Host.RawStepResult))
    (A : WorldInterface.Agent W.Obs W.Act)
    (hMem : A.Memory = CurrentMemoryFinite.Memory construction)
    (work : A.Memory → W.Obs × Rat → Nat) (resume : A.Memory → A.Memory) :
    let ups : A.Memory → W.Obs × Rat → List OneStream.Update :=
      fun m o => hostQuotientUpdates construction (hMem ▸ m) (hObs ▸ o.1, o.2)
    let w := OneStream.learner W A ups work resume
    OneStream.learnsOnArrival.holds w ∧
      OneStream.learnsEveryStep.holds w ∧
      OneStream.neverResetsItself.holds w ∧
      OneStream.keepsItsMemory.holds w ∧
      ((construction.profile.mode = .frozen ∨ construction.profile.usesHierarchy = false ∨
          construction.planning = .none) →
        OneStream.plansEveryStep.holds w) ∧
      (∀ (ins : ℕ → w.Input) t s (st : construction.State),
        let m : A.Memory :=
          hMem.symm ▸ Quotient.mk (CurrentMemoryFinite.sameLearners construction) st
        let givenObs : Host.Observation × Host.RawStepResult := hObs ▸ (w.given s m (ins t)).1
        let percept := Grid.percept construction.profile.taskMode givenObs.1
          givenObs.2.reward givenObs.2.events.done
        OneStream.Update.plan ∈ w.stepUpdates s m (ins t) ↔
          construction.profile.mode ≠ .frozen ∧ construction.profile.usesHierarchy = true ∧
            construction.planning = .expectation ∧
            (st.agent.actOrdered construction.order percept).2.metaDecision.isSome = true) := by
  cases W with
  | mk State Obs Act start observe reward available step =>
    dsimp only at hObs
    subst hObs
    cases A with
    | mk Memory initial act =>
      dsimp only at hMem
      subst hMem
      dsimp only
      refine ⟨?_, ?_, ?_, fun _ _ _ _ _ => rfl, ?_, ?_⟩
      · intro ins t s m _ d hd
        refine Quotient.inductionOn m (fun st hd => ?_) hd
        exact (onArrival_iff_toUpdate (executedStepEvents construction.order st.agent _)).mp
          (executedStepEvents_onArrival construction.order st.agent _) d hd
      · intro ⟨ins₀, t₀, s₀, m₀, d₀, _, hd₀⟩ ins t s m _
        refine Quotient.inductionOn₂ m₀ m (fun st₀ st hd₀ => ?_) hd₀
        by_cases hF : construction.profile.mode = .frozen
        · exact absurd hd₀
            ((actOrdered_frozen_no_learn_or_plan construction.order st₀.agent _ _ hF).1 d₀)
        · exact ⟨.stream 0, (actOrdered_demon0_executes construction.order st.agent _ _ hF).1⟩
      · intro ins t s m _
        refine Quotient.inductionOn m fun st => ?_
        exact (reset_not_mem_toUpdate_iff _).mpr
          (executedStepEvents_no_reset construction.order st.agent _)
      · intro noPlan ⟨ins, t, s, m, _, listed⟩
        refine Quotient.inductionOn m (fun st listed => ?_) listed
        have hPlan := (plan_mem_toUpdate_iff _).mp listed
        have hCond := (executedStepEvents_plan_iff construction.order st.agent _).mp hPlan
        rcases noPlan with hF | hH | hP
        · exact absurd hF hCond.1
        · rw [hH] at hCond; cases hCond.2.1
        · exact absurd (hP.symm.trans hCond.2.2.1) (by decide)
      · intro ins t s st
        change OneStream.Update.plan ∈
          (executedStepEvents construction.order st.agent _).map ConsumptionEvent.toUpdate ↔ _
        rw [plan_mem_toUpdate_iff]
        exact executedStepEvents_plan_iff construction.order st.agent _

end OneStreamDiscipline

section HierarchicalRefutation

theorem hierarchical_expectation_refutes_plansEveryStep_of_witness
    {interface : Interface} {profile : FeatureProfile} {config : Features.Config}
    {criterion : Criterion} {dimension : Dimension} (order : StepOrder)
    (W : WorldInterface.World) (hObs : W.Obs = Percept interface)
    (A : WorldInterface.Agent W.Obs W.Act)
    (hMem : A.Memory = Agent interface profile config criterion dimension .expectation)
    (work : A.Memory → W.Obs × Rat → Nat) (resume : A.Memory → A.Memory)
    (active : profile.mode ≠ .frozen) (hier : profile.usesHierarchy = true)
    (ins : Nat → Bool) (t₀ t₁ : Nat) (s₀ s₁ : W.State) (m₀ m₁ : A.Memory) :
    let w := OneStream.learner W A
      (fun m o => executedUpdates order (hMem ▸ m) (hObs ▸ o.1, o.2)) work resume
    w.Takes ins t₀ s₀ m₀ → w.Takes ins t₁ s₁ m₁ →
    ((hMem ▸ m₀).actOrdered order
        (hObs ▸ (w.given s₀ m₀ (ins t₀)).1)).2.metaDecision.isSome = true →
    ((hMem ▸ m₁).actOrdered order
        (hObs ▸ (w.given s₁ m₁ (ins t₁)).1)).2.metaDecision = none →
    ¬ OneStream.plansEveryStep.holds w := by
  cases W with
  | mk State Obs Act start observe reward available step =>
    dsimp only at hObs
    subst hObs
    cases A with
    | mk Memory initial act =>
      dsimp only at hMem
      subst hMem
      intro w hTake₀ hTake₁ hMeta₀ hMeta₁ hAll
      have hPlan₀ : OneStream.Update.plan ∈ w.stepUpdates s₀ m₀ (ins t₀) := by
        change OneStream.Update.plan ∈
          (executedStepEvents order m₀ (w.given s₀ m₀ (ins t₀)).1).map
            ConsumptionEvent.toUpdate
        rw [plan_mem_toUpdate_iff]
        exact (executedStepEvents_plan_iff order m₀ _).mpr ⟨active, hier, rfl, hMeta₀⟩
      have hPlan₁ :=
        hAll ⟨ins, t₀, s₀, m₀, hTake₀, hPlan₀⟩ ins t₁ s₁ m₁ hTake₁
      change OneStream.Update.plan ∈
        (executedStepEvents order m₁ (w.given s₁ m₁ (ins t₁)).1).map
          ConsumptionEvent.toUpdate at hPlan₁
      have hEv₁ := (plan_mem_toUpdate_iff _).mp hPlan₁
      have hCond₁ := (executedStepEvents_plan_iff order m₁ _).mp hEv₁
      rw [hMeta₁] at hCond₁
      cases hCond₁.2.2.2

def kernelRecordWorld {interface : Interface} (world : Kernel.World interface)
    (start : world.State) (pay : Percept interface → Rat) : WorldInterface.World where
  State := world.State
  Obs := Percept interface
  Act := Kernel.Act interface
  start := start
  observe := world.percept
  reward s := pay (world.percept s)
  available _ _ := True
  step := world.step

def refutationSeed : UInt64 := 37919

private def coldMetaRng (seed : UInt64) : Rng.Xoshiro256 :=
  Rng.Xoshiro256.seed (Rng.streamKey seed 0xA6E0000000000001)

private def refutationMidRng : Rng.Xoshiro256 :=
  (uniformAction metaCount (coldMetaRng refutationSeed).next.2).2

private theorem refutation_seed_meta_prim :
    ((coldMetaRng refutationSeed).next.1 >>> 11).toNat < 10737418 * 2 ^ 23 ∧
      (uniformAction metaCount (coldMetaRng refutationSeed).next.2).1.val = 0 := by
  simp only [uniformAction_def]
  decide

private theorem refutation_seed_prim_exploring :
    (refutationMidRng.next.1 >>> 11).toNat < 10737418 * 2 ^ 23 ∧
      0 < (durationRemaining refutationMidRng.next.2.nextF64.1).val := by
  simp only [refutationMidRng, uniformAction_def, durationRemaining_val]
  decide

private theorem drawMeta_refutation_prim
    {interface : Interface} {profile : FeatureProfile} {config : Features.Config}
    {criterion : Criterion} {dimension : Dimension}
    (s : TemporalControl interface profile config criterion dimension)
    (features : SwiftTd.ActiveSet dimension) (declared : profile.rate = .declared)
    (hRng : s.runtime.references.rng = coldMetaRng refutationSeed) :
    skillOfMeta (s.drawMeta features).2.action = none ∧
      (s.drawMeta features).1.runtime.references.rng = refutationMidRng := by
  unfold TemporalControl.drawMeta
  rw [hRng]
  let mc : Controller (criterion.config .control) dimension metaCount.word.toNat :=
    s.runtime.lifecycle.consumers.metaController
  have hEps : (mc.snapshot (count := metaCount) features s.metaRate).epsilon = declaredRate := by
    have hEq : (mc.snapshot (count := metaCount) features s.metaRate).epsilon = s.metaRate := by
      rw [Controller.snapshot_def]
    exact hEq.trans (s.declared_rates declared).2.1
  have hDraw := PolicySnapshot.draw_def
    (mc.snapshot (count := metaCount) features s.metaRate) (coldMetaRng refutationSeed)
  have hLess : (coldMetaRng refutationSeed).nextF64.1.less
      (Conversion.widen declaredRate.value) = true := by
    rw [TemporalSupport.declared_branch]
    exact decide_eq_true refutation_seed_meta_prim.1
  change skillOfMeta ((mc.snapshot (count := metaCount) features s.metaRate).draw
      (coldMetaRng refutationSeed)).1.action = none ∧
    ((mc.snapshot (count := metaCount) features s.metaRate).draw
      (coldMetaRng refutationSeed)).2 = refutationMidRng
  rw [hDraw, hEps]
  dsimp only
  rw [hLess]
  simp only [↓reduceIte, PolicyDecision.stored_action]
  refine ⟨?_, rfl⟩
  unfold skillOfMeta
  have hZero : (uniformAction metaCount (coldMetaRng refutationSeed).next.2).1.val = 0 :=
    refutation_seed_meta_prim.2
  change (if h : (uniformAction metaCount (coldMetaRng refutationSeed).next.2).1.val = 0 then none
    else _) = none
  simp only [hZero, ↓reduceDIte]

private theorem choosePrimitive_refutation_exploring
    {interface : Interface} {profile : FeatureProfile} {config : Features.Config}
    {criterion : Criterion} {dimension : Dimension}
    (s : TemporalControl interface profile config criterion dimension)
    (features : SwiftTd.ActiveSet dimension)
    (metaVals : Vector Binary32 metaCount.word.toNat)
    (md : Option (PolicyDecision metaCount)) (ended : Option EndEvent)
    (declared : profile.rate = .declared)
    (hRng : s.runtime.references.rng = refutationMidRng) :
    ∃ committed,
      (s.choosePrimitive features metaVals md ended).1.runtime.references.phase =
          .exploring committed ∧
        0 < committed.run.remaining.val := by
  unfold TemporalControl.choosePrimitive
  dsimp only
  rw [hRng]
  have hCtrlRate : s.controlRate = declaredRate := (s.declared_rates declared).1
  have hEps : (s.runtime.lifecycle.consumers.control.snapshot (count := interface.actions) features
      s.controlRate).epsilon = declaredRate := by
    rw [Controller.snapshot_def]
    exact hCtrlRate
  rw [PolicySnapshot.drawPersistent_def]
  dsimp only
  rw [hEps]
  unfold beginExploration
  dsimp only
  have hLess : refutationMidRng.nextF64.1.less (Conversion.widen declaredRate.value) = true := by
    rw [TemporalSupport.declared_branch]
    exact decide_eq_true refutation_seed_prim_exploring.1
  simp only [hLess, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold Occupancy.afterPrimitive
  have hPos : 0 < (durationRemaining refutationMidRng.next.2.nextF64.1).val :=
    refutation_seed_prim_exploring.2
  change ∃ committed, (if 0 < (durationRemaining refutationMidRng.next.2.nextF64.1).val then
      Occupancy.exploring (CommittedRun.bare ⟨(uniformAction interface.actions
        refutationMidRng.next.2.nextF64.2).1,
        durationRemaining refutationMidRng.next.2.nextF64.1⟩)
    else .idle) = .exploring committed ∧ 0 < committed.run.remaining.val
  simp only [hPos, ↓reduceIte]
  exact ⟨_, rfl, hPos⟩

private theorem initial_hierarchical_step0_starts_exploring
    {interface : Interface} {profile : FeatureProfile} {config : Features.Config}
    {criterion : Criterion} {dimension : Dimension} (order : StepOrder)
    (hier : profile.usesHierarchy = true) (declared : profile.rate = .declared)
    (seedEq : config.seed = refutationSeed) (p₀ : Percept interface) :
    let start := Agent.initial interface profile config criterion dimension .expectation
    let step₀ := start.actOrdered order p₀
    step₀.2.metaDecision.isSome = true ∧
      ∃ committed, step₀.1.control.runtime.references.phase = .exploring committed ∧
        0 < committed.run.remaining.val := by
  let start := Agent.initial interface profile config criterion dimension .expectation
  have hRng₀ : start.control.runtime.references.rng = coldMetaRng refutationSeed := by
    change Rng.Xoshiro256.seed (Rng.streamKey config.seed 0xA6E0000000000001) =
      coldMetaRng refutationSeed
    rw [seedEq]
    rfl
  have hPlanPhase : ∀ (st : TemporalControl interface profile config criterion dimension)
      (f : SwiftTd.ActiveSet dimension),
      (st.planFree (planningBoundary .expectation) f).runtime.references.phase =
        st.runtime.references.phase := fun _ _ => rfl
  have hKeepPhase : ∀ (chosen : Chosen interface profile config criterion dimension .expectation),
      chosen.learn.control.runtime.references.phase = chosen.control.runtime.references.phase := by
    intro chosen
    refine (retire_phase chosen.learned chosen.units).trans ?_
    refine (learn_phase _ chosen.features chosen.percept.frame chosen.percept.reward
      chosen.percept.frame.achieved chosen.decision).trans ?_
    cases chosen.order with
    | learnThenAct => rfl
    | planAfterAct =>
      unfold TemporalControl.deferred TemporalControl.planAfter
      dsimp only
      split
      · exact hPlanPhase _ _
      · rfl
    | actThenLearn =>
      have hSetPh := (chosen.control.settle_framed chosen.owed (modelOperations criterion dimension)
        chosen.features chosen.percept.reward chosen.percept.frame.achieved).2.1
      unfold TemporalControl.deferred TemporalControl.planAfter
      dsimp only
      split
      · exact (hPlanPhase _ _).trans hSetPh
      · exact hSetPh
  have hCloseRng : ∀ (st : TemporalControl interface profile config criterion dimension)
      (f : SwiftTd.ActiveSet dimension)
      (cl : Closing interface.actions config criterion dimension interface.layout
        (EndingPayload (profile.mode != .frozen))) (r est : Binary32),
      (st.closeOption (modelOperations criterion dimension) f cl r est).1.runtime.references.rng =
        st.runtime.references.rng := by
    intro st f cl r est
    rw [TemporalControl.closeOption_eq]
    cases cl.oldOwner <;> rfl
  have hLearnMetaRng : ∀ (st : TemporalControl interface profile config criterion dimension)
      (f : SwiftTd.ActiveSet dimension) (md : PolicyDecision metaCount),
      (st.learnMeta f md).runtime.references.rng = st.runtime.references.rng := by
    intro st f md
    rw [TemporalControl.learnMeta_eq]
    split <;> rfl
  cases order with
  | learnThenAct =>
    obtain ⟨hSel, -, -, -, -, -⟩ := start.choose_selected .learnThenAct (by decide) p₀
    unfold TemporalControl.select TemporalControl.selectWithOperations at hSel
    have hPrepPhase : (start.advanceClock.control.prepareSelection
        (modelOperations criterion dimension) (start.advanceClock.frame p₀.frame).active
        p₀.reward).runtime.references.phase = .idle := by
      unfold TemporalControl.prepareSelection; dsimp only; split <;> split <;> rfl
    have hPrepRng : (start.advanceClock.control.prepareSelection
        (modelOperations criterion dimension) (start.advanceClock.frame p₀.frame).active
        p₀.reward).runtime.references.rng = coldMetaRng refutationSeed := by
      unfold TemporalControl.prepareSelection; dsimp only; split <;> split <;> exact hRng₀
    obtain ⟨prep, hPrep⟩ : ∃ prep, start.advanceClock.control.prepareSelection
        (modelOperations criterion dimension) (start.advanceClock.frame p₀.frame).active
        p₀.reward = prep := ⟨_, rfl⟩
    rw [hPrep] at hSel hPrepPhase hPrepRng
    have hServeNone : prep.serve (start.advanceClock.frame p₀.frame).active = none := by
      simp [TemporalControl.serve, hPrepPhase]
    simp only [hServeNone, hier, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hPrepPhase] at hSel
    unfold TemporalControl.atBoundary at hSel
    dsimp only [firstPlanning] at hSel
    have hPlRng : (((prep.withPhase .idle).refreshFree none).1.planFree
        (planningBoundary .expectation)
        (start.advanceClock.frame p₀.frame).active).runtime.references.rng =
        coldMetaRng refutationSeed := hPrepRng
    have hMeta := drawMeta_refutation_prim _ (start.advanceClock.frame p₀.frame).active declared
      hPlRng
    cases hCl : ((prep.withPhase .idle).refreshFree none).2 with
    | none =>
      simp only [hCl] at hSel
      rw [TemporalControl.dispatchMeta_eq] at hSel
      dsimp only at hSel
      simp only [hMeta.1, pure, Option.some.injEq] at hSel
      have h1 := congrArg Prod.fst hSel
      have h2 := congrArg Prod.snd hSel
      dsimp only at h1 h2
      refine ⟨by rw [Agent.actOrdered, ← h2]; rfl, ?_⟩
      change ∃ committed,
          (start.choose .learnThenAct p₀).learn.control.runtime.references.phase =
            .exploring committed ∧ 0 < committed.run.remaining.val
      rw [hKeepPhase, ← h1]
      exact choosePrimitive_refutation_exploring _ _ _ _ _ declared
        ((hLearnMetaRng _ _ _).trans hMeta.2)
    | some cl =>
      simp only [hCl] at hSel
      rw [TemporalControl.dispatchMeta_eq] at hSel
      dsimp only at hSel
      simp only [hMeta.1, pure, Option.some.injEq] at hSel
      have h1 := congrArg Prod.fst hSel
      have h2 := congrArg Prod.snd hSel
      dsimp only at h1 h2
      refine ⟨by rw [Agent.actOrdered, ← h2]; rfl, ?_⟩
      change ∃ committed,
          (start.choose .learnThenAct p₀).learn.control.runtime.references.phase =
            .exploring committed ∧ 0 < committed.run.remaining.val
      rw [hKeepPhase, ← h1]
      exact choosePrimitive_refutation_exploring _ _ _ _ _ declared
        ((hLearnMetaRng _ _ _).trans ((hCloseRng _ _ _ _ _).trans hMeta.2))
  | planAfterAct =>
    obtain ⟨hSel, -, -, -, -, -⟩ := start.choose_selected .planAfterAct (by decide) p₀
    unfold TemporalControl.select TemporalControl.selectWithOperations at hSel
    have hPrepPhase : (start.advanceClock.control.prepareSelection
        (modelOperations criterion dimension) (start.advanceClock.frame p₀.frame).active
        p₀.reward).runtime.references.phase = .idle := by
      unfold TemporalControl.prepareSelection; dsimp only; split <;> split <;> rfl
    have hPrepRng : (start.advanceClock.control.prepareSelection
        (modelOperations criterion dimension) (start.advanceClock.frame p₀.frame).active
        p₀.reward).runtime.references.rng = coldMetaRng refutationSeed := by
      unfold TemporalControl.prepareSelection; dsimp only; split <;> split <;> exact hRng₀
    obtain ⟨prep, hPrep⟩ : ∃ prep, start.advanceClock.control.prepareSelection
        (modelOperations criterion dimension) (start.advanceClock.frame p₀.frame).active
        p₀.reward = prep := ⟨_, rfl⟩
    rw [hPrep] at hSel hPrepPhase hPrepRng
    have hServeNone : prep.serve (start.advanceClock.frame p₀.frame).active = none := by
      simp [TemporalControl.serve, hPrepPhase]
    simp only [hServeNone, hier, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hPrepPhase] at hSel
    unfold TemporalControl.atBoundary at hSel
    dsimp only [firstPlanning] at hSel
    have hPlRng : (((prep.withPhase .idle).refreshFree none).1.planFree
        (planningBoundary .none)
        (start.advanceClock.frame p₀.frame).active).runtime.references.rng =
        coldMetaRng refutationSeed := hPrepRng
    have hMeta := drawMeta_refutation_prim _ (start.advanceClock.frame p₀.frame).active declared
      hPlRng
    cases hCl : ((prep.withPhase .idle).refreshFree none).2 with
    | none =>
      simp only [hCl] at hSel
      rw [TemporalControl.dispatchMeta_eq] at hSel
      dsimp only at hSel
      simp only [hMeta.1, pure, Option.some.injEq] at hSel
      have h1 := congrArg Prod.fst hSel
      have h2 := congrArg Prod.snd hSel
      dsimp only at h1 h2
      refine ⟨by rw [Agent.actOrdered, ← h2]; rfl, ?_⟩
      change ∃ committed,
          (start.choose .planAfterAct p₀).learn.control.runtime.references.phase =
            .exploring committed ∧ 0 < committed.run.remaining.val
      rw [hKeepPhase, ← h1]
      exact choosePrimitive_refutation_exploring _ _ _ _ _ declared
        ((hLearnMetaRng _ _ _).trans hMeta.2)
    | some cl =>
      simp only [hCl] at hSel
      rw [TemporalControl.dispatchMeta_eq] at hSel
      dsimp only at hSel
      simp only [hMeta.1, pure, Option.some.injEq] at hSel
      have h1 := congrArg Prod.fst hSel
      have h2 := congrArg Prod.snd hSel
      dsimp only at h1 h2
      refine ⟨by rw [Agent.actOrdered, ← h2]; rfl, ?_⟩
      change ∃ committed,
          (start.choose .planAfterAct p₀).learn.control.runtime.references.phase =
            .exploring committed ∧ 0 < committed.run.remaining.val
      rw [hKeepPhase, ← h1]
      exact choosePrimitive_refutation_exploring _ _ _ _ _ declared
        ((hLearnMetaRng _ _ _).trans ((hCloseRng _ _ _ _ _).trans hMeta.2))
  | actThenLearn =>
    obtain ⟨hDraw, -, -, -, -⟩ := start.choose_drawn p₀
    unfold TemporalControl.drawFirst at hDraw
    have hPrepPhase : (start.advanceClock.control.prepareDraw
        (modelOperations criterion dimension)
        (start.advanceClock.frame p₀.frame).active).runtime.references.phase = .idle := by
      unfold TemporalControl.prepareDraw; dsimp only; split <;> rfl
    have hPrepRng : (start.advanceClock.control.prepareDraw
        (modelOperations criterion dimension)
        (start.advanceClock.frame p₀.frame).active).runtime.references.rng =
        coldMetaRng refutationSeed := by
      unfold TemporalControl.prepareDraw; dsimp only; split <;> exact hRng₀
    obtain ⟨prep, hPrep⟩ : ∃ prep, start.advanceClock.control.prepareDraw
        (modelOperations criterion dimension)
        (start.advanceClock.frame p₀.frame).active = prep := ⟨_, rfl⟩
    rw [hPrep] at hDraw hPrepPhase hPrepRng
    have hServeNone : prep.serveDraw (start.advanceClock.frame p₀.frame).active = none := by
      simp [TemporalControl.serveDraw, hPrepPhase]
    simp only [hServeNone, hier, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hPrepPhase] at hDraw
    unfold TemporalControl.drawBoundary at hDraw
    dsimp only at hDraw
    have hPlRng : (((prep.withPhase .idle).refreshFree none).1.planFree
        (planningBoundary .none)
        (start.advanceClock.frame p₀.frame).active).runtime.references.rng =
        coldMetaRng refutationSeed := hPrepRng
    have hMeta := drawMeta_refutation_prim _ (start.advanceClock.frame p₀.frame).active declared
      hPlRng
    simp only [hMeta.1, Option.some.injEq, Prod.mk.injEq] at hDraw
    refine ⟨by rw [Agent.actOrdered, ← hDraw.2.2]; rfl, ?_⟩
    change ∃ committed, (start.choose .actThenLearn p₀).learn.control.runtime.references.phase =
        .exploring committed ∧ 0 < committed.run.remaining.val
    rw [hKeepPhase, ← hDraw.1]
    exact choosePrimitive_refutation_exploring _ _ _ _ _ declared hMeta.2

private theorem exploring_step1_no_meta
    {interface : Interface} {profile : FeatureProfile} {config : Features.Config}
    {criterion : Criterion} {dimension : Dimension} {planning : PlanningSelection}
    (order : StepOrder) (state : Agent interface profile config criterion dimension planning)
    (p₁ : Percept interface)
    (exploring : ∃ committed, state.control.runtime.references.phase = .exploring committed ∧
      0 < committed.run.remaining.val) :
    (state.actOrdered order p₁).2.metaDecision = none := by
  obtain ⟨comm, hPh, hRem⟩ := exploring
  cases order with
  | learnThenAct =>
    obtain ⟨hSel, -, -, -, -, -⟩ := state.choose_selected .learnThenAct (by decide) p₁
    unfold TemporalControl.select TemporalControl.selectWithOperations at hSel
    have hPrepPhase : (state.advanceClock.control.prepareSelection
        (modelOperations criterion dimension) (state.advanceClock.frame p₁.frame).active
        p₁.reward).runtime.references.phase = state.control.runtime.references.phase := by
      unfold TemporalControl.prepareSelection; dsimp only; split <;> split <;> rfl
    obtain ⟨prep, hPrep⟩ : ∃ prep, state.advanceClock.control.prepareSelection
        (modelOperations criterion dimension) (state.advanceClock.frame p₁.frame).active
        p₁.reward = prep := ⟨_, rfl⟩
    rw [hPrep] at hSel hPrepPhase
    have hS : ∃ res, prep.serve (state.advanceClock.frame p₁.frame).active = some res := by
      unfold TemporalControl.serve
      rw [hPrepPhase, hPh]
      unfold ExploratoryRun.serve
      simp [hRem]
    obtain ⟨⟨r1, r2⟩, hServe⟩ := hS
    simp only [hServe, pure, Option.some.injEq, Prod.mk.injEq] at hSel
    rw [Agent.actOrdered, ← hSel.2]
    exact (serve_keepsPlanRefs _ _ _ _ hServe).2
  | planAfterAct =>
    obtain ⟨hSel, -, -, -, -, -⟩ := state.choose_selected .planAfterAct (by decide) p₁
    unfold TemporalControl.select TemporalControl.selectWithOperations at hSel
    have hPrepPhase : (state.advanceClock.control.prepareSelection
        (modelOperations criterion dimension) (state.advanceClock.frame p₁.frame).active
        p₁.reward).runtime.references.phase = state.control.runtime.references.phase := by
      unfold TemporalControl.prepareSelection; dsimp only; split <;> split <;> rfl
    obtain ⟨prep, hPrep⟩ : ∃ prep, state.advanceClock.control.prepareSelection
        (modelOperations criterion dimension) (state.advanceClock.frame p₁.frame).active
        p₁.reward = prep := ⟨_, rfl⟩
    rw [hPrep] at hSel hPrepPhase
    have hS : ∃ res, prep.serve (state.advanceClock.frame p₁.frame).active = some res := by
      unfold TemporalControl.serve
      rw [hPrepPhase, hPh]
      unfold ExploratoryRun.serve
      simp [hRem]
    obtain ⟨⟨r1, r2⟩, hServe⟩ := hS
    simp only [hServe, pure, Option.some.injEq, Prod.mk.injEq] at hSel
    rw [Agent.actOrdered, ← hSel.2]
    exact (serve_keepsPlanRefs _ _ _ _ hServe).2
  | actThenLearn =>
    obtain ⟨hDraw, -, -, -, -⟩ := state.choose_drawn p₁
    unfold TemporalControl.drawFirst at hDraw
    have hPrepPhase : (state.advanceClock.control.prepareDraw
        (modelOperations criterion dimension)
        (state.advanceClock.frame p₁.frame).active).runtime.references.phase =
        state.control.runtime.references.phase := by
      unfold TemporalControl.prepareDraw; dsimp only; split <;> rfl
    obtain ⟨prep, hPrep⟩ : ∃ prep, state.advanceClock.control.prepareDraw
        (modelOperations criterion dimension)
        (state.advanceClock.frame p₁.frame).active = prep := ⟨_, rfl⟩
    rw [hPrep] at hDraw hPrepPhase
    have hS : ∃ res, prep.serveDraw (state.advanceClock.frame p₁.frame).active = some res := by
      unfold TemporalControl.serveDraw
      rw [hPrepPhase, hPh]
      unfold ExploratoryRun.serve
      simp [hRem]
    obtain ⟨⟨r1, r2, r3⟩, hServe⟩ := hS
    simp only [hServe, pure, Option.some.injEq, Prod.mk.injEq] at hDraw
    rw [Agent.actOrdered, ← hDraw.2.2]
    exact (serveDraw_keepsPlanRefs _ _ _ _ _ hServe).2

abbrev refutationConstruction (criterion : Criterion) (order : StepOrder) : AgentConstruction :=
  AgentConstruction.standard refutationSeed ⟨.ranked, criterion⟩ .expectation order

theorem hierarchical_expectation_refutes_plansEveryStep (criterion : Criterion) (order : StepOrder)
    (world : Kernel.World Grid.interface) (start : world.State)
    (pay : Percept Grid.interface → Rat)
    (work : Agent Grid.interface (refutationConstruction criterion order).profile
        (refutationConstruction criterion order).config
        (refutationConstruction criterion order).criterion
        (refutationConstruction criterion order).dimension
        (refutationConstruction criterion order).planning →
      Percept Grid.interface × Rat → Nat)
    (resume : Agent Grid.interface (refutationConstruction criterion order).profile
        (refutationConstruction criterion order).config
        (refutationConstruction criterion order).criterion
        (refutationConstruction criterion order).dimension
        (refutationConstruction criterion order).planning →
      Agent Grid.interface (refutationConstruction criterion order).profile
        (refutationConstruction criterion order).config
        (refutationConstruction criterion order).criterion
        (refutationConstruction criterion order).dimension
        (refutationConstruction criterion order).planning) :
    let construction := refutationConstruction criterion order
    let recordWorld := kernelRecordWorld world start pay
    let agent := recordAgent (orderedAgent order construction.initial.agent)
    let w := OneStream.learner recordWorld agent (executedUpdates order) work resume
    ¬ OneStream.plansEveryStep.holds w := by
  let construction := refutationConstruction criterion order
  let recordWorld := kernelRecordWorld world start pay
  let agent := recordAgent (orderedAgent order construction.initial.agent)
  let w := OneStream.learner recordWorld agent (executedUpdates order) work resume
  let p₀ := recordWorld.observe recordWorld.start
  have hInit : construction.initial.agent =
      Agent.initial Grid.interface construction.profile construction.config construction.criterion
        construction.dimension .expectation :=
    AgentConstruction.initial_agent construction
  have hStep0 := initial_hierarchical_step0_starts_exploring
    (interface := Grid.interface) (profile := construction.profile) (config := construction.config)
    (criterion := construction.criterion) (dimension := construction.dimension) order
    rfl rfl rfl p₀
  rw [← hInit] at hStep0
  let s₁ := recordWorld.step recordWorld.start
    (construction.initial.agent.actOrdered order p₀).2.action
  let m₁ := (construction.initial.agent.actOrdered order p₀).1
  let p₁ := recordWorld.observe s₁
  have hStep1 := exploring_step1_no_meta order m₁ p₁ hStep0.2
  have hTake₀ : w.Takes WorldInterface.neverStop 0 recordWorld.start construction.initial.agent :=
    ⟨.start, rfl⟩
  have hTake₁ : w.Takes WorldInterface.neverStop 1 s₁ m₁ :=
    ⟨.next .start rfl, rfl⟩
  have hNf : construction.profile.mode ≠ .frozen := by
    cases criterion <;> cases order <;> decide
  exact hierarchical_expectation_refutes_plansEveryStep_of_witness order recordWorld rfl agent rfl
    work resume hNf rfl WorldInterface.neverStop 0 1 recordWorld.start s₁
    construction.initial.agent m₁ hTake₀ hTake₁ hStep0.1 hStep1

theorem hierarchical_expectation_quotient_refutes_plansEveryStep (criterion : Criterion)
    (order : StepOrder) (world : Kernel.World Grid.interface) (start : world.State)
    (pay : Percept Grid.interface → Rat)
    (work : KernelQuotientMemory Grid.interface (refutationConstruction criterion order).profile
        (refutationConstruction criterion order).config
        (refutationConstruction criterion order).criterion
        (refutationConstruction criterion order).dimension
        (refutationConstruction criterion order).planning →
      Percept Grid.interface × Rat → Nat)
    (resume : KernelQuotientMemory Grid.interface (refutationConstruction criterion order).profile
        (refutationConstruction criterion order).config
        (refutationConstruction criterion order).criterion
        (refutationConstruction criterion order).dimension
        (refutationConstruction criterion order).planning →
      KernelQuotientMemory Grid.interface (refutationConstruction criterion order).profile
        (refutationConstruction criterion order).config
        (refutationConstruction criterion order).criterion
        (refutationConstruction criterion order).dimension
        (refutationConstruction criterion order).planning) :
    let construction := refutationConstruction criterion order
    let recordWorld := kernelRecordWorld world start pay
    let agent := recordAgent (kernelQuotientAgent order construction.initial.agent)
    let w := OneStream.learner recordWorld agent (kernelQuotientUpdates order) work resume
    ¬ OneStream.plansEveryStep.holds w := by
  dsimp only
  intro hAll
  let construction := refutationConstruction criterion order
  let recordWorld := kernelRecordWorld world start pay
  let agent := recordAgent (kernelQuotientAgent order construction.initial.agent)
  let w := OneStream.learner recordWorld agent (kernelQuotientUpdates order) work resume
  let p₀ := recordWorld.observe recordWorld.start
  have hInit : construction.initial.agent =
      Agent.initial Grid.interface construction.profile construction.config construction.criterion
        construction.dimension .expectation :=
    AgentConstruction.initial_agent construction
  have hStep0 := initial_hierarchical_step0_starts_exploring
    (interface := Grid.interface) (profile := construction.profile) (config := construction.config)
    (criterion := construction.criterion) (dimension := construction.dimension) order
    rfl rfl rfl p₀
  rw [← hInit] at hStep0
  let s₁ := recordWorld.step recordWorld.start
    (construction.initial.agent.actOrdered order p₀).2.action
  let m₁ := (construction.initial.agent.actOrdered order p₀).1
  let p₁ := recordWorld.observe s₁
  have hStep1 := exploring_step1_no_meta order m₁ p₁ hStep0.2
  have hNf : construction.profile.mode ≠ .frozen := by
    cases criterion <;> cases order <;> decide
  let q₀ := Quotient.mk (sameAgentLearners Grid.interface construction.profile construction.config
    construction.criterion construction.dimension .expectation) construction.initial.agent
  let q₁ := Quotient.mk (sameAgentLearners Grid.interface construction.profile construction.config
    construction.criterion construction.dimension .expectation) m₁
  have hTake₀ : w.Takes WorldInterface.neverStop 0 recordWorld.start q₀ := ⟨.start, rfl⟩
  have hTake₁ : w.Takes WorldInterface.neverStop 1 s₁ q₁ := ⟨.next .start rfl, rfl⟩
  have hPlan₀ : OneStream.Update.plan ∈ w.stepUpdates recordWorld.start q₀ false := by
    change OneStream.Update.plan ∈
      (executedStepEvents order construction.initial.agent p₀).map ConsumptionEvent.toUpdate
    rw [plan_mem_toUpdate_iff]
    exact (executedStepEvents_plan_iff order construction.initial.agent p₀).mpr
      ⟨hNf, rfl, rfl, hStep0.1⟩
  have hPlan₁ :=
    hAll ⟨WorldInterface.neverStop, 0, recordWorld.start, q₀, hTake₀, hPlan₀⟩
      WorldInterface.neverStop 1 s₁ q₁ hTake₁
  change OneStream.Update.plan ∈
    (executedStepEvents order m₁ p₁).map ConsumptionEvent.toUpdate at hPlan₁
  have hEv₁ := (plan_mem_toUpdate_iff _).mp hPlan₁
  have hCond₁ := (executedStepEvents_plan_iff order m₁ p₁).mp hEv₁
  rw [hStep1] at hCond₁
  cases hCond₁.2.2.2

end HierarchicalRefutation

end AcornVerif.CurrentDiscipline
