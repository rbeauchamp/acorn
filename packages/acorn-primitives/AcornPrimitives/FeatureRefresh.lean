module

public import AcornContracts.FeatureConstants
public import AcornPrimitives.FeatureLifecycle

public section

namespace Acorn.Features

variable {actions : Word.Count}

structure ModelCache where
  reward : Binary32
  continuation : Binary32
  duration : Binary32
  deriving DecidableEq

def ModelCache.initial : ModelCache := ⟨.zero, .zero, .one⟩

structure Closing (actions : Word.Count) (config : Config) (criterion : Criterion) (dimension : Dimension)
    (discounts : List Discount) (payload : Type) where
  slot : Fin Acorn.FeatureConstants.skillCount
  activation : payload
  oldOwner : Option (Skill actions config criterion dimension discounts)

structure FreeDispatch (shape : PatchShape) (actions : Word.Count) (config : Config) (criterion : Criterion)
    (dimension : Dimension) (discounts : List Discount) (payload : Type) where
  lifecycle : Lifecycle shape actions config criterion dimension (.g99 :: discounts)
  predictions : Vector ModelCache Acorn.FeatureConstants.skillCount
  closing : Option (Closing actions config criterion dimension (.g99 :: discounts) payload)

@[expose] def metaOfSkill (slot : Fin Acorn.FeatureConstants.skillCount) :
    Fin Acorn.FeatureConstants.metaActionCount :=
  ⟨slot.val + 1, by have := slot.isLt; simp [Acorn.FeatureConstants.skillCount,
    Acorn.FeatureConstants.metaActionCount] at *; omega⟩

def Interest.sameAssignment {config : Config} (interest : Interest config)
    (target : Assignment config) : Bool :=
  match interest with
  | .learned prior => prior.same target
  | .declared _ _ => false

theorem Interest.sameAssignment_iff {config : Config} (interest : Interest config)
    (target : Assignment config) : interest.sameAssignment target = true ↔
      ∃ prior, interest = .learned prior ∧ prior.identity = target.identity := by
  cases interest <;> simp [Interest.sameAssignment, Assignment.same_iff]

def FreeDispatch.install {shape : PatchShape} {config : Config} {criterion : Criterion}
    {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload)
    (slot : Fin Acorn.FeatureConstants.skillCount) (target : Assignment config) :
    FreeDispatch shape actions config criterion dimension discounts payload :=
  let previous := state.lifecycle.consumers.skills[slot.val]
  if previous.interest.sameAssignment target then
    { state with
      lifecycle := { state.lifecycle with consumers := { state.lifecycle.consumers with
        skills := state.lifecycle.consumers.skills.set slot.val
          { previous with interest := .learned target } slot.isLt } } }
  else
    { state with
      lifecycle := { state.lifecycle with consumers := { state.lifecycle.consumers with
        skills := state.lifecycle.consumers.skills.set slot.val
          (Skill.initial config criterion dimension (.learned target)) slot.isLt
        metaController := state.lifecycle.consumers.metaController.resetAction (metaOfSkill slot) } }
      predictions := state.predictions.set slot.val ModelCache.initial slot.isLt
      closing := state.closing.map fun ending =>
        if ending.slot == slot then
          { ending with oldOwner := some (ending.oldOwner.getD previous) } else ending }

theorem FreeDispatch.install_def {shape : PatchShape} {config : Config} {criterion : Criterion}
    {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload)
    (slot : Fin Acorn.FeatureConstants.skillCount) (target : Assignment config) :
    state.install slot target =
      let previous := state.lifecycle.consumers.skills[slot.val]
      if previous.interest.sameAssignment target then
        { state with
          lifecycle := { state.lifecycle with consumers := { state.lifecycle.consumers with
            skills := state.lifecycle.consumers.skills.set slot.val
              { previous with interest := .learned target } slot.isLt } } }
      else
        { state with
          lifecycle := { state.lifecycle with consumers := { state.lifecycle.consumers with
            skills := state.lifecycle.consumers.skills.set slot.val
              (Skill.initial config criterion dimension (.learned target)) slot.isLt
            metaController :=
              state.lifecycle.consumers.metaController.resetAction (metaOfSkill slot) } }
          predictions := state.predictions.set slot.val ModelCache.initial slot.isLt
          closing := state.closing.map fun ending =>
            if ending.slot == slot then
              { ending with oldOwner := some (ending.oldOwner.getD previous) } else ending } := by
  rfl

def Ensemble.release {config : Config} {criterion : Criterion} {dimension : Dimension}
    {discounts : List Discount} (ensemble : Ensemble actions config criterion dimension discounts)
    (unit : Fin config.units.count) : Ensemble actions config criterion dimension discounts :=
  { ensemble with
    skills := ensemble.skills.map fun skill =>
      if skill.interest.held.holds unit then Skill.initial config criterion dimension (.learned .neutral)
      else skill
    metaController := (List.finRange Acorn.FeatureConstants.skillCount).foldl (fun controller slot =>
      if ensemble.skills[slot.val].interest.held.holds unit then
        controller.resetAction (metaOfSkill slot)
      else controller) ensemble.metaController }

theorem Ensemble.release_def {config : Config} {criterion : Criterion} {dimension : Dimension}
    {discounts : List Discount} (ensemble : Ensemble actions config criterion dimension discounts)
    (unit : Fin config.units.count) :
    ensemble.release unit =
      { ensemble with
        skills := ensemble.skills.map fun skill =>
          if skill.interest.held.holds unit then
            Skill.initial config criterion dimension (.learned .neutral)
          else skill
        metaController :=
          (List.finRange Acorn.FeatureConstants.skillCount).foldl (fun controller slot =>
            if ensemble.skills[slot.val].interest.held.holds unit then
              controller.resetAction (metaOfSkill slot)
            else controller) ensemble.metaController } := by
  rfl

theorem Ensemble.release_skill {config : Config} {criterion : Criterion} {dimension : Dimension}
    {discounts : List Discount} (ensemble : Ensemble actions config criterion dimension discounts)
    (unit : Fin config.units.count) (slot : Fin Acorn.FeatureConstants.skillCount) :
    (ensemble.release unit).skills[slot.val] =
      if ensemble.skills[slot.val].interest.held.holds unit then
        Skill.initial config criterion dimension (.learned .neutral)
      else ensemble.skills[slot.val] := by
  simp only [Ensemble.release, Vector.getElem_map]

theorem Ensemble.release_holds {config : Config} {criterion : Criterion} {dimension : Dimension}
    {discounts : List Discount} (ensemble : Ensemble actions config criterion dimension discounts)
    (unit : Fin config.units.count) (slot : Fin Acorn.FeatureConstants.skillCount) :
    (ensemble.release unit).skills[slot.val].interest.held.holds unit = false := by
  simp only [Ensemble.release, Vector.getElem_map]
  split
  · rw [Skill.initial_interest, Interest.held_learned, Assignment.holds_neutral]
  · simp_all

theorem Ensemble.release_unheld {config : Config} {criterion : Criterion} {dimension : Dimension}
    {discounts : List Discount} (ensemble : Ensemble actions config criterion dimension discounts)
    (unit : Fin config.units.count) (unheld : ensemble.holds unit = false) :
    ensemble.release unit = ensemble := by
  have fresh (slot : Fin Acorn.FeatureConstants.skillCount) :
      ensemble.skills[slot.val].interest.held.holds unit = false := by
    rw [Ensemble.holds_def] at unheld
    have absent := List.any_eq_false.mp unheld ensemble.skills[slot.val] (by simp)
    simpa using absent
  have skills : ensemble.skills.map (fun skill =>
      if skill.interest.held.holds unit then Skill.initial config criterion dimension (.learned .neutral)
      else skill) = ensemble.skills := by
    ext index bound
    simp [fresh ⟨index, bound⟩]
  have rows (slots : List (Fin Acorn.FeatureConstants.skillCount)) :
      slots.foldl (fun controller slot =>
        if ensemble.skills[slot.val].interest.held.holds unit then
          controller.resetAction (metaOfSkill slot)
        else controller) ensemble.metaController = ensemble.metaController := by
    induction slots with
    | nil => rfl
    | cons slot rest ih =>
      simp only [List.foldl_cons, fresh slot, Bool.false_eq_true, ↓reduceIte]
      exact ih
  simp only [Ensemble.release, skills, rows]

@[expose] def Ensemble.Distinct {config : Config} {criterion : Criterion} {dimension : Dimension}
    {discounts : List Discount} (ensemble : Ensemble actions config criterion dimension discounts) : Prop :=
  Assignment.Distinct (ensemble.skills.map (·.interest.held))

theorem Ensemble.retire_distinct {config : Config} {criterion : Criterion} {dimension : Dimension}
    {discounts : List Discount} (ensemble : Ensemble actions config criterion dimension discounts)
    (feature : FeatIdx dimension) (distinct : ensemble.Distinct) : (ensemble.retire feature).Distinct := by
  apply Assignment.Distinct.mono distinct
  intro slot unit named
  simpa [Ensemble.retire_skills, Skill.retire_interest] using named

theorem Ensemble.release_distinct {config : Config} {criterion : Criterion} {dimension : Dimension}
    {discounts : List Discount} (ensemble : Ensemble actions config criterion dimension discounts)
    (unit : Fin config.units.count) (distinct : ensemble.Distinct) : (ensemble.release unit).Distinct := by
  apply Assignment.Distinct.mono distinct
  intro slot named held
  simp only [Ensemble.release, Vector.getElem_map] at held ⊢
  split at held
  · simp [Skill.initial_interest, Interest.held_learned, Assignment.identity_neutral] at held
  · exact held

def DemonBank.rankingWeights {dimension : Dimension} {discounts : List Discount}
    (bank : DemonBank dimension (.g99 :: discounts)) : WeightArray (.discounted .g99) dimension :=
  match bank with | .cons learner _ => learner.state.weights

theorem DemonBank.rankingWeights_cons {dimension : Dimension} {discounts : List Discount}
    (learner : Managed ⟨.demon, .discounted .g99⟩ dimension)
    (tail : DemonBank dimension discounts) :
    (DemonBank.cons learner tail).rankingWeights = learner.state.weights := by
  rfl

def FreeDispatch.refreshRanked {shape : PatchShape} {config : Config} {criterion : Criterion}
    {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload) :
    FreeDispatch shape actions config criterion dimension discounts payload :=
  let targets := rankAssignments dimension config state.lifecycle.consumers.demons.rankingWeights
    (state.lifecycle.consumers.skills.map (·.interest.held))
  (List.finRange Acorn.FeatureConstants.skillCount).foldl
    (fun current slot => current.install slot targets[slot.val]) state

theorem FreeDispatch.refreshRanked_def {shape : PatchShape} {config : Config} {criterion : Criterion}
    {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload) :
    state.refreshRanked =
      let targets := rankAssignments dimension config state.lifecycle.consumers.demons.rankingWeights
        (state.lifecycle.consumers.skills.map (·.interest.held))
      (List.finRange Acorn.FeatureConstants.skillCount).foldl
        (fun current slot => current.install slot targets[slot.val]) state := by
  rfl

def rankedSlots (dimension : Dimension) (config : Config)
    (weights : WeightArray (.discounted .g99) dimension) : List (FeatIdx dimension) :=
  (ranked ((rankDimension dimension).capacity - 1)
    ((List.finRange config.units.count).filterMap (candidateOfWeight config weights))).map
    fun candidate => unitFeature dimension config candidate.unit

theorem rankedSlots_def (dimension : Dimension) (config : Config)
    (weights : WeightArray (.discounted .g99) dimension) :
    rankedSlots dimension config weights =
      (ranked ((rankDimension dimension).capacity - 1)
        ((List.finRange config.units.count).filterMap (candidateOfWeight config weights))).map
        fun candidate => unitFeature dimension config candidate.unit := by
  rfl

theorem candidateOfWeight_key (dimension : Dimension) (config : Config)
    (weights : WeightArray (.discounted .g99) dimension) (unit : Fin config.units.count)
    (candidate : Candidate config) (found : candidateOfWeight config weights unit = some candidate) :
    candidate.key = (weights.get (unitFeature dimension config candidate.unit)).value.bits.toNat :=
  candidateOfWeight_key_eq config weights unit candidate found

theorem rankedSlots_nodup (dimension : Dimension) (config : Config)
    (weights : WeightArray (.discounted .g99) dimension) :
    (rankedSlots dimension config weights).Nodup := by
  unfold rankedSlots
  rw [List.Nodup, List.pairwise_map]
  refine (ranked_strict _ _).imp_of_mem ?_
  intro first second left right lower same
  obtain ⟨_, _, foundLeft⟩ := List.mem_filterMap.mp (ranked_subset _ _ first left)
  obtain ⟨_, _, foundRight⟩ := List.mem_filterMap.mp (ranked_subset _ _ second right)
  rw [candidateOfWeight_key dimension config weights _ first foundLeft,
    candidateOfWeight_key dimension config weights _ second foundRight, same] at lower
  exact Nat.lt_irrefl _ lower

theorem rankedSlots_length (dimension : Dimension) (config : Config)
    (weights : WeightArray (.discounted .g99) dimension) :
    (rankedSlots dimension config weights).length ≤ (rankDimension dimension).capacity - 1 := by
  simpa [rankedSlots] using ranked_length ((rankDimension dimension).capacity - 1)
    ((List.finRange config.units.count).filterMap (candidateOfWeight config weights))

def FreeDispatch.rerankModels {shape : PatchShape} {config : Config} {criterion : Criterion}
    {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload) :
    FreeDispatch shape actions config criterion dimension discounts payload :=
  let order := rankedSlots dimension config state.lifecycle.consumers.demons.rankingWeights
  { state with lifecycle := { state.lifecycle with consumers := { state.lifecycle.consumers with
      skills := state.lifecycle.consumers.skills.map fun skill =>
        { skill with model := skill.model.rerank order (rankedSlots_nodup dimension config
          state.lifecycle.consumers.demons.rankingWeights) } } } }

def FreeDispatch.refreshModels {shape : PatchShape} {config : Config} {criterion : Criterion}
    {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload) (assign : Bool) :
    FreeDispatch shape actions config criterion dimension discounts payload :=
  (if assign then state.refreshRanked else state).rerankModels

theorem FreeDispatch.refreshModels_assign {shape : PatchShape} {config : Config}
    {criterion : Criterion} {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload) :
    state.refreshModels true = state.refreshRanked.rerankModels := by
  rfl

theorem FreeDispatch.refreshModels_keep {shape : PatchShape} {config : Config}
    {criterion : Criterion} {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload) :
    state.refreshModels false = state.rerankModels := by
  rfl

theorem FreeDispatch.rerankModels_preserves {shape : PatchShape} {config : Config}
    {criterion : Criterion} {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload) :
    state.rerankModels.predictions = state.predictions ∧
      state.rerankModels.closing = state.closing ∧
      state.rerankModels.lifecycle.representation = state.lifecycle.representation ∧
      state.rerankModels.lifecycle.consumers.metaController =
        state.lifecycle.consumers.metaController ∧
      state.rerankModels.lifecycle.consumers.control = state.lifecycle.consumers.control ∧
      state.rerankModels.lifecycle.consumers.demons = state.lifecycle.consumers.demons := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem FreeDispatch.rerankModels_skill {shape : PatchShape} {config : Config}
    {criterion : Criterion} {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload)
    (slot : Fin Acorn.FeatureConstants.skillCount) :
    state.rerankModels.lifecycle.consumers.skills[slot.val] =
      { state.lifecycle.consumers.skills[slot.val] with
        model := state.lifecycle.consumers.skills[slot.val].model.rerank
          (rankedSlots dimension config state.lifecycle.consumers.demons.rankingWeights)
          (rankedSlots_nodup dimension config
            state.lifecycle.consumers.demons.rankingWeights) } := by
  simp [FreeDispatch.rerankModels]

theorem FreeDispatch.rerankModels_distinct {shape : PatchShape} {config : Config}
    {criterion : Criterion} {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload)
    (distinct : state.lifecycle.consumers.Distinct) :
    state.rerankModels.lifecycle.consumers.Distinct := by
  apply Assignment.Distinct.mono distinct
  intro slot unit named
  simpa [FreeDispatch.rerankModels] using named

theorem FreeDispatch.install_same {shape : PatchShape} {config : Config} {criterion : Criterion}
    {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload)
    (slot : Fin Acorn.FeatureConstants.skillCount) (target : Assignment config)
    (same : state.lifecycle.consumers.skills[slot.val].interest.sameAssignment target = true) :
    (state.install slot target).lifecycle.consumers.skills[slot.val] =
        { state.lifecycle.consumers.skills[slot.val] with interest := .learned target } ∧
      (state.install slot target).predictions = state.predictions ∧
      (state.install slot target).lifecycle.consumers.metaController =
        state.lifecycle.consumers.metaController ∧
      (state.install slot target).closing = state.closing := by
  simp [FreeDispatch.install, same]

theorem FreeDispatch.install_cache {shape : PatchShape} {config : Config} {criterion : Criterion}
    {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload)
    (slot : Fin Acorn.FeatureConstants.skillCount) (target : Assignment config)
    (changed : state.lifecycle.consumers.skills[slot.val].interest.sameAssignment target = false) :
    (state.install slot target).predictions[slot.val] = ModelCache.initial := by
  simp [FreeDispatch.install, changed]

theorem FreeDispatch.install_unlinked {shape : PatchShape} {config : Config} {criterion : Criterion}
    {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload)
    (slot : Fin Acorn.FeatureConstants.skillCount) (target : Assignment config)
    (changed : state.lifecycle.consumers.skills[slot.val].interest.sameAssignment target = false) :
    (state.install slot target).lifecycle.consumers.skills[slot.val].following = none := by
  simp [FreeDispatch.install, changed, Skill.initial_following]

theorem FreeDispatch.install_model {shape : PatchShape} {config : Config} {criterion : Criterion}
    {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload)
    (slot : Fin Acorn.FeatureConstants.skillCount) (target : Assignment config)
    (changed : state.lifecycle.consumers.skills[slot.val].interest.sameAssignment target = false) :
    (state.install slot target).lifecycle.consumers.skills[slot.val].model =
      Model.initial dimension criterion := by
  simp [FreeDispatch.install, changed, Skill.initial_model]

theorem Ensemble.release_unlinked {config : Config} {criterion : Criterion} {dimension : Dimension}
    {discounts : List Discount} (ensemble : Ensemble actions config criterion dimension discounts)
    (unit : Fin config.units.count) (slot : Fin Acorn.FeatureConstants.skillCount)
    (held : ensemble.skills[slot.val].interest.held.holds unit = true) :
    (ensemble.release unit).skills[slot.val].following = none := by
  simp [Ensemble.release, held, Skill.initial_following]

theorem FreeDispatch.install_target {shape : PatchShape} {config : Config} {criterion : Criterion}
    {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload)
    (slot : Fin Acorn.FeatureConstants.skillCount) (target : Assignment config) :
    (state.install slot target).lifecycle.consumers.skills[slot.val].interest = .learned target := by
  cases same : state.lifecycle.consumers.skills[slot.val].interest.sameAssignment target with
  | false => simp [FreeDispatch.install, same, Skill.initial_interest]
  | true => simp [FreeDispatch.install, same]

theorem FreeDispatch.install_closing_owner {shape : PatchShape} {config : Config} {criterion : Criterion}
    {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload)
    (slot : Fin Acorn.FeatureConstants.skillCount) (target : Assignment config)
    (ending : Closing actions config criterion dimension (.g99 :: discounts) payload) (closing : state.closing = some ending)
    (owns : ending.slot = slot)
    (changed : state.lifecycle.consumers.skills[slot.val].interest.sameAssignment target = false) :
    (state.install slot target).closing =
      some { ending with
        oldOwner := some (ending.oldOwner.getD state.lifecycle.consumers.skills[slot.val]) } := by
  simp [FreeDispatch.install, changed, closing, owns]

theorem FreeDispatch.install_retains_owner {shape : PatchShape} {config : Config}
    {criterion : Criterion} {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload)
    (slot : Fin Acorn.FeatureConstants.skillCount) (target : Assignment config)
    (ending : Closing actions config criterion dimension (.g99 :: discounts) payload) (closing : state.closing = some ending)
    (owner : Skill actions config criterion dimension (.g99 :: discounts)) (detached : ending.oldOwner = some owner) :
    (state.install slot target).closing = some ending := by
  simp only [FreeDispatch.install]
  split
  · exact closing
  · simp only [closing, Option.map_some]
    split
    · simp only [detached, Option.getD_some]
      congr 1
      cases ending
      simp_all
    · rfl

theorem FreeDispatch.install_representation {shape : PatchShape} {config : Config}
    {criterion : Criterion} {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload)
    (slot : Fin Acorn.FeatureConstants.skillCount) (target : Assignment config) :
    (state.install slot target).lifecycle.representation = state.lifecycle.representation := by
  simp only [FreeDispatch.install]
  split <;> rfl

theorem FreeDispatch.install_other {shape : PatchShape} {config : Config}
    {criterion : Criterion} {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload)
    (slot other : Fin Acorn.FeatureConstants.skillCount) (target : Assignment config)
    (different : other ≠ slot) :
    (state.install slot target).lifecycle.consumers.skills[other.val] =
        state.lifecycle.consumers.skills[other.val] ∧
      (state.install slot target).predictions[other.val] = state.predictions[other.val] := by
  have values : other.val ≠ slot.val := fun equal => different (Fin.ext equal)
  simp only [FreeDispatch.install]
  split <;> simp [Ne.symm values]

theorem FreeDispatch.install_preserves {shape : PatchShape} {config : Config}
    {criterion : Criterion} {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload)
    (slot : Fin Acorn.FeatureConstants.skillCount) (target : Assignment config) :
    (state.install slot target).lifecycle.consumers.demons = state.lifecycle.consumers.demons ∧
      (state.install slot target).lifecycle.consumers.control = state.lifecycle.consumers.control := by
  simp only [FreeDispatch.install]
  split <;> exact ⟨rfl, rfl⟩

theorem FreeDispatch.fold_preserves {shape : PatchShape} {config : Config}
    {criterion : Criterion} {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (slots : List (Fin Acorn.FeatureConstants.skillCount))
    (targets : Vector (Assignment config) Acorn.FeatureConstants.skillCount)
    (state : FreeDispatch shape actions config criterion dimension discounts payload) :
    (slots.foldl (fun current slot => current.install slot targets[slot.val])
      state).lifecycle.representation = state.lifecycle.representation := by
  induction slots generalizing state with
  | nil => rfl
  | cons slot rest ih =>
    exact (ih (state.install slot targets[slot.val])).trans
      (state.install_representation slot targets[slot.val])

theorem FreeDispatch.fold_demons {shape : PatchShape} {config : Config}
    {criterion : Criterion} {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (slots : List (Fin Acorn.FeatureConstants.skillCount))
    (targets : Vector (Assignment config) Acorn.FeatureConstants.skillCount)
    (state : FreeDispatch shape actions config criterion dimension discounts payload) :
    (slots.foldl (fun current slot => current.install slot targets[slot.val])
      state).lifecycle.consumers.demons = state.lifecycle.consumers.demons := by
  induction slots generalizing state with
  | nil => rfl
  | cons slot rest ih =>
    exact (ih (state.install slot targets[slot.val])).trans
      (state.install_preserves slot targets[slot.val]).1

theorem FreeDispatch.fold_target {shape : PatchShape} {config : Config}
    {criterion : Criterion} {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (slots : List (Fin Acorn.FeatureConstants.skillCount))
    (targets : Vector (Assignment config) Acorn.FeatureConstants.skillCount)
    (state : FreeDispatch shape actions config criterion dimension discounts payload)
    (slot : Fin Acorn.FeatureConstants.skillCount)
    (covered : slot ∈ slots ∨ state.lifecycle.consumers.skills[slot.val].interest = .learned targets[slot.val]) :
    (slots.foldl (fun current next => current.install next targets[next.val]) state).lifecycle.consumers.skills[slot.val].interest = .learned targets[slot.val] := by
  induction slots generalizing state with
  | nil => simpa using covered
  | cons next rest ih =>
    apply ih
    by_cases same : slot = next
    · subst next
      exact Or.inr (state.install_target slot targets[slot.val])
    · rcases covered with member | already
      · exact Or.inl ((List.mem_cons.mp member).resolve_left same)
      · exact Or.inr (by rw [(state.install_other next slot targets[next.val] same).1]; exact already)

theorem FreeDispatch.install_meta_other {shape : PatchShape} {config : Config}
    {criterion : Criterion} {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload)
    (slot other : Fin Acorn.FeatureConstants.skillCount) (target : Assignment config)
    (different : other ≠ slot) :
    (state.install slot target).lifecycle.consumers.metaController.learners[(metaOfSkill other).val] =
      state.lifecycle.consumers.metaController.learners[(metaOfSkill other).val] := by
  have values : (metaOfSkill slot).val ≠ (metaOfSkill other).val := by
    intro equal
    exact different (Fin.ext (by simp only [metaOfSkill] at equal; omega))
  simp only [FreeDispatch.install]
  split
  · rfl
  · simp [Controller.resetAction_learners, values]

theorem FreeDispatch.fold_retains {shape : PatchShape} {config : Config}
    {criterion : Criterion} {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (slots : List (Fin Acorn.FeatureConstants.skillCount))
    (targets : Vector (Assignment config) Acorn.FeatureConstants.skillCount)
    (state : FreeDispatch shape actions config criterion dimension discounts payload)
    (slot : Fin Acorn.FeatureConstants.skillCount)
    (keeps : state.lifecycle.consumers.skills[slot.val].interest.sameAssignment targets[slot.val] = true) :
    (slots.foldl (fun current next => current.install next targets[next.val]) state).lifecycle.consumers.skills[slot.val].policy =
        state.lifecycle.consumers.skills[slot.val].policy ∧
      (slots.foldl (fun current next => current.install next targets[next.val]) state).lifecycle.consumers.skills[slot.val].model =
        state.lifecycle.consumers.skills[slot.val].model ∧
      (slots.foldl (fun current next => current.install next targets[next.val]) state).predictions[slot.val] =
        state.predictions[slot.val] ∧
      (slots.foldl (fun current next => current.install next targets[next.val]) state).lifecycle.consumers.metaController.learners[(metaOfSkill slot).val] =
        state.lifecycle.consumers.metaController.learners[(metaOfSkill slot).val] := by
  induction slots generalizing state with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons next rest ih =>
    simp only [List.foldl_cons]
    by_cases same : next = slot
    · subst next
      have installed := state.install_same slot targets[slot.val] keeps
      have after := ih (state.install slot targets[slot.val]) (by
        rw [installed.1]
        exact Assignment.same_refl targets[slot.val])
      rw [installed.1] at after
      rw [installed.2.1, installed.2.2.1] at after
      exact after
    · have other := state.install_other next slot targets[next.val] (Ne.symm same)
      have row := state.install_meta_other next slot targets[next.val] (Ne.symm same)
      have after := ih (state.install next targets[next.val]) (by rw [other.1]; exact keeps)
      rw [other.1, other.2, row] at after
      exact after

theorem FreeDispatch.refresh_conserves {shape : PatchShape} {config : Config}
    {criterion : Criterion} {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload) :
    state.refreshRanked.lifecycle.representation = state.lifecycle.representation := by
  unfold FreeDispatch.refreshRanked
  exact FreeDispatch.fold_preserves _ _ _

theorem FreeDispatch.refresh_targets {shape : PatchShape} {config : Config} {criterion : Criterion}
    {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload)
    (slot : Fin Acorn.FeatureConstants.skillCount) :
    state.refreshRanked.lifecycle.consumers.skills[slot.val].interest =
      .learned (rankAssignments dimension config state.lifecycle.consumers.demons.rankingWeights
        (state.lifecycle.consumers.skills.map (·.interest.held)))[slot.val] := by
  unfold FreeDispatch.refreshRanked
  exact FreeDispatch.fold_target _ _ _ slot (Or.inl (List.mem_finRange slot))

theorem FreeDispatch.refresh_distinct {shape : PatchShape} {config : Config}
    {criterion : Criterion} {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload) :
    state.refreshRanked.lifecycle.consumers.Distinct := by
  intro left right unit leftHolds rightHolds
  simp only [Vector.getElem_map] at leftHolds rightHolds
  simp only [FreeDispatch.refresh_targets, Interest.held_learned] at leftHolds rightHolds
  exact rankAssignments_distinct dimension config _ _ left right unit leftHolds rightHolds

theorem FreeDispatch.refresh_covers {shape : PatchShape} {config : Config}
    {criterion : Criterion} {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload)
    (candidate : Candidate config)
    (member : candidate ∈ rankedCandidates dimension config
      state.lifecycle.consumers.demons.rankingWeights) :
    ∃ slot : Fin Acorn.FeatureConstants.skillCount,
      state.refreshRanked.lifecycle.consumers.skills[slot.val].interest.held.identity =
        some candidate.unit := by
  obtain ⟨slot, named⟩ := rankAssignments_covers dimension config
    state.lifecycle.consumers.demons.rankingWeights
    (state.lifecycle.consumers.skills.map (·.interest.held)) candidate member
  exact ⟨slot, by rw [state.refresh_targets slot, Interest.held_learned]; exact named⟩

theorem FreeDispatch.refresh_ranked {shape : PatchShape} {config : Config}
    {criterion : Criterion} {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload)
    (slot : Fin Acorn.FeatureConstants.skillCount) (unit : Fin config.units.count)
    (named : state.refreshRanked.lifecycle.consumers.skills[slot.val].interest.held.identity =
      some unit) :
    unit ∈ (rankedCandidates dimension config
      state.lifecycle.consumers.demons.rankingWeights).map (·.unit) := by
  rw [state.refresh_targets slot, Interest.held_learned] at named
  exact rankAssignments_ranked dimension config _ _ slot unit named

theorem FreeDispatch.refresh_full {shape : PatchShape} {config : Config}
    {criterion : Criterion} {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload)
    (full : (rankedCandidates dimension config
      state.lifecycle.consumers.demons.rankingWeights).length = Acorn.FeatureConstants.skillCount)
    (slot : Fin Acorn.FeatureConstants.skillCount) :
    ∃ unit bonus, state.refreshRanked.lifecycle.consumers.skills[slot.val].interest =
      .learned (.selected unit bonus) := by
  obtain ⟨unit, bonus, target⟩ := rankAssignments_full dimension config
    state.lifecycle.consumers.demons.rankingWeights
    (state.lifecycle.consumers.skills.map (·.interest.held)) full slot
  exact ⟨unit, bonus, by rw [state.refresh_targets slot, target]⟩

theorem FreeDispatch.refresh_occupancy {shape : PatchShape} {config : Config}
    {criterion : Criterion} {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload) :
    ((List.finRange Acorn.FeatureConstants.skillCount).filter fun slot =>
      state.refreshRanked.lifecycle.consumers.skills[slot.val].interest.held.identity.isSome).length =
        (rankedCandidates dimension config
          state.lifecycle.consumers.demons.rankingWeights).length := by
  rw [← rankAssignments_count dimension config state.lifecycle.consumers.demons.rankingWeights
    (state.lifecycle.consumers.skills.map (·.interest.held))]
  refine congrArg List.length (List.filter_congr ?_)
  intro slot _
  rw [state.refresh_targets slot, Interest.held_learned]

theorem FreeDispatch.refresh_keeps {shape : PatchShape} {config : Config} {criterion : Criterion}
    {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload)
    (slot : Fin Acorn.FeatureConstants.skillCount) (unit : Fin config.units.count) (bonus : Bonus)
    (holds : state.lifecycle.consumers.skills[slot.val].interest = .learned (.selected unit bonus))
    (ranked : unit ∈ (rankedCandidates dimension config
      state.lifecycle.consumers.demons.rankingWeights).map (·.unit))
    (first : ∀ other : Fin Acorn.FeatureConstants.skillCount, other.val < slot.val →
      state.lifecycle.consumers.skills[other.val].interest.held.identity ≠ some unit) :
    ∃ raised : Bonus,
      (rankAssignments dimension config state.lifecycle.consumers.demons.rankingWeights
        (state.lifecycle.consumers.skills.map (·.interest.held)))[slot.val] =
          .selected unit raised ∧
      bonus.value.bits.toNat ≤ raised.value.bits.toNat ∧
      state.lifecycle.consumers.skills[slot.val].interest.sameAssignment
        (rankAssignments dimension config state.lifecycle.consumers.demons.rankingWeights
          (state.lifecycle.consumers.skills.map (·.interest.held)))[slot.val] = true := by
  have held : (state.lifecycle.consumers.skills.map
      (fun skill : Skill actions config criterion dimension (.g99 :: discounts) => skill.interest.held))[slot.val] =
        .selected unit bonus := by simp [holds, Interest.held_learned]
  obtain ⟨raised, target, raises⟩ := rankAssignments_retained dimension config
    state.lifecycle.consumers.demons.rankingWeights _ slot unit bonus held ranked
    (fun other before => by simpa using first other before)
  refine ⟨raised, target, raises, ?_⟩
  rw [holds, target]
  simp [Interest.sameAssignment, Assignment.same_selected]

theorem FreeDispatch.refresh_retains {shape : PatchShape} {config : Config} {criterion : Criterion}
    {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload)
    (slot : Fin Acorn.FeatureConstants.skillCount) (unit : Fin config.units.count) (bonus : Bonus)
    (holds : state.lifecycle.consumers.skills[slot.val].interest = .learned (.selected unit bonus))
    (ranked : unit ∈ (rankedCandidates dimension config
      state.lifecycle.consumers.demons.rankingWeights).map (·.unit))
    (first : ∀ other : Fin Acorn.FeatureConstants.skillCount, other.val < slot.val →
      state.lifecycle.consumers.skills[other.val].interest.held.identity ≠ some unit) :
    state.refreshRanked.lifecycle.consumers.skills[slot.val].policy =
        state.lifecycle.consumers.skills[slot.val].policy ∧
      state.refreshRanked.lifecycle.consumers.skills[slot.val].model =
        state.lifecycle.consumers.skills[slot.val].model ∧
      state.refreshRanked.predictions[slot.val] = state.predictions[slot.val] ∧
      state.refreshRanked.lifecycle.consumers.metaController.learners[(metaOfSkill slot).val] =
        state.lifecycle.consumers.metaController.learners[(metaOfSkill slot).val] ∧
      ∃ raised : Bonus, state.refreshRanked.lifecycle.consumers.skills[slot.val].interest =
        .learned (.selected unit raised) ∧ bonus.value.bits.toNat ≤ raised.value.bits.toNat := by
  obtain ⟨raised, target, raises, keeps⟩ := state.refresh_keeps slot unit bonus holds ranked first
  have kept := FreeDispatch.fold_retains (List.finRange Acorn.FeatureConstants.skillCount) _
    state slot keeps
  exact ⟨kept.1, kept.2.1, kept.2.2.1, kept.2.2.2, raised,
    (state.refresh_targets slot).trans (by rw [target]), raises⟩

theorem FreeDispatch.refresh_demons {shape : PatchShape} {config : Config} {criterion : Criterion}
    {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload) :
    state.refreshRanked.lifecycle.consumers.demons = state.lifecycle.consumers.demons := by
  unfold FreeDispatch.refreshRanked
  exact FreeDispatch.fold_demons _ _ _

theorem FreeDispatch.refreshModels_distinct {shape : PatchShape} {config : Config}
    {criterion : Criterion} {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload) (assign : Bool)
    (distinct : state.lifecycle.consumers.Distinct) :
    (state.refreshModels assign).lifecycle.consumers.Distinct := by
  cases assign with
  | false =>
    rw [FreeDispatch.refreshModels_keep]
    exact state.rerankModels_distinct distinct
  | true =>
    rw [FreeDispatch.refreshModels_assign]
    exact state.refreshRanked.rerankModels_distinct state.refresh_distinct

theorem FreeDispatch.refreshModels_interest {shape : PatchShape} {config : Config}
    {criterion : Criterion} {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload)
    (slot : Fin Acorn.FeatureConstants.skillCount) :
    (state.refreshModels true).lifecycle.consumers.skills[slot.val].interest =
      state.refreshRanked.lifecycle.consumers.skills[slot.val].interest := by
  simp only [FreeDispatch.refreshModels_assign, FreeDispatch.rerankModels_skill]

theorem FreeDispatch.refreshModels_retains {shape : PatchShape} {config : Config}
    {criterion : Criterion} {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload) (assign : Bool)
    (slot : Fin Acorn.FeatureConstants.skillCount) (unit : Fin config.units.count) (bonus : Bonus)
    (holds : state.lifecycle.consumers.skills[slot.val].interest = .learned (.selected unit bonus))
    (ranked : unit ∈ (rankedCandidates dimension config
      state.lifecycle.consumers.demons.rankingWeights).map (·.unit))
    (first : ∀ other : Fin Acorn.FeatureConstants.skillCount, other.val < slot.val →
      state.lifecycle.consumers.skills[other.val].interest.held.identity ≠ some unit) :
    (state.refreshModels assign).lifecycle.consumers.skills[slot.val].policy =
        state.lifecycle.consumers.skills[slot.val].policy ∧
      (state.refreshModels assign).predictions[slot.val] = state.predictions[slot.val] ∧
      (state.refreshModels assign).lifecycle.consumers.metaController.learners[(metaOfSkill slot).val] =
        state.lifecycle.consumers.metaController.learners[(metaOfSkill slot).val] ∧
      ∃ raised : Bonus, (state.refreshModels assign).lifecycle.consumers.skills[slot.val].interest =
        .learned (.selected unit raised) ∧ bonus.value.bits.toNat ≤ raised.value.bits.toNat := by
  cases assign with
  | false =>
    rw [FreeDispatch.refreshModels_keep]
    have reranked := state.rerankModels_skill slot
    refine ⟨?_, rfl, rfl, bonus, ?_, Nat.le_refl _⟩
    · simp only [reranked]
    · simp only [reranked]
      exact holds
  | true =>
    rw [FreeDispatch.refreshModels_assign]
    have kept := state.refresh_retains slot unit bonus holds ranked first
    obtain ⟨raised, interest, raises⟩ := kept.2.2.2.2
    have reranked := state.refreshRanked.rerankModels_skill slot
    have preserved := state.refreshRanked.rerankModels_preserves
    refine ⟨?_, ?_, ?_, raised, ?_, raises⟩
    · rw [reranked]
      exact kept.1
    · rw [preserved.1]
      exact kept.2.2.1
    · rw [preserved.2.2.2.1]
      exact kept.2.2.2.1
    · rw [reranked]
      exact interest

theorem FreeDispatch.refreshModels_model {shape : PatchShape} {config : Config}
    {criterion : Criterion} {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload) (assign : Bool)
    (slot : Fin Acorn.FeatureConstants.skillCount) (unit : Fin config.units.count) (bonus : Bonus)
    (holds : state.lifecycle.consumers.skills[slot.val].interest = .learned (.selected unit bonus))
    (ranked : unit ∈ (rankedCandidates dimension config
      state.lifecycle.consumers.demons.rankingWeights).map (·.unit))
    (first : ∀ other : Fin Acorn.FeatureConstants.skillCount, other.val < slot.val →
      state.lifecycle.consumers.skills[other.val].interest.held.identity ≠ some unit) :
    (state.refreshModels assign).lifecycle.consumers.skills[slot.val].model =
      state.lifecycle.consumers.skills[slot.val].model.rerank
        (rankedSlots dimension config state.lifecycle.consumers.demons.rankingWeights)
        (rankedSlots_nodup dimension config
          state.lifecycle.consumers.demons.rankingWeights) := by
  cases assign with
  | false => simp only [FreeDispatch.refreshModels_keep, state.rerankModels_skill slot]
  | true =>
    have kept := (state.refresh_retains slot unit bonus holds ranked first).2.1
    rw [FreeDispatch.refreshModels_assign, state.refreshRanked.rerankModels_skill slot,
      state.refresh_demons, kept]

theorem FreeDispatch.install_closing_slot_eq
    {shape : PatchShape} {config : Config} {criterion : Criterion}
    {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload)
    (slot : Fin Acorn.FeatureConstants.skillCount) (target : Assignment config) :
    (state.install slot target).closing.map (·.slot) = state.closing.map (·.slot) := by
  unfold FreeDispatch.install
  dsimp only
  split
  · rfl
  · simp only [Option.map_map]
    congr 1
    funext closing
    dsimp only [Function.comp_apply]
    split <;> rfl

theorem FreeDispatch.refresh_closing_slot_eq
    {shape : PatchShape} {config : Config} {criterion : Criterion}
    {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload) :
    state.refreshRanked.closing.map (·.slot) = state.closing.map (·.slot) := by
  simp only [FreeDispatch.refreshRanked]
  generalize rankAssignments dimension config state.lifecycle.consumers.demons.rankingWeights
    (state.lifecycle.consumers.skills.map (·.interest.held)) = targets
  have fold (slots : List (Fin Acorn.FeatureConstants.skillCount))
      (current : FreeDispatch shape actions config criterion dimension discounts payload) :
      (slots.foldl (fun next slot => next.install slot targets[slot.val]) current).closing.map (·.slot) =
        current.closing.map (·.slot) := by
    induction slots generalizing current with
    | nil => rfl
    | cons slot tail ih =>
      exact (ih (current.install slot targets[slot.val])).trans
        (current.install_closing_slot_eq slot _)
  exact fold _ _

theorem FreeDispatch.install_following_preserved
    {shape : PatchShape} {config : Config} {criterion : Criterion}
    {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload)
    (slot : Fin Acorn.FeatureConstants.skillCount) (target : Assignment config)
    (unlinked : ∀ index : Fin Acorn.FeatureConstants.skillCount,
      (state.lifecycle.consumers.skills.get index).following = none) :
    ∀ index : Fin Acorn.FeatureConstants.skillCount,
      ((state.install slot target).lifecycle.consumers.skills.get index).following = none := by
  intro index
  unfold FreeDispatch.install
  dsimp only
  split
  · change ((state.lifecycle.consumers.skills.set slot.val _ slot.isLt)[index.val]).following = none
    simp only [Vector.getElem_set]
    split
    · exact unlinked slot
    · exact unlinked index
  · change ((state.lifecycle.consumers.skills.set slot.val _ slot.isLt)[index.val]).following = none
    simp only [Vector.getElem_set]
    split
    · exact Skill.initial_following ..
    · exact unlinked index

theorem FreeDispatch.refresh_following_preserved
    {shape : PatchShape} {config : Config} {criterion : Criterion}
    {dimension : Dimension} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape actions config criterion dimension discounts payload)
    (unlinked : ∀ index : Fin Acorn.FeatureConstants.skillCount,
      (state.lifecycle.consumers.skills.get index).following = none) :
    ∀ index : Fin Acorn.FeatureConstants.skillCount,
      (state.refreshRanked.lifecycle.consumers.skills.get index).following = none := by
  simp only [FreeDispatch.refreshRanked]
  generalize rankAssignments dimension config state.lifecycle.consumers.demons.rankingWeights
    (state.lifecycle.consumers.skills.map (·.interest.held)) = targets
  have fold (slots : List (Fin Acorn.FeatureConstants.skillCount))
      (current : FreeDispatch shape actions config criterion dimension discounts payload)
      (valid : ∀ index : Fin Acorn.FeatureConstants.skillCount,
        (current.lifecycle.consumers.skills.get index).following = none) :
      ∀ index : Fin Acorn.FeatureConstants.skillCount,
        ((slots.foldl (fun next slot => next.install slot targets[slot.val])
          current).lifecycle.consumers.skills.get index).following = none := by
    induction slots generalizing current with
    | nil => exact valid
    | cons slot tail ih => exact ih _ (current.install_following_preserved slot _ valid)
  exact fold _ _ unlinked

end Acorn.Features
