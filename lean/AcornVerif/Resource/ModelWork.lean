module

public import AcornPrimitives.Models
public import AcornVerif.Resource.ControlWork

@[expose] public section

namespace AcornVerif.Resource.Twin

open Acorn Acorn.Features

variable {dimension : Dimension} {criterion : Criterion} {count : Word.Count}

abbrev inputBound (κ : Costs) (width : Nat) : Nat :=
  κ .insert + (Library.contains.control (κ .visit + κ .compare) width +
    Library.append.control (κ .visit) width)

theorem insertCosted_within (κ : Costs) (active : SwiftTd.ActiveSet dimension)
    (index : FeatIdx dimension) :
    (insertCosted active index).Within κ (inputBound κ active.indices.length) :=
  Features.insertCosted_within κ active index

def insert (κ : Costs) (active : SwiftTd.ActiveSet dimension) (index : FeatIdx dimension) :
    Costed (SwiftTd.ActiveSet dimension) :=
  ⟨Features.insert active index, inputBound κ active.indices.length⟩

theorem insert_val (κ : Costs) (active : SwiftTd.ActiveSet dimension)
    (index : FeatIdx dimension) : (insert κ active index).val = Features.insert active index :=
  rfl

theorem insert_work (κ : Costs) (active : SwiftTd.ActiveSet dimension)
    (index : FeatIdx dimension) :
    (insert κ active index).work ≤ inputBound κ active.indices.length :=
  Nat.le_refl _

theorem insert_costed (κ : Costs) (active : SwiftTd.ActiveSet dimension)
    (index : FeatIdx dimension) :
    (insertCosted active index).Within κ (insert κ active index).work :=
  insertCosted_within κ active index

theorem modelInputCosted_within (κ : Costs) (criterion : Criterion)
    (base : SwiftTd.ActiveSet dimension) (age : ModelAge) :
    (modelInputCosted criterion base age).Within κ
      (κ .hashFeature + inputBound κ base.indices.length) :=
  Features.modelInputCosted_within κ criterion base age

def modelInput (κ : Costs) (criterion : Criterion) (base : SwiftTd.ActiveSet dimension)
    (age : ModelAge) : Costed (SwiftTd.ActiveSet dimension) :=
  ⟨Features.modelInput criterion base age, κ .hashFeature + inputBound κ base.indices.length⟩

theorem modelInput_val (κ : Costs) (criterion : Criterion) (base : SwiftTd.ActiveSet dimension)
    (age : ModelAge) :
    (modelInput κ criterion base age).val = Features.modelInput criterion base age := rfl

theorem modelInput_work (κ : Costs) (criterion : Criterion) (base : SwiftTd.ActiveSet dimension)
    (age : ModelAge) :
    (modelInput κ criterion base age).work ≤
      κ .hashFeature + inputBound κ base.indices.length :=
  Nat.le_refl _

theorem modelInput_costed (κ : Costs) (criterion : Criterion)
    (base : SwiftTd.ActiveSet dimension) (age : ModelAge) :
    (modelInputCosted criterion base age).Within κ (modelInput κ criterion base age).work :=
  modelInputCosted_within κ criterion base age

theorem modelInput_length (criterion : Criterion) (base : SwiftTd.ActiveSet dimension)
    (age : ModelAge) :
    (Features.modelInput criterion base age).indices.length ≤ base.indices.length + 1 := by
  rw [Features.modelInput_def]
  cases criterion
  · exact Nat.le_succ _
  · exact insert_length base _

theorem activeCosted_within (κ : Costs) (ranked : RankedFeatures dimension)
    (features : SwiftTd.ActiveSet dimension) :
    (ranked.activeCosted features).Within κ
      (Library.filterMap.work (κ .visit) features.indices.length (κ .position)) :=
  ranked.activeCosted_within κ features

def rankedActive (κ : Costs) (ranked : RankedFeatures dimension)
    (features : SwiftTd.ActiveSet dimension) :
    Costed (SwiftTd.ActiveSet (rankDimension dimension)) :=
  ⟨ranked.active features,
    Library.filterMap.work (κ .visit) features.indices.length (κ .position)⟩

theorem rankedActive_work (κ : Costs) (ranked : RankedFeatures dimension)
    (features : SwiftTd.ActiveSet dimension) :
    (rankedActive κ ranked features).work ≤
      Library.filterMap.work (κ .visit) features.indices.length (κ .position) :=
  Nat.le_refl _

theorem rankedActive_costed (κ : Costs) (ranked : RankedFeatures dimension)
    (features : SwiftTd.ActiveSet dimension) :
    (ranked.activeCosted features).Within κ (rankedActive κ ranked features).work :=
  activeCosted_within κ ranked features

abbrev rowInputBound (κ : Costs) (width : Nat) : Nat :=
  (Library.filterMap.work (κ .visit) width (κ .position)) +
    (κ .rankWidth + (κ .rankWidth + inputBound κ width))

theorem inputCosted_within (κ : Costs) (ranked : RankedFeatures dimension)
    (features : SwiftTd.ActiveSet dimension) :
    (ranked.inputCosted features).Within κ (rowInputBound κ features.indices.length) :=
  ranked.inputCosted_within κ features

def rankedInput (κ : Costs) (ranked : RankedFeatures dimension)
    (features : SwiftTd.ActiveSet dimension) :
    Costed (SwiftTd.ActiveSet (rankDimension dimension)) :=
  ⟨ranked.input features, rowInputBound κ features.indices.length⟩

theorem rankedInput_val (κ : Costs) (ranked : RankedFeatures dimension)
    (features : SwiftTd.ActiveSet dimension) :
    (rankedInput κ ranked features).val = ranked.input features := rfl

theorem rankedInput_work (κ : Costs) (ranked : RankedFeatures dimension)
    (features : SwiftTd.ActiveSet dimension) :
    (rankedInput κ ranked features).work ≤ rowInputBound κ features.indices.length :=
  Nat.le_refl _

theorem rankedInput_costed (κ : Costs) (ranked : RankedFeatures dimension)
    (features : SwiftTd.ActiveSet dimension) :
    (ranked.inputCosted features).Within κ (rankedInput κ ranked features).work :=
  inputCosted_within κ ranked features

abbrev occupiedBound (κ : Costs) (width : Nat) : Nat :=
  κ .rankWidth + Library.finRange.control (κ .visit) width +
    (Library.filterMap.work (κ .visit) width (κ .read))

theorem occupiedCosted_within (κ : Costs) (ranked : RankedFeatures dimension) :
    ranked.occupiedCosted.Within κ (occupiedBound κ (rankDimension dimension).capacity) :=
  ranked.occupiedCosted_within κ

def occupied (κ : Costs) (ranked : RankedFeatures dimension) :
    Costed (List (RankIdx dimension × FeatIdx dimension)) :=
  ⟨ranked.occupied, occupiedBound κ (rankDimension dimension).capacity⟩

theorem occupied_val (κ : Costs) (ranked : RankedFeatures dimension) :
    (occupied κ ranked).val = ranked.occupied := rfl

theorem occupied_work (κ : Costs) (ranked : RankedFeatures dimension) :
    (occupied κ ranked).work ≤ occupiedBound κ (rankDimension dimension).capacity :=
  Nat.le_refl _

theorem occupied_costed (κ : Costs) (ranked : RankedFeatures dimension) :
    ranked.occupiedCosted.Within κ (occupied κ ranked).work :=
  occupiedCosted_within κ ranked

abbrev indicatorBound (κ : Costs) (width positions : Nat) : Nat :=
  (Library.filterMap.work (κ .visit) width (κ .position)) +
    (κ .rankWidth + Library.replicate.control (κ .visit) positions) +
    Library.foldl.work (κ .visit) width (κ .write)

theorem indicatorCosted_within (κ : Costs) (ranked : RankedFeatures dimension)
    (features : SwiftTd.ActiveSet dimension) :
    (ranked.indicatorCosted features).Within κ
      (indicatorBound κ features.indices.length (rankDimension dimension).capacity) :=
  ranked.indicatorCosted_within κ features

def indicator (κ : Costs) (ranked : RankedFeatures dimension)
    (features : SwiftTd.ActiveSet dimension) :
    Costed (Vector Expectation (rankDimension dimension).capacity) :=
  ⟨ranked.indicator features,
    indicatorBound κ features.indices.length (rankDimension dimension).capacity⟩

theorem indicator_val (κ : Costs) (ranked : RankedFeatures dimension)
    (features : SwiftTd.ActiveSet dimension) :
    (indicator κ ranked features).val = ranked.indicator features := rfl

theorem indicator_work (κ : Costs) (ranked : RankedFeatures dimension)
    (features : SwiftTd.ActiveSet dimension) :
    (indicator κ ranked features).work ≤
      indicatorBound κ features.indices.length (rankDimension dimension).capacity :=
  Nat.le_refl _

theorem indicator_costed (κ : Costs) (ranked : RankedFeatures dimension)
    (features : SwiftTd.ActiveSet dimension) :
    (ranked.indicatorCosted features).Within κ (indicator κ ranked features).work :=
  indicatorCosted_within κ ranked features

abbrev rankedValuesBound (κ : Costs) (positions : Nat) : Nat :=
  occupiedBound κ positions +
    Library.vectorMap.work (κ .visit) metaCount.word.toNat
      (Library.foldl.work (κ .visit) positions (κ .productTerm))

theorem rankedValuesCosted_within (κ : Costs) (value : ValueFunction criterion dimension)
    (ranked : RankedFeatures dimension)
    (expected : Vector Expectation (rankDimension dimension).capacity) :
    (value.rankedValuesCosted ranked expected).Within κ
      (rankedValuesBound κ (rankDimension dimension).capacity) :=
  value.rankedValuesCosted_within κ ranked expected

def rankedValues (κ : Costs) (value : ValueFunction criterion dimension)
    (ranked : RankedFeatures dimension)
    (expected : Vector Expectation (rankDimension dimension).capacity) :
    Costed (Vector Binary32 metaCount.word.toNat) :=
  ⟨value.rankedValues ranked expected, rankedValuesBound κ (rankDimension dimension).capacity⟩

theorem rankedValues_val (κ : Costs) (value : ValueFunction criterion dimension)
    (ranked : RankedFeatures dimension)
    (expected : Vector Expectation (rankDimension dimension).capacity) :
    (rankedValues κ value ranked expected).val = value.rankedValues ranked expected := rfl

theorem rankedValues_work (κ : Costs) (value : ValueFunction criterion dimension)
    (ranked : RankedFeatures dimension)
    (expected : Vector Expectation (rankDimension dimension).capacity) :
    (rankedValues κ value ranked expected).work ≤
      rankedValuesBound κ (rankDimension dimension).capacity :=
  Nat.le_refl _

theorem rankedValues_costed (κ : Costs) (value : ValueFunction criterion dimension)
    (ranked : RankedFeatures dimension)
    (expected : Vector Expectation (rankDimension dimension).capacity) :
    (value.rankedValuesCosted ranked expected).Within κ
      (rankedValues κ value ranked expected).work :=
  rankedValuesCosted_within κ value ranked expected

abbrev comparisonBound (κ : Costs) (size : Nat) : Nat := expectedBound κ size + bestBound κ size

theorem comparisonValueCosted_within (κ : Costs) (criterion : Criterion)
    (policy : PolicySnapshot count) :
    (comparisonValueCosted criterion policy).Within κ (comparisonBound κ count.word.toNat) :=
  Features.comparisonValueCosted_within κ criterion policy
    (expectedCosted_within κ policy) (bestCosted_within κ policy)

def comparisonValue (κ : Costs) (criterion : Criterion) (policy : PolicySnapshot count) :
    Costed Binary32 :=
  ⟨Features.comparisonValue criterion policy, comparisonBound κ count.word.toNat⟩

theorem comparisonValue_val (κ : Costs) (criterion : Criterion) (policy : PolicySnapshot count) :
    (comparisonValue κ criterion policy).val = Features.comparisonValue criterion policy := rfl

theorem comparisonValue_work (κ : Costs) (criterion : Criterion) (policy : PolicySnapshot count) :
    (comparisonValue κ criterion policy).work ≤ comparisonBound κ count.word.toNat :=
  Nat.le_refl _

theorem comparisonValue_costed (κ : Costs) (criterion : Criterion)
    (policy : PolicySnapshot count) :
    (comparisonValueCosted criterion policy).Within κ
      (comparisonValue κ criterion policy).work :=
  comparisonValueCosted_within κ criterion policy

abbrev expectedAtBound (κ : Costs) (positions width : Nat) : Nat :=
  Library.vectorMap.work (κ .visit) positions
    (Library.foldl.work (κ .visit) width (κ .sumTerm) + κ .project)

theorem expectedAtCosted_within (κ : Costs) (transition : Transition dimension criterion)
    (input : SwiftTd.ActiveSet (rankDimension dimension)) :
    (transition.expectedAtCosted input).Within κ
      (expectedAtBound κ (rankDimension dimension).capacity input.indices.length) :=
  transition.expectedAtCosted_within κ input

def expectedAt (κ : Costs) (transition : Transition dimension criterion)
    (input : SwiftTd.ActiveSet (rankDimension dimension)) :
    Costed (Vector Expectation (rankDimension dimension).capacity) :=
  ⟨transition.expectedAt input,
    expectedAtBound κ (rankDimension dimension).capacity input.indices.length⟩

theorem expectedAt_val (κ : Costs) (transition : Transition dimension criterion)
    (input : SwiftTd.ActiveSet (rankDimension dimension)) :
    (expectedAt κ transition input).val = transition.expectedAt input := rfl

theorem expectedAt_work (κ : Costs) (transition : Transition dimension criterion)
    (input : SwiftTd.ActiveSet (rankDimension dimension)) :
    (expectedAt κ transition input).work ≤
      expectedAtBound κ (rankDimension dimension).capacity input.indices.length :=
  Nat.le_refl _

theorem expectedAt_costed (κ : Costs) (transition : Transition dimension criterion)
    (input : SwiftTd.ActiveSet (rankDimension dimension)) :
    (transition.expectedAtCosted input).Within κ (expectedAt κ transition input).work :=
  expectedAtCosted_within κ transition input

abbrev outcomeValuesBound (κ : Costs) (positions width : Nat) : Nat :=
  rowInputBound κ width + expectedAtBound κ positions (width + 1) +
    rankedValuesBound κ positions +
    Library.ofFn.work (κ .visit) metaCount.word.toNat
      (Library.foldl.work (κ .visit) (width + 1) (κ .sumTerm) + κ .outcomeValue)

theorem expectedAtBound_mono (κ : Costs) (positions : Nat) {width limit : Nat}
    (fits : width ≤ limit) :
    expectedAtBound κ positions width ≤ expectedAtBound κ positions limit :=
  Library.vectorMap.work_mono (Nat.le_refl _)
    (Nat.add_le_add_right (Library.foldl.work_mono fits (Nat.le_refl _)) _)

theorem outcomeValuesCosted_within (κ : Costs) (transition : Transition dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (shared : Binary32) :
    (transition.outcomeValuesCosted value features shared).Within κ
      (outcomeValuesBound κ (rankDimension dimension).capacity features.indices.length) := by
  have width := transition.ranked.input_length features
  refine (transition.outcomeValuesCosted_within κ value features shared
    (inputCosted_within κ transition.ranked features)
    ((expectedAtCosted_within κ transition (transition.ranked.input features)).mono
      (expectedAtBound_mono κ (rankDimension dimension).capacity width))
    (rankedValuesCosted_within κ value transition.ranked
      (transition.expectedAt (transition.ranked.input features)))
    (fun action => (linearPredictionCosted_within κ (transition.deviations.get action).state
      (transition.ranked.input features)).mono
      (Library.foldl.work_mono (visit := κ .visit) width (Nat.le_refl (κ .sumTerm))))).mono ?_
  simp only [outcomeValuesBound]
  omega

def outcomeValues (κ : Costs) (transition : Transition dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (shared : Binary32) : Costed (Vector Binary32 metaCount.word.toNat) :=
  ⟨transition.outcomeValues value features shared,
    outcomeValuesBound κ (rankDimension dimension).capacity features.indices.length⟩

theorem outcomeValues_val (κ : Costs) (transition : Transition dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (shared : Binary32) :
    (outcomeValues κ transition value features shared).val =
      transition.outcomeValues value features shared := rfl

theorem outcomeValues_work (κ : Costs) (transition : Transition dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (shared : Binary32) :
    (outcomeValues κ transition value features shared).work ≤
      outcomeValuesBound κ (rankDimension dimension).capacity features.indices.length :=
  Nat.le_refl _

theorem outcomeValues_costed (κ : Costs) (transition : Transition dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (shared : Binary32) :
    (transition.outcomeValuesCosted value features shared).Within κ
      (outcomeValues κ transition value features shared).work :=
  outcomeValuesCosted_within κ transition value features shared

abbrev lookaheadBound (κ : Costs) (positions width : Nat) : Nat :=
  outcomeValuesBound κ positions width + comparisonBound κ metaCount.word.toNat

theorem lookaheadCosted_within (κ : Costs) (transition : Transition dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (shared : Binary32) :
    (transition.lookaheadCosted value features shared).Within κ
      (lookaheadBound κ (rankDimension dimension).capacity features.indices.length) :=
  transition.lookaheadCosted_within κ value features shared
    (outcomeValuesCosted_within κ transition value features shared)
    (fun policy => comparisonValueCosted_within κ criterion policy)

def lookahead (κ : Costs) (transition : Transition dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (shared : Binary32) : Costed Binary32 :=
  ⟨transition.lookahead value features shared,
    lookaheadBound κ (rankDimension dimension).capacity features.indices.length⟩

theorem lookahead_val (κ : Costs) (transition : Transition dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (shared : Binary32) :
    (lookahead κ transition value features shared).val =
      transition.lookahead value features shared := rfl

theorem lookahead_work (κ : Costs) (transition : Transition dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (shared : Binary32) :
    (lookahead κ transition value features shared).work ≤
      lookaheadBound κ (rankDimension dimension).capacity features.indices.length :=
  Nat.le_refl _

theorem lookahead_costed (κ : Costs) (transition : Transition dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (shared : Binary32) :
    (transition.lookaheadCosted value features shared).Within κ
      (lookahead κ transition value features shared).work :=
  lookaheadCosted_within κ transition value features shared

abbrev predictBound (κ : Costs) (positions width : Nat) : Nat :=
  κ .hashFeature + inputBound κ width +
    (3 * Library.foldl.work (κ .visit) (width + 1) (κ .sumTerm) +
      lookaheadBound κ positions width + κ .prediction)

theorem predictCosted_within (κ : Costs) (model : Model dimension criterion)
    (value : ValueFunction criterion dimension) (base : SwiftTd.ActiveSet dimension)
    (age : ModelAge) :
    (model.predictCosted value base age).Within κ
      (predictBound κ (rankDimension dimension).capacity base.indices.length) := by
  have width := modelInput_length criterion base age
  exact model.predictCosted_within κ value base age
    (modelInputCosted_within κ criterion base age)
    (fun learner =>
      (learner.predictCosted_within κ (Features.modelInput criterion base age)).mono
        (Library.foldl.work_mono width (Nat.le_refl (κ .sumTerm))))
    (fun learner =>
      (linearPredictionCosted_within κ learner (Features.modelInput criterion base age)).mono
        (Library.foldl.work_mono width (Nat.le_refl (κ .sumTerm))))
    (fun t shared => lookaheadCosted_within κ t value base shared)

def predict (κ : Costs) (model : Model dimension criterion)
    (value : ValueFunction criterion dimension) (base : SwiftTd.ActiveSet dimension)
    (age : ModelAge) : Costed (ModelPrediction criterion) :=
  ⟨model.predict value base age, predictBound κ (rankDimension dimension).capacity
    base.indices.length⟩

theorem predict_val (κ : Costs) (model : Model dimension criterion)
    (value : ValueFunction criterion dimension) (base : SwiftTd.ActiveSet dimension)
    (age : ModelAge) : (predict κ model value base age).val = model.predict value base age := rfl

theorem predict_work (κ : Costs) (model : Model dimension criterion)
    (value : ValueFunction criterion dimension) (base : SwiftTd.ActiveSet dimension)
    (age : ModelAge) :
    (predict κ model value base age).work ≤
      predictBound κ (rankDimension dimension).capacity base.indices.length :=
  Nat.le_refl _

theorem predict_costed (κ : Costs) (model : Model dimension criterion)
    (value : ValueFunction criterion dimension) (base : SwiftTd.ActiveSet dimension)
    (age : ModelAge) :
    (model.predictCosted value base age).Within κ (predict κ model value base age).work :=
  predictCosted_within κ model value base age

theorem secondLoopBound_mono (κ : Costs) {width limit : Nat} (fits : width ≤ limit) :
    secondLoopBound κ width ≤ secondLoopBound κ limit := by
  have := Library.map.work_mono (visit := κ .visit) fits (Nat.le_refl (κ .read))
  have := Library.foldl.work_mono (visit := κ .visit) fits (Nat.le_refl (κ .sumTerm))
  have := pass_mono (visit := κ .visit) fits (Nat.le_refl (κ .secondElement))
  simp only [secondLoopBound]
  omega

theorem beginBound_mono (κ : Costs) (capacity : Nat) {width limit : Nat} (fits : width ≤ limit) :
    beginBound κ capacity width ≤ beginBound κ capacity limit := by
  have := Library.foldl.work_mono (visit := κ .visit) fits (Nat.le_refl (κ .sumTerm))
  have := secondLoopBound_mono κ fits
  simp only [beginBound]
  omega

theorem stepBound_mono (κ : Costs) (count : Nat) {width limit : Nat} (fits : width ≤ limit) :
    stepBound κ count width ≤ stepBound κ count limit := by
  have := Library.foldl.work_mono (visit := κ .visit) fits (Nat.le_refl (κ .sumTerm))
  have := secondLoopBound_mono κ fits
  simp only [stepBound]
  omega

theorem applyCosted_capacity (κ : Costs) {learnerConfig : Acorn.Config} {space : Dimension}
    (learner : Managed learnerConfig space) (entry : SwiftTd.Entry space)
    (permitted : SwiftTd.Permitted entry learner.phase) :
    (learner.applyCosted entry permitted).Within κ
      (κ .managedEntry + entryBound κ space.capacity space.capacity entry) :=
  (managedApply_costed κ learner entry permitted).mono
    (managedApply_work κ learner entry permitted)

abbrev updateRowsBound (κ : Costs) (positions rowBound deviationBound : Nat) : Nat :=
  Library.mapFinIdx.work (κ .visit) positions rowBound +
    (Library.mapFinIdx.work (κ .visit) metaCount.word.toNat deviationBound + κ .modelClose)

theorem updateRowsCosted_within (κ : Costs) (transition : Transition dimension criterion)
    (update : RankIdx dimension → Managed (criterion.config .demon) (rankDimension dimension) →
      Acorn.Costed (Managed (criterion.config .demon) (rankDimension dimension)))
    (deviate : Action metaCount.word.toNat →
      Managed (criterion.config .demon) (rankDimension dimension) →
      Acorn.Costed (Managed (criterion.config .demon) (rankDimension dimension)))
    (rowBound deviationBound : Nat)
    (rowFits : ∀ position row, (update position row).Within κ rowBound)
    (deviationFits : ∀ action learner, (deviate action learner).Within κ deviationBound) :
    (transition.updateRowsCosted update deviate).Within κ
      (updateRowsBound κ (rankDimension dimension).capacity rowBound deviationBound) :=
  transition.updateRowsCosted_within κ update deviate rowBound deviationBound rowFits deviationFits

abbrev transitionBeginBound (κ : Costs) (positions width : Nat) : Nat :=
  rowInputBound κ width + (κ .rankWidth + updateRowsBound κ positions
    (κ .managedEntry + beginBound κ positions (width + 1))
    (κ .managedEntry + beginBound κ positions (width + 1)))

theorem transitionBeginCosted_within (κ : Costs) (transition : Transition dimension criterion)
    (features : SwiftTd.ActiveSet dimension) :
    (transition.beginCosted features).Within κ
      (transitionBeginBound κ (rankDimension dimension).capacity features.indices.length) := by
  have width := transition.ranked.input_length features
  exact transition.beginCosted_within κ features
    (inputCosted_within κ transition.ranked features)
    fun row => (applyCosted_capacity κ row _ _).mono
      (Nat.add_le_add_left (beginBound_mono κ _ width) _)

def transitionBegin (κ : Costs) (transition : Transition dimension criterion)
    (features : SwiftTd.ActiveSet dimension) : Costed (Transition dimension criterion) :=
  ⟨transition.begin features,
    transitionBeginBound κ (rankDimension dimension).capacity features.indices.length⟩

theorem transitionBegin_val (κ : Costs) (transition : Transition dimension criterion)
    (features : SwiftTd.ActiveSet dimension) :
    (transitionBegin κ transition features).val = transition.begin features := rfl

theorem transitionBegin_work (κ : Costs) (transition : Transition dimension criterion)
    (features : SwiftTd.ActiveSet dimension) :
    (transitionBegin κ transition features).work ≤
      transitionBeginBound κ (rankDimension dimension).capacity features.indices.length :=
  Nat.le_refl _

theorem transitionBegin_costed (κ : Costs) (transition : Transition dimension criterion)
    (features : SwiftTd.ActiveSet dimension) :
    (transition.beginCosted features).Within κ (transitionBegin κ transition features).work :=
  transitionBeginCosted_within κ transition features

abbrev transitionStepBound (κ : Costs) (positions width : Nat) : Nat :=
  rowInputBound κ width + (κ .rankWidth + updateRowsBound κ positions
    (κ .managedEntry + stepBound κ positions (width + 1))
    (κ .managedEntry + stepBound κ positions (width + 1)))

theorem transitionStepCosted_within (κ : Costs) (transition : Transition dimension criterion)
    (features : SwiftTd.ActiveSet dimension) :
    (transition.stepCosted features).Within κ
      (transitionStepBound κ (rankDimension dimension).capacity features.indices.length) := by
  have width := transition.ranked.input_length features
  exact transition.stepCosted_within κ features
    (inputCosted_within κ transition.ranked features)
    fun row => (applyCosted_capacity κ row _ _).mono
      (Nat.add_le_add_left (stepBound_mono κ _ width) _)

def transitionStep (κ : Costs) (transition : Transition dimension criterion)
    (features : SwiftTd.ActiveSet dimension) : Costed (Transition dimension criterion) :=
  ⟨transition.step features,
    transitionStepBound κ (rankDimension dimension).capacity features.indices.length⟩

theorem transitionStep_val (κ : Costs) (transition : Transition dimension criterion)
    (features : SwiftTd.ActiveSet dimension) :
    (transitionStep κ transition features).val = transition.step features := rfl

theorem transitionStep_work (κ : Costs) (transition : Transition dimension criterion)
    (features : SwiftTd.ActiveSet dimension) :
    (transitionStep κ transition features).work ≤
      transitionStepBound κ (rankDimension dimension).capacity features.indices.length :=
  Nat.le_refl _

theorem transitionStep_costed (κ : Costs) (transition : Transition dimension criterion)
    (features : SwiftTd.ActiveSet dimension) :
    (transition.stepCosted features).Within κ (transitionStep κ transition features).work :=
  transitionStepCosted_within κ transition features

abbrev outcomeBound (κ : Costs) (positions width : Nat) : Nat :=
  indicatorBound κ width positions +
    (predictAllBound κ metaCount.word.toNat width + (rankedValuesBound κ positions +
      (comparisonBound κ metaCount.word.toNat + (comparisonBound κ metaCount.word.toNat +
        (Library.ofFn.work (κ .visit) metaCount.word.toNat (κ .deviation) + 0)))))

theorem outcomeCosted_within (κ : Costs) (transition : Transition dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension) :
    (transition.outcomeCosted value features).Within κ
      (outcomeBound κ (rankDimension dimension).capacity features.indices.length) :=
  transition.outcomeCosted_within κ value features
    (indicatorCosted_within κ transition.ranked features)
    (predictAllCosted_within κ value.controller features)
    (rankedValuesCosted_within κ value transition.ranked _)
    (fun policy => comparisonValueCosted_within κ criterion policy)

def outcome (κ : Costs) (transition : Transition dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension) :
    Costed (Outcome dimension) :=
  ⟨transition.outcome value features,
    outcomeBound κ (rankDimension dimension).capacity features.indices.length⟩

theorem outcome_val (κ : Costs) (transition : Transition dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension) :
    (outcome κ transition value features).val = transition.outcome value features := by
  unfold outcome
  rfl

theorem outcome_work (κ : Costs) (transition : Transition dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension) :
    (outcome κ transition value features).work ≤
      outcomeBound κ (rankDimension dimension).capacity features.indices.length :=
  Nat.le_refl _

theorem outcome_costed (κ : Costs) (transition : Transition dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension) :
    (transition.outcomeCosted value features).Within κ
      (outcome κ transition value features).work :=
  outcomeCosted_within κ transition value features

abbrev modelTerminalBound (κ : Costs) (capacity : Nat) : Nat :=
  κ .managedEntry + terminalBound κ capacity capacity

theorem transitionTerminalCosted_within (κ : Costs) (transition : Transition dimension criterion)
    (outcome : Outcome dimension) :
    (transition.terminalCosted outcome).Within κ
      ((κ .rankWidth + updateRowsBound κ (rankDimension dimension).capacity
        (κ .learnerError + modelTerminalBound κ (rankDimension dimension).capacity)
        (κ .learnerError + modelTerminalBound κ (rankDimension dimension).capacity))) :=
  transition.terminalCosted_within κ outcome fun row target =>
    applyCosted_capacity κ row (.terminal target) trivial

def transitionTerminal (κ : Costs) (transition : Transition dimension criterion)
    (outcome : Outcome dimension) : Costed (Transition dimension criterion) :=
  ⟨transition.terminal outcome,
    κ .rankWidth + updateRowsBound κ (rankDimension dimension).capacity
    (κ .learnerError + modelTerminalBound κ (rankDimension dimension).capacity)
    (κ .learnerError + modelTerminalBound κ (rankDimension dimension).capacity)⟩

theorem transitionTerminal_val (κ : Costs) (transition : Transition dimension criterion)
    (outcome : Outcome dimension) :
    (transitionTerminal κ transition outcome).val = transition.terminal outcome := rfl

theorem transitionTerminal_work (κ : Costs) (transition : Transition dimension criterion)
    (outcome : Outcome dimension) :
    (transitionTerminal κ transition outcome).work ≤
      (κ .rankWidth + updateRowsBound κ (rankDimension dimension).capacity
        (κ .learnerError + modelTerminalBound κ (rankDimension dimension).capacity)
        (κ .learnerError + modelTerminalBound κ (rankDimension dimension).capacity)) :=
  Nat.le_refl _

theorem transitionTerminal_costed (κ : Costs) (transition : Transition dimension criterion)
    (outcome : Outcome dimension) :
    (transition.terminalCosted outcome).Within κ (transitionTerminal κ transition outcome).work :=
  transitionTerminalCosted_within κ transition outcome

abbrev stopTrajectoryBound (κ : Costs) (capacity : Nat) : Nat :=
  κ .learnerError + ((κ .managedEntry + firstLoopBound κ capacity) +
    (κ .managedEntry + releaseBound κ capacity))

theorem stopTrajectoryCosted_within {learnerConfig : Acorn.Config} {space : Dimension}
    (κ : Costs) (learner : Managed learnerConfig space) (target : Binary32) :
    (learner.stopTrajectoryCosted target).Within κ (stopTrajectoryBound κ space.capacity) :=
  learner.stopTrajectoryCosted_within κ target
    (applyCosted_capacity κ learner _ _)
    (fun l p => applyCosted_capacity κ l .release p)

def stopTrajectory {learnerConfig : Acorn.Config} {space : Dimension} (κ : Costs)
    (learner : Managed learnerConfig space) (target : Binary32) :
    Costed (Managed learnerConfig space) :=
  ⟨learner.stopTrajectory target, stopTrajectoryBound κ space.capacity⟩

theorem stopTrajectory_val {learnerConfig : Acorn.Config} {space : Dimension} (κ : Costs)
    (learner : Managed learnerConfig space) (target : Binary32) :
    (stopTrajectory κ learner target).val = learner.stopTrajectory target := rfl

theorem stopTrajectory_work {learnerConfig : Acorn.Config} {space : Dimension} (κ : Costs)
    (learner : Managed learnerConfig space) (target : Binary32) :
    (stopTrajectory κ learner target).work ≤ stopTrajectoryBound κ space.capacity :=
  Nat.le_refl _

theorem stopTrajectory_costed {learnerConfig : Acorn.Config} {space : Dimension} (κ : Costs)
    (learner : Managed learnerConfig space) (target : Binary32) :
    (learner.stopTrajectoryCosted target).Within κ (stopTrajectory κ learner target).work :=
  stopTrajectoryCosted_within κ learner target

theorem transitionStopCosted_within (κ : Costs) (transition : Transition dimension criterion)
    (outcome : Outcome dimension) :
    (transition.stopCosted outcome).Within κ
      ((κ .rankWidth + updateRowsBound κ (rankDimension dimension).capacity
        (κ .learnerError + stopTrajectoryBound κ (rankDimension dimension).capacity)
        (κ .learnerError + stopTrajectoryBound κ (rankDimension dimension).capacity))) :=
  transition.stopCosted_within κ outcome fun row target =>
    stopTrajectoryCosted_within κ row target

def transitionStop (κ : Costs) (transition : Transition dimension criterion)
    (outcome : Outcome dimension) : Costed (Transition dimension criterion) :=
  ⟨transition.stop outcome, κ .rankWidth + updateRowsBound κ (rankDimension dimension).capacity
    (κ .learnerError + stopTrajectoryBound κ (rankDimension dimension).capacity)
    (κ .learnerError + stopTrajectoryBound κ (rankDimension dimension).capacity)⟩

theorem transitionStop_val (κ : Costs) (transition : Transition dimension criterion)
    (outcome : Outcome dimension) :
    (transitionStop κ transition outcome).val = transition.stop outcome := rfl

theorem transitionStop_work (κ : Costs) (transition : Transition dimension criterion)
    (outcome : Outcome dimension) :
    (transitionStop κ transition outcome).work ≤
      (κ .rankWidth + updateRowsBound κ (rankDimension dimension).capacity
        (κ .learnerError + stopTrajectoryBound κ (rankDimension dimension).capacity)
        (κ .learnerError + stopTrajectoryBound κ (rankDimension dimension).capacity)) :=
  Nat.le_refl _

theorem transitionStop_costed (κ : Costs) (transition : Transition dimension criterion)
    (outcome : Outcome dimension) :
    (transition.stopCosted outcome).Within κ (transitionStop κ transition outcome).work :=
  transitionStopCosted_within κ transition outcome

abbrev restartTrajectoryBound (κ : Costs) (capacity width : Nat) : Nat :=
  (κ .managedEntry + releaseBound κ capacity) + (κ .managedEntry + stepBound κ capacity width)

theorem restartTrajectoryCosted_within {learnerConfig : Acorn.Config} {space : Dimension}
    (κ : Costs) (learner : Managed learnerConfig space) (features : SwiftTd.ActiveSet space) :
    (learner.restartTrajectoryCosted features).Within κ
      (restartTrajectoryBound κ space.capacity features.indices.length) :=
  learner.restartTrajectoryCosted_within κ features
    (applyCosted_capacity κ learner .release trivial)
    (fun l => applyCosted_capacity κ l (.step features .zero) trivial)

abbrev transitionRestartBound (κ : Costs) (positions width : Nat) : Nat :=
  rowInputBound κ width + (κ .rankWidth + updateRowsBound κ positions
    (restartTrajectoryBound κ positions (width + 1))
    (restartTrajectoryBound κ positions (width + 1)))

theorem transitionRestartCosted_within (κ : Costs) (transition : Transition dimension criterion)
    (features : SwiftTd.ActiveSet dimension) :
    (transition.restartCosted features).Within κ
      (transitionRestartBound κ (rankDimension dimension).capacity features.indices.length) := by
  have width := transition.ranked.input_length features
  exact transition.restartCosted_within κ features
    (inputCosted_within κ transition.ranked features)
    fun row => (restartTrajectoryCosted_within κ row _).mono
      (Nat.add_le_add_left (Nat.add_le_add_left (stepBound_mono κ _ width) _) _)

abbrev modelBeginBound (κ : Costs) (capacity positions width : Nat) : Nat :=
  κ .hashFeature + inputBound κ width +
    (3 * (κ .managedEntry + beginBound κ capacity (width + 1)) +
      (transitionBeginBound κ positions width + κ .modelClose))

theorem modelBeginCosted_within (κ : Costs) (model : Model dimension criterion)
    (base : SwiftTd.ActiveSet dimension) :
    (model.beginCosted base).Within κ
      (modelBeginBound κ dimension.capacity (rankDimension dimension).capacity
        base.indices.length) := by
  have width := modelInput_length criterion base ⟨0, by decide⟩
  exact model.beginCosted_within κ base
    (modelInputCosted_within κ criterion base _)
    (fun row => (applyCosted_capacity κ row (.beginTrajectory (Features.modelInput criterion base
      ⟨0, by decide⟩)) trivial).mono
      (Nat.add_le_add_left (beginBound_mono κ dimension.capacity width) _))
    (fun t => transitionBeginCosted_within κ t base)

def modelBegin (κ : Costs) (model : Model dimension criterion)
    (base : SwiftTd.ActiveSet dimension) : Costed (Model dimension criterion) :=
  ⟨model.begin base,
    modelBeginBound κ dimension.capacity (rankDimension dimension).capacity base.indices.length⟩

theorem modelBegin_val (κ : Costs) (model : Model dimension criterion)
    (base : SwiftTd.ActiveSet dimension) : (modelBegin κ model base).val = model.begin base := rfl

theorem modelBegin_work (κ : Costs) (model : Model dimension criterion)
    (base : SwiftTd.ActiveSet dimension) :
    (modelBegin κ model base).work ≤
      modelBeginBound κ dimension.capacity (rankDimension dimension).capacity
        base.indices.length :=
  Nat.le_refl _

theorem modelBegin_costed (κ : Costs) (model : Model dimension criterion)
    (base : SwiftTd.ActiveSet dimension) :
    (model.beginCosted base).Within κ (modelBegin κ model base).work :=
  modelBeginCosted_within κ model base

abbrev modelStepBound (κ : Costs) (capacity positions width : Nat) : Nat :=
  κ .hashFeature + inputBound κ width +
    (3 * (κ .managedEntry + stepBound κ capacity (width + 1)) +
      (transitionStepBound κ positions width + κ .modelClose))

theorem modelStepCosted_within (κ : Costs) (model : Model dimension criterion)
    (base : SwiftTd.ActiveSet dimension) (age : ModelAge) (reward : Binary32) :
    (model.stepCosted base age reward).Within κ
      (modelStepBound κ dimension.capacity (rankDimension dimension).capacity
        base.indices.length) := by
  have width := modelInput_length criterion base age
  exact model.stepCosted_within κ base age reward
    (modelInputCosted_within κ criterion base age)
    (fun row target => (applyCosted_capacity κ row
      (.step (Features.modelInput criterion base age) target) trivial).mono
      (Nat.add_le_add_left (stepBound_mono κ dimension.capacity width) _))
    (fun t => transitionStepCosted_within κ t base)

def modelStep (κ : Costs) (model : Model dimension criterion)
    (base : SwiftTd.ActiveSet dimension) (age : ModelAge) (reward : Binary32) :
    Costed (Model dimension criterion) :=
  ⟨model.step base age reward,
    modelStepBound κ dimension.capacity (rankDimension dimension).capacity base.indices.length⟩

theorem modelStep_val (κ : Costs) (model : Model dimension criterion)
    (base : SwiftTd.ActiveSet dimension) (age : ModelAge) (reward : Binary32) :
    (modelStep κ model base age reward).val = model.step base age reward := rfl

theorem modelStep_work (κ : Costs) (model : Model dimension criterion)
    (base : SwiftTd.ActiveSet dimension) (age : ModelAge) (reward : Binary32) :
    (modelStep κ model base age reward).work ≤
      modelStepBound κ dimension.capacity (rankDimension dimension).capacity
        base.indices.length :=
  Nat.le_refl _

theorem modelStep_costed (κ : Costs) (model : Model dimension criterion)
    (base : SwiftTd.ActiveSet dimension) (age : ModelAge) (reward : Binary32) :
    (model.stepCosted base age reward).Within κ (modelStep κ model base age reward).work :=
  modelStepCosted_within κ model base age reward

abbrev modelTerminalWorkBound (κ : Costs) (capacity positions width : Nat) : Nat :=
  outcomeBound κ positions width + (3 * modelTerminalBound κ capacity +
    ((κ .rankWidth + updateRowsBound κ positions
      (κ .learnerError + modelTerminalBound κ positions)
      (κ .learnerError + modelTerminalBound κ positions)) + κ .modelClose))

theorem modelTerminalCosted_within (κ : Costs) (model : Model dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (reward : Binary32) :
    (model.terminalCosted value features reward).Within κ
      (modelTerminalWorkBound κ dimension.capacity (rankDimension dimension).capacity
        features.indices.length) :=
  model.terminalCosted_within κ value features reward
    (fun t => outcomeCosted_within κ t value features)
    (fun row target => applyCosted_capacity κ row (.terminal target) trivial)
    (fun t o => transitionTerminalCosted_within κ t o)

def modelTerminal (κ : Costs) (model : Model dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (reward : Binary32) : Costed (Model dimension criterion) :=
  ⟨model.terminal value features reward, modelTerminalWorkBound κ dimension.capacity
    (rankDimension dimension).capacity features.indices.length⟩

theorem modelTerminal_val (κ : Costs) (model : Model dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (reward : Binary32) :
    (modelTerminal κ model value features reward).val = model.terminal value features reward :=
  rfl

theorem modelTerminal_work (κ : Costs) (model : Model dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (reward : Binary32) :
    (modelTerminal κ model value features reward).work ≤
      modelTerminalWorkBound κ dimension.capacity (rankDimension dimension).capacity
        features.indices.length :=
  Nat.le_refl _

theorem modelTerminal_costed (κ : Costs) (model : Model dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (reward : Binary32) :
    (model.terminalCosted value features reward).Within κ
      (modelTerminal κ model value features reward).work :=
  modelTerminalCosted_within κ model value features reward

abbrev modelStopBound (κ : Costs) (capacity positions width : Nat) : Nat :=
  outcomeBound κ positions width + (3 * stopTrajectoryBound κ capacity +
    ((κ .rankWidth + updateRowsBound κ positions
      (κ .learnerError + stopTrajectoryBound κ positions)
      (κ .learnerError + stopTrajectoryBound κ positions)) + κ .modelClose))

theorem modelStopCosted_within (κ : Costs) (model : Model dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (reward : Binary32) :
    (model.stopCosted value features reward).Within κ
      (modelStopBound κ dimension.capacity (rankDimension dimension).capacity
        features.indices.length) :=
  model.stopCosted_within κ value features reward
    (fun t => outcomeCosted_within κ t value features)
    (fun row target => stopTrajectoryCosted_within κ row target)
    (fun t o => transitionStopCosted_within κ t o)

def modelStop (κ : Costs) (model : Model dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (reward : Binary32) : Costed (Model dimension criterion) :=
  ⟨model.stop value features reward,
    modelStopBound κ dimension.capacity (rankDimension dimension).capacity
      features.indices.length⟩

theorem modelStop_val (κ : Costs) (model : Model dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (reward : Binary32) :
    (modelStop κ model value features reward).val = model.stop value features reward := rfl

theorem modelStop_work (κ : Costs) (model : Model dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (reward : Binary32) :
    (modelStop κ model value features reward).work ≤
      modelStopBound κ dimension.capacity (rankDimension dimension).capacity
        features.indices.length :=
  Nat.le_refl _

theorem modelStop_costed (κ : Costs) (model : Model dimension criterion)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (reward : Binary32) :
    (model.stopCosted value features reward).Within κ
      (modelStop κ model value features reward).work :=
  modelStopCosted_within κ model value features reward

abbrev modelRestartBound (κ : Costs) (capacity positions width : Nat) : Nat :=
  κ .hashFeature + inputBound κ width +
    (3 * restartTrajectoryBound κ capacity (width + 1) +
      (transitionRestartBound κ positions width + κ .modelClose))

theorem modelRestartCosted_within (κ : Costs) (model : Model dimension criterion)
    (base : SwiftTd.ActiveSet dimension) (age : ModelAge) :
    (model.restartCosted base age).Within κ
      (modelRestartBound κ dimension.capacity (rankDimension dimension).capacity
        base.indices.length) := by
  have width := modelInput_length criterion base age
  exact model.restartCosted_within κ base age
    (modelInputCosted_within κ criterion base age)
    (fun row => (restartTrajectoryCosted_within κ row
      (Features.modelInput criterion base age)).mono
      (Nat.add_le_add_left (Nat.add_le_add_left (stepBound_mono κ dimension.capacity width) _) _))
    (fun t => transitionRestartCosted_within κ t base)

end AcornVerif.Resource.Twin
