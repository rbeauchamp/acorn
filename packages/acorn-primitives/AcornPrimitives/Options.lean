module

public import AcornPrimitives.Exploration
public import AcornPrimitives.FeatureModelInput

public section

namespace Acorn.Features

@[expose] def Potential.value (potential : Potential) : Binary32 := if potential then .one else .zero

def Interest.potentialCosted {config : Config} {dimension : Dimension} (interest : Interest config)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials) :
    Costed (Option Potential) :=
  match interest with
  | .learned assignment => do
    let potential ← assignment.potentialCosted features
    pure (some potential)
  | .declared origin tag => Costed.op .declaredPotential
    (if origin = declared.origin then some (declared.values.get tag) else none)

def Interest.potential {config : Config} {dimension : Dimension} (interest : Interest config)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials) : Option Potential :=
  (interest.potentialCosted features declared).val

theorem Interest.potentialCosted_val {config : Config} {dimension : Dimension}
    (interest : Interest config) (features : SwiftTd.ActiveSet dimension)
    (declared : DeclaredPotentials) :
    (interest.potentialCosted features declared).val = interest.potential features declared := by
  rfl

theorem Interest.potentialCosted_within (κ : Costs) {config : Config} {dimension : Dimension}
    (interest : Interest config) (features : SwiftTd.ActiveSet dimension)
    (declared : DeclaredPotentials) :
    (interest.potentialCosted features declared).Within κ
      (κ .assignmentPotential +
        Library.contains.control (κ .visit + κ .compare) features.indices.length +
        κ .declaredPotential) := by
  unfold Interest.potentialCosted
  cases interest with
  | learned assignment =>
    exact (Costed.bind_within_all (assignment.potentialCosted_within κ features)
      fun _ => Costed.pure_within _ κ).mono (by omega)
  | declared origin tag =>
    exact (Costed.op_within _ _ κ).mono (by omega)

theorem Interest.potential_def {config : Config} {dimension : Dimension}
    (interest : Interest config) (features : SwiftTd.ActiveSet dimension)
    (declared : DeclaredPotentials) :
    interest.potential features declared =
      match interest with
      | .learned assignment => some (assignment.potential features)
      | .declared origin tag =>
        if origin = declared.origin then some (declared.values.get tag) else none := by
  cases interest <;>
    simp only [Interest.potential, Interest.potentialCosted, Costed.bind_val, Costed.pure_eq,
      Costed.pure_val, Costed.op_val, Assignment.potentialCosted_val]

@[expose] def Interest.stoppingValue {config : Config} (interest : Interest config)
    (estimate : Binary32) (potential : Potential) : Binary32 :=
  match interest with
  | .learned assignment => assignment.stoppingValue estimate potential
  | .declared _ _ => estimate

@[expose] def shapedCumulant (reward gamma : Binary32) (next previous : Potential) : Binary32 :=
  (reward.add (gamma.mul next.value)).sub previous.value

@[expose] def terminalCumulant (reward stopping : Binary32) (previous : Potential) : Binary32 :=
  (reward.add stopping).sub previous.value

inductive OptionEnd where
  | goal
  | duration
  | interrupted
  deriving DecidableEq

structure OptionActivation (mode : Bool) where
  private mk ::
  age : ModelAge
  previous : Potential

def OptionActivation.stored {mode : Bool} (age : ModelAge) (previous : Potential) :
    OptionActivation mode := ⟨age, previous⟩

theorem OptionActivation.stored_age {mode : Bool} (age : ModelAge) (previous : Potential) :
    (OptionActivation.stored (mode := mode) age previous).age = age := by rfl

theorem OptionActivation.stored_previous {mode : Bool} (age : ModelAge) (previous : Potential) :
    (OptionActivation.stored (mode := mode) age previous).previous = previous := by rfl

theorem OptionActivation.stored_eta {mode : Bool} (activation : OptionActivation mode) :
    OptionActivation.stored activation.age activation.previous = activation := by rfl

@[expose] def OptionActivation.learning {mode : Bool} (_activation : OptionActivation mode) : Bool := mode

def Following.activation (following : Following) : OptionActivation true :=
  ⟨following.age, following.previous⟩

theorem Following.activation_age (following : Following) :
    following.activation.age = following.age := by rfl

theorem Following.activation_previous (following : Following) :
    following.activation.previous = following.previous := by rfl

variable {mode : Bool}

@[expose] def OptionActivation.following (activation : OptionActivation mode) : Following :=
  ⟨activation.age, decide (0 < activation.age.val), activation.previous⟩

structure OptionContinuation (actions : Word.Count) (dimension : Dimension) (activation : OptionActivation mode) where
  private mk ::
  features : SwiftTd.ActiveSet dimension
  potential : Potential
  policy : PolicySnapshot actions
  room : activation.age.val < Acorn.FeatureConstants.optionMaxDuration

inductive OptionDecision (actions : Word.Count) (dimension : Dimension) (activation : OptionActivation mode) where
  | continuing (next : OptionContinuation actions dimension activation)
  | ending (reason : OptionEnd)

inductive ConsumerRate where
  | own
  | fixed (rate : SwiftTd.ExploreRate)

def ConsumerRate.resolveCosted (source : ConsumerRate) (own : Unit → Costed SwiftTd.ExploreRate) :
    Costed SwiftTd.ExploreRate :=
  match source with | .own => own () | .fixed rate => Costed.pure rate

def ConsumerRate.resolve (source : ConsumerRate) (own : Unit → SwiftTd.ExploreRate) : SwiftTd.ExploreRate :=
  match source with | .own => own () | .fixed rate => rate

theorem ConsumerRate.resolve_fixed (rate : SwiftTd.ExploreRate)
    (own : Unit → SwiftTd.ExploreRate) :
    (ConsumerRate.fixed rate).resolve own = rate := by
  rfl

theorem ConsumerRate.resolveCosted_val (source : ConsumerRate)
    (own : Unit → Costed SwiftTd.ExploreRate) :
    (source.resolveCosted own).val = source.resolve fun unused => (own unused).val := by
  cases source <;> simp only [ConsumerRate.resolveCosted, ConsumerRate.resolve, Costed.pure_val]

theorem ConsumerRate.resolveCosted_within (κ : Costs) (source : ConsumerRate)
    (own : Unit → Costed SwiftTd.ExploreRate) {bound : Nat}
    (hOwn : (own ()).Within κ bound) :
    (source.resolveCosted own).Within κ bound := by
  unfold ConsumerRate.resolveCosted
  cases source
  · exact hOwn
  · exact (Costed.pure_within _ κ).mono (Nat.zero_le _)

variable {actions : Word.Count} {config : Config} {criterion : Criterion} {dimension : Dimension}
  {discounts : List Discount}

def Skill.beginOptionCosted (skill : Skill actions config criterion dimension discounts)
    (features : SwiftTd.ActiveSet dimension) (potential : Potential)
    (learning : Bool) (rate : ConsumerRate) :
    Costed (Skill actions config criterion dimension discounts ×
      (activation : OptionActivation learning) ×
        OptionContinuation actions dimension activation) := do
  let skill ← Costed.ite (learning = true)
    (fun _ => do
      let policy ← skill.policy.clearCosted
      Costed.pure { skill with policy })
    (fun _ => Costed.pure skill)
  let activation : OptionActivation learning := ⟨ ⟨0, by decide⟩, potential⟩
  Costed.charge .beginOption do
    let freeze := skill.policy.snapshotCosted (count := actions) features
    let epsilon ← rate.resolveCosted fun _ => skill.policy.exploreRateCosted (count := actions)
    let policy ← freeze epsilon
    Costed.pure (skill, ⟨activation, ⟨features, potential, policy,
      by change 0 < Acorn.FeatureConstants.optionMaxDuration; decide⟩⟩)

theorem Skill.beginOptionCosted_within (κ : Costs)
    (skill : Skill actions config criterion dimension discounts)
    (features : SwiftTd.ActiveSet dimension) (potential : Potential) (learning : Bool)
    (rate : ConsumerRate) {clearB rateB snapB : Nat}
    (hClear : skill.policy.clearCosted.Within κ clearB)
    (hRate : ∀ s : Skill actions config criterion dimension discounts,
      (rate.resolveCosted fun _ => s.policy.exploreRateCosted (count := actions)).Within κ rateB)
    (hSnap : ∀ (s : Skill actions config criterion dimension discounts) (eps : SwiftTd.ExploreRate),
      (s.policy.snapshotCosted (count := actions) features eps).Within κ snapB) :
    (skill.beginOptionCosted features potential learning rate).Within κ
      ((clearB + 0) + (κ .beginOption + (rateB + (snapB + 0)))) := by
  unfold Skill.beginOptionCosted
  exact Costed.bind_within_all
    (Costed.ite_within
      (fun _ => Costed.bind_within_all hClear fun _ => Costed.pure_within _ κ)
      fun _ => (Costed.pure_within _ κ).mono (Nat.zero_le _))
    fun s => Costed.charge_within
      (Costed.bind_within_all (hRate s) fun eps =>
        Costed.bind_within_all (hSnap s eps) fun _ => Costed.pure_within _ κ)

def Skill.beginOption (skill : Skill actions config criterion dimension discounts)
    (features : SwiftTd.ActiveSet dimension) (potential : Potential)
    (learning : Bool) (rate : ConsumerRate) :
    Skill actions config criterion dimension discounts ×
      (activation : OptionActivation learning) × OptionContinuation actions dimension activation :=
  (skill.beginOptionCosted features potential learning rate).val

theorem Skill.beginOptionCosted_val (skill : Skill actions config criterion dimension discounts)
    (features : SwiftTd.ActiveSet dimension) (potential : Potential)
    (learning : Bool) (rate : ConsumerRate) :
    (skill.beginOptionCosted features potential learning rate).val =
      skill.beginOption features potential learning rate := by
  rfl

private theorem Skill.beginOption_raw (skill : Skill actions config criterion dimension discounts)
    (features : SwiftTd.ActiveSet dimension) (potential : Potential)
    (learning : Bool) (rate : ConsumerRate) :
    skill.beginOption features potential learning rate =
      let skill := if learning then { skill with policy := skill.policy.clear } else skill
      let activation : OptionActivation learning := ⟨ ⟨0, by decide⟩, potential⟩
      let policy := skill.policy.snapshot (count := actions) features
        (rate.resolve fun _ => skill.policy.exploreRate (count := actions))
      (skill, ⟨activation, ⟨features, potential, policy,
        by change 0 < Acorn.FeatureConstants.optionMaxDuration; decide⟩⟩) := by
  unfold Skill.beginOption Skill.beginOptionCosted
  rw [Costed.bind_val, Costed.charge_val, Costed.bind_val, Costed.bind_val, Costed.pure_val,
    Costed.ite_val]
  cases learning <;>
    simp only [↓reduceIte, Bool.false_eq_true, Costed.bind_val, Costed.pure_val,
      ConsumerRate.resolveCosted_val, Controller.clearCosted_val, Controller.snapshotCosted_val,
      Controller.exploreRateCosted_val]

theorem Skill.beginOption_def (skill : Skill actions config criterion dimension discounts)
    (features : SwiftTd.ActiveSet dimension) (potential : Potential)
    (learning : Bool) (rate : ConsumerRate) :
    (skill.beginOption features potential learning rate).1 =
        (if learning then { skill with policy := skill.policy.clear } else skill) ∧
      (skill.beginOption features potential learning rate).2.1 =
        OptionActivation.stored ⟨0, by decide⟩ potential ∧
      (skill.beginOption features potential learning rate).2.2.features = features ∧
      (skill.beginOption features potential learning rate).2.2.potential = potential ∧
      (skill.beginOption features potential learning rate).2.2.policy =
        (if learning then { skill with policy := skill.policy.clear } else skill).policy.snapshot
          (count := actions) features
          (rate.resolve fun _ =>
            (if learning then { skill with policy := skill.policy.clear } else skill).policy.exploreRate
              (count := actions)) := by
  rw [Skill.beginOption_raw]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

def comparisonValueCosted (criterion : Criterion) {count : Word.Count}
    (policy : PolicySnapshot count) : Costed Binary32 :=
  match criterion with | .differential => policy.expectedCosted | .discounted => policy.bestCosted

@[expose] def comparisonValue (criterion : Criterion) {count : Word.Count} (policy : PolicySnapshot count) : Binary32 :=
  (comparisonValueCosted criterion policy).val

theorem comparisonValueCosted_val (criterion : Criterion) {count : Word.Count}
    (policy : PolicySnapshot count) :
    (comparisonValueCosted criterion policy).val = comparisonValue criterion policy := by
  rfl

theorem comparisonValueCosted_within (κ : Costs) (criterion : Criterion) {count : Word.Count}
    (policy : PolicySnapshot count) {expB bestB : Nat}
    (hExp : policy.expectedCosted.Within κ expB)
    (hBest : policy.bestCosted.Within κ bestB) :
    (comparisonValueCosted criterion policy).Within κ (expB + bestB) := by
  unfold comparisonValueCosted
  cases criterion
  · exact hBest.mono (Nat.le_add_left _ _)
  · exact hExp.mono (Nat.le_add_right _ _)

theorem comparisonValue_def (criterion : Criterion) {count : Word.Count}
    (policy : PolicySnapshot count) :
    comparisonValue criterion policy =
      match criterion with | .differential => policy.expected | .discounted => policy.best := by
  cases criterion <;>
    simp only [comparisonValue, comparisonValueCosted, PolicySnapshot.expectedCosted_val,
      PolicySnapshot.bestCosted_val]

def Skill.decideOptionCosted (skill : Skill actions config criterion dimension discounts)
    (activation : OptionActivation mode) (features : SwiftTd.ActiveSet dimension)
    (potential : Potential) (goal : Bool) (estimate : Binary32) (rate : ConsumerRate) :
    Costed (OptionDecision actions dimension activation) :=
  Costed.charge .decide <|
  Costed.ite (goal = true) (fun _ => Costed.pure (.ending .goal)) fun _ =>
  Costed.dite (activation.age.val < Acorn.FeatureConstants.optionMaxDuration)
    (fun h => do
      let freeze := skill.policy.snapshotCosted (count := actions) features
      let epsilon ← rate.resolveCosted fun _ => skill.policy.exploreRateCosted (count := actions)
      let policy ← freeze epsilon
      let comparison ← comparisonValueCosted criterion policy
      let continuing := comparison.add potential.value
      Costed.ite (continuing.less (skill.interest.stoppingValue estimate potential) = true)
        (fun _ => Costed.pure (.ending .interrupted))
        (fun _ => Costed.pure (.continuing ⟨features, potential, policy, h⟩)))
    fun _ => Costed.pure (.ending .duration)

theorem Skill.decideOptionCosted_within (κ : Costs)
    (skill : Skill actions config criterion dimension discounts)
    (activation : OptionActivation mode) (features : SwiftTd.ActiveSet dimension)
    (potential : Potential) (goal : Bool) (estimate : Binary32) (rate : ConsumerRate)
    {rateB snapB cmpB : Nat}
    (hRate : (rate.resolveCosted fun _ => skill.policy.exploreRateCosted (count := actions)).Within κ rateB)
    (hSnap : ∀ eps : SwiftTd.ExploreRate,
      (skill.policy.snapshotCosted (count := actions) features eps).Within κ snapB)
    (hCmp : ∀ policy : PolicySnapshot actions,
      (comparisonValueCosted criterion policy).Within κ cmpB) :
    (skill.decideOptionCosted activation features potential goal estimate rate).Within κ
      (κ .decide + (rateB + (snapB + (cmpB + 0)))) := by
  unfold Skill.decideOptionCosted
  refine Costed.charge_within (Costed.ite_within
    (fun _ => (Costed.pure_within _ κ).mono (Nat.zero_le _)) fun _ => ?_)
  refine Costed.dite_within (fun _ => ?_)
    fun _ => (Costed.pure_within _ κ).mono (Nat.zero_le _)
  exact Costed.bind_within_all hRate fun eps =>
    Costed.bind_within_all (hSnap eps) fun policy =>
      Costed.bind_within_all (hCmp policy) fun _ =>
        Costed.ite_within (fun _ => Costed.pure_within _ κ) fun _ => Costed.pure_within _ κ

def Skill.decideOption (skill : Skill actions config criterion dimension discounts) (activation : OptionActivation mode)
    (features : SwiftTd.ActiveSet dimension) (potential : Potential) (goal : Bool)
    (estimate : Binary32) (rate : ConsumerRate) : OptionDecision actions dimension activation :=
  (skill.decideOptionCosted activation features potential goal estimate rate).val

theorem Skill.decideOptionCosted_val (skill : Skill actions config criterion dimension discounts)
    (activation : OptionActivation mode) (features : SwiftTd.ActiveSet dimension)
    (potential : Potential) (goal : Bool) (estimate : Binary32) (rate : ConsumerRate) :
    (skill.decideOptionCosted activation features potential goal estimate rate).val =
      skill.decideOption activation features potential goal estimate rate := by
  rfl

private theorem Skill.decideOption_def (skill : Skill actions config criterion dimension discounts)
    (activation : OptionActivation mode) (features : SwiftTd.ActiveSet dimension)
    (potential : Potential) (goal : Bool) (estimate : Binary32) (rate : ConsumerRate) :
    skill.decideOption activation features potential goal estimate rate =
      if goal then .ending .goal
      else if h : activation.age.val < Acorn.FeatureConstants.optionMaxDuration then
        let policy := skill.policy.snapshot (count := actions) features
          (rate.resolve fun _ => skill.policy.exploreRate (count := actions))
        let continuing := (comparisonValue criterion policy).add potential.value
        if continuing.less (skill.interest.stoppingValue estimate potential) then
          .ending .interrupted
        else .continuing ⟨features, potential, policy, h⟩
      else .ending .duration := by
  unfold Skill.decideOption Skill.decideOptionCosted
  rw [Costed.charge_val, Costed.ite_val]
  split
  · simp only [Costed.pure_val]
  · rw [Costed.dite_val]
    split
    · simp only [Costed.bind_val, Costed.ite_val, Costed.pure_val, ConsumerRate.resolveCosted_val,
        Controller.snapshotCosted_val, Controller.exploreRateCosted_val, comparisonValue]
      rfl
    · simp only [Costed.pure_val]

def Skill.optionStepCosted (skill : Skill actions config criterion dimension discounts)
    (activation : OptionActivation mode) (next : OptionContinuation actions dimension activation)
    (reward : Binary32) (gain : RewardRate) (rng : Rng.Xoshiro256) :
    Costed (Skill actions config criterion dimension discounts × OptionActivation mode ×
      PersistentDecision actions × Rng.Xoshiro256) := do
  let drawn ← next.policy.drawPersistentCosted rng
  let skill ← Costed.charge .optionStep <| Costed.ite (activation.learning = true)
    (fun _ => do
      let policy ← skill.policy.persistentStepCosted next.features next.policy drawn.1
        (shapedCumulant (criterion.center reward 1 gain) criterion.rule.gamma next.potential
          activation.previous) 1
      Costed.pure { skill with policy })
    (fun _ => Costed.pure skill)
  Costed.pure (skill, ⟨activation.age.advance, next.potential⟩, drawn.1, drawn.2)

theorem Skill.optionStepCosted_within (κ : Costs)
    (skill : Skill actions config criterion dimension discounts)
    (activation : OptionActivation mode) (next : OptionContinuation actions dimension activation)
    (reward : Binary32) (gain : RewardRate) (rng : Rng.Xoshiro256)
    {drawB stepB : Nat}
    (hDraw : (next.policy.drawPersistentCosted rng).Within κ drawB)
    (hStep : ∀ drawn : PersistentDecision actions,
      (skill.policy.persistentStepCosted next.features next.policy drawn
        (shapedCumulant (criterion.center reward 1 gain) criterion.rule.gamma next.potential
          activation.previous) 1).Within κ stepB) :
    (skill.optionStepCosted activation next reward gain rng).Within κ
      (drawB + ((κ .optionStep + stepB) + 0)) := by
  unfold Skill.optionStepCosted
  exact Costed.bind_within_all hDraw fun drawn =>
    Costed.bind_within_all
      (Costed.charge_within (Costed.ite_within
        (fun _ => (Costed.bind_within_all (hStep drawn.1) fun _ =>
          Costed.pure_within _ κ).mono (Nat.le_of_eq (Nat.add_zero _)))
        fun _ => (Costed.pure_within _ κ).mono (Nat.zero_le _)))
      fun _ => Costed.pure_within _ κ

def Skill.optionStep (skill : Skill actions config criterion dimension discounts) (activation : OptionActivation mode)
    (next : OptionContinuation actions dimension activation) (reward : Binary32) (gain : RewardRate)
    (rng : Rng.Xoshiro256) :
    Skill actions config criterion dimension discounts × OptionActivation mode × PersistentDecision actions × Rng.Xoshiro256 :=
  (skill.optionStepCosted activation next reward gain rng).val

theorem Skill.optionStepCosted_val (skill : Skill actions config criterion dimension discounts)
    (activation : OptionActivation mode) (next : OptionContinuation actions dimension activation)
    (reward : Binary32) (gain : RewardRate) (rng : Rng.Xoshiro256) :
    (skill.optionStepCosted activation next reward gain rng).val =
      skill.optionStep activation next reward gain rng := by
  rfl

theorem Skill.optionStep_def (skill : Skill actions config criterion dimension discounts)
    (activation : OptionActivation mode) (next : OptionContinuation actions dimension activation)
    (reward : Binary32) (gain : RewardRate) (rng : Rng.Xoshiro256) :
    skill.optionStep activation next reward gain rng =
      let drawn := next.policy.drawPersistent rng
      let skill := if activation.learning then
        { skill with policy := (skill.policy.persistentStep next.features next.policy drawn.1
            (shapedCumulant (criterion.center reward 1 gain) criterion.rule.gamma next.potential
              activation.previous) 1) }
        else skill
      (skill, OptionActivation.stored activation.age.advance next.potential, drawn.1, drawn.2) := by
  unfold Skill.optionStep Skill.optionStepCosted
  rw [Costed.bind_val, Costed.bind_val, Costed.pure_val, Costed.charge_val, Costed.ite_val]
  cases activation.learning <;>
    simp only [↓reduceIte, Bool.false_eq_true, Costed.bind_val, Costed.pure_val,
      PolicySnapshot.drawPersistentCosted_val, Controller.persistentStepCosted_val,
      OptionActivation.stored]

def OptionActivation.advance (activation : OptionActivation mode)
    (next : OptionContinuation actions dimension activation) : OptionActivation mode :=
  ⟨activation.age.advance, next.potential⟩

theorem OptionActivation.advance_age (activation : OptionActivation mode)
    (next : OptionContinuation actions dimension activation) :
    (activation.advance next).age = activation.age.advance := by rfl

theorem OptionActivation.advance_previous (activation : OptionActivation mode)
    (next : OptionContinuation actions dimension activation) :
    (activation.advance next).previous = next.potential := by rfl

def Skill.optionCreditCosted (skill : Skill actions config criterion dimension discounts)
    (activation : OptionActivation mode) (next : OptionContinuation actions dimension activation)
    (drawn : PersistentDecision actions) (reward : Binary32) (gain : RewardRate) :
    Costed (Skill actions config criterion dimension discounts) :=
  Costed.charge .optionStep <| Costed.ite (activation.learning = true)
    (fun _ => do
      let policy ← skill.policy.persistentStepCosted next.features next.policy drawn
        (shapedCumulant (criterion.center reward 1 gain) criterion.rule.gamma next.potential
          activation.previous) 1
      Costed.pure { skill with policy })
    (fun _ => Costed.pure skill)

def Skill.optionCredit (skill : Skill actions config criterion dimension discounts) (activation : OptionActivation mode)
    (next : OptionContinuation actions dimension activation) (drawn : PersistentDecision actions)
    (reward : Binary32) (gain : RewardRate) : Skill actions config criterion dimension discounts :=
  (skill.optionCreditCosted activation next drawn reward gain).val

theorem Skill.optionCreditCosted_val (skill : Skill actions config criterion dimension discounts)
    (activation : OptionActivation mode) (next : OptionContinuation actions dimension activation)
    (drawn : PersistentDecision actions) (reward : Binary32) (gain : RewardRate) :
    (skill.optionCreditCosted activation next drawn reward gain).val =
      skill.optionCredit activation next drawn reward gain := by
  rfl

theorem Skill.optionCreditCosted_within (κ : Costs)
    (skill : Skill actions config criterion dimension discounts)
    (activation : OptionActivation mode) (next : OptionContinuation actions dimension activation)
    (drawn : PersistentDecision actions) (reward : Binary32) (gain : RewardRate) {stepB : Nat}
    (hStep : (skill.policy.persistentStepCosted next.features next.policy drawn
      (shapedCumulant (criterion.center reward 1 gain) criterion.rule.gamma next.potential
        activation.previous) 1).Within κ stepB) :
    (skill.optionCreditCosted activation next drawn reward gain).Within κ
      (κ .optionStep + stepB) := by
  unfold Skill.optionCreditCosted
  exact Costed.charge_within (Costed.ite_within
    (fun _ => (Costed.bind_within_all hStep fun _ =>
      Costed.pure_within _ κ).mono (Nat.le_of_eq (Nat.add_zero _)))
    fun _ => (Costed.pure_within _ κ).mono (Nat.zero_le _))

theorem Skill.optionCredit_def (skill : Skill actions config criterion dimension discounts)
    (activation : OptionActivation mode) (next : OptionContinuation actions dimension activation)
    (drawn : PersistentDecision actions) (reward : Binary32) (gain : RewardRate) :
    skill.optionCredit activation next drawn reward gain =
      if activation.learning then
        { skill with policy := (skill.policy.persistentStep next.features next.policy drawn
            (shapedCumulant (criterion.center reward 1 gain) criterion.rule.gamma next.potential
              activation.previous) 1) }
        else skill := by
  unfold Skill.optionCredit Skill.optionCreditCosted
  rw [Costed.charge_val, Costed.ite_val]
  cases activation.learning <;>
    simp only [↓reduceIte, Bool.false_eq_true, Costed.bind_val, Costed.pure_val,
      Controller.persistentStepCosted_val]

def Skill.frozenPolicyCosted (skill : Skill actions config criterion dimension discounts)
    (features : SwiftTd.ActiveSet dimension) (rate : ConsumerRate) :
    Costed (PolicySnapshot actions) := do
  let freeze := skill.policy.snapshotCosted (count := actions) features
  let epsilon ← rate.resolveCosted fun _ => skill.policy.exploreRateCosted (count := actions)
  freeze epsilon

def Skill.frozenPolicy (skill : Skill actions config criterion dimension discounts)
    (features : SwiftTd.ActiveSet dimension) (rate : ConsumerRate) : PolicySnapshot actions :=
  (skill.frozenPolicyCosted features rate).val

theorem Skill.frozenPolicy_def (skill : Skill actions config criterion dimension discounts)
    (features : SwiftTd.ActiveSet dimension) (rate : ConsumerRate) :
    skill.frozenPolicy features rate =
      skill.policy.snapshot (count := actions) features
        (rate.resolve fun _ => skill.policy.exploreRate (count := actions)) := by
  simp only [Skill.frozenPolicy, Skill.frozenPolicyCosted, Costed.bind_val,
    ConsumerRate.resolveCosted_val, Controller.snapshotCosted_val, Controller.exploreRateCosted_val]

theorem Skill.frozenPolicyCosted_within (κ : Costs)
    (skill : Skill actions config criterion dimension discounts)
    (features : SwiftTd.ActiveSet dimension) (rate : ConsumerRate) {rateB snapB : Nat}
    (hRate : (rate.resolveCosted fun _ =>
      skill.policy.exploreRateCosted (count := actions)).Within κ rateB)
    (hSnap : ∀ eps : SwiftTd.ExploreRate,
      (skill.policy.snapshotCosted (count := actions) features eps).Within κ snapB) :
    (skill.frozenPolicyCosted features rate).Within κ (rateB + snapB) := by
  unfold Skill.frozenPolicyCosted
  exact Costed.bind_within_all hRate hSnap

def OptionActivation.first (learning : Bool) (potential : Potential) : OptionActivation learning :=
  ⟨ModelAge.advance ⟨0, by decide⟩, potential⟩

theorem OptionActivation.first_previous (learning : Bool) (potential : Potential) :
    (OptionActivation.first learning potential).previous = potential := by rfl

def Skill.terminateOptionCosted (skill : Skill actions config criterion dimension discounts)
    (activation : OptionActivation mode) (potential : Potential) (reward terminal : Binary32)
    (gain : RewardRate) : Costed (Skill actions config criterion dimension discounts) :=
  Costed.charge .terminateOption <| Costed.ite (activation.learning = true)
    (fun _ => do
      let policy ← skill.policy.terminalCosted (terminalCumulant (criterion.center reward 1 gain)
        (skill.interest.stoppingValue terminal potential) activation.previous)
      Costed.pure { skill with policy, following := none })
    (fun _ => Costed.pure skill)

def Skill.terminateOption (skill : Skill actions config criterion dimension discounts) (activation : OptionActivation mode)
    (potential : Potential) (reward terminal : Binary32) (gain : RewardRate) :
    Skill actions config criterion dimension discounts :=
  (skill.terminateOptionCosted activation potential reward terminal gain).val

theorem Skill.terminateOptionCosted_val (skill : Skill actions config criterion dimension discounts)
    (activation : OptionActivation mode) (potential : Potential) (reward terminal : Binary32)
    (gain : RewardRate) :
    (skill.terminateOptionCosted activation potential reward terminal gain).val =
      skill.terminateOption activation potential reward terminal gain := by
  rfl

theorem Skill.terminateOptionCosted_within (κ : Costs)
    (skill : Skill actions config criterion dimension discounts)
    (activation : OptionActivation mode) (potential : Potential) (reward terminal : Binary32)
    (gain : RewardRate) {termB : Nat}
    (hTerm : (skill.policy.terminalCosted (terminalCumulant (criterion.center reward 1 gain)
      (skill.interest.stoppingValue terminal potential) activation.previous)).Within κ termB) :
    (skill.terminateOptionCosted activation potential reward terminal gain).Within κ
      (κ .terminateOption + termB) := by
  unfold Skill.terminateOptionCosted
  exact Costed.charge_within (Costed.ite_within
    (fun _ => (Costed.bind_within_all hTerm fun _ =>
      Costed.pure_within _ κ).mono (Nat.le_of_eq (Nat.add_zero _)))
    fun _ => (Costed.pure_within _ κ).mono (Nat.zero_le _))

theorem Skill.terminateOption_def (skill : Skill actions config criterion dimension discounts)
    (activation : OptionActivation mode) (potential : Potential) (reward terminal : Binary32)
    (gain : RewardRate) :
    skill.terminateOption activation potential reward terminal gain =
      if activation.learning then
        { skill with
          policy := (skill.policy.terminal
            (terminalCumulant (criterion.center reward 1 gain)
              (skill.interest.stoppingValue terminal potential) activation.previous))
          following := none }
      else skill := by
  unfold Skill.terminateOption Skill.terminateOptionCosted
  rw [Costed.charge_val, Costed.ite_val]
  cases activation.learning <;>
    simp only [↓reduceIte, Bool.false_eq_true, Costed.bind_val, Costed.pure_val,
      Controller.terminalCosted_val]

theorem Skill.begin_coordinate (skill : Skill actions config criterion dimension discounts)
    (features : SwiftTd.ActiveSet dimension) (potential : Potential) (learning : Bool) (rate : ConsumerRate) :
    (skill.beginOption features potential learning rate).2.1.previous = potential ∧
    (skill.beginOption features potential learning rate).2.1.age.val = 0 := by
  rw [Skill.beginOption_raw]
  exact ⟨rfl, rfl⟩

theorem Skill.goal_ends (skill : Skill actions config criterion dimension discounts) (activation : OptionActivation mode)
    (features : SwiftTd.ActiveSet dimension) (potential : Potential) (estimate : Binary32) (rate : ConsumerRate) :
    skill.decideOption activation features potential true estimate rate = .ending .goal := by
  rw [Skill.decideOption_def]
  rfl

theorem Skill.cap_ends (skill : Skill actions config criterion dimension discounts) (activation : OptionActivation mode)
    (features : SwiftTd.ActiveSet dimension) (potential : Potential) (estimate : Binary32) (rate : ConsumerRate)
    (full : activation.age.val = Acorn.FeatureConstants.optionMaxDuration) :
    skill.decideOption activation features potential false estimate rate = .ending .duration := by
  simp [Skill.decideOption_def, full]

theorem Skill.step_age (skill : Skill actions config criterion dimension discounts) (activation : OptionActivation mode)
    (next : OptionContinuation actions dimension activation) (reward : Binary32) (gain : RewardRate)
    (rng : Rng.Xoshiro256) :
    (skill.optionStep activation next reward gain rng).2.1.age.val = activation.age.val + 1 := by
  have := next.room
  simp only [Skill.optionStep_def, OptionActivation.stored_age, ModelAge.advance_val]
  omega

theorem Skill.step_frozen (skill : Skill actions config criterion dimension discounts) (activation : OptionActivation mode)
    (next : OptionContinuation actions dimension activation) (reward : Binary32) (gain : RewardRate)
    (rng : Rng.Xoshiro256) (frozen : activation.learning = false) :
    (skill.optionStep activation next reward gain rng).1 = skill := by
  simp [Skill.optionStep_def, frozen]

theorem Skill.decide_policy (skill : Skill actions config criterion dimension discounts) (activation : OptionActivation mode)
    (features : SwiftTd.ActiveSet dimension) (potential : Potential) (goal : Bool)
    (estimate : Binary32) (rate : ConsumerRate) (next : OptionContinuation actions dimension activation)
    (continuing : skill.decideOption activation features potential goal estimate rate = .continuing next) :
    next.policy = skill.policy.snapshot (count := actions) features
      (rate.resolve fun _ => skill.policy.exploreRate (count := actions)) := by
  simp only [Skill.decideOption_def] at continuing
  repeat' split at continuing
  all_goals first
    | (cases continuing; rfl)
    | cases continuing

theorem Skill.decide_frame (skill : Skill actions config criterion dimension discounts) (activation : OptionActivation mode)
    (features : SwiftTd.ActiveSet dimension) (potential : Potential) (goal : Bool)
    (estimate : Binary32) (rate : ConsumerRate) (next : OptionContinuation actions dimension activation)
    (continuing : skill.decideOption activation features potential goal estimate rate = .continuing next) :
    next.features = features ∧ next.potential = potential := by
  simp only [Skill.decideOption_def] at continuing
  repeat' split at continuing
  all_goals first
    | (cases continuing; exact ⟨rfl, rfl⟩)
    | cases continuing

theorem Skill.step_drawn (skill : Skill actions config criterion dimension discounts) (activation : OptionActivation mode)
    (next : OptionContinuation actions dimension activation) (reward : Binary32) (gain : RewardRate)
    (rng : Rng.Xoshiro256) :
    (skill.optionStep activation next reward gain rng).2.2 = next.policy.drawPersistent rng := by
  rw [Skill.optionStep_def]

theorem Skill.optionStep_credit (skill : Skill actions config criterion dimension discounts) (activation : OptionActivation mode)
    (next : OptionContinuation actions dimension activation) (reward : Binary32) (gain : RewardRate)
    (rng : Rng.Xoshiro256) :
    skill.optionStep activation next reward gain rng =
      (skill.optionCredit activation next (next.policy.drawPersistent rng).1 reward gain,
        activation.advance next, next.policy.drawPersistent rng) := by
  rw [Skill.optionStep_def, Skill.optionCredit_def]
  rfl

theorem Skill.optionCredit_action (skill : Skill actions config criterion dimension discounts) (activation : OptionActivation mode)
    (next : OptionContinuation actions dimension activation) (first second : PersistentDecision actions)
    (reward : Binary32) (gain : RewardRate) (same : first.action = second.action) :
    skill.optionCredit activation next first reward gain =
      skill.optionCredit activation next second reward gain := by
  simp only [Skill.optionCredit_def, Controller.persistentStep_def, same]

theorem Skill.optionCredit_frozen (skill : Skill actions config criterion dimension discounts) (activation : OptionActivation mode)
    (next : OptionContinuation actions dimension activation) (drawn : PersistentDecision actions)
    (reward : Binary32) (gain : RewardRate) (frozen : activation.learning = false) :
    skill.optionCredit activation next drawn reward gain = skill := by
  simp [Skill.optionCredit_def, frozen]

theorem Skill.begin_first (skill : Skill actions config criterion dimension discounts)
    (features : SwiftTd.ActiveSet dimension) (potential : Potential) (learning : Bool) (rate : ConsumerRate) :
    (skill.beginOption features potential learning rate).2.1.advance
        (skill.beginOption features potential learning rate).2.2 =
      OptionActivation.first learning potential := by
  rw [Skill.beginOption_raw]
  rfl

theorem Skill.frozenPolicy_fixed (skill : Skill actions config criterion dimension discounts)
    (features : SwiftTd.ActiveSet dimension) (rate : SwiftTd.ExploreRate) :
    (skill.frozenPolicy features (.fixed rate)).epsilon = rate := by
  rw [Skill.frozenPolicy_def, Controller.snapshot_def]
  rfl

theorem Skill.decide_frozen (skill : Skill actions config criterion dimension discounts) (activation : OptionActivation mode)
    (features : SwiftTd.ActiveSet dimension) (potential : Potential) (goal : Bool)
    (estimate : Binary32) (rate : ConsumerRate) (next : OptionContinuation actions dimension activation)
    (continuing : skill.decideOption activation features potential goal estimate rate = .continuing next) :
    next.policy = skill.frozenPolicy features rate := by
  rw [Skill.frozenPolicy_def]
  exact skill.decide_policy activation features potential goal estimate rate next continuing

theorem Skill.begin_policy (skill : Skill actions config criterion dimension discounts)
    (features : SwiftTd.ActiveSet dimension) (potential : Potential) (learning : Bool) (rate : ConsumerRate) :
    (skill.beginOption features potential learning rate).2.2.policy =
      (skill.beginOption features potential learning rate).1.policy.snapshot
        (count := actions) features
        (rate.resolve fun _ => (skill.beginOption features potential learning
          rate).1.policy.exploreRate (count := actions)) := by
  rw [Skill.beginOption_raw]

theorem OptionActivation.following_activation (activation : OptionActivation true) :
    activation.following.activation = activation := by rfl

theorem Skill.terminal_owners (skill : Skill actions config criterion dimension discounts) (activation : OptionActivation mode)
    (potential : Potential) (reward terminal : Binary32) (gain : RewardRate) :
    (skill.terminateOption activation potential reward terminal gain).interest = skill.interest ∧
    (skill.terminateOption activation potential reward terminal gain).model = skill.model := by
  rw [Skill.terminateOption_def]
  split <;> exact ⟨rfl, rfl⟩

theorem Skill.terminateOption_unlinked (skill : Skill actions config criterion dimension discounts)
    (activation : OptionActivation mode) (potential : Potential) (reward terminal : Binary32)
    (gain : RewardRate) (learning : activation.learning = true) :
    (skill.terminateOption activation potential reward terminal gain).following = none := by
  simp [Skill.terminateOption_def, learning]

end Acorn.Features
