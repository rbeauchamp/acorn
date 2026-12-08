module

public import AcornPrimitives.FeatureReferences
public import AcornContracts.SignalValues

public section

namespace Acorn.Features

structure Demon {S Obs Res : Type} [Signal S Obs Res] (signal : S) (dimension : Dimension) where
  learner : Managed ⟨.demon, .discounted (Signal.discount (Obs := Obs) (Res := Res) signal)⟩ dimension

def Demon.initial {S Obs Res : Type} [Signal S Obs Res] (signal : S) (dimension : Dimension) :
    Demon (Obs := Obs) (Res := Res) signal dimension := ⟨Managed.initial _ _⟩

structure DemonOutput (discount : Discount) where
  cumulant : Binary32
  prediction : Prediction discount
  error : Binary32

def Demon.step {S Obs Res : Type} [Signal S Obs Res] {signal : S} {dimension : Dimension}
    (demon : Demon (Obs := Obs) (Res := Res) signal dimension)
    (features : SwiftTd.ActiveSet dimension) (obs : Obs) (res : Res) :
    Demon (Obs := Obs) (Res := Res) signal dimension ×
      DemonOutput (Signal.discount (Obs := Obs) (Res := Res) signal) :=
  let reward := Signal.eval signal obs res
  let result := demon.learner.state.step _ features reward
  (⟨⟨result.1, false,
      Eq.mp (congrArg (fun st => ManagedAdmission _ dimension st false)
        (SwiftTd.Entry.apply_def (.step features reward) demon.learner.state))
        (.transition (.step features reward) trivial demon.learner.admitted)⟩⟩,
    ⟨reward, Prediction.project _ result.2.value, result.2.error⟩)

def Demon.prediction {S Obs Res : Type} [Signal S Obs Res] {signal : S} {dimension : Dimension}
    (demon : Demon (Obs := Obs) (Res := Res) signal dimension)
    (features : SwiftTd.ActiveSet dimension) : Prediction (Signal.discount (Obs := Obs) (Res := Res) signal) :=
  Prediction.project _ (demon.learner.state.linearPrediction features)

structure DemonBankOutput (dimension : Dimension) (discounts : List Discount) where
  bank : DemonBank dimension discounts
  predictions : PredictionCache discounts
  errors : Vector Binary32 discounts.length
  cumulants : Vector Binary32 discounts.length

def DemonBank.stepCosted {dimension : Dimension} {discounts : List Discount}
    (bank : DemonBank dimension discounts) (features : SwiftTd.ActiveSet dimension)
    (rewards : Cumulants discounts) : Costed (DemonBankOutput dimension discounts) :=
  match bank, rewards with
  | .nil, .nil => Costed.op .visit ⟨.nil, .nil, #v[], #v[]⟩
  | .cons learner rest, .cons _origin reward rewards => Costed.charge .visit do
    let result ← Costed.attach (learner.state.stepCosted _ features reward)
    let next ← rest.stepCosted features rewards
    let bank := DemonBank.cons ⟨result.val.1, false, by
      rw [result.property, NumericState.stepCosted_val]
      exact Eq.mp (congrArg (fun st => ManagedAdmission _ dimension st false)
        (SwiftTd.Entry.apply_def (.step features reward) learner.state))
        (.transition (.step features reward) trivial learner.admitted)⟩ next.bank
    let predictions := PredictionCache.cons (Prediction.project _ result.val.2.value)
      next.predictions
    let error := result.val.2.error.abs
    Costed.charge .demonOutput do
      let errors ← Costed.prepend error next.errors
      let cumulants ← Costed.prepend reward next.cumulants
      Costed.op .demonClose ⟨bank, predictions, errors, cumulants⟩

theorem DemonBank.stepCosted_within {dimension : Dimension} {discounts : List Discount}
    {limit stepBound : Nat} (κ : Costs) (bank : DemonBank dimension discounts)
    (features : SwiftTd.ActiveSet dimension) (rewards : Cumulants discounts)
    (fits : discounts.length ≤ limit)
    (stepFits : ∀ (d : Discount)
      (learner : Managed { role := .demon, rule := .discounted d } dimension) (reward : Binary32),
      (learner.state.stepCosted { role := .demon, rule := .discounted d } features reward).Within κ
        stepBound) :
    (bank.stepCosted features rewards).Within κ
      (discounts.length * (κ .visit +
        (stepBound + κ .demonOutput +
          2 * (κ .read + Library.vectorAppend.control (κ .visit) limit) + κ .demonClose)) +
        κ .visit) := by
  induction bank with
  | nil =>
    cases rewards
    unfold DemonBank.stepCosted
    exact (Costed.op_within _ _ κ).mono (by omega)
  | cons learner rest ih =>
    cases rewards with
    | cons origin reward rewards =>
      have tail := Library.vectorAppend.control_mono (visit := κ .visit)
        (Nat.le_of_succ_le fits)
      unfold DemonBank.stepCosted
      refine (Costed.charge_within
        (Costed.bind_within_all (Costed.attach_within (stepFits _ learner reward)) fun _ =>
          Costed.bind_within_all (ih rewards (Nat.le_of_succ_le fits)) fun _ =>
            Costed.charge_within
              (Costed.bind_within_all (Costed.prepend_within _ _ κ) fun _ =>
                Costed.bind_within_all (Costed.prepend_within _ _ κ) fun _ =>
                  Costed.op_within _ _ κ))).mono ?_
      simp only [List.length_cons, Nat.succ_mul]
      omega

def DemonBank.step {dimension : Dimension} {discounts : List Discount}
    (bank : DemonBank dimension discounts) (features : SwiftTd.ActiveSet dimension)
    (rewards : Cumulants discounts) : DemonBankOutput dimension discounts :=
  (bank.stepCosted features rewards).val

theorem DemonBank.step_def {dimension : Dimension} {discounts : List Discount}
    (bank : DemonBank dimension discounts) (features : SwiftTd.ActiveSet dimension)
    (rewards : Cumulants discounts) :
    bank.step features rewards =
      match bank, rewards with
      | .nil, .nil => ⟨.nil, .nil, #v[], #v[]⟩
      | .cons learner rest, .cons _origin reward rewards =>
        let result := learner.state.step _ features reward
        let next := rest.step features rewards
        ⟨.cons ⟨result.1, false,
            Eq.mp (congrArg (fun st => ManagedAdmission _ dimension st false)
              (SwiftTd.Entry.apply_def (.step features reward) learner.state))
              (.transition (.step features reward) trivial learner.admitted)⟩
            next.bank,
          .cons (Prediction.project _ result.2.value) next.predictions,
          (#v[result.2.error.abs] ++ next.errors).cast (by simp [Nat.add_comm]),
          (#v[reward] ++ next.cumulants).cast (by simp [Nat.add_comm])⟩ := by
  cases bank <;> cases rewards
  · simp only [DemonBank.step, DemonBank.stepCosted, Costed.op_val]
  · simp only [DemonBank.step, DemonBank.stepCosted, Costed.op_val, Costed.charge_val,
      Costed.bind_val, Costed.attach_val, Costed.prepend_val, NumericState.stepCosted_val]

theorem DemonBank.step_cons_predictions {dimension : Dimension} {discount : Discount}
    {rest : List Discount}
    (learner : Managed { role := .demon, rule := .discounted discount } dimension)
    (tail : DemonBank dimension rest) (features : SwiftTd.ActiveSet dimension)
    (origin : Option Departure) (reward : Binary32) (rewards : Cumulants rest) :
    ((DemonBank.cons learner tail).step features (.cons origin reward rewards)).predictions =
      .cons (Prediction.project discount (learner.state.step _ features reward).2.value)
        (tail.step features rewards).predictions := by
  simp only [DemonBank.step, DemonBank.stepCosted, Costed.op_val, Costed.charge_val,
    Costed.bind_val, Costed.attach_val, Costed.prepend_val, NumericState.stepCosted_val]

theorem Demon.step_prediction_legal {S Obs Res : Type} [Signal S Obs Res]
    {signal : S} {dimension : Dimension} (demon : Demon (Obs := Obs) (Res := Res) signal dimension)
    (features : SwiftTd.ActiveSet dimension) (obs : Obs) (res : Res) :
    (Signal.discount (Obs := Obs) (Res := Res) signal).predictionRange.Contains
      (demon.step features obs res).2.prediction.value :=
  (demon.step features obs res).2.prediction.legal

theorem DemonBank.step_feedback_length {dimension : Dimension} {discounts : List Discount}
    (bank : DemonBank dimension discounts) (features : SwiftTd.ActiveSet dimension)
    (rewards : Cumulants discounts) :
    (bank.step features rewards).predictions.words.length = discounts.length :=
  (bank.step features rewards).predictions.length

end Acorn.Features
