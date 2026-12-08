module

public import AcornPrimitives.FeatureConsumers
public import AcornPrimitives.Average

public section

namespace Acorn.Features

variable {config : Acorn.Config} {dimension : Dimension} {actions : Nat}

def Controller.predictAllCosted (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) : Costed (Vector Binary32 actions) :=
  Costed.mapVector (fun learner => learner.state.linearPredictionCosted features)
    controller.learners

theorem Controller.predictAllCosted_within (κ : Costs)
    (controller : Controller config dimension actions) (features : SwiftTd.ActiveSet dimension) :
    (controller.predictAllCosted features).Within κ
      (Library.vectorMap.work (κ .visit) actions
        (Library.foldl.work (κ .visit) features.indices.length (κ .sumTerm))) :=
  Costed.mapVector_within fun learner _ => learner.state.linearPredictionCosted_within κ features

def Controller.predictAll (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) : Vector Binary32 actions :=
  (controller.predictAllCosted features).val

theorem Controller.predictAllCosted_val (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) :
    (controller.predictAllCosted features).val = controller.predictAll features := by
  rfl

theorem Controller.predictAll_def (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) :
    controller.predictAll features =
      controller.learners.map (fun learner => learner.state.linearPrediction features) := by
  simp only [Controller.predictAll, Controller.predictAllCosted, Costed.mapVector_val,
    NumericState.linearPredictionCosted_val]

def Controller.traceDecay (_controller : Controller config dimension actions) : Binary32 :=
  config.rule.gamma.mul config.lambda

theorem Controller.traceDecay_def (controller : Controller config dimension actions) :
    controller.traceDecay = config.rule.gamma.mul config.lambda := by
  rfl

def Controller.clearCosted (controller : Controller config dimension actions) :
    Costed (Controller config dimension actions) := do
  let learners ← Costed.mapVector (fun learner => learner.applyCosted .clear trivial)
    controller.learners
  Costed.op .controllerClose ⟨learners, .zero, .zero, false⟩

theorem Controller.clearCosted_within (κ : Costs)
    (controller : Controller config dimension actions) {rowBound : Nat}
    (rowFits : ∀ learner : Managed config dimension,
      (learner.applyCosted .clear trivial).Within κ rowBound) :
    controller.clearCosted.Within κ
      (Library.vectorMap.work (κ .visit) actions rowBound + κ .controllerClose) := by
  unfold Controller.clearCosted
  exact Costed.bind_within (Costed.mapVector_within fun learner _ => rowFits learner)
    (Costed.op_within _ _ κ)

def Controller.clear (controller : Controller config dimension actions) :
    Controller config dimension actions :=
  controller.clearCosted.val

theorem Controller.clearCosted_val (controller : Controller config dimension actions) :
    controller.clearCosted.val = controller.clear := by
  rfl

theorem Controller.clear_def (controller : Controller config dimension actions) :
    controller.clear =
      ⟨controller.learners.map (fun learner => learner.apply .clear trivial), .zero, .zero,
        false⟩ := by
  simp only [Controller.clear, Controller.clearCosted, Costed.bind_val, Costed.mapVector_val,
    Costed.op_val, Managed.applyCosted_val]

def Managed.creditCosted (learner : Managed config dimension) (delta vd decay : Binary32)
    (restart : Bool) : Costed { result : Managed config dimension // result.phase = true } :=
  Costed.bind (Costed.attach (learner.applyCosted (.first delta vd decay) trivial)) fun credited =>
    Costed.charge .creditRestart <|
      if restart then
        Costed.bind (Costed.attach (credited.val.applyCosted .clear trivial)) fun cleared =>
          Costed.pure ⟨cleared.val, by
            rw [cleared.property, Managed.applyCosted_val]
            exact Managed.apply_phase credited.val .clear trivial⟩
      else Costed.pure ⟨credited.val, by
        rw [credited.property, Managed.applyCosted_val]
        exact Managed.apply_phase learner (.first delta vd decay) trivial⟩

theorem Managed.creditCosted_within (κ : Costs) (learner : Managed config dimension)
    (delta vd decay : Binary32) (restart : Bool) {firstBound clearBound : Nat}
    (firstFits : (learner.applyCosted (.first delta vd decay) trivial).Within κ firstBound)
    (clearFits : ∀ m : Managed config dimension, (m.applyCosted .clear trivial).Within κ clearBound) :
    (learner.creditCosted delta vd decay restart).Within κ
      (firstBound + (κ .creditRestart + clearBound)) := by
  unfold Managed.creditCosted
  refine Costed.bind_within (Costed.attach_within firstFits) ?_
  refine Costed.charge_within ?_
  split
  · refine (Costed.bind_within (b := 0) (Costed.attach_within (clearFits _)) ?_).mono
      (Nat.le_of_eq (Nat.add_zero _))
    exact Costed.pure_within _ κ
  · exact (Costed.pure_within _ κ).mono (Nat.zero_le _)

def Managed.credit (learner : Managed config dimension) (delta vd decay : Binary32)
    (restart : Bool) : { result : Managed config dimension // result.phase = true } :=
  (learner.creditCosted delta vd decay restart).val

theorem Managed.credit_def (learner : Managed config dimension) (delta vd decay : Binary32)
    (restart : Bool) :
    learner.credit delta vd decay restart =
      let credited := learner.apply (.first delta vd decay) trivial
      if restart then ⟨credited.apply .clear trivial, by rw [Managed.apply_phase]; rfl⟩
      else ⟨credited, by rw [Managed.apply_phase]; rfl⟩ := by
  unfold Managed.credit Managed.creditCosted
  rw [← Costed.bind_eq, Costed.bind_val, Costed.charge_val]
  cases restart
  · simp only [Bool.false_eq_true, ↓reduceIte, Costed.pure_val, Costed.attach_val,
      Managed.applyCosted_val]
  · simp only [↓reduceIte, ← Costed.bind_eq, Costed.bind_val, Costed.pure_val, Costed.attach_val,
      Managed.applyCosted_val]

def Controller.creditStepCosted (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (action : Action actions)
    (lag delta decay : Binary32) : Costed (Controller config dimension actions) :=
  let ⟨learners, _, vDelta, restart⟩ := controller
  Costed.bind (detachedUpdateCosted learners action fun learner =>
      Costed.bind (Costed.attach (learner.creditCosted delta vDelta decay restart)) fun chosen =>
        Costed.bind (Costed.attach (chosen.val.val.state.learnSecondLoopCosted config features .zero))
          fun second => Costed.pure (⟨second.val.1, false, by
            rw [second.property, NumericState.learnSecondLoopCosted_val]
            exact Eq.mp (congrArg (fun st => ManagedAdmission config dimension st false)
              (SwiftTd.Entry.apply_def (.second features .zero) chosen.val.val.state))
              (.transition (.second features .zero) chosen.val.property chosen.val.val.admitted)⟩,
            second.val.2))
    fun taken =>
      Costed.bind (Costed.mapFinIdx taken.1 fun index learner _ =>
          Costed.ite (index = action.val) (fun _ => Costed.pure learner) fun _ =>
            Costed.bind (learner.creditCosted delta vDelta decay restart) fun credited =>
              Costed.pure credited.val)
        fun rows => Costed.op .creditClose ⟨rows, lag, taken.2, false⟩

theorem Controller.creditStepCosted_within (κ : Costs)
    (controller : Controller config dimension actions) (features : SwiftTd.ActiveSet dimension)
    (action : Action actions) (lag delta decay : Binary32) {creditBound secondBound : Nat}
    (creditFits : ∀ learner : Managed config dimension,
      (learner.creditCosted delta controller.vDelta decay controller.restartPending).Within κ
        creditBound)
    (secondFits : ∀ state : NumericState config dimension,
      (state.learnSecondLoopCosted config features .zero).Within κ secondBound) :
    (controller.creditStepCosted features action lag delta decay).Within κ
      (creditBound + (secondBound +
        (Library.mapFinIdx.work (κ .visit) actions creditBound + κ .creditClose))) := by
  cases controller with
  | mk learners vOld vDelta restart =>
  unfold Controller.creditStepCosted
  refine Costed.Within.mono
    (a := (creditBound + (secondBound + 0)) +
      (Library.mapFinIdx.work (κ .visit) actions creditBound + κ .creditClose)) ?_ (by omega)
  refine Costed.bind_within (detachedUpdateCosted_within ?_) ?_
  · refine Costed.bind_within (Costed.attach_within (creditFits _)) ?_
    exact Costed.bind_within (Costed.attach_within (secondFits _)) (Costed.pure_within _ κ)
  · refine Costed.bind_within (Costed.mapFinIdx_within fun index =>
      Costed.ite_within (fun _ => (Costed.pure_within _ κ).mono (Nat.zero_le _))
        fun _ => by
          rw [← Costed.bind_eq]
          exact (Costed.bind_within_all (b := 0) (creditFits _)
            fun _ => Costed.pure_within _ κ).mono (Nat.le_of_eq (Nat.add_zero _)))
      (Costed.op_within _ _ κ)

def Controller.creditStep (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (action : Action actions)
    (lag delta decay : Binary32) : Controller config dimension actions :=
  (controller.creditStepCosted features action lag delta decay).val

theorem Controller.creditStepCosted_val (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (action : Action actions)
    (lag delta decay : Binary32) :
    (controller.creditStepCosted features action lag delta decay).val =
      controller.creditStep features action lag delta decay := by
  rfl

theorem Controller.creditStep_def (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (action : Action actions)
    (lag delta decay : Binary32) :
    controller.creditStep features action lag delta decay =
      let ⟨learners, _, vDelta, restart⟩ := controller
      let taken := detachedUpdate learners action fun learner =>
        let chosen := learner.credit delta vDelta decay restart
        let second := chosen.val.state.learnSecondLoop config features .zero
        (⟨second.1, false,
            Eq.mp (congrArg (fun st => ManagedAdmission config dimension st false)
              (SwiftTd.Entry.apply_def (.second features .zero) chosen.val.state))
              (.transition (.second features .zero) chosen.property chosen.val.admitted)⟩, second.2)
      ⟨taken.1.mapFinIdx fun index learner _ =>
          if index = action.val then learner else (learner.credit delta vDelta decay restart).val,
        lag, taken.2, false⟩ := by
  cases controller
  simp only [Controller.creditStep, Controller.creditStepCosted, detachedUpdateCosted_val,
    ← Costed.bind_eq, Costed.bind_val, Costed.op_val, Costed.mapFinIdx_val,
    Costed.ite_val, Costed.pure_val, Costed.attach_val, Managed.credit,
    NumericState.learnSecondLoopCosted_val]

theorem Controller.creditStep_eq (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (action : Action actions)
    (lag delta decay : Binary32) :
    controller.creditStep features action lag delta decay =
      let rows := controller.learners.map (fun learner =>
        learner.credit delta controller.vDelta decay controller.restartPending)
      let chosen := rows.get action
      let second := chosen.val.state.learnSecondLoop config features .zero
      let updated : Managed config dimension :=
        ⟨second.1, false,
          Eq.mp (congrArg (fun st => ManagedAdmission config dimension st false)
            (SwiftTd.Entry.apply_def (.second features .zero) chosen.val.state))
            (.transition (.second features .zero) chosen.property chosen.val.admitted)⟩
      ⟨(rows.map Subtype.val).set action.val updated action.isLt, lag, second.2, false⟩ := by
  cases controller with
  | mk learners vOld vDelta restart =>
    have row : (learners.map fun learner => learner.credit delta vDelta decay restart).get action =
        (learners.get action).credit delta vDelta decay restart :=
      Vector.getElem_map _ action.isLt
    simp only [Controller.creditStep_def, detachedUpdate_eq, row]
    congr 1
    apply Vector.ext
    intro position inside
    by_cases here : action.val = position
    · subst here
      simp only [Vector.getElem_mapFinIdx, Vector.getElem_set_self, ite_true]
    · have there : ¬position = action.val := fun same => here same.symm
      simp only [Vector.getElem_mapFinIdx, Vector.getElem_map,
        Vector.getElem_set_ne action.isLt inside here, there, ite_false]

def Controller.valuesStepCosted (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (values : Vector Binary32 actions)
    (action : Action actions) (reward bootstrap decay : Binary32) :
    Costed (Controller config dimension actions) :=
  Costed.charge .valuesOpen <| controller.creditStepCosted features action (values.get action)
    ((reward.add (bootstrap.mul (values.get action))).sub controller.vOld) decay

theorem Controller.valuesStepCosted_within (κ : Costs)
    (controller : Controller config dimension actions) (features : SwiftTd.ActiveSet dimension)
    (values : Vector Binary32 actions) (action : Action actions) (reward bootstrap decay : Binary32)
    {bound : Nat}
    (creditFits : (controller.creditStepCosted features action (values.get action)
      ((reward.add (bootstrap.mul (values.get action))).sub controller.vOld) decay).Within κ bound) :
    (controller.valuesStepCosted features values action reward bootstrap decay).Within κ
      (κ .valuesOpen + bound) :=
  Costed.charge_within creditFits

def Controller.valuesStep (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (values : Vector Binary32 actions)
    (action : Action actions) (reward bootstrap decay : Binary32) :
    Controller config dimension actions :=
  (controller.valuesStepCosted features values action reward bootstrap decay).val

theorem Controller.valuesStepCosted_val (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (values : Vector Binary32 actions)
    (action : Action actions) (reward bootstrap decay : Binary32) :
    (controller.valuesStepCosted features values action reward bootstrap decay).val =
      controller.valuesStep features values action reward bootstrap decay := by
  rfl

theorem Controller.valuesStep_def (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (values : Vector Binary32 actions)
    (action : Action actions) (reward bootstrap decay : Binary32) :
    controller.valuesStep features values action reward bootstrap decay =
      controller.creditStep features action (values.get action)
        ((reward.add (bootstrap.mul (values.get action))).sub controller.vOld) decay := by
  simp only [Controller.valuesStep, Controller.valuesStepCosted, Costed.charge_val,
    Controller.creditStep]

def Controller.releaseCosted (controller : Controller config dimension actions) :
    Costed (Controller config dimension actions) := do
  let learners ← Costed.mapVector (fun learner => learner.applyCosted .release trivial)
    controller.learners
  Costed.op .controllerClose { controller with learners := learners, vDelta := .zero }

theorem Controller.releaseCosted_within (κ : Costs)
    (controller : Controller config dimension actions) {rowBound : Nat}
    (rowFits : ∀ learner : Managed config dimension,
      (learner.applyCosted .release trivial).Within κ rowBound) :
    controller.releaseCosted.Within κ
      (Library.vectorMap.work (κ .visit) actions rowBound + κ .controllerClose) := by
  unfold Controller.releaseCosted
  exact Costed.bind_within (Costed.mapVector_within fun learner _ => rowFits learner)
    (Costed.op_within _ _ κ)

def Controller.release (controller : Controller config dimension actions) :
    Controller config dimension actions :=
  controller.releaseCosted.val

theorem Controller.release_def (controller : Controller config dimension actions) :
    controller.release =
      { controller with
        learners := controller.learners.map (fun learner => learner.apply .release trivial)
        vDelta := .zero } := by
  simp only [Controller.release, Controller.releaseCosted, Costed.bind_val, Costed.mapVector_val,
    Costed.op_val, Managed.applyCosted_val]

def Controller.startStepCosted (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (action : Action actions) (lag : Binary32) :
    Costed (Controller config dimension actions) := do
  let released ← controller.releaseCosted
  released.creditStepCosted features action lag .zero .zero

theorem Controller.startStepCosted_within (κ : Costs)
    (controller : Controller config dimension actions) (features : SwiftTd.ActiveSet dimension)
    (action : Action actions) (lag : Binary32) {relBound creditBound : Nat}
    (relFits : controller.releaseCosted.Within κ relBound)
    (creditFits : ∀ c : Controller config dimension actions,
      (c.creditStepCosted features action lag .zero .zero).Within κ creditBound) :
    (controller.startStepCosted features action lag).Within κ (relBound + creditBound) :=
  Costed.bind_within relFits (creditFits _)

def Controller.startStep (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (action : Action actions) (lag : Binary32) :
    Controller config dimension actions :=
  (controller.startStepCosted features action lag).val

theorem Controller.startStepCosted_val (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (action : Action actions) (lag : Binary32) :
    (controller.startStepCosted features action lag).val =
      controller.startStep features action lag := by
  rfl

theorem Controller.startStep_def (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (action : Action actions) (lag : Binary32) :
    controller.startStep features action lag =
      controller.release.creditStep features action lag .zero .zero := by
  simp only [Controller.startStep, Controller.startStepCosted, Costed.bind_val, Controller.release,
    Controller.creditStep]

def Controller.stopStepCosted (controller : Controller config dimension actions)
    (delta : Binary32) : Costed (Controller config dimension actions) :=
  let ⟨learners, _, vDelta, restart⟩ := controller
  Costed.bind (Costed.mapVector (fun learner =>
      Costed.bind (learner.creditCosted delta vDelta .zero restart) fun credited =>
        credited.val.applyCosted .release trivial) learners)
    fun rows => Costed.op .controllerClose ⟨rows, .zero, .zero, false⟩

theorem Controller.stopStepCosted_within (κ : Costs)
    (controller : Controller config dimension actions) (delta : Binary32)
    {creditBound relBound : Nat}
    (creditFits : ∀ learner : Managed config dimension,
      (learner.creditCosted delta controller.vDelta .zero controller.restartPending).Within κ
        creditBound)
    (relFits : ∀ learner : Managed config dimension,
      (learner.applyCosted .release trivial).Within κ relBound) :
    (controller.stopStepCosted delta).Within κ
      (Library.vectorMap.work (κ .visit) actions (creditBound + relBound) + κ .controllerClose) := by
  cases controller with
  | mk learners vOld vDelta restart =>
  unfold Controller.stopStepCosted
  exact Costed.bind_within (Costed.mapVector_within fun learner _ =>
      Costed.bind_within (creditFits learner) (relFits _))
    (Costed.op_within _ _ κ)

def Controller.stopStep (controller : Controller config dimension actions) (delta : Binary32) :
    Controller config dimension actions :=
  (controller.stopStepCosted delta).val

theorem Controller.stopStepCosted_val (controller : Controller config dimension actions)
    (delta : Binary32) :
    (controller.stopStepCosted delta).val = controller.stopStep delta := by
  rfl

theorem Controller.stopStep_def (controller : Controller config dimension actions)
    (delta : Binary32) :
    controller.stopStep delta =
      let ⟨learners, _, vDelta, restart⟩ := controller
      ⟨learners.map (fun learner =>
        (learner.credit delta vDelta .zero restart).val.apply .release trivial), .zero, .zero,
        false⟩ := by
  cases controller
  simp only [Controller.stopStep, Controller.stopStepCosted, ← Costed.bind_eq, Costed.bind_val,
    Costed.mapVector_val, Costed.op_val, Managed.credit, Managed.applyCosted_val]

theorem Controller.stopStep_eq (controller : Controller config dimension actions)
    (delta : Binary32) :
    controller.stopStep delta =
      ⟨controller.learners.map (fun learner =>
        (learner.credit delta controller.vDelta .zero controller.restartPending).val.apply
          .release trivial), .zero, .zero, false⟩ :=
  Controller.stopStep_def controller delta

def Controller.stepCosted (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (action : Action actions) (reward : Binary32) :
    Costed (Controller config dimension actions × Vector Binary32 actions) := do
  let values ← controller.predictAllCosted features
  let next ← controller.valuesStepCosted features values action reward config.rule.gamma
    controller.traceDecay
  Costed.pure (next, values)

theorem Controller.stepCosted_within (κ : Costs) (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (action : Action actions) (reward : Binary32)
    {predBound valBound : Nat}
    (predFits : (controller.predictAllCosted features).Within κ predBound)
    (valFits : ∀ vals : Vector Binary32 actions,
      (controller.valuesStepCosted features vals action reward config.rule.gamma
        controller.traceDecay).Within κ valBound) :
    (controller.stepCosted features action reward).Within κ (predBound + (valBound + 0)) :=
  Costed.bind_within predFits (Costed.bind_within (valFits _) (Costed.pure_within _ κ))

def Controller.step (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (action : Action actions) (reward : Binary32) :
    Controller config dimension actions × Vector Binary32 actions :=
  (controller.stepCosted features action reward).val

theorem Controller.step_def (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (action : Action actions) (reward : Binary32) :
    controller.step features action reward =
      let values := controller.predictAll features
      (controller.valuesStep features values action reward config.rule.gamma
        controller.traceDecay, values) := by
  simp only [Controller.step, Controller.stepCosted, Costed.bind_val, Costed.pure_val,
    Controller.predictAll, Controller.valuesStep]

def Controller.smdpStepCosted (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (action : Action actions)
    (reward : Binary32) (duration : UInt32) :
    Costed (Controller config dimension actions × Vector Binary32 actions) := do
  let values ← controller.predictAllCosted features
  let next ← Costed.charge .policyOpen <| controller.valuesStepCosted features values action
    reward (Portable.pow config.rule.gamma duration) (Portable.pow controller.traceDecay duration)
  Costed.pure (next, values)

theorem Controller.smdpStepCosted_within (κ : Costs)
    (controller : Controller config dimension actions) (features : SwiftTd.ActiveSet dimension)
    (action : Action actions) (reward : Binary32) (duration : UInt32) {predBound valBound : Nat}
    (predFits : (controller.predictAllCosted features).Within κ predBound)
    (valFits : ∀ vals : Vector Binary32 actions,
      (controller.valuesStepCosted features vals action reward
        (Portable.pow config.rule.gamma duration)
        (Portable.pow controller.traceDecay duration)).Within κ valBound) :
    (controller.smdpStepCosted features action reward duration).Within κ
      (predBound + ((κ .policyOpen + valBound) + 0)) :=
  Costed.bind_within predFits
    (Costed.bind_within (Costed.charge_within (valFits _)) (Costed.pure_within _ κ))

def Controller.smdpStep (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (action : Action actions)
    (reward : Binary32) (duration : UInt32) :
    Controller config dimension actions × Vector Binary32 actions :=
  (controller.smdpStepCosted features action reward duration).val

theorem Controller.smdpStep_def (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (action : Action actions)
    (reward : Binary32) (duration : UInt32) :
    controller.smdpStep features action reward duration =
      let values := controller.predictAll features
      (controller.valuesStep features values action reward
        (Portable.pow config.rule.gamma duration) (Portable.pow controller.traceDecay duration),
        values) := by
  simp only [Controller.smdpStep, Controller.smdpStepCosted, Costed.bind_val, Costed.charge_val,
    Costed.pure_val, Controller.predictAll, Controller.valuesStep]

def Controller.closeStepCosted (controller : Controller config dimension actions)
    (reward continuation : Binary32) (duration : UInt32) :
    Costed (Controller config dimension actions) := do
  let discount ← Costed.op .policyOpen (Portable.pow config.rule.gamma duration)
  let delta := (reward.add (discount.mul continuation)).sub controller.vOld
  Costed.charge .learnerError (controller.stopStepCosted delta)

theorem Controller.closeStepCosted_within (κ : Costs)
    (controller : Controller config dimension actions) (reward continuation : Binary32)
    (duration : UInt32) {stopBound : Nat}
    (stopFits : ∀ d : Binary32, (controller.stopStepCosted d).Within κ stopBound) :
    (controller.closeStepCosted reward continuation duration).Within κ
      (κ .policyOpen + (κ .learnerError + stopBound)) :=
  Costed.bind_within (Costed.op_within _ _ κ) (Costed.charge_within (stopFits _))

def Controller.closeStep (controller : Controller config dimension actions)
    (reward continuation : Binary32) (duration : UInt32) :
    Controller config dimension actions :=
  (controller.closeStepCosted reward continuation duration).val

theorem Controller.closeStep_def (controller : Controller config dimension actions)
    (reward continuation : Binary32) (duration : UInt32) :
    controller.closeStep reward continuation duration =
      controller.stopStep
        ((reward.add ((Portable.pow config.rule.gamma duration).mul continuation)).sub
          controller.vOld) := by
  simp only [Controller.closeStep, Controller.closeStepCosted, Costed.bind_val, Costed.op_val,
    Costed.charge_val, Controller.stopStep]

def Controller.terminalCosted (controller : Controller config dimension actions)
    (reward : Binary32) : Costed (Controller config dimension actions) :=
  let decay := controller.traceDecay
  let ⟨learners, vOld, vDelta, restart⟩ := controller
  let delta := reward.sub vOld
  Costed.charge .learnerError <| Costed.bind (Costed.mapVector
      (fun learner => learner.applyCosted (.first delta vDelta decay) trivial) learners)
    fun credited => (Controller.mk credited vOld vDelta restart).clearCosted

theorem Controller.terminalCosted_within (κ : Costs)
    (controller : Controller config dimension actions) (reward : Binary32)
    {firstBound clearBound : Nat}
    (firstFits : ∀ learner : Managed config dimension,
      (learner.applyCosted (.first (reward.sub controller.vOld) controller.vDelta
        controller.traceDecay) trivial).Within κ firstBound)
    (clearFits : ∀ c : Controller config dimension actions, c.clearCosted.Within κ clearBound) :
    (controller.terminalCosted reward).Within κ
      (κ .learnerError + (Library.vectorMap.work (κ .visit) actions firstBound + clearBound)) := by
  cases controller with
  | mk learners vOld vDelta restart =>
  unfold Controller.terminalCosted
  exact Costed.charge_within (Costed.bind_within
    (Costed.mapVector_within fun learner _ => firstFits learner) (clearFits _))

def Controller.terminal (controller : Controller config dimension actions) (reward : Binary32) :
    Controller config dimension actions :=
  (controller.terminalCosted reward).val

theorem Controller.terminalCosted_val (controller : Controller config dimension actions)
    (reward : Binary32) :
    (controller.terminalCosted reward).val = controller.terminal reward := by
  rfl

theorem Controller.terminal_def (controller : Controller config dimension actions)
    (reward : Binary32) :
    controller.terminal reward =
      let decay := controller.traceDecay
      let ⟨learners, vOld, vDelta, restart⟩ := controller
      let delta := reward.sub vOld
      let credited := learners.map
        (fun learner => learner.apply (.first delta vDelta decay) trivial)
      (Controller.mk credited vOld vDelta restart).clear := by
  cases controller
  simp only [Controller.terminal, Controller.terminalCosted, Costed.charge_val, ← Costed.bind_eq,
    Costed.bind_val, Costed.mapVector_val, Managed.applyCosted_val, Controller.clear]

theorem Controller.terminal_eq (controller : Controller config dimension actions)
    (reward : Binary32) :
    controller.terminal reward =
      (Controller.mk (controller.learners.map fun learner =>
          learner.apply (.first (reward.sub controller.vOld) controller.vDelta
            controller.traceDecay) trivial)
        controller.vOld controller.vDelta controller.restartPending).clear :=
  Controller.terminal_def controller reward

def Controller.stepRaw (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (raw : Nat) (reward : Binary32) :
    Option (Controller config dimension actions × Vector Binary32 actions) :=
  (Action.admit actions raw).map (fun action => controller.step features action reward)

theorem Controller.stepRaw_def (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (raw : Nat) (reward : Binary32) :
    controller.stepRaw features raw reward =
      (Action.admit actions raw).map (fun action => controller.step features action reward) := by
  rfl

theorem Controller.stepRaw_refuses (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (raw : Nat) (reward : Binary32)
    (outside : actions ≤ raw) : controller.stepRaw features raw reward = none := by
  simp [Controller.stepRaw, Action.admit, Nat.not_lt.mpr outside]

theorem Controller.step_observation (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (action : Action actions) (reward : Binary32) :
    (controller.step features action reward).2 = controller.predictAll features := by
  rw [Controller.step_def]

theorem Controller.valuesStep_lag (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (values : Vector Binary32 actions)
    (action : Action actions) (reward bootstrap decay : Binary32) :
    (controller.valuesStep features values action reward bootstrap decay).vOld = values.get action := by
  rw [Controller.valuesStep_def, Controller.creditStep_eq]

theorem Controller.valuesStep_eq_creditStep (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (values : Vector Binary32 actions)
    (action : Action actions) (reward bootstrap decay : Binary32) :
    controller.valuesStep features values action reward bootstrap decay =
      controller.creditStep features action (values.get action)
        ((reward.add (bootstrap.mul (values.get action))).sub controller.vOld) decay :=
  Controller.valuesStep_def controller features values action reward bootstrap decay

theorem Controller.stopStep_lags (controller : Controller config dimension actions)
    (delta : Binary32) :
    (controller.stopStep delta).vOld = .zero ∧ (controller.stopStep delta).vDelta = .zero ∧
    (controller.stopStep delta).restartPending = false := by
  rw [Controller.stopStep_eq]
  exact ⟨rfl, rfl, rfl⟩

theorem Controller.terminal_lags (controller : Controller config dimension actions) (reward : Binary32) :
    (controller.terminal reward).vOld = .zero ∧
    (controller.terminal reward).vDelta = .zero ∧
    (controller.terminal reward).restartPending = false := by
  rw [Controller.terminal_eq, Controller.clear_def]
  exact ⟨rfl, rfl, rfl⟩

def Criterion.center (criterion : Criterion) (reward : Binary32) (duration : UInt32)
    (rate : RewardRate) : Binary32 :=
  match criterion with
  | .discounted => reward
  | .differential => reward.sub ((Binary32.ofUInt64 duration.toUInt64).mul rate.value)

theorem Criterion.center_discounted (reward : Binary32) (duration : UInt32) (rate : RewardRate) :
    Criterion.discounted.center reward duration rate = reward := by
  rfl

theorem Criterion.center_differential (reward : Binary32) (duration : UInt32) (rate : RewardRate) :
    Criterion.differential.center reward duration rate =
      reward.sub ((Binary32.ofUInt64 duration.toUInt64).mul rate.value) := by
  rfl

def Criterion.observe (criterion : Criterion) (tracker : AverageRewardTracker)
    (pending learning : Bool) (reward : Binary32) : AverageRewardTracker :=
  if pending && learning && criterion == .differential then tracker.observe reward else tracker

theorem Criterion.observe_def (criterion : Criterion) (tracker : AverageRewardTracker)
    (pending learning : Bool) (reward : Binary32) :
    criterion.observe tracker pending learning reward =
      if pending && learning && criterion == .differential then tracker.observe reward
      else tracker := by
  rfl

theorem Criterion.observe_initial (criterion : Criterion) (tracker : AverageRewardTracker)
    (learning : Bool) (reward : Binary32) : criterion.observe tracker false learning reward = tracker := by
  simp [Criterion.observe]

end Acorn.Features
