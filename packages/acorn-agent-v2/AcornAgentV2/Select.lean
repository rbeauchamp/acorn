module

public import AcornContracts.Conversion
public import AcornContracts.Poly
public import AcornContracts.Portable
public import AcornAgentV2.Config
public import AcornAgentV2.Encoder
public import AcornAgentV2.State

public section

namespace Acorn.V2.Agent

structure SmdpStepSignals (cfg : AgentConfig) (HookState : Type) where
  nextHookState : HookState
  trackEvent : Acorn.V2.SmdpOptionPlanner.TrackEvent cfg.optionCount
  optionTargetProbs : Vector Acorn.V2.LatentActionModel.UnitProb cfg.optionCount
  optionTermProbs : Vector Acorn.V2.LatentActionModel.UnitProb cfg.optionCount
  optionNextPolicies :
    Vector (Vector Acorn.V2.LatentActionModel.UnitProb cfg.maxActions.word.toNat)
      cfg.optionCount

structure SmdpHook (cfg : AgentConfig) (HookState : Type) where
  initial : HookState
  actionBonusCosted : HookState → Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig →
    Acorn.V2.LatentActionModel.LatentVec cfg.latentDim →
    Acorn.Poly.ActionMask cfg.maxActions →
    AgentCosted (Option (Vector Binary32 cfg.maxActions.word.toNat))
  stepSignalsCosted : HookState → Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig →
    Acorn.V2.LatentActionModel.LatentVec cfg.latentDim →
    Acorn.Poly.ActionMask cfg.maxActions →
    Fin cfg.maxActions.word.toNat →
    AgentCosted (SmdpStepSignals cfg HookState)

@[expose] def execOptionBonusWeight64 : Binary64 := ⟨0x3fe0000000000000⟩

@[expose] def followOptionBonusWeight64 : Binary64 := ⟨0x3fd0000000000000⟩

@[expose] def optionBonusVectorCosted (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (opt : Fin cfg.optionCount) (weight64 : Binary64) :
    AgentCosted (Option (Vector Binary32 cfg.maxActions.word.toNat)) := do
  let optVal ← ((planner.optionValues.get opt).evalCosted zLatent).mapSite
    (fun s => AgentSite.smdp (.planner s))
  let fallback ← firstLegalActionCosted mask
  let target := v2OptionTargetActionWithFallback cfg mask fallback opt
  let bonusVal := Conversion.narrow (weight64.mul (Conversion.widen optVal.value))
  let vec ← CostedWith.ofFn fun a : Fin cfg.maxActions.word.toNat =>
    CostedWith.op .smdpHook (if a.val = target.val then bonusVal else Binary32.zero)
  CostedWith.op .smdpHook (some vec)

@[expose] def defaultActionBonusCosted (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (mask : Acorn.Poly.ActionMask cfg.maxActions) :
    AgentCosted (Option (Vector Binary32 cfg.maxActions.word.toNat)) :=
  match hTr : planner.track with
  | .idle => CostedWith.op .smdpHook none
  | .executing opt =>
    have hOpt : opt < cfg.optionCount := by
      have hV := planner.trackValid
      rw [hTr] at hV
      exact hV
    optionBonusVectorCosted cfg planner zLatent mask ⟨opt, hOpt⟩ execOptionBonusWeight64
  | .following opt =>
    have hOpt : opt < cfg.optionCount := by
      have hV := planner.trackValid
      rw [hTr] at hV
      exact hV
    optionBonusVectorCosted cfg planner zLatent mask ⟨opt, hOpt⟩ followOptionBonusWeight64

theorem defaultActionBonus_idle (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (mask : Acorn.Poly.ActionMask cfg.maxActions) (hIdle : planner.track = .idle) :
    (defaultActionBonusCosted cfg planner zLatent mask).val = none := by
  unfold defaultActionBonusCosted
  split
  · exact CostedWith.op_val AgentSite.smdpHook none
  · rename_i hEq; rw [hIdle] at hEq; exact nomatch hEq
  · rename_i hEq; rw [hIdle] at hEq; exact nomatch hEq

theorem defaultActionBonus_executing (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (opt : Fin cfg.optionCount) (hExec : planner.track = .executing opt.val) :
    (defaultActionBonusCosted cfg planner zLatent mask).val =
      some (Vector.ofFn fun a : Fin cfg.maxActions.word.toNat =>
        if a.val = (v2OptionTargetAction cfg mask opt).val then
          Conversion.narrow (execOptionBonusWeight64.mul
            (Conversion.widen ((planner.optionValues.get opt).eval zLatent).value))
        else Binary32.zero) := by
  unfold defaultActionBonusCosted
  split
  · rename_i hEq; rw [hExec] at hEq; exact nomatch hEq
  · rename_i o hEq
    rw [hExec] at hEq
    have hO : o = opt.val := by cases hEq; rfl
    subst hO
    simp only [optionBonusVectorCosted, v2OptionTargetAction, v2FirstLegal,
      Acorn.V2.AmortizedPlanner.LinearHead.eval, CostedWith.bind_val, CostedWith.mapSite_val,
      CostedWith.ofFn_val, CostedWith.op_val]
    rfl
  · rename_i hEq; rw [hExec] at hEq; exact nomatch hEq

theorem defaultActionBonus_following (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (opt : Fin cfg.optionCount) (hFollow : planner.track = .following opt.val) :
    (defaultActionBonusCosted cfg planner zLatent mask).val =
      some (Vector.ofFn fun a : Fin cfg.maxActions.word.toNat =>
        if a.val = (v2OptionTargetAction cfg mask opt).val then
          Conversion.narrow (followOptionBonusWeight64.mul
            (Conversion.widen ((planner.optionValues.get opt).eval zLatent).value))
        else Binary32.zero) := by
  unfold defaultActionBonusCosted
  split
  · rename_i hEq; rw [hFollow] at hEq; exact nomatch hEq
  · rename_i hEq; rw [hFollow] at hEq; exact nomatch hEq
  · rename_i o hEq
    rw [hFollow] at hEq
    have hO : o = opt.val := by cases hEq; rfl
    subst hO
    simp only [optionBonusVectorCosted, v2OptionTargetAction, v2FirstLegal,
      Acorn.V2.AmortizedPlanner.LinearHead.eval, CostedWith.bind_val, CostedWith.mapSite_val,
      CostedWith.ofFn_val, CostedWith.op_val]
    rfl

theorem defaultActionBonus_zero_on_illegal (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (vec : Vector Binary32 cfg.maxActions.word.toNat)
    (hSome : (defaultActionBonusCosted cfg planner zLatent mask).val = some vec)
    (a : Fin cfg.maxActions.word.toNat) (hIll : mask.allowed[a] = false) :
    vec.get a = Binary32.zero := by
  cases hTr : planner.track with
  | idle =>
    rw [defaultActionBonus_idle cfg planner zLatent mask hTr] at hSome
    exact nomatch hSome
  | executing o =>
    have hOpt : o < cfg.optionCount := by have hV := planner.trackValid; rw [hTr] at hV; exact hV
    rw [defaultActionBonus_executing cfg planner zLatent mask ⟨o, hOpt⟩ hTr] at hSome
    cases hSome
    have hLeg := v2OptionTargetAction_legal cfg mask ⟨o, hOpt⟩
    have hNe : a.val ≠ (v2OptionTargetAction cfg mask ⟨o, hOpt⟩).val := by
      intro hEq
      have hFin : a = v2OptionTargetAction cfg mask ⟨o, hOpt⟩ := Fin.ext hEq
      have hEqAllow : mask.allowed[a] = mask.allowed[v2OptionTargetAction cfg mask ⟨o, hOpt⟩] := by
        cases hFin; rfl
      rw [hIll, hLeg] at hEqAllow
      exact Bool.noConfusion hEqAllow
    change (Vector.ofFn _)[a.val]'a.isLt = Binary32.zero
    rw [Vector.getElem_ofFn, ite_eq_right hNe]
  | following o =>
    have hOpt : o < cfg.optionCount := by have hV := planner.trackValid; rw [hTr] at hV; exact hV
    rw [defaultActionBonus_following cfg planner zLatent mask ⟨o, hOpt⟩ hTr] at hSome
    cases hSome
    have hLeg := v2OptionTargetAction_legal cfg mask ⟨o, hOpt⟩
    have hNe : a.val ≠ (v2OptionTargetAction cfg mask ⟨o, hOpt⟩).val := by
      intro hEq
      have hFin : a = v2OptionTargetAction cfg mask ⟨o, hOpt⟩ := Fin.ext hEq
      have hEqAllow : mask.allowed[a] = mask.allowed[v2OptionTargetAction cfg mask ⟨o, hOpt⟩] := by
        cases hFin; rfl
      rw [hIll, hLeg] at hEqAllow
      exact Bool.noConfusion hEqAllow
    change (Vector.ofFn _)[a.val]'a.isLt = Binary32.zero
    rw [Vector.getElem_ofFn, ite_eq_right hNe]

def defaultTrackEventCosted (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim) :
    AgentCosted (Acorn.V2.SmdpOptionPlanner.TrackEvent cfg.optionCount) :=
  CostedWith.dite (0 < cfg.optionCount)
    (fun hOpt =>
      if planner.track.isIdle then
        CostedWith.bind
          ((Acorn.V2.SmdpOptionPlanner.smdpChooseOptionCosted planner zLatent hOpt).mapSite
            AgentSite.smdp)
          fun bestOpt =>
            CostedWith.op .smdpHook
              (Acorn.V2.SmdpOptionPlanner.TrackEvent.startExecuting bestOpt.1)
      else
        CostedWith.op .smdpHook Acorn.V2.SmdpOptionPlanner.TrackEvent.terminate)
    (fun _ => CostedWith.op .smdpHook Acorn.V2.SmdpOptionPlanner.TrackEvent.stay)

theorem defaultTrackEvent_idle (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (hOpt : 0 < cfg.optionCount) (hIdle : planner.track = .idle) :
    ∃ opt : Fin cfg.optionCount,
      (defaultTrackEventCosted cfg planner zLatent).val =
        Acorn.V2.SmdpOptionPlanner.TrackEvent.startExecuting opt := by
  unfold defaultTrackEventCosted
  rw [CostedWith.dite_val, dite_eq_left hOpt, hIdle]
  simp only [Acorn.V2.LatentActionModel.OptionTrack.isIdle, ↓reduceIte]
  rw [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.op_val]
  exact ⟨_, rfl⟩

theorem defaultTrackEvent_not_idle (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (hOpt : 0 < cfg.optionCount) (hNotIdle : planner.track.isIdle = false) :
    (defaultTrackEventCosted cfg planner zLatent).val =
      Acorn.V2.SmdpOptionPlanner.TrackEvent.terminate := by
  unfold defaultTrackEventCosted
  rw [CostedWith.dite_val, dite_eq_left hOpt, hNotIdle]
  simp only [Bool.false_eq_true, ↓reduceIte, CostedWith.op_val]

def defaultOptionNextPoliciesCosted (cfg : AgentConfig)
    (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (fallback : { a : Fin cfg.maxActions.word.toNat // mask.allowed[a] = true }) :
    AgentCosted
      (Vector (Vector Acorn.V2.LatentActionModel.UnitProb cfg.maxActions.word.toNat)
        cfg.optionCount) :=
  CostedWith.ofFn fun opt : Fin cfg.optionCount =>
    let target := v2OptionTargetActionWithFallback cfg mask fallback opt
    CostedWith.ofFn fun a : Fin cfg.maxActions.word.toNat =>
      CostedWith.op .smdpHook
        (if a.val = target.val then
          Acorn.V2.LatentActionModel.oneUnit
        else
          Acorn.V2.LatentActionModel.zeroUnit)

def defaultStepSignalsCosted (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (action : Fin cfg.maxActions.word.toNat) :
    AgentCosted (SmdpStepSignals cfg Unit) := do
  let trackEvent ← defaultTrackEventCosted cfg planner zLatent
  let fallback ← firstLegalActionCosted mask
  let optTargets ← CostedWith.ofFn fun opt : Fin cfg.optionCount =>
    CostedWith.op .smdpHook
      (if action.val = (v2OptionTargetActionWithFallback cfg mask fallback opt).val then
        Acorn.V2.LatentActionModel.oneUnit
      else
        Acorn.V2.LatentActionModel.zeroUnit)
  let optTerms ← CostedWith.ofFn fun _ : Fin cfg.optionCount =>
    CostedWith.op .smdpHook defaultOptionTermProb
  let optNextPols ← defaultOptionNextPoliciesCosted cfg mask fallback
  CostedWith.op .smdpHook ⟨(), trackEvent, optTargets, optTerms, optNextPols⟩

@[expose] def defaultSmdpHook (cfg : AgentConfig) : SmdpHook cfg Unit where
  initial := ()
  actionBonusCosted _ planner zLatent mask :=
    defaultActionBonusCosted cfg planner zLatent mask
  stepSignalsCosted _ planner zLatent mask action :=
    defaultStepSignalsCosted cfg planner zLatent mask action

theorem defaultStepSignals_fields (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (action : Fin cfg.maxActions.word.toNat) :
    let sig := (defaultStepSignalsCosted cfg planner zLatent mask action).val
    sig.trackEvent = (defaultTrackEventCosted cfg planner zLatent).val ∧
      sig.optionTargetProbs = v2OptionTargetProbs cfg mask action ∧
      sig.optionTermProbs = v2OptionTermProbs cfg ∧
      sig.optionNextPolicies = v2OptionNextPolicies cfg mask zLatent := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [defaultStepSignalsCosted, CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val]
  · simp only [defaultStepSignalsCosted, v2OptionTargetProbs, v2OptionTargetAction, v2FirstLegal,
      CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val]
    rfl
  · simp only [defaultStepSignalsCosted, v2OptionTermProbs,
      CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val]
    ext k hk
    rw [Vector.getElem_ofFn, Vector.getElem_replicate hk]
  · simp only [defaultStepSignalsCosted, defaultOptionNextPoliciesCosted,
      v2OptionNextPolicies, v2OptionPolicy, v2OptionPolicyWithFallback, v2FirstLegal,
      CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val]
    rfl

structure ForwardOutput (cfg : AgentConfig) where
  rtuFeats32 : Vector Binary32 cfg.rtuFeatureDim
  rtuFeatsFinite : Vector Acorn.DiagonalRtu.Finite32 cfg.rtuFeatureDim
  nextRtuState : Acorn.DiagonalRtu.LinearState cfg.rtuUnits cfg.obsDim
  zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim
  controlFeats : Vector Binary32 cfg.controlDim

structure SelectionOutput (cfg : AgentConfig) where
  action : Fin cfg.maxActions.word.toNat
  behaviorProb : Acorn.V2.LatentActionModel.UnitProb
  targetProb : Acorn.V2.LatentActionModel.UnitProb
  nextControlRng : Acorn.CompactTrunk.NonZeroXoshiro

structure ChoiceOutput (cfg : AgentConfig) (HookState : Type) where
  rtuFeatsFinite : Vector Acorn.DiagonalRtu.Finite32 cfg.rtuFeatureDim
  nextRtuState : Acorn.DiagonalRtu.LinearState cfg.rtuUnits cfg.obsDim
  zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim
  controlFeats : Vector Binary32 cfg.controlDim
  action : Fin cfg.maxActions.word.toNat
  behaviorProb : Acorn.V2.LatentActionModel.UnitProb
  targetProb : Acorn.V2.LatentActionModel.UnitProb
  nextControlRng : Acorn.CompactTrunk.NonZeroXoshiro
  signals : SmdpStepSignals cfg HookState

@[expose] def half64 : Binary64 := ⟨0x3fe0000000000000⟩

@[expose] def preserveNonZeroRng (raw : Rng.Xoshiro256)
    (fallback : Acorn.CompactTrunk.NonZeroXoshiro) : Acorn.CompactTrunk.NonZeroXoshiro :=
  if h : raw = .zero then fallback else ⟨raw, h⟩

@[expose] def controlFeatureEntry (cfg : AgentConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim) (idx : Fin cfg.controlDim) :
    Binary32 :=
  if h : idx.val < cfg.latentDim then
    (Bounded32.project controlLatentRange
      ((zLatent.get ⟨idx.val, h⟩).value.mul controlLatentScale32)).value
  else
    Binary32.one

@[expose] def buildControlFeatures (cfg : AgentConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim) :
    Vector Binary32 cfg.controlDim :=
  Vector.ofFn (controlFeatureEntry cfg zLatent)

def buildControlFeaturesCosted (cfg : AgentConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim) :
    AgentCosted (Vector Binary32 cfg.controlDim) :=
  CostedWith.ofFn fun idx : Fin cfg.controlDim =>
    CostedWith.op .bridgeStep (controlFeatureEntry cfg zLatent idx)

theorem buildControlFeaturesCosted_val (cfg : AgentConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim) :
    (buildControlFeaturesCosted cfg zLatent).val = buildControlFeatures cfg zLatent := by
  simp only [buildControlFeaturesCosted, buildControlFeatures, CostedWith.ofFn_val, CostedWith.op_val]

theorem buildControlFeatures_bias_one (cfg : AgentConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim) :
    (buildControlFeatures cfg zLatent).get
        ⟨cfg.latentDim, by unfold AgentConfig.controlDim; omega⟩ = Binary32.one := by
  have hDim : cfg.latentDim < cfg.controlDim := by unfold AgentConfig.controlDim; omega
  change (Vector.ofFn (controlFeatureEntry cfg zLatent))[cfg.latentDim]'hDim = Binary32.one
  rw [Vector.getElem_ofFn]
  simp only [controlFeatureEntry, Nat.lt_irrefl, ↓reduceDIte]

theorem buildControlFeatures_latent_bounded (cfg : AgentConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim) (j : Fin cfg.latentDim) :
    controlLatentRange.Contains
      ((buildControlFeatures cfg zLatent).get ⟨j.val, by unfold AgentConfig.controlDim; omega⟩) := by
  have hDim : j.val < cfg.controlDim := by unfold AgentConfig.controlDim; omega
  change controlLatentRange.Contains ((Vector.ofFn (controlFeatureEntry cfg zLatent))[j.val]'hDim)
  rw [Vector.getElem_ofFn]
  simp only [controlFeatureEntry, j.isLt, ↓reduceDIte]
  exact (Bounded32.project controlLatentRange _).legal

def concatRtuOutCosted (cfg : AgentConfig)
    (out : Acorn.DiagonalRtu.LinearStepOutput cfg.rtuUnits) :
    AgentCosted (Vector Binary32 cfg.rtuFeatureDim) :=
  CostedWith.ofFn fun idx : Fin cfg.rtuFeatureDim =>
    let v :=
      if h : idx.val < cfg.rtuUnits then
        out.out1[idx.val]'h
      else
        out.out2[idx.val - cfg.rtuUnits]'(by
          have hLt := idx.isLt
          unfold AgentConfig.rtuFeatureDim at hLt
          omega)
    CostedWith.op .bridgeStep v

def toFiniteRtuFeatsCosted {n : Nat} (xs : Vector Binary32 n) :
    AgentCosted (Vector Acorn.DiagonalRtu.Finite32 n) :=
  CostedWith.ofFn fun idx : Fin n =>
    CostedWith.op .bridgeStep (Acorn.DiagonalRtu.Finite32.orFallback .zero (xs.get idx))

def clampLatentCosted (cfg : AgentConfig) (raw : Vector Binary32 cfg.latentDim) :
    AgentCosted (Acorn.V2.LatentActionModel.LatentVec cfg.latentDim) :=
  CostedWith.ofFn fun idx : Fin cfg.latentDim =>
    CostedWith.op .bridgeStep
      (Bounded32.project Acorn.Poly.unitSigned (Portable.tanh (raw.get idx)))

def encodeAndRtuCosted {maxTokens maxScalars : Nat} (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) :
    AgentCosted
      (Vector Binary32 cfg.rtuFeatureDim ×
        Vector Acorn.DiagonalRtu.Finite32 cfg.rtuFeatureDim ×
        Acorn.DiagonalRtu.LinearState cfg.rtuUnits cfg.obsDim) := do
  let obsVec ← encodeObsCosted cfg obs
  let obs32 := unitScalarVecToBinary32 obsVec
  let rtuStep ← (Acorn.DiagonalRtu.linearStepCosted .tanh state.rtuParams state.rtuState obs32).mapSite
    AgentSite.rtu
  let rtuFeats32 ← concatRtuOutCosted cfg rtuStep.1
  let rtuFeatsFinite ← toFiniteRtuFeatsCosted rtuFeats32
  CostedWith.op .bridgeStep (rtuFeats32, rtuFeatsFinite, rtuStep.2)

def encodeAndForwardCosted {maxTokens maxScalars : Nat} (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) :
    AgentCosted (ForwardOutput cfg) := do
  let rtuRes ← encodeAndRtuCosted cfg state obs
  let cache ← (Acorn.CompactTrunk.forwardWithCacheCosted cfg.trunkCfg state.trunk rtuRes.1).mapSite
    AgentSite.trunk
  let zLatent ← clampLatentCosted cfg cache.output
  let controlFeats ← buildControlFeaturesCosted cfg zLatent
  CostedWith.op .bridgeStep ⟨rtuRes.1, rtuRes.2.1, rtuRes.2.2, zLatent, controlFeats⟩

theorem encodeAndForward_controlFeats_eq {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (state : State cfg) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) :
    (encodeAndForwardCosted cfg state obs).val.controlFeats =
      buildControlFeatures cfg (encodeAndForwardCosted cfg state obs).val.zLatent := by
  simp only [encodeAndForwardCosted, CostedWith.bind_val, CostedWith.mapSite_val,
    CostedWith.op_val, buildControlFeaturesCosted_val]

theorem encodeAndRtu_feats_get {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (state : State cfg) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (j : Fin cfg.rtuFeatureDim) :
    ((encodeAndRtuCosted cfg state obs).val.1).get j =
      let rtuOut := (Acorn.DiagonalRtu.linearStepCosted .tanh state.rtuParams state.rtuState
        (unitScalarVecToBinary32 (encodeObs cfg obs))).val.1
      if h : j.val < cfg.rtuUnits then
        rtuOut.out1[j.val]'h
      else
        rtuOut.out2[j.val - cfg.rtuUnits]'(by
          have hLt := j.isLt; unfold AgentConfig.rtuFeatureDim at hLt; omega) := by
  simp only [encodeAndRtuCosted, encodeObs_val_eq, concatRtuOutCosted,
    CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.ofFn_val, CostedWith.op_val]
  change (Vector.ofFn _)[j.val]'j.isLt = _
  rw [Vector.getElem_ofFn]

theorem encodeAndRtu_nextRtuState_eq {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (state : State cfg) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) :
    (encodeAndRtuCosted cfg state obs).val.2.2 =
      (Acorn.DiagonalRtu.linearStepCosted .tanh state.rtuParams state.rtuState
        (unitScalarVecToBinary32 (encodeObs cfg obs))).val.2 := by
  simp only [encodeAndRtuCosted, encodeObs_val_eq,
    CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]

theorem encodeAndForward_zLatent_get {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (state : State cfg) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (k : Fin cfg.latentDim) :
    (encodeAndForwardCosted cfg state obs).val.zLatent.get k =
      Bounded32.project Acorn.Poly.unitSigned
        (Portable.tanh
          ((Acorn.CompactTrunk.forwardWithCache cfg.trunkCfg state.trunk
            (encodeAndRtuCosted cfg state obs).val.1).output.get k)) := by
  simp only [encodeAndForwardCosted, clampLatentCosted, CostedWith.bind_val,
    CostedWith.mapSite_val, CostedWith.ofFn_val, CostedWith.op_val]
  change (Vector.ofFn _)[k.val]'k.isLt = _
  rw [Vector.getElem_ofFn]
  have hF := Acorn.CompactTrunk.forwardWithCacheCosted_val cfg.trunkCfg state.trunk
    (encodeAndRtuCosted cfg state obs).val.1
  rw [hF]; rfl

theorem encodeAndForward_nextRtuState_eq {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (state : State cfg) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) :
    (encodeAndForwardCosted cfg state obs).val.nextRtuState =
      (encodeAndRtuCosted cfg state obs).val.2.2 := by
  simp only [encodeAndForwardCosted, CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]

def plannerActionValuesCosted (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim) :
    AgentCosted (Vector Binary32 cfg.maxActions.word.toNat) :=
  CostedWith.ofFn fun a : Fin cfg.maxActions.word.toNat =>
    CostedWith.bind
      ((planner.actionValues.get a).evalCosted zLatent |>.mapSite
        (fun s => AgentSite.smdp (.planner s)))
      fun v => CostedWith.op .bridgeStep v.value

theorem plannerActionValues_get (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (a : Fin cfg.maxActions.word.toNat) :
    (plannerActionValuesCosted cfg planner zLatent).val.get a =
      ((planner.actionValues.get a).eval zLatent).value := by
  unfold plannerActionValuesCosted Acorn.V2.AmortizedPlanner.LinearHead.eval
  rw [CostedWith.ofFn_val]
  change (Vector.ofFn _)[a.val]'a.isLt = _
  rw [Vector.getElem_ofFn, ← CostedWith.bind_eq, CostedWith.bind_val,
    CostedWith.mapSite_val, CostedWith.op_val]

def blendActionValuesCosted {n : Nat}
    (sarsaVals planVals : Vector Binary32 n)
    (hookVals : Option (Vector Binary32 n)) :
    AgentCosted (Vector Binary32 n) :=
  CostedWith.ofFn fun a : Fin n =>
    let base64 := half64.mul
      ((Conversion.widen (sarsaVals.get a)).add (Conversion.widen (planVals.get a)))
    let total64 :=
      match hookVals with
      | none => base64
      | some bonus => base64.add (Conversion.widen (bonus.get a))
    CostedWith.op .bridgeStep (Conversion.narrow total64)

theorem blendActionValues_none_get {n : Nat} (sarsaVals planVals : Vector Binary32 n)
    (a : Fin n) :
    (blendActionValuesCosted sarsaVals planVals none).val.get a =
      Conversion.narrow (half64.mul
        ((Conversion.widen (sarsaVals.get a)).add (Conversion.widen (planVals.get a)))) := by
  unfold blendActionValuesCosted
  rw [CostedWith.ofFn_val]
  change (Vector.ofFn _)[a.val]'a.isLt = _
  rw [Vector.getElem_ofFn, CostedWith.op_val]

theorem blendActionValues_some_get {n : Nat} (sarsaVals planVals bonus : Vector Binary32 n)
    (a : Fin n) :
    (blendActionValuesCosted sarsaVals planVals (some bonus)).val.get a =
      Conversion.narrow ((half64.mul
        ((Conversion.widen (sarsaVals.get a)).add (Conversion.widen (planVals.get a)))).add
        (Conversion.widen (bonus.get a))) := by
  unfold blendActionValuesCosted
  rw [CostedWith.ofFn_val]
  change (Vector.ofFn _)[a.val]'a.isLt = _
  rw [Vector.getElem_ofFn, CostedWith.op_val]

@[expose] def sarsaTargetProbRawCosted {maxActions : Word.Count}
    (sarsaVals : Vector Binary32 maxActions.word.toNat)
    (mask : Acorn.Poly.ActionMask maxActions)
    (targetEpsilon : Bounded32 Acorn.Poly.unitInterval)
    (action : Fin maxActions.word.toNat) :
    CostedWith Acorn.RealSwiftTd.RealTdSite (Bounded32 Acorn.Poly.unitInterval) := do
  let legal ← Acorn.RealSwiftTd.legalActionsCosted mask
  let cands ← Acorn.RealSwiftTd.maskedCandidatesCosted sarsaVals legal
  let legalCount ← CostedWith.length legal
  let greedyCount ← CostedWith.length cands
  let inCands ← CostedWith.foldl
    (fun found a => CostedWith.op .compare (found || (a == action))) false cands
  CostedWith.op .policyOp
    (Acorn.RealSwiftTd.maskedActionProb targetEpsilon legalCount greedyCount
      mask.allowed[action] inCands)

def evalBlendedValuesCosted (cfg : AgentConfig) (state : State cfg)
    (controlFeats : Vector Binary32 cfg.controlDim)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (hookVals : Option (Vector Binary32 cfg.maxActions.word.toNat)) :
    AgentCosted (Vector Binary32 cfg.maxActions.word.toNat × Vector Binary32 cfg.maxActions.word.toNat) := do
  let sarsaVals ← (state.control.predictAllCosted controlFeats).mapSite AgentSite.control
  let planVals ← plannerActionValuesCosted cfg state.planner zLatent
  let blendedVals ← blendActionValuesCosted sarsaVals planVals hookVals
  CostedWith.op .bridgeStep (sarsaVals, blendedVals)

def selectBlendedFromValuesCosted (cfg : AgentConfig) (state : State cfg)
    (sarsaVals blendedVals : Vector Binary32 cfg.maxActions.word.toNat)
    (mask : Acorn.Poly.ActionMask cfg.maxActions) :
    AgentCosted (SelectionOutput cfg) := do
  let selPair ← (Acorn.RealSwiftTd.selectMaskedActionCosted blendedVals mask
    state.control.epsilon cfg.sarsaCfg.targetEpsilon state.controlRng.val).mapSite AgentSite.control
  let targetProb ← (sarsaTargetProbRawCosted sarsaVals mask cfg.sarsaCfg.targetEpsilon
    selPair.1.action).mapSite AgentSite.control
  let nextRng := preserveNonZeroRng selPair.2 state.controlRng
  CostedWith.op .bridgeStep ⟨selPair.1.action, selPair.1.behaviorProb, targetProb, nextRng⟩

theorem evalBlendedValues_val_of (cfg : AgentConfig) (state : State cfg)
    (controlFeats : Vector Binary32 cfg.controlDim)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (hookVals : Option (Vector Binary32 cfg.maxActions.word.toNat))
    (sarsaVals : Vector Binary32 cfg.maxActions.word.toNat)
    (hSarsa : (state.control.predictAllCosted controlFeats).val = sarsaVals)
    (planVals : Vector Binary32 cfg.maxActions.word.toNat)
    (hPlan : (plannerActionValuesCosted cfg state.planner zLatent).val = planVals)
    (blendedVals : Vector Binary32 cfg.maxActions.word.toNat)
    (hBlend : (blendActionValuesCosted sarsaVals planVals hookVals).val = blendedVals) :
    (evalBlendedValuesCosted cfg state controlFeats zLatent hookVals).val =
      (sarsaVals, blendedVals) := by
  unfold evalBlendedValuesCosted
  rw [CostedWith.bind_val, CostedWith.mapSite_val, hSarsa]
  rw [CostedWith.bind_val, hPlan]
  rw [CostedWith.bind_val, hBlend]
  rw [CostedWith.op_val]

theorem selectBlendedFromValues_val_of (cfg : AgentConfig) (state : State cfg)
    (sarsaVals blendedVals : Vector Binary32 cfg.maxActions.word.toNat)
    (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (sel : Acorn.RealSwiftTd.ActionSelection cfg.maxActions × Rng.Xoshiro256)
    (hSel : Acorn.RealSwiftTd.selectMaskedAction blendedVals mask
      state.control.epsilon cfg.sarsaCfg.targetEpsilon state.controlRng.val = sel)
    (tgt : Bounded32 Acorn.Poly.unitInterval)
    (hTgt : (sarsaTargetProbRawCosted sarsaVals mask cfg.sarsaCfg.targetEpsilon sel.1.action).val = tgt) :
    (selectBlendedFromValuesCosted cfg state sarsaVals blendedVals mask).val =
      ⟨sel.1.action, sel.1.behaviorProb, tgt, preserveNonZeroRng sel.2 state.controlRng⟩ := by
  unfold selectBlendedFromValuesCosted
  have hSelC :
      (Acorn.RealSwiftTd.selectMaskedActionCosted blendedVals mask
        state.control.epsilon cfg.sarsaCfg.targetEpsilon state.controlRng.val).val = sel := hSel
  rw [CostedWith.bind_val, CostedWith.mapSite_val, hSelC]
  rw [CostedWith.bind_val, CostedWith.mapSite_val, hTgt]
  rw [CostedWith.op_val]

theorem selectBlendedFromValues_action_eq (cfg : AgentConfig) (state : State cfg)
    (sarsaVals blendedVals : Vector Binary32 cfg.maxActions.word.toNat)
    (mask : Acorn.Poly.ActionMask cfg.maxActions) :
    (selectBlendedFromValuesCosted cfg state sarsaVals blendedVals mask).val.action =
      (Acorn.RealSwiftTd.selectMaskedAction blendedVals mask
        state.control.epsilon cfg.sarsaCfg.targetEpsilon state.controlRng.val).1.action := by
  simp only [selectBlendedFromValuesCosted, Acorn.RealSwiftTd.selectMaskedAction,
    CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]

private theorem reservoir_rng_advance {actions : Nat} (pending : List (Fin actions))
    (seen : UInt64) (pick : Fin actions) (rng : Rng.Xoshiro256) :
    (Acorn.RealSwiftTd.reservoir pending seen pick rng).2 = Rng.advance pending.length rng := by
  induction pending generalizing seen pick rng with
  | nil =>
    simp only [Acorn.RealSwiftTd.reservoir, Acorn.RealSwiftTd.reservoirCosted,
      CostedWith.op_val, List.length_nil, Rng.advance]
  | cons a rest ih =>
    simp only [Acorn.RealSwiftTd.reservoir, Acorn.RealSwiftTd.reservoirCosted,
      CostedWith.charge_val, List.length_cons]
    have hNext := ih (seen + 1)
      (if (rng.nextBelow (Word.Count.ofWord (seen + 1))).1.val == 0 then a else pick)
      (rng.nextBelow (Word.Count.ofWord (seen + 1))).2
    rw [Acorn.RealSwiftTd.reservoir] at hNext
    rw [hNext, Rng.nextBelow_transition]
    rfl

private theorem foldl_pad_rng_advance {maxActions : Word.Count} (items : List Nat)
    (drawn : Fin maxActions.word.toNat × Rng.Xoshiro256) :
    (items.foldl (fun d _ => (d.1, (d.2.nextBelow maxActions).2)) drawn).2 =
      Rng.advance items.length drawn.2 := by
  induction items generalizing drawn with
  | nil => rfl
  | cons _ rest ih =>
    rw [List.foldl_cons, ih, Rng.nextBelow_transition]
    rfl

theorem selectMaskedAction_rng_nonzero {maxActions : Word.Count}
    (values : Vector Binary32 maxActions.word.toNat)
    (mask : Acorn.Poly.ActionMask maxActions)
    (behaviorEpsilon targetEpsilon : Bounded32 Acorn.Poly.unitInterval)
    (rng : Rng.Xoshiro256) (hNz : rng ≠ .zero) :
    (Acorn.RealSwiftTd.selectMaskedAction values mask behaviorEpsilon targetEpsilon rng).2 ≠ .zero := by
  unfold Acorn.RealSwiftTd.selectMaskedAction Acorn.RealSwiftTd.selectMaskedActionCosted
  simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.length_val,
    CostedWith.range_val, CostedWith.foldl_val]
  rw [foldl_pad_rng_advance]
  change Rng.advance _ (Acorn.RealSwiftTd.reservoir _ 0 _ rng.nextF64.2).2 ≠ .zero
  rw [reservoir_rng_advance, Rng.nextF64_transition]
  exact Rng.advance_nonzero _ _ (Rng.advance_nonzero _ _ (Rng.advance_nonzero 1 rng hNz))

theorem preserveNonZeroRng_of_nonzero (raw : Rng.Xoshiro256)
    (fallback : Acorn.CompactTrunk.NonZeroXoshiro) (hNz : raw ≠ .zero) :
    (preserveNonZeroRng raw fallback).val = raw := by
  simp only [preserveNonZeroRng, hNz, ↓reduceDIte]

@[expose] def zeroBiasFeatures (cfg : AgentConfig) : Vector Binary32 cfg.controlDim :=
  buildControlFeatures cfg (Vector.replicate cfg.latentDim Acorn.V2.LatentActionModel.zeroLatent)

theorem zeroBiasFeatures_bias_one (cfg : AgentConfig) :
    (zeroBiasFeatures cfg).get ⟨cfg.latentDim, by unfold AgentConfig.controlDim; omega⟩ =
      Binary32.one :=
  buildControlFeatures_bias_one cfg _

theorem zeroBiasFeatures_latent_zero (cfg : AgentConfig) (j : Fin cfg.latentDim) :
    (zeroBiasFeatures cfg).get ⟨j.val, by unfold AgentConfig.controlDim; omega⟩ = Binary32.zero := by
  have hDim : j.val < cfg.controlDim := by unfold AgentConfig.controlDim; omega
  change (Vector.ofFn (controlFeatureEntry cfg
    (Vector.replicate cfg.latentDim Acorn.V2.LatentActionModel.zeroLatent)))[j.val]'hDim =
    Binary32.zero
  rw [Vector.getElem_ofFn]
  simp only [controlFeatureEntry, j.isLt, ↓reduceDIte]
  have hRep :
      (Vector.replicate cfg.latentDim Acorn.V2.LatentActionModel.zeroLatent).get j =
        Acorn.V2.LatentActionModel.zeroLatent := by
    change (Vector.replicate cfg.latentDim Acorn.V2.LatentActionModel.zeroLatent)[j.val]'j.isLt = _
    exact Vector.getElem_replicate j.isLt
  rw [hRep]
  decide

@[expose] def encodeAndRtuWork (cfg : AgentConfig) (maxTokens maxScalars : Nat)
    (κ : CostsOf AgentSite) : Nat :=
  encodeObsWork cfg maxTokens maxScalars κ +
    (Acorn.DiagonalRtu.linearStepWork (fun s => κ (.rtu s)) cfg.rtuUnits cfg.obsDim +
      (Library.ofFn.work (κ .visit) cfg.rtuFeatureDim (κ .bridgeStep) +
        (Library.ofFn.work (κ .visit) cfg.rtuFeatureDim (κ .bridgeStep) + κ .bridgeStep)))

@[expose] def encodeAndForwardWork (cfg : AgentConfig) (maxTokens maxScalars : Nat)
    (κ : CostsOf AgentSite) : Nat :=
  encodeAndRtuWork cfg maxTokens maxScalars κ +
    (Acorn.CompactTrunk.forwardWork cfg.trunkShape (fun s => κ (.trunk s)) +
      (Library.ofFn.work (κ .visit) cfg.latentDim (κ .bridgeStep) +
        (Library.ofFn.work (κ .visit) cfg.controlDim (κ .bridgeStep) + κ .bridgeStep)))

@[expose] def plannerActionValuesWork (cfg : AgentConfig) (κ : CostsOf AgentSite) : Nat :=
  Library.ofFn.work (κ .visit) cfg.maxActions.word.toNat
    (Acorn.V2.AmortizedPlanner.linearEvalWork cfg.latentDim (fun s => κ (.smdp (.planner s))) +
      κ .bridgeStep)

@[expose] def defaultActionBonusWork (cfg : AgentConfig) (κ : CostsOf AgentSite) : Nat :=
  Acorn.V2.AmortizedPlanner.linearEvalWork cfg.latentDim (fun s => κ (.smdp (.planner s))) +
    (firstLegalActionWork cfg.maxActions.word.toNat κ +
      (Library.ofFn.work (κ .visit) cfg.maxActions.word.toNat (κ .smdpHook) + κ .smdpHook))

@[expose] def defaultStepSignalsWork (cfg : AgentConfig) (κ : CostsOf AgentSite) : Nat :=
  (Acorn.V2.SmdpOptionPlanner.smdpChooseOptionWorkBound cfg.plannerConfig (fun s => κ (.smdp s)) +
      κ .smdpHook) +
    (firstLegalActionWork cfg.maxActions.word.toNat κ +
      (Library.ofFn.work (κ .visit) cfg.optionCount (κ .smdpHook) +
        (Library.ofFn.work (κ .visit) cfg.optionCount (κ .smdpHook) +
          (Library.ofFn.work (κ .visit) cfg.optionCount
              (Library.ofFn.work (κ .visit) cfg.maxActions.word.toNat (κ .smdpHook)) +
            κ .smdpHook))))

@[expose] def sarsaTargetProbWork (actions : Nat) (κ : CostsOf Acorn.RealSwiftTd.RealTdSite) : Nat :=
  (Library.finRange.control (κ CostSite.visit) actions +
      Library.filter.work (κ CostSite.visit) actions (κ .read)) +
    ((κ .read + Library.foldl.work (κ CostSite.visit) actions (κ .compare) +
        κ .policyOp + Library.filter.work (κ CostSite.visit) actions (κ .compare) + κ .policyOp) +
      (Library.length.control (κ CostSite.visit) actions +
        (Library.length.control (κ CostSite.visit) actions +
          (Library.foldl.work (κ CostSite.visit) actions (κ .compare) + κ .policyOp))))

@[expose] def selectPolicyWork (cfg : AgentConfig) (κ : CostsOf AgentSite) (selBound : Nat) : Nat :=
  (Library.vectorMap.work (κ (.control CostSite.visit)) cfg.maxActions.word.toNat
      (Acorn.RealSwiftTd.dotReduceWork (fun s => κ (.control s)) cfg.controlDim) +
    (plannerActionValuesWork cfg κ +
      (Library.ofFn.work (κ .visit) cfg.maxActions.word.toNat (κ .bridgeStep) + κ .bridgeStep))) +
  (selBound + (sarsaTargetProbWork cfg.maxActions.word.toNat (fun s => κ (.control s)) +
    κ .bridgeStep))

theorem concatRtuOutCosted_within (cfg : AgentConfig)
    (out : Acorn.DiagonalRtu.LinearStepOutput cfg.rtuUnits) (κ : CostsOf AgentSite) :
    (concatRtuOutCosted cfg out).Within κ
      (Library.ofFn.work (κ .visit) cfg.rtuFeatureDim (κ .bridgeStep)) :=
  CostedWith.ofFn_within fun _ => CostedWith.op_within .bridgeStep _ κ

theorem toFiniteRtuFeatsCosted_within {n : Nat} (xs : Vector Binary32 n)
    (κ : CostsOf AgentSite) :
    (toFiniteRtuFeatsCosted xs).Within κ (Library.ofFn.work (κ .visit) n (κ .bridgeStep)) :=
  CostedWith.ofFn_within fun _ => CostedWith.op_within .bridgeStep _ κ

theorem clampLatentCosted_within (cfg : AgentConfig) (raw : Vector Binary32 cfg.latentDim)
    (κ : CostsOf AgentSite) :
    (clampLatentCosted cfg raw).Within κ
      (Library.ofFn.work (κ .visit) cfg.latentDim (κ .bridgeStep)) :=
  CostedWith.ofFn_within fun _ => CostedWith.op_within .bridgeStep _ κ

theorem buildControlFeaturesCosted_within (cfg : AgentConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim) (κ : CostsOf AgentSite) :
    (buildControlFeaturesCosted cfg zLatent).Within κ
      (Library.ofFn.work (κ .visit) cfg.controlDim (κ .bridgeStep)) :=
  CostedWith.ofFn_within fun _ => CostedWith.op_within .bridgeStep _ κ

theorem encodeAndRtuCosted_within {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (state : State cfg) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (κ : CostsOf AgentSite) :
    (encodeAndRtuCosted cfg state obs).Within κ (encodeAndRtuWork cfg maxTokens maxScalars κ) := by
  unfold encodeAndRtuCosted encodeAndRtuWork
  refine CostedWith.bind_within_all (encodeObsCosted_within cfg obs κ) fun obsVec => ?_
  refine CostedWith.bind_mapSite_within_all
    (Acorn.DiagonalRtu.linearStepCosted_within .tanh state.rtuParams state.rtuState
      (unitScalarVecToBinary32 obsVec) (fun s => κ (.rtu s))) fun rtuStep => ?_
  refine CostedWith.bind_within_all (concatRtuOutCosted_within cfg rtuStep.1 κ) fun rtuFeats32 => ?_
  exact CostedWith.bind_within_all (toFiniteRtuFeatsCosted_within rtuFeats32 κ) fun _ =>
    CostedWith.op_within .bridgeStep _ κ

theorem encodeAndForwardCosted_within {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (state : State cfg) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (κ : CostsOf AgentSite) :
    (encodeAndForwardCosted cfg state obs).Within κ
      (encodeAndForwardWork cfg maxTokens maxScalars κ) := by
  unfold encodeAndForwardCosted encodeAndForwardWork
  refine CostedWith.bind_within_all (encodeAndRtuCosted_within cfg state obs κ) fun rtuRes => ?_
  refine CostedWith.bind_mapSite_within_all
    (Acorn.CompactTrunk.forwardWithCacheCosted_within cfg.trunkCfg state.trunk rtuRes.1
      (fun s => κ (.trunk s))) fun cache => ?_
  refine CostedWith.bind_within_all (clampLatentCosted_within cfg cache.output κ) fun zLatent => ?_
  exact CostedWith.bind_within_all (buildControlFeaturesCosted_within cfg zLatent κ) fun _ =>
    CostedWith.op_within .bridgeStep _ κ

theorem plannerActionValuesCosted_within (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim) (κ : CostsOf AgentSite) :
    (plannerActionValuesCosted cfg planner zLatent).Within κ (plannerActionValuesWork cfg κ) := by
  unfold plannerActionValuesCosted plannerActionValuesWork
  refine CostedWith.ofFn_within fun a => ?_
  rw [← CostedWith.bind_eq]
  exact CostedWith.bind_mapSite_within_all
    ((planner.actionValues.get a).evalCosted_within zLatent (fun s => κ (.smdp (.planner s))))
    fun _ => CostedWith.op_within .bridgeStep _ κ

theorem optionBonusVectorCosted_within (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (opt : Fin cfg.optionCount) (weight64 : Binary64) (κ : CostsOf AgentSite) :
    (optionBonusVectorCosted cfg planner zLatent mask opt weight64).Within κ
      (defaultActionBonusWork cfg κ) := by
  unfold optionBonusVectorCosted defaultActionBonusWork
  refine CostedWith.bind_mapSite_within_all
    ((planner.optionValues.get opt).evalCosted_within zLatent
      (fun s => κ (.smdp (.planner s)))) fun _ => ?_
  refine CostedWith.bind_within_all (firstLegalActionCosted_within mask κ) fun _ => ?_
  exact CostedWith.bind_within_all
    (CostedWith.ofFn_within fun _ => CostedWith.op_within .smdpHook _ κ)
    fun _ => CostedWith.op_within .smdpHook _ κ

theorem defaultActionBonusCosted_within (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (mask : Acorn.Poly.ActionMask cfg.maxActions) (κ : CostsOf AgentSite) :
    (defaultActionBonusCosted cfg planner zLatent mask).Within κ
      (defaultActionBonusWork cfg κ) := by
  unfold defaultActionBonusCosted
  split
  · exact (CostedWith.op_within .smdpHook none κ).mono
      (show κ .smdpHook ≤ defaultActionBonusWork cfg κ by unfold defaultActionBonusWork; omega)
  · exact optionBonusVectorCosted_within cfg planner zLatent mask _ execOptionBonusWeight64 κ
  · exact optionBonusVectorCosted_within cfg planner zLatent mask _ followOptionBonusWeight64 κ

theorem defaultStepSignalsCosted_within (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (action : Fin cfg.maxActions.word.toNat) (κ : CostsOf AgentSite) :
    (defaultStepSignalsCosted cfg planner zLatent mask action).Within κ
      (defaultStepSignalsWork cfg κ) := by
  unfold defaultStepSignalsCosted defaultStepSignalsWork defaultTrackEventCosted
    defaultOptionNextPoliciesCosted
  refine CostedWith.bind_within_all
    (CostedWith.dite_within
      (fun hOpt => by
        split
        · rw [← CostedWith.bind_eq]
          exact CostedWith.bind_mapSite_within_all
            (Acorn.V2.SmdpOptionPlanner.smdpChooseOptionCosted_within planner zLatent hOpt
              (fun s => κ (.smdp s)))
            fun _ => CostedWith.op_within .smdpHook _ κ
        · exact (CostedWith.op_within .smdpHook _ κ).mono (Nat.le_add_left _ _))
      (fun _ => (CostedWith.op_within .smdpHook _ κ).mono (Nat.le_add_left _ _)))
    fun _ => ?_
  refine CostedWith.bind_within_all (firstLegalActionCosted_within mask κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within fun _ => CostedWith.op_within .smdpHook _ κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within fun _ => CostedWith.op_within .smdpHook _ κ) fun _ => ?_
  exact CostedWith.bind_within_all
    (CostedWith.ofFn_within fun _ =>
      CostedWith.ofFn_within fun _ => CostedWith.op_within .smdpHook _ κ)
    fun _ => CostedWith.op_within .smdpHook _ κ

theorem blendActionValuesCosted_within {n : Nat}
    (sarsaVals planVals : Vector Binary32 n) (hookVals : Option (Vector Binary32 n))
    (κ : CostsOf AgentSite) :
    (blendActionValuesCosted sarsaVals planVals hookVals).Within κ
      (Library.ofFn.work (κ .visit) n (κ .bridgeStep)) :=
  CostedWith.ofFn_within fun _ => CostedWith.op_within .bridgeStep _ κ

theorem sarsaTargetProbRawCosted_within {maxActions : Word.Count}
    (sarsaVals : Vector Binary32 maxActions.word.toNat)
    (mask : Acorn.Poly.ActionMask maxActions)
    (targetEpsilon : Bounded32 Acorn.Poly.unitInterval)
    (action : Fin maxActions.word.toNat) (κ : CostsOf Acorn.RealSwiftTd.RealTdSite) :
    (sarsaTargetProbRawCosted sarsaVals mask targetEpsilon action).Within κ
      (sarsaTargetProbWork maxActions.word.toNat κ) := by
  unfold sarsaTargetProbRawCosted sarsaTargetProbWork
  have hLegalLen : (Acorn.RealSwiftTd.legalActionsCosted mask).val.length ≤
      maxActions.word.toNat := by
    change (Acorn.RealSwiftTd.legalActions mask).length ≤ maxActions.word.toNat
    rw [Acorn.RealSwiftTd.legalActions_def]
    simpa only [List.length_finRange] using
      List.length_filter_le (fun a => mask.allowed[a]) (List.finRange maxActions.word.toNat)
  have hLegalW : (Acorn.RealSwiftTd.legalActionsCosted mask).Within κ
      (Library.finRange.control (κ CostSite.visit) maxActions.word.toNat +
        Library.filter.work (κ CostSite.visit) maxActions.word.toNat (κ .read)) := by
    unfold Acorn.RealSwiftTd.legalActionsCosted
    refine CostedWith.bind_within (CostedWith.finRange_within maxActions.word.toNat κ) ?_
    have hF := CostedWith.filter_within (κ := κ) (bound := κ .read)
      (items := List.finRange maxActions.word.toNat)
      (test := fun a => CostedWith.op .read mask.allowed[a])
      (fun _ _ => CostedWith.op_within .read _ κ)
    simpa only [CostedWith.finRange_val, List.length_finRange] using hF
  have hCandW :
      (Acorn.RealSwiftTd.maskedCandidatesCosted sarsaVals
        (Acorn.RealSwiftTd.legalActionsCosted mask).val).Within κ
      (κ .read + Library.foldl.work (κ CostSite.visit) maxActions.word.toNat (κ .compare) +
        κ .policyOp + Library.filter.work (κ CostSite.visit) maxActions.word.toNat (κ .compare) +
        κ .policyOp) := by
    unfold Acorn.RealSwiftTd.maskedCandidatesCosted Acorn.RealSwiftTd.maskedBestCosted
    refine CostedWith.Within.mono
      (a := (κ .read + Library.foldl.work (κ CostSite.visit) maxActions.word.toNat (κ .compare)) +
        (κ .policyOp +
          (Library.filter.work (κ CostSite.visit) maxActions.word.toNat (κ .compare) +
            κ .policyOp))) ?_ (by omega)
    refine CostedWith.bind_within_all
      (CostedWith.bind_within_all (CostedWith.op_within .read _ κ) fun _ =>
        (CostedWith.foldl_within (κ := κ) (bound := κ .compare)
          (fun _ _ _ => CostedWith.op_within .compare _ κ)).mono
          (Library.work_mono .foldl hLegalLen (Nat.le_refl _))) fun _ => ?_
    refine CostedWith.bind_within_all (CostedWith.op_within .policyOp _ κ) fun _ => ?_
    exact CostedWith.bind_within_all
      ((CostedWith.filter_within (κ := κ) (bound := κ .compare)
        (fun _ _ => CostedWith.op_within .compare _ κ)).mono
        (Library.work_mono .filter hLegalLen (Nat.le_refl _))) fun _ =>
      CostedWith.op_within .policyOp _ κ
  have hCandLen :
      (Acorn.RealSwiftTd.maskedCandidatesCosted sarsaVals
        (Acorn.RealSwiftTd.legalActionsCosted mask).val).val.length ≤ maxActions.word.toNat := by
    unfold Acorn.RealSwiftTd.maskedCandidatesCosted
    simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.filter_val]
    split
    · exact hLegalLen
    · exact Nat.le_trans (List.length_filter_le _ _) hLegalLen
  refine CostedWith.bind_within hLegalW ?_
  refine CostedWith.bind_within hCandW ?_
  refine CostedWith.bind_within_all
    ((CostedWith.length_within _ κ).mono (Library.control_mono .length hLegalLen)) fun _ => ?_
  refine CostedWith.bind_within_all
    ((CostedWith.length_within _ κ).mono (Library.control_mono .length hCandLen)) fun _ => ?_
  exact CostedWith.bind_within_all
    ((CostedWith.foldl_within (κ := κ) (bound := κ .compare)
      (fun _ _ _ => CostedWith.op_within .compare _ κ)).mono
      (Library.work_mono .foldl hCandLen (Nat.le_refl _))) fun _ =>
    CostedWith.op_within .policyOp _ κ

theorem evalBlendedValuesCosted_within (cfg : AgentConfig) (state : State cfg)
    (controlFeats : Vector Binary32 cfg.controlDim)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (hookVals : Option (Vector Binary32 cfg.maxActions.word.toNat)) (κ : CostsOf AgentSite) :
    (evalBlendedValuesCosted cfg state controlFeats zLatent hookVals).Within κ
      (Library.vectorMap.work (κ (.control CostSite.visit)) cfg.maxActions.word.toNat
          (Acorn.RealSwiftTd.dotReduceWork (fun s => κ (.control s)) cfg.controlDim) +
        (plannerActionValuesWork cfg κ +
          (Library.ofFn.work (κ .visit) cfg.maxActions.word.toNat (κ .bridgeStep) +
            κ .bridgeStep))) := by
  unfold evalBlendedValuesCosted Acorn.RealSwiftTd.RealSwiftSarsaState.predictAllCosted
  have hPred := CostedWith.mapVector_within (κ := fun s => κ (.control s))
    (bound := Acorn.RealSwiftTd.dotReduceWork (fun s => κ (.control s)) cfg.controlDim)
    (items := state.control.heads) (operation := fun head => head.predictCosted controlFeats)
    (fun head _ => head.predictCosted_within (fun s => κ (.control s)) controlFeats)
  refine CostedWith.bind_mapSite_within_all hPred fun sarsaVals => ?_
  refine CostedWith.bind_within_all
    (plannerActionValuesCosted_within cfg state.planner zLatent κ) fun planVals => ?_
  exact CostedWith.bind_within_all
    (blendActionValuesCosted_within sarsaVals planVals hookVals κ) fun _ =>
    CostedWith.op_within .bridgeStep _ κ

theorem selectBlendedFromValuesCosted_within_of (cfg : AgentConfig) (state : State cfg)
    (sarsaVals blendedVals : Vector Binary32 cfg.maxActions.word.toNat)
    (mask : Acorn.Poly.ActionMask cfg.maxActions) (κ : CostsOf AgentSite) (selBound : Nat)
    (hSel : (Acorn.RealSwiftTd.selectMaskedActionCosted blendedVals mask
      state.control.epsilon cfg.sarsaCfg.targetEpsilon state.controlRng.val).Within
      (fun s => κ (.control s)) selBound) :
    (selectBlendedFromValuesCosted cfg state sarsaVals blendedVals mask).Within κ
      (selBound + (sarsaTargetProbWork cfg.maxActions.word.toNat (fun s => κ (.control s)) +
        κ .bridgeStep)) := by
  unfold selectBlendedFromValuesCosted
  refine CostedWith.bind_mapSite_within_all hSel fun selPair => ?_
  exact CostedWith.bind_mapSite_within_all
    (sarsaTargetProbRawCosted_within sarsaVals mask cfg.sarsaCfg.targetEpsilon
      selPair.1.action (fun s => κ (.control s)))
    fun _ => CostedWith.op_within .bridgeStep _ κ

end Acorn.V2.Agent
