module

public import AcornAgentV2.Config
public import AcornAgentV2.Encoder
public import AcornAgentV2.State
public import AcornAgentV2.Backward
public import AcornAgentV2.Select
public import AcornAgentV2.Step
public import AcornVerif.Intent.OneStream
public import AcornVerif.Intent.WorldInterface
public import AcornVerif.V2.RealSwiftTd
public import AcornVerif.V2.AgentV2Sensitivity
public import AcornVerif.V2.AgentV2SensitivityColdStart

@[expose] public section

namespace AcornVerif.V2.AgentV2Core

open Acorn Acorn.Checkpoint Acorn.Poly Acorn.Wire
open Acorn.V2.Agent Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner
open AcornVerif.Intent
open Float.Model (Format UnpackedFloat)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentRounding AcornVerif.PortableErrorBase AcornVerif.PortableActivationError
open AcornVerif.V2.AgentV2SensitivityColdCtrl AcornVerif.V2.AgentV2SensitivityColdStart

theorem v2StepWithHook_legal {HookState : Type} {maxTokens maxScalars signalCount : Nat}
    (cfg : AgentConfig) (hook : SmdpHook cfg HookState) (state : State cfg)
    (hookState : HookState) (obs : StructuredObs maxTokens maxScalars)
    (reward : Binary32) (mask : ActionMask cfg.maxActions)
    (signals : Vector Binary32 signalCount) :
    mask.allowed[(stepWithHook cfg hook state hookState obs reward mask signals).1] = true := by
  obtain ⟨blendedVals, hEq⟩ := chooseWithHook_action_exists_select cfg hook state hookState obs mask
  have hAct : (stepWithHook cfg hook state hookState obs reward mask signals).1 =
      (Acorn.RealSwiftTd.selectMaskedAction blendedVals mask
        state.control.epsilon cfg.sarsaCfg.targetEpsilon state.controlRng.val).1.action := by
    rw [stepWithHook_action_eq_choose, hEq]
  have hCongr :
      ∀ x y : Fin cfg.maxActions.word.toNat, x = y → mask.allowed[x] = mask.allowed[y] := by
    rintro x _ rfl; rfl
  rw [hCongr _ _ hAct]
  exact AcornVerif.V2.RealSwiftTd.selectMaskedAction_legal blendedVals mask
    state.control.epsilon cfg.sarsaCfg.targetEpsilon state.controlRng.val

theorem v2Step_legal {maxTokens maxScalars signalCount : Nat} (cfg : AgentConfig)
    (state : State cfg) (obs : StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount) :
    mask.allowed[(step cfg state obs reward mask signals).1] = true := by
  obtain ⟨blendedVals, hEq⟩ := step_action_exists_select cfg state obs reward mask signals
  have hCongr :
      ∀ x y : Fin cfg.maxActions.word.toNat, x = y → mask.allowed[x] = mask.allowed[y] := by
    rintro x _ rfl; rfl
  rw [hCongr _ _ hEq]
  exact AcornVerif.V2.RealSwiftTd.selectMaskedAction_legal blendedVals mask
    state.control.epsilon cfg.sarsaCfg.targetEpsilon state.controlRng.val

theorem v2WireStep_legal (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface) :
    PolyAction.Legal percept.available (v2WireStep w state percept).1 := by
  rw [PolyAction.Legal, v2WireStep_eq_step]
  exact v2Step_legal (AgentConfig.forWire w) state percept.obs percept.reward
    percept.available percept.signals

theorem v2WireFactory_legal (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface) :
    PolyAction.Legal percept.available (v2WireFactory.step w state percept).1 := by
  rw [v2WireFactory_step_eq]
  exact v2WireStep_legal w state percept

theorem v2OptionTrack_exclusive (track : OptionTrack) :
    ¬ (track.isExecuting = true ∧ track.isFollowing = true) := by
  cases track <;> simp [OptionTrack.isExecuting, OptionTrack.isFollowing]

theorem v2State_optionTrack_exclusive (cfg : AgentConfig) (s : State cfg) :
    ¬ (s.optionTrack.isExecuting = true ∧ s.optionTrack.isFollowing = true) ∧
      s.optionTrack.Valid cfg.optionCount :=
  ⟨v2OptionTrack_exclusive s.optionTrack, State.optionTrack_valid s⟩

theorem v2Step_optionTrack_exclusive {maxTokens maxScalars signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg)
    (obs : StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount) :
    let next := (step cfg state obs reward mask signals).2.1
    ¬ (next.optionTrack.isExecuting = true ∧ next.optionTrack.isFollowing = true) ∧
      next.optionTrack.Valid cfg.optionCount :=
  v2State_optionTrack_exclusive cfg (step cfg state obs reward mask signals).2.1

theorem v2StepWithHook_optionTrack_exclusive {HookState : Type}
    {maxTokens maxScalars signalCount : Nat} (cfg : AgentConfig)
    (hook : SmdpHook cfg HookState) (state : State cfg) (hookState : HookState)
    (obs : StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount) :
    let next := (stepWithHook cfg hook state hookState obs reward mask signals).2.1
    ¬ (next.optionTrack.isExecuting = true ∧ next.optionTrack.isFollowing = true) ∧
      next.optionTrack.Valid cfg.optionCount :=
  v2State_optionTrack_exclusive cfg
    (stepWithHook cfg hook state hookState obs reward mask signals).2.1

def v2StepWork (cfg : AgentConfig) (maxTokens maxScalars : Nat)
    (κ : CostsOf AgentSite) : Nat :=
  (encodeAndForwardWork cfg maxTokens maxScalars κ +
    (defaultActionBonusWork cfg κ +
      (selectPolicyWork cfg κ
          (AcornVerif.V2.RealSwiftTd.selectMaskedActionWork (fun s => κ (.control s))
            cfg.maxActions.word.toNat) +
        (defaultStepSignalsWork cfg κ + κ .chooseClose)))) +
    ((AcornVerif.V2.RealSwiftTd.realSwiftSarsaStepWork (fun s => κ (.control s))
          cfg.controlDim cfg.maxActions.word.toNat +
        (updateTrunkAndRtuWork cfg κ + (stepPlannerWork cfg κ + κ .learnClose))) +
      κ .stepClose) + κ .stepClose

theorem v2StepCosted_within {maxTokens maxScalars signalCount : Nat} (cfg : AgentConfig)
    (state : State cfg) (obs : StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount)
    (κ : CostsOf AgentSite) :
    (stepCosted cfg state obs reward mask signals).Within κ
      (v2StepWork cfg maxTokens maxScalars κ) :=
  stepCosted_within_of cfg state obs reward mask signals κ
    (AcornVerif.V2.RealSwiftTd.selectMaskedActionWork (fun s => κ (.control s))
      cfg.maxActions.word.toNat)
    (AcornVerif.V2.RealSwiftTd.realSwiftSarsaStepWork (fun s => κ (.control s))
      cfg.controlDim cfg.maxActions.word.toNat)
    (fun vals =>
      AcornVerif.V2.RealSwiftTd.selectMaskedActionCosted_within (fun s => κ (.control s))
        vals mask state.control.epsilon cfg.sarsaCfg.targetEpsilon state.controlRng.val)
    (fun inp =>
      AcornVerif.V2.RealSwiftTd.realSwiftSarsa_stepCosted_within (fun s => κ (.control s))
        state.control inp)

theorem v2TransitionInput_aligned {HookState : Type} (cfg : AgentConfig)
    (prev : PrevStep cfg) (reward : Binary32)
    (choice : ChoiceOutput cfg HookState)
    (extCumulants : Vector Acorn.V2.LatentActionModel.LatentScalar cfg.gvfCount) :
    let inp := mkSmdpTransitionInput cfg prev reward choice extCumulants
    inp.prevLatent = prev.latent ∧
    inp.action = prev.action ∧
    inp.nextLatent = choice.zLatent ∧
    inp.behaviorProb = prev.behaviorProb ∧
    inp.targetProb = prev.targetProb ∧
    inp.optionTargetProbs = prev.optionTargetProbs ∧
    inp.optionTermProbs = choice.signals.optionTermProbs ∧
    inp.optionNextPolicies = choice.signals.optionNextPolicies ∧
    inp.gvfTargetProbs = Vector.replicate cfg.gvfCount prev.targetProb ∧
    inp.trackEvent = choice.signals.trackEvent :=
  mkSmdpTransitionInput_aligned cfg prev reward choice extCumulants

private theorem obsDim_le_rtuParamCount (cfg : AgentConfig) :
    cfg.obsDim ≤ cfg.rtuParamCount := by
  have hr : 1 ≤ cfg.rtuUnits := cfg.rtuUnitsPos
  have hMul : cfg.obsDim ≤ cfg.rtuUnits * cfg.obsDim := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right cfg.obsDim hr
  unfold AgentConfig.rtuParamCount
  rw [Nat.mul_assoc]
  omega

private theorem rtuUnits_le_rtuParamCount (cfg : AgentConfig) :
    cfg.rtuUnits ≤ cfg.rtuParamCount := by
  unfold AgentConfig.rtuParamCount
  omega

private theorem trunkForwardWork_unit_le (shape : Acorn.CompactTrunk.Shape) :
    Acorn.CompactTrunk.forwardWork shape (fun _ => 1) ≤ 10 * shape.paramCount + 16 := by
  have hIn := shape.inputDim_le_paramCount
  have hHid := shape.hiddenDim_le_paramCount
  have hOut := shape.outputDim_le_paramCount
  unfold Acorn.CompactTrunk.forwardWork Acorn.CompactTrunk.rmsNormWork
    Acorn.CompactTrunk.rmsSumSqWork Acorn.CompactTrunk.dot64Work
    Library.work Library.control Library.passes Acorn.CompactTrunk.Shape.paramCount at *
  simp only [Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.add_zero]
  omega

private theorem encodeAndForwardWork_unit_le (cfg : AgentConfig) (maxTokens maxScalars : Nat) :
    encodeAndForwardWork cfg maxTokens maxScalars (fun _ => 1) ≤
      52 * cfg.rtuParamCount + 16 * cfg.trunkShape.paramCount +
        4 * maxTokens + 4 * maxScalars + 40 := by
  have hRtu := Acorn.DiagonalRtu.linearStepWork_unit_bound cfg.rtuUnits cfg.obsDim
  have hFwd := trunkForwardWork_unit_le cfg.trunkShape
  have hObs := obsDim_le_rtuParamCount cfg
  have hU := rtuUnits_le_rtuParamCount cfg
  have hLat : cfg.latentDim ≤ cfg.trunkShape.paramCount := cfg.trunkShape.outputDim_le_paramCount
  have hMul : cfg.rtuUnits * cfg.obsDim ≤ cfg.rtuParamCount := by
    unfold AgentConfig.rtuParamCount
    rw [Nat.mul_assoc]
    omega
  unfold encodeAndForwardWork encodeAndRtuWork encodeObsWork AgentConfig.rtuFeatureDim
    AgentConfig.controlDim Library.work Library.control Library.passes
  simp only [Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

private theorem selectPolicyWork_unit_le (cfg : AgentConfig) :
    selectPolicyWork cfg (fun _ => 1)
        (AcornVerif.V2.RealSwiftTd.selectMaskedActionWork (fun _ => 1) cfg.maxActions.word.toNat) +
      AcornVerif.V2.RealSwiftTd.realSwiftSarsaStepWork (fun _ => 1)
        cfg.controlDim cfg.maxActions.word.toNat ≤
      96 * cfg.controlParamCount + 12 * cfg.modelParamCount + 120 := by
  have hMax :
      max 1 (AcornVerif.V2.RealSwiftTd.maskedExpectedWork (fun _ => 1) cfg.maxActions.word.toNat) =
        AcornVerif.V2.RealSwiftTd.maskedExpectedWork (fun _ => 1) cfg.maxActions.word.toNat := by
    simp only [AcornVerif.V2.RealSwiftTd.maskedExpectedWork,
      Library.work, Library.control, Library.passes]
    omega
  have hActPos : 1 ≤ cfg.maxActions.word.toNat := cfg.maxActions.positive
  have hDimLe : cfg.controlDim ≤ cfg.controlParamCount := by
    unfold AgentConfig.controlParamCount
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right cfg.controlDim hActPos
  have hActLe : cfg.maxActions.word.toNat ≤ cfg.controlParamCount := by
    have hD : 1 ≤ cfg.controlDim := cfg.controlDimPos
    unfold AgentConfig.controlParamCount
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left cfg.maxActions.word.toNat hD
  have hActLat : cfg.maxActions.word.toNat * cfg.latentDim ≤ cfg.controlParamCount := by
    unfold AgentConfig.controlParamCount AgentConfig.controlDim
    rw [Nat.mul_add, Nat.mul_one]
    omega
  unfold selectPolicyWork plannerActionValuesWork sarsaTargetProbWork
    AcornVerif.V2.RealSwiftTd.selectMaskedActionWork
    AcornVerif.V2.RealSwiftTd.realSwiftSarsaStepWork
  rw [hMax]
  simp only [AcornVerif.V2.RealSwiftTd.maskedExpectedWork, Acorn.RealSwiftTd.dotReduceWork,
    Acorn.RealSwiftTd.firstLoopWork, Acorn.RealSwiftTd.secondLoopWork,
    Acorn.V2.AmortizedPlanner.linearEvalWork, Acorn.V2.LatentActionModel.affineWideWork,
    Acorn.V2.LatentActionModel.dotProductWideWork,
    Library.work, Library.control, Library.passes]
  have hCtrlDef : cfg.controlParamCount = cfg.maxActions.word.toNat * cfg.controlDim := rfl
  simp only [Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

private theorem updateTrunkAndRtuWork_unit_le (cfg : AgentConfig) :
    updateTrunkAndRtuWork cfg (fun _ => 1) ≤
      70 * cfg.trunkShape.paramCount + 40 * cfg.rtuParamCount + 96 := by
  have hTrunkStep := Acorn.CompactTrunk.stepWorkBound_linear cfg.trunkShape
  have hTrunkFwd := trunkForwardWork_unit_le cfg.trunkShape
  have hBack := Acorn.DiagonalRtu.backwardWork_unit_bound cfg.rtuUnits cfg.obsDim
  have hIn : cfg.rtuFeatureDim ≤ cfg.trunkShape.paramCount := cfg.trunkShape.inputDim_le_paramCount
  have hHid : cfg.trunkHidden ≤ cfg.trunkShape.paramCount := cfg.trunkShape.hiddenDim_le_paramCount
  have hOut : cfg.latentDim ≤ cfg.trunkShape.paramCount := cfg.trunkShape.outputDim_le_paramCount
  have hObs := obsDim_le_rtuParamCount cfg
  have hU := rtuUnits_le_rtuParamCount cfg
  have hRtuProd : cfg.rtuUnits * cfg.obsDim ≤ cfg.rtuParamCount := by
    unfold AgentConfig.rtuParamCount
    rw [Nat.mul_assoc]
    omega
  have hOutHid : cfg.trunkHidden * cfg.latentDim ≤ cfg.trunkShape.paramCount := by
    unfold Acorn.CompactTrunk.Shape.paramCount AgentConfig.trunkShape
    dsimp only
    rw [Nat.mul_comm cfg.trunkHidden cfg.latentDim]
    omega
  have hInHid : cfg.rtuFeatureDim * cfg.trunkHidden ≤ cfg.trunkShape.paramCount := by
    unfold Acorn.CompactTrunk.Shape.paramCount AgentConfig.trunkShape
    dsimp only
    rw [Nat.mul_comm cfg.rtuFeatureDim cfg.trunkHidden]
    omega
  unfold updateTrunkAndRtuWork trunkInputGradWork applyRtuParamUpdateWork
    Library.work Library.control Library.passes
  simp only [Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

private theorem actions_le_modelParamCount (cfg : AgentConfig) :
    cfg.maxActions.word.toNat ≤ cfg.modelParamCount := by
  have hd : 1 ≤ cfg.latentDim := cfg.latentDimPos
  have h1 : 1 ≤ 5 * cfg.latentDim + 1 := by omega
  have hMul : cfg.maxActions.word.toNat ≤
      cfg.maxActions.word.toNat * (5 * cfg.latentDim + 1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left cfg.maxActions.word.toNat h1
  unfold AgentConfig.modelParamCount smdpParamCount AgentConfig.plannerConfig
    AgentConfig.modelConfig
  dsimp only
  omega

private theorem latentDim_le_modelParamCount (cfg : AgentConfig) :
    cfg.latentDim ≤ cfg.modelParamCount := by
  have hA : 1 ≤ cfg.maxActions.word.toNat := cfg.maxActions.positive
  have hMul : 5 * cfg.latentDim + 1 ≤
      cfg.maxActions.word.toNat * (5 * cfg.latentDim + 1) := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (5 * cfg.latentDim + 1) hA
  unfold AgentConfig.modelParamCount smdpParamCount AgentConfig.plannerConfig
    AgentConfig.modelConfig
  dsimp only
  omega

private theorem defaultActionBonusWork_unit_le (cfg : AgentConfig) :
    defaultActionBonusWork cfg (fun _ => 1) ≤ 10 * cfg.modelParamCount + 24 := by
  have hA := actions_le_modelParamCount cfg
  have hD := latentDim_le_modelParamCount cfg
  simp only [defaultActionBonusWork, firstLegalActionWork,
    Acorn.V2.AmortizedPlanner.linearEvalWork, Acorn.V2.LatentActionModel.affineWideWork,
    Acorn.V2.LatentActionModel.dotProductWideWork,
    Library.work, Library.control, Library.passes]
  omega

private theorem defaultStepSignalsWork_unit_le (cfg : AgentConfig) :
    defaultStepSignalsWork cfg (fun _ => 1) ≤ 18 * cfg.modelParamCount + 40 := by
  have hChoose := AcornVerif.V2.SmdpOptionPlanner.smdpChooseOption_work_linear_in_params
    cfg.plannerConfig
  have hd : 1 ≤ cfg.latentDim := cfg.latentDimPos
  have hA : 1 ≤ cfg.maxActions.word.toNat := cfg.maxActions.positive
  have hActLe := actions_le_modelParamCount cfg
  have hOptLe : cfg.optionCount ≤ cfg.modelParamCount := by
    have hD1 : 1 ≤ cfg.latentDim + 1 := by omega
    have hMul : cfg.optionCount ≤ cfg.optionCount * (cfg.latentDim + 1) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left cfg.optionCount hD1
    unfold AgentConfig.modelParamCount smdpParamCount AgentConfig.plannerConfig
      AgentConfig.modelConfig
    dsimp only
    rw [Nat.add_mul, Nat.add_mul]
    omega
  have hOALe : cfg.optionCount * cfg.maxActions.word.toNat ≤ cfg.modelParamCount := by
    have h4 : 1 ≤ 4 * cfg.latentDim + 2 := by omega
    have hMul : cfg.optionCount * cfg.maxActions.word.toNat ≤
        cfg.optionCount * cfg.maxActions.word.toNat * (4 * cfg.latentDim + 2) := by
      simpa only [Nat.mul_one] using
        Nat.mul_le_mul_left (cfg.optionCount * cfg.maxActions.word.toNat) h4
    unfold AgentConfig.modelParamCount smdpParamCount AgentConfig.plannerConfig
      AgentConfig.modelConfig
    dsimp only
    omega
  simp only [defaultStepSignalsWork, firstLegalActionWork,
    Library.work, Library.control, Library.passes]
  have hModelEq : smdpParamCount cfg.plannerConfig = cfg.modelParamCount := rfl
  rw [hModelEq] at hChoose
  simp only [Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

private theorem stepPlannerWork_unit_le (cfg : AgentConfig) :
    stepPlannerWork cfg (fun _ => 1) ≤ 776 * cfg.modelParamCount + 3530 := by
  have hSmdp := AcornVerif.V2.SmdpOptionPlanner.smdpStep_work_linear_in_params cfg.plannerConfig
  have hActLe := actions_le_modelParamCount cfg
  have hGvfLe : cfg.gvfCount ≤ cfg.modelParamCount := by
    have hD1 : 1 ≤ cfg.latentDim + 1 := by omega
    have hMul : cfg.gvfCount ≤ cfg.gvfCount * (cfg.latentDim + 1) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left cfg.gvfCount hD1
    unfold AgentConfig.modelParamCount smdpParamCount AgentConfig.plannerConfig
      AgentConfig.modelConfig
    dsimp only
    omega
  simp only [stepPlannerWork, firstLegalActionWork, Library.work, Library.control, Library.passes]
  have hModelEq : smdpParamCount cfg.plannerConfig = cfg.modelParamCount := rfl
  rw [hModelEq] at hSmdp
  omega

theorem v2StepWork_unit_linear (cfg : AgentConfig) (maxTokens maxScalars : Nat) :
    v2StepWork cfg maxTokens maxScalars (fun _ => 1) ≤
      v2StepUnitWorkBound cfg maxTokens maxScalars := by
  have h1 := encodeAndForwardWork_unit_le cfg maxTokens maxScalars
  have hBonus := defaultActionBonusWork_unit_le cfg
  have h2 := selectPolicyWork_unit_le cfg
  have hSig := defaultStepSignalsWork_unit_le cfg
  have h3 := updateTrunkAndRtuWork_unit_le cfg
  have h4 := stepPlannerWork_unit_le cfg
  unfold v2StepWork v2StepUnitWorkBound AgentConfig.paramCount
  dsimp only
  omega

theorem v2StepCosted_within_linear {maxTokens maxScalars signalCount : Nat} (cfg : AgentConfig)
    (state : State cfg) (obs : StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount) :
    (stepCosted cfg state obs reward mask signals).Within (fun _ => 1)
      (v2StepUnitWorkBound cfg maxTokens maxScalars) :=
  (v2StepCosted_within cfg state obs reward mask signals (fun _ => 1)).mono
    (v2StepWork_unit_linear cfg maxTokens maxScalars)

private def v2AllBytes : List UInt8 :=
  (List.range 256).map UInt8.ofNat

private theorem mem_v2AllBytes (b : UInt8) : b ∈ v2AllBytes := by
  unfold v2AllBytes
  refine List.mem_map.mpr ⟨b.toNat, List.mem_range.mpr b.toNat_lt, ?_⟩
  exact UInt8.ofNat_toNat

private def v2ByteListsOfLength : Nat → List (List UInt8)
  | 0 => [[]]
  | n + 1 =>
    v2AllBytes.flatMap fun b =>
      (v2ByteListsOfLength n).map fun rest => b :: rest

private theorem mem_v2ByteListsOfLength :
    ∀ (xs : List UInt8), xs ∈ v2ByteListsOfLength xs.length
  | [] => List.mem_cons_self
  | b :: rest => by
    simp only [List.length_cons, v2ByteListsOfLength, List.mem_flatMap, List.mem_map]
    exact ⟨b, mem_v2AllBytes b, rest, mem_v2ByteListsOfLength rest, rfl⟩

private def v2ByteListsUpTo : Nat → List (List UInt8)
  | 0 => v2ByteListsOfLength 0
  | n + 1 => v2ByteListsUpTo n ++ v2ByteListsOfLength (n + 1)

private theorem mem_v2ByteListsUpTo :
    ∀ (n : Nat) (xs : List UInt8), xs.length ≤ n → xs ∈ v2ByteListsUpTo n
  | 0, xs, h => by
    cases xs with
    | nil => exact List.mem_cons_self
    | cons _ _ => simp at h
  | n + 1, xs, h => by
    unfold v2ByteListsUpTo
    rw [List.mem_append]
    by_cases hEq : xs.length = n + 1
    · right
      rw [← hEq]
      exact mem_v2ByteListsOfLength xs
    · left
      exact mem_v2ByteListsUpTo n xs (by omega)

private def allV2States (cfg : AgentConfig) : List (State cfg) :=
  (v2ByteListsUpTo (stateFormat_boundedExact cfg).bounds.maxBytes).filterMap fun bs =>
    match (stateFormat cfg).decode bs with
    | some (s, []) => some s
    | _ => none

private theorem mem_allV2States (cfg : AgentConfig) (s : State cfg) :
    s ∈ allV2States cfg := by
  unfold allV2States
  refine List.mem_filterMap.mpr ⟨(stateFormat cfg).encode s, ?_, ?_⟩
  · exact mem_v2ByteListsUpTo _ _ ((stateFormat_boundedExact cfg).encodedBounded s)
  · have hDec := (stateFormat_boundedExact cfg).exact.lawful s []
    rw [List.append_nil] at hDec
    rw [hDec]

theorem v2State_finite_enumeration (cfg : AgentConfig) :
    ∃ L : List (State cfg), ∀ s : State cfg, s ∈ L :=
  ⟨allV2States cfg, mem_allV2States cfg⟩

theorem v2ResumeState_roundtrip (cfg : AgentConfig) (s : State cfg) :
    resumeState cfg s = s :=
  resumeState_eq cfg s

def toOneStreamUpdate : UpdateKind → OneStream.Update
  | .learnCurrent => .learn (.stream 0)
  | .planBackup => .plan

theorem v2Step_backups_pos {maxTokens maxScalars signalCount : Nat} (cfg : AgentConfig)
    (state : State cfg) (obs : StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount) :
    0 < (step cfg state obs reward mask signals).2.2.backupsExecuted := by
  rw [step_backupsExecuted]
  exact cfg.planBudgetPos

theorem v2Step_updates_learnsOnArrival {maxTokens maxScalars signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg)
    (obs : StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount)
    (d : OneStream.Datum)
    (hMem : OneStream.Update.learn d ∈
      (step cfg state obs reward mask signals).2.2.updates.map toOneStreamUpdate) :
    d = .stream 0 := by
  rw [step_receipt] at hMem
  simp only [List.map_cons, List.map_replicate, toOneStreamUpdate, List.mem_cons,
    List.mem_replicate] at hMem
  rcases hMem with hEq | ⟨_, hEq⟩
  · exact OneStream.Update.learn.inj hEq
  · exact nomatch hEq

theorem v2Step_updates_learnsEveryStep {maxTokens maxScalars signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg)
    (obs : StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount) :
    OneStream.Update.learn (.stream 0) ∈
      (step cfg state obs reward mask signals).2.2.updates.map toOneStreamUpdate := by
  rw [step_receipt]
  simp only [List.map_cons, toOneStreamUpdate]
  exact List.mem_cons_self

theorem v2Step_updates_plansEveryStep {maxTokens maxScalars signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg)
    (obs : StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount) :
    OneStream.Update.plan ∈
      (step cfg state obs reward mask signals).2.2.updates.map toOneStreamUpdate := by
  exact List.mem_map.mpr ⟨.planBackup, step_plansEveryStep cfg state obs reward mask signals, rfl⟩

theorem v2Step_updates_noReset {maxTokens maxScalars signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg)
    (obs : StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount) :
    OneStream.Update.reset ∉
      (step cfg state obs reward mask signals).2.2.updates.map toOneStreamUpdate := by
  intro hMem
  rw [step_receipt] at hMem
  simp only [List.map_cons, List.map_replicate, toOneStreamUpdate, List.mem_cons,
    List.mem_replicate] at hMem
  rcases hMem with hEq | ⟨_, hEq⟩
  · exact nomatch hEq
  · exact nomatch hEq

theorem v2Step_updates_length {maxTokens maxScalars signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg)
    (obs : StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount) :
    ((step cfg state obs reward mask signals).2.2.updates.map toOneStreamUpdate).length =
      cfg.planBudget + 1 := by
  rw [step_receipt]
  simp only [List.length_map, List.length_cons, List.length_replicate]

noncomputable def v2StepActualWork {maxTokens maxScalars signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg)
    (obs : StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount) : Nat :=
  Classical.choose ((stepCosted cfg state obs reward mask signals).single (fun _ => 1))

theorem v2StepActualWork_le_bound {maxTokens maxScalars signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg)
    (obs : StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount) :
    v2StepActualWork cfg state obs reward mask signals ≤
      v2StepUnitWorkBound cfg maxTokens maxScalars :=
  v2StepCosted_within_linear cfg state obs reward mask signals _
    (Classical.choose_spec
      ((stepCosted cfg state obs reward mask signals).single (fun _ => 1))).1

structure V2WorldAdapter (W : WorldInterface.World) (cfg : AgentConfig)
    (maxTokens maxScalars signalCount : Nat) where
  obsOf : W.Obs × Rat → StructuredObs maxTokens maxScalars
  rewardOf : W.Obs × Rat → Binary32
  maskOf : W.Obs × Rat → ActionMask cfg.maxActions
  signalsOf : W.Obs × Rat → Vector Binary32 signalCount
  decodeAct : Fin cfg.maxActions.word.toNat → W.Act

def v2WorldAgent (W : WorldInterface.World) (cfg : AgentConfig) (seed : UInt64)
    {maxTokens maxScalars signalCount : Nat}
    (adapter : V2WorldAdapter W cfg maxTokens maxScalars signalCount) :
    WorldInterface.Agent W.Obs W.Act where
  Memory := State cfg
  initial := State.initial cfg seed
  act state pair :=
    let res := step cfg state (adapter.obsOf pair) (adapter.rewardOf pair)
      (adapter.maskOf pair) (adapter.signalsOf pair)
    (adapter.decodeAct res.1, res.2.1)

noncomputable def v2OneStreamLearner (W : WorldInterface.World) (cfg : AgentConfig)
    (seed : UInt64) {maxTokens maxScalars signalCount : Nat}
    (adapter : V2WorldAdapter W cfg maxTokens maxScalars signalCount) :
    OneStream.Learner :=
  OneStream.learner W (v2WorldAgent W cfg seed adapter)
    (fun state pair =>
      (step cfg state (adapter.obsOf pair) (adapter.rewardOf pair)
        (adapter.maskOf pair) (adapter.signalsOf pair)).2.2.updates.map toOneStreamUpdate)
    (fun state pair =>
      v2StepActualWork cfg state (adapter.obsOf pair) (adapter.rewardOf pair)
        (adapter.maskOf pair) (adapter.signalsOf pair))
    (resumeState cfg)

theorem v2Learner_meets_oneStream (W : WorldInterface.World) (cfg : AgentConfig)
    (seed : UInt64) {maxTokens maxScalars signalCount : Nat}
    (adapter : V2WorldAdapter W cfg maxTokens maxScalars signalCount) :
    OneStream.oneStream.Meets (v2OneStreamLearner W cfg seed adapter) := by
  refine OneStream.learner_meets W (v2WorldAgent W cfg seed adapter) _ _ (resumeState cfg)
    ?_ ?_ ?_ (v2State_finite_enumeration cfg) ?_ ?_ ?_ (v2ResumeState_roundtrip cfg)
  · intro m o
    change State cfg at m
    rw [step_receipt]
    simp only [List.map_cons, List.map_replicate, toOneStreamUpdate,
      OneStream.learnCount_cons_learn, OneStream.learnCount_replicate_plan]
    decide
  · intro m o d hMem
    exact v2Step_updates_learnsOnArrival cfg m _ _ _ _ d hMem
  · refine ⟨max (v2StepUnitWorkBound cfg maxTokens maxScalars) (cfg.planBudget + 1), ?_⟩
    intro m o
    exact ⟨le_trans (v2StepActualWork_le_bound cfg m _ _ _ _) (le_max_left _ _),
      le_trans (le_of_eq (v2Step_updates_length cfg m _ _ _ _)) (le_max_right _ _)⟩
  · exact Or.inl fun m o => ⟨.stream 0, v2Step_updates_learnsEveryStep cfg m _ _ _ _⟩
  · exact Or.inl fun m o => v2Step_updates_plansEveryStep cfg m _ _ _ _
  · intro m o
    exact v2Step_updates_noReset cfg m _ _ _ _

theorem v2Learner_meets_worldInterface (W : WorldInterface.World) (cfg : AgentConfig)
    (seed : UInt64) {maxTokens maxScalars signalCount : Nat}
    (adapter : V2WorldAdapter W cfg maxTokens maxScalars signalCount)
    (hAvail : ∀ s o a, (adapter.maskOf o).allowed[a] = true →
      W.available s (adapter.decodeAct a)) :
    WorldInterface.worldInterface.Meets (v2OneStreamLearner W cfg seed adapter).toSystem :=
  WorldInterface.couple_meets W (v2WorldAgent W cfg seed adapter) fun s m =>
    hAvail s (W.observe s, W.reward s) _
      (v2Step_legal cfg m (adapter.obsOf (W.observe s, W.reward s))
        (adapter.rewardOf (W.observe s, W.reward s))
        (adapter.maskOf (W.observe s, W.reward s))
        (adapter.signalsOf (W.observe s, W.reward s)))

theorem v2Envelope_exact (cfg : AgentConfig) :
    (v2EnvelopeFormat cfg).Exact :=
  (v2EnvelopeFormat_boundedExact cfg).exact

theorem v2Envelope_roundtrip (cfg : AgentConfig) (s : State cfg) :
    decodeState cfg (encodeState cfg s) = .ok s :=
  decodeEnvelopeExact_roundtrip (v2EnvelopeSpec cfg) (stateFormat_boundedExact cfg)
    (Nat.le_refl _) s

theorem v2Envelope_canonical (cfg : AgentConfig) (bytes : List UInt8) (s : State cfg)
    (hDec : decodeState cfg bytes = .ok s) :
    bytes = encodeState cfg s :=
  decodeEnvelopeExact_canonical (v2EnvelopeSpec cfg) (stateFormat_boundedExact cfg)
    (Nat.le_refl _) bytes s hDec

theorem v2Envelope_refuses_badMagic (cfg : AgentConfig) (magic : UInt64)
    (rest : List UInt8) (hBad : magic ≠ envelopeMagicWord) :
    decodeState cfg (u64Codec.encode magic ++ rest) = .error .invalidMagic :=
  decodeEnvelopeExact_rejects_badMagic (v2EnvelopeSpec cfg) (stateFormat cfg) magic rest hBad

theorem v2Envelope_refuses_badVersion (cfg : AgentConfig) (version : UInt32)
    (rest : List UInt8) (hBad : version ≠ (v2EnvelopeSpec cfg).version) :
    decodeState cfg (u64Codec.encode envelopeMagicWord ++ u32Codec.encode version ++ rest) =
      .error .unsupportedVersion :=
  decodeEnvelopeExact_rejects_badVersion (v2EnvelopeSpec cfg) (stateFormat cfg) version rest hBad

theorem v2Envelope_refuses_badSchemaTag (cfg : AgentConfig) (schemaTag : UInt64)
    (rest : List UInt8) (hBad : schemaTag ≠ v2SchemaTag) :
    decodeState cfg
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode (v2EnvelopeSpec cfg).version ++
        u64Codec.encode schemaTag ++ rest) = .error .schemaMismatch :=
  decodeEnvelopeExact_rejects_badSchemaTag (v2EnvelopeSpec cfg) (stateFormat cfg)
    schemaTag rest hBad

theorem v2Envelope_refuses_oversizedPayload (cfg : AgentConfig) (payloadLen : UInt32)
    (rest : List UInt8) (hBig : (v2EnvelopeSpec cfg).maxPayloadBytes < payloadLen.toNat) :
    decodeState cfg
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode (v2EnvelopeSpec cfg).version ++
        u64Codec.encode v2SchemaTag ++ u32Codec.encode payloadLen ++ rest) =
      .error .payloadTooLarge :=
  decodeEnvelopeExact_rejects_oversizedPayload (v2EnvelopeSpec cfg) (stateFormat cfg)
    payloadLen rest hBig

theorem v2Envelope_refuses_truncatedPayload (cfg : AgentConfig) (payloadLen : UInt32)
    (short : List UInt8)
    (hAdmit : payloadLen.toNat ≤ (v2EnvelopeSpec cfg).maxPayloadBytes)
    (hShort : short.length < payloadLen.toNat) :
    decodeState cfg
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode (v2EnvelopeSpec cfg).version ++
        u64Codec.encode v2SchemaTag ++ u32Codec.encode payloadLen ++ short) =
      .error .truncatedPayload :=
  decodeEnvelopeExact_rejects_truncatedPayload (v2EnvelopeSpec cfg) (stateFormat cfg)
    payloadLen short hAdmit hShort

theorem v2Envelope_refuses_trailingBytes (cfg : AgentConfig) (s : State cfg)
    (extra : List UInt8) (hNonempty : extra ≠ []) :
    decodeState cfg (encodeState cfg s ++ extra) = .error .trailingBytes :=
  decodeEnvelopeExact_rejects_trailingBytes (v2EnvelopeSpec cfg) (stateFormat_boundedExact cfg)
    (Nat.le_refl _) s extra hNonempty

private theorem decodeState_invalidPayload_of_none (cfg : AgentConfig)
    (payload : List UInt8) (hPayLe : payload.length ≤ (v2EnvelopeSpec cfg).maxPayloadBytes)
    (hNone : (stateFormat cfg).decode payload = none) :
    let header := envelopeHeaderFormat.encode
      ⟨(v2EnvelopeSpec cfg).version, v2SchemaTag, payload.length.toUInt32⟩
    decodeState cfg (header ++ payload) = .error .invalidPayload := by
  dsimp only
  let env : Envelope (v2EnvelopeSpec cfg) := ⟨payload, hPayLe⟩
  have hBytes : decodeEnvelopeBytes (v2EnvelopeSpec cfg)
      ((envelopeFormat (v2EnvelopeSpec cfg)).encode env) = .ok (env, []) :=
    (decodeEnvelopeBytes_ok_iff (v2EnvelopeSpec cfg) _ env []).mpr
      (by simpa using (envelopeFormat_exact (v2EnvelopeSpec cfg)).lawful env [])
  have hEncEq : (envelopeFormat (v2EnvelopeSpec cfg)).encode env =
      envelopeHeaderFormat.encode
        ⟨(v2EnvelopeSpec cfg).version, v2SchemaTag, payload.length.toUInt32⟩ ++ payload := by
    simp only [envelopeFormat, admittedEnvelopeHeaderFormat, Format.filterMap,
      env, v2EnvelopeSpec]
  rw [hEncEq] at hBytes
  unfold decodeState decodeEnvelopeExact decodeEnvelopePayloadExact
  simp only [hBytes, bind, Except.bind, List.isEmpty_nil, ↓reduceIte, env, hNone]

theorem v2Envelope_refuses_allZero_controlRng (cfg : AgentConfig) (state : State cfg) :
    let payload := (stateBodyFormat cfg).encode (stateBodyOf state) ++ List.replicate 32 0
    let header := envelopeHeaderFormat.encode
      ⟨(v2EnvelopeSpec cfg).version, v2SchemaTag, payload.length.toUInt32⟩
    (∀ suffix : List UInt8, (stateFormat cfg).decode (payload ++ suffix) = none) ∧
      decodeState cfg (header ++ payload) = .error .invalidPayload := by
  dsimp only
  set bodyEnc := (stateBodyFormat cfg).encode (stateBodyOf state)
  set payload := bodyEnc ++ List.replicate 32 0
  have hRaw : ∀ suffix : List UInt8, (stateFormat cfg).decode (payload ++ suffix) = none := by
    intro suffix
    have hBodyDec : (stateBodyFormat cfg).decode (bodyEnc ++ (List.replicate 32 0 ++ suffix)) =
        some (stateBodyOf state, List.replicate 32 0 ++ suffix) :=
      (stateBodyFormat_boundedExact cfg).exact.lawful (stateBodyOf state)
        (List.replicate 32 0 ++ suffix)
    have hZeroDec :
        Acorn.CompactTrunk.xoshiroFormat.decode (List.replicate 32 0 ++ suffix) = none :=
      (AcornVerif.V2.CompactTrunk.xoshiroFormat_refuses_allZero suffix).1
    unfold stateFormat Format.map Format.filterMap Format.pair
    simp only [payload, List.append_assoc, hBodyDec, hZeroDec, bind, Option.bind]
  have hXLen : (Acorn.CompactTrunk.xoshiroFormat.encode state.controlRng).length = 32 := by
    simp only [Acorn.CompactTrunk.xoshiroFormat, Acorn.CompactTrunk.xoshiroRawFormat,
      Format.filterMap, Format.map, Format.pair, Codec.format, List.length_append,
      Codec.u64Codec_length]
  have hPayEq : payload.length = ((stateFormat cfg).encode state).length := by
    change (bodyEnc ++ List.replicate 32 0).length =
      (bodyEnc ++ Acorn.CompactTrunk.xoshiroFormat.encode state.controlRng).length
    simp only [List.length_append, List.length_replicate, hXLen]
  have hPayLe : payload.length ≤ (v2EnvelopeSpec cfg).maxPayloadBytes := by
    rw [hPayEq]
    exact (stateFormat_boundedExact cfg).encodedBounded state
  refine ⟨hRaw, decodeState_invalidPayload_of_none cfg payload hPayLe ?_⟩
  simpa using hRaw []

theorem v2Envelope_refuses_allZero_trunkRng (cfg : AgentConfig) (state : State cfg) :
    let rtuEnc := (Acorn.DiagonalRtu.linearCheckpointFormat cfg.rtuUnits cfg.obsDim).encode
      (state.rtuParams, state.rtuState)
    let badTrunkEnc :=
      (Acorn.CompactTrunk.trunkStateBodyFormat cfg.trunkShape).encode
        (Acorn.CompactTrunk.trunkStateBody state.trunk) ++ List.replicate 32 0
    let restEnc :=
      ((stateMidFormat cfg).pair (Format.option (prevStepFormat cfg))).encode
        ((state.control, state.planner), state.prevStep) ++
        Acorn.CompactTrunk.xoshiroFormat.encode state.controlRng
    let payload := rtuEnc ++ badTrunkEnc ++ restEnc
    let header := envelopeHeaderFormat.encode
      ⟨(v2EnvelopeSpec cfg).version, v2SchemaTag, payload.length.toUInt32⟩
    (∀ suffix : List UInt8, (stateFormat cfg).decode (payload ++ suffix) = none) ∧
      decodeState cfg (header ++ payload) = .error .invalidPayload := by
  dsimp only
  set rtuEnc := (Acorn.DiagonalRtu.linearCheckpointFormat cfg.rtuUnits cfg.obsDim).encode
    (state.rtuParams, state.rtuState)
  set trunkBodyEnc :=
    (Acorn.CompactTrunk.trunkStateBodyFormat cfg.trunkShape).encode
      (Acorn.CompactTrunk.trunkStateBody state.trunk)
  set badTrunkEnc := trunkBodyEnc ++ List.replicate 32 0
  set restEnc :=
    ((stateMidFormat cfg).pair (Format.option (prevStepFormat cfg))).encode
      ((state.control, state.planner), state.prevStep) ++
      Acorn.CompactTrunk.xoshiroFormat.encode state.controlRng
  set payload := rtuEnc ++ badTrunkEnc ++ restEnc
  have hRaw : ∀ suffix : List UInt8, (stateFormat cfg).decode (payload ++ suffix) = none := by
    intro suffix
    have hRtuDec :=
      (Acorn.DiagonalRtu.linearCheckpointFormat_boundedExact cfg.rtuUnits cfg.obsDim).exact.lawful
        (state.rtuParams, state.rtuState)
        (trunkBodyEnc ++ (List.replicate 32 0 ++ (restEnc ++ suffix)))
    have hTrunkBodyDec :=
      (Acorn.CompactTrunk.trunkStateBodyFormat_boundedExact cfg.trunkShape).exact.lawful
        (Acorn.CompactTrunk.trunkStateBody state.trunk)
        (List.replicate 32 0 ++ (restEnc ++ suffix))
    have hZeroDec :=
      (AcornVerif.V2.CompactTrunk.xoshiroFormat_refuses_allZero (restEnc ++ suffix)).1
    unfold stateFormat stateBodyFormat statePrefixFormat Acorn.CompactTrunk.trunkStateFormat
      Format.map Format.filterMap Format.pair
    simp only [payload, badTrunkEnc, rtuEnc, trunkBodyEnc, List.append_assoc,
      hRtuDec, hTrunkBodyDec, hZeroDec, bind, Option.bind]
  have hXLen :
      (Acorn.CompactTrunk.xoshiroFormat.encode
        ⟨state.trunk.rng, state.trunk.rngNonzero⟩).length = 32 := by
    simp only [Acorn.CompactTrunk.xoshiroFormat, Acorn.CompactTrunk.xoshiroRawFormat,
      Format.filterMap, Format.map, Format.pair, Codec.format, List.length_append,
      Codec.u64Codec_length]
  have hPayEq : payload.length = ((stateFormat cfg).encode state).length := by
    change (rtuEnc ++ (trunkBodyEnc ++ List.replicate 32 0) ++ restEnc).length =
      (((rtuEnc ++ (trunkBodyEnc ++
          Acorn.CompactTrunk.xoshiroFormat.encode ⟨state.trunk.rng, state.trunk.rngNonzero⟩)) ++
        ((stateMidFormat cfg).pair (Format.option (prevStepFormat cfg))).encode
          ((state.control, state.planner), state.prevStep)) ++
        Acorn.CompactTrunk.xoshiroFormat.encode state.controlRng).length
    simp only [restEnc, List.length_append, List.length_replicate, hXLen]
    omega
  have hPayLe : payload.length ≤ (v2EnvelopeSpec cfg).maxPayloadBytes := by
    rw [hPayEq]
    exact (stateFormat_boundedExact cfg).encodedBounded state
  refine ⟨hRaw, decodeState_invalidPayload_of_none cfg payload hPayLe ?_⟩
  simpa using hRaw []

theorem v2Envelope_refuses_nonfinite_rtu (cfg : AgentConfig) (state : State cfg)
    (words : List Binary32)
    (hLen : words.length = Acorn.DiagonalRtu.linearCheckpointWords cfg.rtuUnits cfg.obsDim)
    (hBad : ∃ w ∈ words, ¬ w.Finite) :
    let badRtuEnc := words.flatMap Acorn.DiagonalRtu.binary32Format.encode
    let tailEnc :=
      (Acorn.CompactTrunk.trunkStateFormat cfg.trunkShape).encode state.trunk ++
        ((stateMidFormat cfg).pair (Format.option (prevStepFormat cfg))).encode
          ((state.control, state.planner), state.prevStep) ++
        Acorn.CompactTrunk.xoshiroFormat.encode state.controlRng
    let payload := badRtuEnc ++ tailEnc
    let header := envelopeHeaderFormat.encode
      ⟨(v2EnvelopeSpec cfg).version, v2SchemaTag, payload.length.toUInt32⟩
    (∀ suffix : List UInt8, (stateFormat cfg).decode (payload ++ suffix) = none) ∧
      decodeState cfg (header ++ payload) = .error .invalidPayload := by
  dsimp only
  set badRtuEnc := words.flatMap Acorn.DiagonalRtu.binary32Format.encode
  set tailEnc :=
    (Acorn.CompactTrunk.trunkStateFormat cfg.trunkShape).encode state.trunk ++
      ((stateMidFormat cfg).pair (Format.option (prevStepFormat cfg))).encode
        ((state.control, state.planner), state.prevStep) ++
      Acorn.CompactTrunk.xoshiroFormat.encode state.controlRng
  set payload := badRtuEnc ++ tailEnc
  have hRtuRefuse :=
    (AcornVerif.V2.DiagonalRtu.linearCheckpoint_refuses_nonfinite cfg.rtuUnits cfg.obsDim
      words hLen hBad).1
  have hRaw : ∀ suffix : List UInt8, (stateFormat cfg).decode (payload ++ suffix) = none := by
    intro suffix
    have hNone := hRtuRefuse (tailEnc ++ suffix)
    unfold stateFormat stateBodyFormat statePrefixFormat Format.map Format.filterMap Format.pair
    simp only [payload, badRtuEnc, List.append_assoc, hNone, bind, Option.bind]
  have hWordLen : ∀ ws : List Binary32,
      (ws.flatMap Acorn.DiagonalRtu.binary32Format.encode).length = 4 * ws.length := by
    intro ws
    induction ws with
    | nil => rfl
    | cons w rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
      have hB : (Acorn.DiagonalRtu.binary32Format.encode w).length = 4 := by
        simp only [Acorn.DiagonalRtu.binary32Format, Codec.format, Codec.binary32Codec_length]
      omega
  have hBadLe : badRtuEnc.length ≤
      Acorn.DiagonalRtu.linearCheckpointMaxBytes cfg.rtuUnits cfg.obsDim := by
    unfold Acorn.DiagonalRtu.linearCheckpointMaxBytes
    rw [show badRtuEnc.length = 4 * words.length from hWordLen words, hLen]
  have hPayLe : payload.length ≤ (v2EnvelopeSpec cfg).maxPayloadBytes :=
    stateFormat_replace_rtu_bounded cfg state badRtuEnc hBadLe
  refine ⟨hRaw, decodeState_invalidPayload_of_none cfg payload hPayLe ?_⟩
  simpa using hRaw []

theorem v2EncodeObs_finite {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (obs : StructuredObs maxTokens maxScalars) (i : Fin cfg.obsDim) :
    ((encodeObs cfg obs).get i).value.Finite ∧
      unitSigned.Contains ((encodeObs cfg obs).get i).value :=
  ⟨encodeObs_coord_finite cfg obs i, encodeObs_coord_unitSigned cfg obs i⟩

abbrev emptyObs (maxTokens maxScalars : Nat) : StructuredObs maxTokens maxScalars :=
  AcornVerif.V2.AgentV2Sensitivity.emptyObs maxTokens maxScalars

abbrev singleTokenObs {maxTokens maxScalars : Nat} (hTok : 0 < maxTokens)
    (word : Features.SensorWord) : StructuredObs maxTokens maxScalars :=
  AcornVerif.V2.AgentV2Sensitivity.singleTokenObs (maxScalars := maxScalars) hTok word

abbrev singleScalarObs {maxTokens maxScalars : Nat} (idx : Fin maxScalars) (val : UnitScalar) :
    StructuredObs maxTokens maxScalars :=
  AcornVerif.V2.AgentV2Sensitivity.singleScalarObs (maxTokens := maxTokens) idx val

private theorem u64_or_shift_mask (a b : UInt64) :
    (((a ||| b) >>> 52) &&& (0x7ff : UInt64)) =
      ((a >>> 52) &&& (0x7ff : UInt64)) ||| ((b >>> 52) &&& (0x7ff : UInt64)) := by
  apply UInt64.eq_of_toBitVec_eq
  ext i
  simp [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_ushiftRight,
    Bool.and_or_distrib_right]

private theorem u64_and_or_distrib (a b mask : UInt64) :
    ((a ||| b) &&& mask) = (a &&& mask) ||| (b &&& mask) := by
  apply UInt64.eq_of_toBitVec_eq
  ext i
  simp [BitVec.getElem_and, BitVec.getElem_or, Bool.and_or_distrib_right]

private theorem u64_and_le_right (a b : UInt64) : (a &&& b).toNat ≤ b.toNat := by
  rw [UInt64.toNat_and]
  exact Nat.and_le_right

private theorem u64_and_le_left (a b : UInt64) : (a &&& b).toNat ≤ a.toNat := by
  rw [UInt64.toNat_and]
  exact Nat.and_le_left

private theorem tokenContribution64_exponent (word : Features.SensorWord) :
    (((tokenContribution64 word).bits >>> 52) &&& 0x7ff).toNat = 1022 := by
  unfold tokenContribution64
  generalize tokenHash word = h
  dsimp only
  rw [u64_or_shift_mask, u64_or_shift_mask]
  have hSign : ((((h &&& (1 : UInt64)) <<< 63) >>> 52) &&& (0x7ff : UInt64)) = 0 := by
    have hLt : (h &&& (1 : UInt64)).toNat < 2 := by
      have h1 := u64_and_le_right h 1
      have h2 : (1 : UInt64).toNat = 1 := rfl
      omega
    have hCases : h &&& (1 : UInt64) = 0 ∨ h &&& (1 : UInt64) = 1 := by
      have h01 : (h &&& (1 : UInt64)).toNat = 0 ∨ (h &&& (1 : UInt64)).toNat = 1 := by omega
      rcases h01 with hZ | hO
      · left; exact UInt64.toNat_inj.mp hZ
      · right; exact UInt64.toNat_inj.mp hO
    rcases hCases with hC | hC <;> rw [hC] <;> decide
  have hLevel : (((((h >>> 1) &&& (0xff : UInt64)) <<< 44) >>> 52) &&& (0x7ff : UInt64)) = 0 := by
    have hKLe : ((h >>> 1) &&& (0xff : UInt64)).toNat ≤ 255 := by
      have h1 := u64_and_le_right (h >>> 1) 0xff
      have h2 : (0xff : UInt64).toNat = 255 := rfl
      omega
    have hShift : ((((h >>> 1) &&& (0xff : UInt64)) <<< 44) >>> 52).toNat = 0 := by
      have hL : (((h >>> 1) &&& (0xff : UInt64)) <<< 44).toNat =
          (((h >>> 1) &&& (0xff : UInt64)).toNat * 2 ^ 44) % 2 ^ 64 := by
        simp [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]
      have hBound : (((h >>> 1) &&& (0xff : UInt64)) <<< 44).toNat < 2 ^ 52 := by
        rw [hL, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [UInt64.toNat_shiftRight]
      simp only [show (52 : UInt64).toNat % 64 = 52 by decide, Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt hBound
    have hZero : (((h >>> 1) &&& (0xff : UInt64)) <<< 44) >>> 52 = 0 := UInt64.toNat_inj.mp hShift
    rw [hZero]
    decide
  rw [hSign, hLevel]
  decide

private theorem tokenContribution64_finite_and_bounds (word : Features.SensorWord) :
    let c := tokenContribution64 word
    c.Finite ∧ (1 / 2 : ℚ) ≤ |numerical64 c| ∧ |numerical64 c| ≤ 1 := by
  dsimp only
  set c := tokenContribution64 word
  have hExp : ((c.bits >>> 52) &&& 0x7ff).toNat = 1022 := tokenContribution64_exponent word
  have hFin : c.Finite := by
    unfold Binary64.Finite Binary64.magnitude
    have hBody : c.bits &&& (0x7fffffffffffffff : UInt64) =
        (0x3fe0000000000000 : UInt64) |||
          ((((tokenHash word >>> 1) &&& (0xff : UInt64)) <<< 44) &&&
            (0x7fffffffffffffff : UInt64)) := by
      dsimp only [c, tokenContribution64]
      rw [u64_and_or_distrib, u64_and_or_distrib]
      have hS0 :
          (((tokenHash word &&& (1 : UInt64)) <<< 63) &&& (0x7fffffffffffffff : UInt64)) = 0 := by
        have hLt : (tokenHash word &&& (1 : UInt64)).toNat < 2 := by
          have h1 := u64_and_le_right (tokenHash word) 1
          have h2 : (1 : UInt64).toNat = 1 := rfl
          omega
        have hCases :
            tokenHash word &&& (1 : UInt64) = 0 ∨ tokenHash word &&& (1 : UInt64) = 1 := by
          have h01 :
              (tokenHash word &&& (1 : UInt64)).toNat = 0 ∨
                (tokenHash word &&& (1 : UInt64)).toNat = 1 := by omega
          rcases h01 with hZ | hO
          · left; exact UInt64.toNat_inj.mp hZ
          · right; exact UInt64.toNat_inj.mp hO
        rcases hCases with hC | hC <;> rw [hC] <;> decide
      have hMid :
          ((0x3fe0000000000000 : UInt64) &&& (0x7fffffffffffffff : UInt64)) =
            (0x3fe0000000000000 : UInt64) := by
        decide
      rw [hS0, hMid]
      simp only [UInt64.zero_or]
    have hLvlLt :
        ((((tokenHash word >>> 1) &&& (0xff : UInt64)) <<< 44) &&&
          (0x7fffffffffffffff : UInt64)).toNat < 2 ^ 62 := by
      have hKLe : ((tokenHash word >>> 1) &&& (0xff : UInt64)).toNat ≤ 255 := by
        have h1 := u64_and_le_right (tokenHash word >>> 1) 0xff
        have h2 : (0xff : UInt64).toNat = 255 := rfl
        omega
      have hL : (((tokenHash word >>> 1) &&& (0xff : UInt64)) <<< 44).toNat < 2 ^ 52 := by
        have hE : (((tokenHash word >>> 1) &&& (0xff : UInt64)) <<< 44).toNat =
            (((tokenHash word >>> 1) &&& (0xff : UInt64)).toNat * 2 ^ 44) % 2 ^ 64 := by
          simp [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]
        rw [hE, Nat.mod_eq_of_lt (by omega)]
        omega
      have hLe := u64_and_le_left (((tokenHash word >>> 1) &&& (0xff : UInt64)) <<< 44)
        (0x7fffffffffffffff : UInt64)
      omega
    rw [hBody, UInt64.toNat_or]
    have hLt62 := Nat.or_lt_two_pow (n := 62)
      (show (0x3fe0000000000000 : UInt64).toNat < 2 ^ 62 by decide) hLvlLt
    omega
  have hAbsUnits : |numerical64 c| =
      (Conversion.magnitudeUnits64 c : ℚ) * (2 : ℚ) ^ (-1074 : Int) := by
    have hMagNN : |(Conversion.magnitudeUnits64 c : ℚ)| = (Conversion.magnitudeUnits64 c : ℚ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [numerical64_units c hFin, abs_mul, abs_mul,
      abs_of_pos (zpow_pos (zero_lt_two : (0 : ℚ) < 2) (-1074 : Int)), hMagNN]
    cases (UnpackedFloat.Sign.ofBitVec (UnpackedFloat.unpackSign (spec := Format.binary64)
      c.bits.toBitVec)) <;> simp only [signCoefficient, abs_one, abs_neg, one_mul]
  have hUnits : Conversion.magnitudeUnits64 c =
      (2 ^ 52 + (c.bits &&& 0xfffffffffffff).toNat) * 2 ^ 1021 := by
    rw [Conversion.fields64_units]
    dsimp only
    have hNe : ((c.bits >>> 52) &&& 0x7ff).toNat ≠ 0 := by omega
    rw [ite_eq_right hNe]
    exact congrArg (fun k => (2 ^ 52 + (c.bits &&& 0xfffffffffffff).toNat) * 2 ^ k) (by omega)
  have hFracLt : (c.bits &&& 0xfffffffffffff).toNat < 2 ^ 52 := Conversion.fraction64_bound c.bits
  have hLoU : (2 : ℚ) ^ (52 : Nat) ≤ ((2 ^ 52 + (c.bits &&& 0xfffffffffffff).toNat : Nat) : ℚ) := by
    have h : ((2 ^ 52 : Nat) : ℚ) ≤ ((2 ^ 52 + (c.bits &&& 0xfffffffffffff).toNat : Nat) : ℚ) :=
      Nat.cast_le.mpr (Nat.le_add_right _ _)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  have hHiU : ((2 ^ 52 + (c.bits &&& 0xfffffffffffff).toNat : Nat) : ℚ) ≤ (2 : ℚ) ^ (53 : Nat) := by
    have h : ((2 ^ 52 + (c.bits &&& 0xfffffffffffff).toNat : Nat) : ℚ) ≤ ((2 ^ 53 : Nat) : ℚ) :=
      Nat.cast_le.mpr (by omega)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  have hPowPos : (0 : ℚ) < (2 : ℚ) ^ (1021 : Nat) * (2 : ℚ) ^ (-1074 : Int) :=
    mul_pos (pow_pos zero_lt_two 1021) (zpow_pos zero_lt_two (-1074 : Int))
  have hLoPow :
      (2 : ℚ) ^ (52 : Nat) * ((2 : ℚ) ^ (1021 : Nat) * (2 : ℚ) ^ (-1074 : Int)) = 1 / 2 := by
    rw [← zpow_natCast (2 : ℚ) 52, ← zpow_natCast (2 : ℚ) 1021,
      ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
    change (2 : ℚ) ^ (-1 : Int) = 1 / 2
    rw [zpow_neg_one, one_div]
  have hHiPow : (2 : ℚ) ^ (53 : Nat) * ((2 : ℚ) ^ (1021 : Nat) * (2 : ℚ) ^ (-1074 : Int)) = 1 := by
    rw [← zpow_natCast (2 : ℚ) 53, ← zpow_natCast (2 : ℚ) 1021,
      ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
    exact zpow_zero (2 : ℚ)
  refine ⟨hFin, ?_, ?_⟩
  · rw [hAbsUnits, hUnits, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, ← hLoPow]
    exact mul_le_mul_of_nonneg_right hLoU (le_of_lt hPowPos)
  · rw [hAbsUnits, hUnits, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, ← hHiPow]
    exact mul_le_mul_of_nonneg_right hHiU (le_of_lt hPowPos)

private theorem r_pos_nat (n : Nat) (h : Nat.ble 1 n = true) : (0 : ℝ) < (n : ℝ) :=
  Nat.cast_pos.mpr (Nat.le_of_ble_eq_true h)

private theorem r_div_add_div_le (a b c d e f : Nat)
    (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true) (hf : Nat.ble 1 f = true)
    (h : Nat.ble ((a * d + b * c) * f) (e * (b * d)) = true) :
    (a : ℝ) / (b : ℝ) + (c : ℝ) / (d : ℝ) ≤ (e : ℝ) / (f : ℝ) := by
  have hb0 := r_pos_nat b hb
  have hd0 := r_pos_nat d hd
  rw [div_add_div _ _ hb0.ne' hd0.ne', div_le_div_iff₀ (mul_pos hb0 hd0) (r_pos_nat f hf),
    ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_mul,
    ← Nat.cast_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)

private theorem realTanh_abs_ge_fifth (r : ℝ) (hr : 1 / 4 ≤ |r|) :
    1 / 5 ≤ |realTanh r| := by
  have h3Pos : (0 : ℝ) < 3 := by simpa only [Nat.cast_ofNat] using r_pos_nat 3 rfl
  have h4Pos : (0 : ℝ) < 4 := by simpa only [Nat.cast_ofNat] using r_pos_nat 4 rfl
  have h5Pos : (0 : ℝ) < 5 := by simpa only [Nat.cast_ofNat] using r_pos_nat 5 rfl
  have hNegExp : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
    have hE := Real.add_one_le_exp (1 / 2 : ℝ)
    have h32 : (3 / 2 : ℝ) ≤ 1 / 2 + 1 := by
      rw [div_add_one (two_ne_zero : (2 : ℝ) ≠ 0)]
      have h12 : (1 : ℝ) + 2 = 3 := by
        have hEq : ((1 + 2 : Nat) : ℝ) = ((3 : Nat) : ℝ) := rfl
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hEq
      rw [h12]
    have h32Pos : (0 : ℝ) < 3 / 2 := div_pos h3Pos zero_lt_two
    have hInv := inv_anti₀ h32Pos (h32.trans hE)
    rw [← Real.exp_neg, inv_div] at hInv
    exact hInv
  have hPosCase : ∀ u : ℝ, 1 / 4 ≤ u → 1 / 5 ≤ realTanh u := by
    intro u hu
    rw [realTanh_eq_neg_exp]
    have h2u : (1 / 2 : ℝ) ≤ 2 * u := by
      have h1 := mul_le_mul_of_nonneg_left hu zero_le_two
      have h24 : (2 : ℝ) * (1 / 4) = 1 / 2 := by
        rw [mul_one_div, div_eq_div_iff h4Pos.ne' two_ne_zero, one_mul]
        have hEq : ((2 * 2 : Nat) : ℝ) = ((4 : Nat) : ℝ) := rfl
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using hEq
      rwa [h24] at h1
    have hExpLe : Real.exp (-(2 * u)) ≤ 2 / 3 :=
      (Real.exp_le_exp.mpr (neg_le_neg h2u)).trans hNegExp
    have hDenPos : (0 : ℝ) < 1 + Real.exp (-(2 * u)) :=
      add_pos zero_lt_one (Real.exp_pos (-(2 * u)))
    rw [le_div_iff₀ hDenPos]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h5Pos, sub_mul, one_mul]
    have h6e : Real.exp (-(2 * u)) * 6 ≤ 4 := by
      have h6nn : (0 : ℝ) ≤ 6 := by
        simpa only [Nat.cast_ofNat] using (Nat.cast_nonneg (α := ℝ) 6)
      have h1 := mul_le_mul_of_nonneg_right hExpLe h6nn
      have h236 : (2 / 3 : ℝ) * 6 = 4 := by
        rw [div_mul_eq_mul_div, div_eq_iff h3Pos.ne']
        have hEq : ((2 * 6 : Nat) : ℝ) = ((4 * 3 : Nat) : ℝ) := rfl
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using hEq
      rwa [h236] at h1
    have hStep : (1 : ℝ) + Real.exp (-(2 * u)) + Real.exp (-(2 * u)) * 5 ≤ 5 := by
      have hEq1 : (1 : ℝ) + Real.exp (-(2 * u)) + Real.exp (-(2 * u)) * 5 =
          1 + Real.exp (-(2 * u)) * 6 := by
        calc (1 : ℝ) + Real.exp (-(2 * u)) + Real.exp (-(2 * u)) * 5
            = 1 + (Real.exp (-(2 * u)) * 1 + Real.exp (-(2 * u)) * 5) := by
              rw [add_assoc, mul_one]
          _ = 1 + Real.exp (-(2 * u)) * (1 + 5) := by rw [← mul_add]
          _ = 1 + Real.exp (-(2 * u)) * 6 := by
              have h15 : (1 : ℝ) + 5 = 6 := by
                have hEq : ((1 + 5 : Nat) : ℝ) = ((6 : Nat) : ℝ) := rfl
                simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hEq
              rw [h15]
      rw [hEq1]
      have h14 : (1 : ℝ) + 4 = 5 := by
        have hEq : ((1 + 4 : Nat) : ℝ) = ((5 : Nat) : ℝ) := rfl
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hEq
      exact (add_le_add le_rfl h6e).trans h14.le
    exact le_sub_iff_add_le.mpr hStep
  have h15Pos : (0 : ℝ) < 1 / 5 := div_pos zero_lt_one h5Pos
  rcases le_or_gt 0 r with hNonneg | hNeg
  · rw [abs_of_nonneg hNonneg] at hr
    have hT := hPosCase r hr
    rw [abs_of_nonneg (h15Pos.le.trans hT)]
    exact hT
  · rw [abs_of_neg hNeg] at hr
    have hT := hPosCase (-r) hr
    rw [realTanh_odd] at hT
    rw [abs_of_neg (neg_pos.mp (h15Pos.trans_le hT))]
    exact hT

private theorem b32_neg_one_num : numerical32 (Binary32.mk 0xbf800000) = -1 := by
  change (-1 : ℚ) * ((2 ^ 23 : Nat) : ℚ) * (2 : ℚ) ^ (-23 : Int) = -1
  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, mul_assoc, ← zpow_add₀ two_ne_zero]
  exact mul_one (-1)

private theorem unitSigned_contains_of_abs_le_one (x : Binary32) (hFin : x.Finite)
    (hLo : -1 ≤ numerical32 x) (hHi : numerical32 x ≤ 1) :
    unitSigned.Contains x := by
  have hNegOneFin : (Binary32.mk 0xbf800000).Finite := by decide
  have hOneFin : Binary32.one.Finite := AcornVerif.V2.RealSwiftTd.binary32_one_finite
  have hOneNum : numerical32 Binary32.one = 1 := AcornVerif.V2.RealSwiftTd.binary32_one_numerical
  exact ⟨hFin,
    (numerical32_order (Binary32.mk 0xbf800000) x hNegOneFin hFin).mp
      (by rwa [b32_neg_one_num]),
    (numerical32_order x Binary32.one hFin hOneFin).mp
      (by rwa [hOneNum])⟩

private theorem narrowTanh64_zero_val :
    (narrowTanh64 PortableTrig.zero64).value = Binary32.zero := by decide

private theorem narrowTanh64_ne_zero_of_abs_ge_quarter (x : Binary64) (hFin : x.Finite)
    (hxAbsQ : (1 / 4 : ℚ) ≤ |numerical64 x|) :
    narrowTanh64 x ≠ narrowTanh64 PortableTrig.zero64 := by
  have hxAbsR : (1 / 4 : ℝ) ≤ |(numerical64 x : ℝ)| := by
    have hCast : ((1 / 4 : ℚ) : ℝ) ≤ ((|numerical64 x| : ℚ) : ℝ) := Rat.cast_le.mpr hxAbsQ
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_abs] using hCast
  obtain ⟨hyFin, hyLo, hyHi, hyErr⟩ :=
    AcornVerif.V2.DiagonalRtu.tanhWide64_finite_bounds_and_error x hFin
  set y := PortableTrig.tanhWide64 x
  have hTanhLo : (1 / 5 : ℝ) ≤ |realTanh (numerical64 x : ℝ)| := realTanh_abs_ge_fifth _ hxAbsR
  have hyAbsR : (1 / 6 : ℝ) ≤ |(numerical64 y : ℝ)| := by
    have hTri := abs_sub_abs_le_abs_sub (realTanh (numerical64 x : ℝ)) (numerical64 y : ℝ)
    rw [abs_sub_comm] at hTri
    have h1 : |realTanh (numerical64 x : ℝ)| ≤ |(numerical64 y : ℝ)| + 3 / 100000000 :=
      sub_le_iff_le_add'.mp (hTri.trans hyErr)
    have hStep : (1 / 6 : ℝ) + 3 / 100000000 ≤ 1 / 5 := by
      simpa only [Nat.cast_one, Nat.cast_ofNat] using
        r_div_add_div_le 1 6 3 100000000 1 5 rfl rfl rfl rfl
    exact le_of_add_le_add_right ((hStep.trans hTanhLo).trans h1)
  have hyBdR : |(numerical64 y : ℝ)| ≤ 1 := by
    rw [abs_le]
    exact ⟨by simpa only [Rat.cast_neg, Rat.cast_one] using Rat.cast_le (K := ℝ) |>.mpr hyLo,
      by simpa only [Rat.cast_one] using Rat.cast_le (K := ℝ) |>.mpr hyHi⟩
  have hOneLtLim : (1 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by
    have h1 : (1 : ℝ) ≤ 2 - (2 : ℝ) ^ (-24 : Int) :=
      le_sub_iff_add_le.mpr ((add_le_add le_rfl
        (zpow_le_one_of_nonpos₀ one_le_two (by decide))).trans (by rw [one_add_one_eq_two]))
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (127 : Int) := by
      simpa only [zpow_one] using
        zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (by decide : (1 : Int) ≤ 127)
    exact one_lt_two.trans_le (by
      simpa only [one_mul] using mul_le_mul h1 h2 zero_le_two (zero_le_one.trans h1))
  have hnFin : (Conversion.narrow y).Finite :=
    narrow_finite_of_abs_lt y hyFin (hyBdR.trans_lt hOneLtLim)
  have hnRound := narrow_roundNearestEven y hyFin hnFin
  have hNegOneRound : roundNearestEven Format.binary32 (-1 : ℝ) = -1 := by
    have hF : (Binary32.mk 0xbf800000).Finite := by decide
    simpa only [b32_neg_one_num, Rat.cast_neg, Rat.cast_one] using
      roundNearestEven_exact32 (Binary32.mk 0xbf800000) hF
  have hnLoR : (-1 : ℝ) ≤ (numerical32 (Conversion.narrow y) : ℝ) := by
    rw [hnRound, ← hNegOneRound]
    exact roundNearestEven_mono Format.binary32
      (by simpa only [Rat.cast_neg, Rat.cast_one] using Rat.cast_le (K := ℝ) |>.mpr hyLo)
  have hnHiR : (numerical32 (Conversion.narrow y) : ℝ) ≤ 1 := by
    rw [hnRound, ← AcornVerif.V2.RealSwiftTd.roundNearestEven_binary32_one]
    exact roundNearestEven_mono Format.binary32
      (by simpa only [Rat.cast_one] using Rat.cast_le (K := ℝ) |>.mpr hyHi)
  have hUlpBd : ulp Format.binary32 (numerical64 y : ℝ) ≤ (2 : ℝ) ^ (-23 : Int) := by
    rw [← ulp_abs]
    have hz := ulp_zpow Format.binary32 0
    rw [zpow_zero] at hz
    exact le_trans (ulp_mono Format.binary32 (abs_nonneg _) hyBdR) (le_of_eq hz)
  have hnErr : |(numerical32 (Conversion.narrow y) : ℝ) - (numerical64 y : ℝ)| ≤ 1 / 1000 := by
    rw [hnRound]
    have h24 : (2 : ℝ) ^ (-23 : Int) / 2 ≤ 1 / 1000 := by
      have hNeg : (2 : ℝ) ^ (-23 : Int) = ((2 : ℝ) ^ (23 : Nat))⁻¹ := by
        rw [show (-23 : Int) = -((23 : Nat) : Int) from rfl, zpow_neg, zpow_natCast]
      rw [hNeg, inv_eq_one_div, div_div, ← pow_succ]
      have h1000 : (1000 : ℝ) ≤ (2 : ℝ) ^ (24 : Nat) := by
        have h : ((1000 : Nat) : ℝ) ≤ ((2 ^ 24 : Nat) : ℝ) := Nat.cast_le.mpr (by decide)
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
      have h1000Pos : (0 : ℝ) < 1000 := by
        simpa only [Nat.cast_ofNat] using r_pos_nat 1000 rfl
      exact one_div_le_one_div_of_le h1000Pos h1000
    exact (roundNearestEven_half_ulp Format.binary32 (numerical64 y : ℝ)).trans
      ((div_le_div_of_nonneg_right hUlpBd zero_le_two).trans h24)
  have hnAbsR : (1 / 8 : ℝ) ≤ |(numerical32 (Conversion.narrow y) : ℝ)| := by
    have hTri := abs_sub_abs_le_abs_sub (numerical64 y : ℝ) (numerical32 (Conversion.narrow y) : ℝ)
    rw [abs_sub_comm] at hTri
    have h1 : |(numerical64 y : ℝ)| ≤ |(numerical32 (Conversion.narrow y) : ℝ)| + 1 / 1000 :=
      sub_le_iff_le_add'.mp (hTri.trans hnErr)
    have hStep : (1 / 8 : ℝ) + 1 / 1000 ≤ 1 / 6 := by
      simpa only [Nat.cast_one, Nat.cast_ofNat] using
        r_div_add_div_le 1 8 1 1000 1 6 rfl rfl rfl rfl
    exact le_of_add_le_add_right ((hStep.trans hyAbsR).trans h1)
  have hCont : unitSigned.Contains (Conversion.narrow y) :=
    unitSigned_contains_of_abs_le_one (Conversion.narrow y) hnFin
      (by
        have h : ((-1 : ℚ) : ℝ) ≤ (numerical32 (Conversion.narrow y) : ℝ) := by
          simpa only [Rat.cast_neg, Rat.cast_one] using hnLoR
        exact Rat.cast_le.mp h)
      (by
        have h : (numerical32 (Conversion.narrow y) : ℝ) ≤ ((1 : ℚ) : ℝ) := by
          simpa only [Rat.cast_one] using hnHiR
        exact Rat.cast_le.mp h)
  intro hEq
  have hValEq : (narrowTanh64 x).value = Binary32.zero := by
    rw [hEq, narrowTanh64_zero_val]
  have hProj : (narrowTanh64 x).value = Conversion.narrow y := by
    unfold narrowTanh64
    exact unitSigned.saturate_identity (Conversion.narrow y) hCont
  rw [hProj] at hValEq
  rw [hValEq, AcornVerif.V2.RealSwiftTd.binary32_zero_numerical, Rat.cast_zero, abs_zero] at hnAbsR
  have h8Pos : (0 : ℝ) < 8 := by simpa only [Nat.cast_ofNat] using r_pos_nat 8 rfl
  exact not_lt.mpr hnAbsR (div_pos zero_lt_one h8Pos)

private theorem narrowTanh64_tokenContrib_ne_zero (word : Features.SensorWord) :
    narrowTanh64 (PortableTrig.zero64.add (tokenContribution64 word)) ≠
      narrowTanh64 PortableTrig.zero64 := by
  obtain ⟨hcFin, hcLo, hcHi⟩ := tokenContribution64_finite_and_bounds word
  have hZFin : PortableTrig.zero64.Finite := by decide
  have hZNum : numerical64 PortableTrig.zero64 = 0 := by decide
  have h1le16 : (1 : ℚ) ≤ 16 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℚ)).mpr (by decide : 1 ≤ 16)
  have hAdd := binary64_add_finite_error PortableTrig.zero64 (tokenContribution64 word) hZFin hcFin
    (by rw [hZNum, zero_add]; exact hcHi.trans h1le16)
  refine narrowTanh64_ne_zero_of_abs_ge_quarter _ hAdd.1 ?_
  have h1 := hAdd.2
  rw [hZNum, zero_add] at h1
  have h2 := abs_sub_abs_le_abs_sub (numerical64 (tokenContribution64 word))
    (numerical64 (PortableTrig.zero64.add (tokenContribution64 word)))
  rw [abs_sub_comm] at h2
  have h3 : |numerical64 (tokenContribution64 word)| ≤
      |numerical64 (PortableTrig.zero64.add (tokenContribution64 word))| + 1 / 137438953472 :=
    sub_le_iff_le_add'.mp (h2.trans h1)
  have hQ : (1 / 4 : ℚ) + 1 / 137438953472 ≤ 1 / 2 := by
    have hb0 : (0 : ℚ) < 4 := by
      simpa only [Nat.cast_ofNat] using (Nat.cast_pos (α := ℚ)).mpr (by decide : 0 < 4)
    have hd0 : (0 : ℚ) < 137438953472 := by
      simpa only [Nat.cast_ofNat] using
        (Nat.cast_pos (α := ℚ)).mpr (by decide : 0 < 137438953472)
    rw [div_add_div _ _ hb0.ne' hd0.ne', div_le_div_iff₀ (mul_pos hb0 hd0) zero_lt_two]
    have hNat : (1 * 137438953472 + 4 * 1) * 2 ≤ 1 * (4 * 137438953472) := by decide
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℚ)).mpr hNat
  exact le_of_add_le_add_right ((hQ.trans hcLo).trans h3)

theorem v2EncodeObs_token_nonBlind {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (hTok : 0 < maxTokens) (word : Features.SensorWord) :
    encodeObs cfg (singleTokenObs (maxScalars := maxScalars) hTok word) ≠
      encodeObs cfg (emptyObs maxTokens maxScalars) := by
  intro hEq
  let b := tokenBucket cfg.tokenBuckets cfg.tokenBucketsPos word
  have hCoord := congrArg (fun v : Vector UnitScalar cfg.obsDim =>
    v.get ⟨b.val, by unfold AgentConfig.obsDim; omega⟩) hEq
  rw [encodeObs_get_token cfg (singleTokenObs hTok word) b,
    encodeObs_get_token cfg (emptyObs maxTokens maxScalars) b] at hCoord
  have hEmptyAcc :
      (accumTokensVal cfg.tokenBuckets cfg.tokenBucketsPos
        (emptyObs maxTokens maxScalars).tokens).get b = PortableTrig.zero64 := by
    unfold accumTokensVal emptyObs AcornVerif.V2.AgentV2Sensitivity.emptyObs
    change (Vector.replicate cfg.tokenBuckets PortableTrig.zero64)[b.val]'b.isLt = _
    exact Vector.getElem_replicate b.isLt
  have hSingleAcc :
      (accumTokensVal cfg.tokenBuckets cfg.tokenBucketsPos
        (singleTokenObs (maxScalars := maxScalars) hTok word).tokens).get b =
      PortableTrig.zero64.add (tokenContribution64 word) := by
    unfold accumTokensVal singleTokenObs AcornVerif.V2.AgentV2Sensitivity.singleTokenObs
    simp only [List.foldl_cons, List.foldl_nil]
    have hRep : (Vector.replicate cfg.tokenBuckets PortableTrig.zero64).get b =
        PortableTrig.zero64 := by
      change (Vector.replicate cfg.tokenBuckets PortableTrig.zero64)[b.val]'b.isLt = _
      exact Vector.getElem_replicate b.isLt
    change ((Vector.replicate cfg.tokenBuckets PortableTrig.zero64).set b.val
      ((Vector.replicate cfg.tokenBuckets PortableTrig.zero64).get b |>.add
        (tokenContribution64 word)) b.isLt)[b.val]'b.isLt = _
    rw [Vector.getElem_set_self, hRep]
  rw [hSingleAcc, hEmptyAcc] at hCoord
  exact narrowTanh64_tokenContrib_ne_zero word hCoord

private theorem foldl_scalar_allFalse {maxScalars : Nat} (scalarBuckets : Nat)
    (hPos : 0 < scalarBuckets) (scalars : Vector UnitScalar maxScalars)
    (items : List (Fin maxScalars))
    (acc : Vector Binary64 scalarBuckets × Vector Binary64 scalarBuckets) :
    items.foldl
      (fun a idx =>
        if (Vector.replicate maxScalars false).get idx = true then
          let b : Fin scalarBuckets := ⟨idx.val % scalarBuckets, Nat.mod_lt _ hPos⟩
          let valSum := (a.1.get b).add (Conversion.widen (scalars.get idx).value)
          let maskSum := (a.2.get b).add PortableTrig.one64
          (a.1.set b.val valSum b.isLt, a.2.set b.val maskSum b.isLt)
        else a) acc = acc := by
  induction items generalizing acc with
  | nil => rfl
  | cons x rest ih =>
    rw [List.foldl_cons]
    have hF : (Vector.replicate maxScalars false).get x = false := by
      change (Vector.replicate maxScalars false)[x.val]'x.isLt = false
      exact Vector.getElem_replicate x.isLt
    rw [hF]
    exact ih acc

private theorem foldl_scalar_single_of_not_mem {maxScalars : Nat} (scalarBuckets : Nat)
    (hPos : 0 < scalarBuckets) (target : Fin maxScalars) (scalars : Vector UnitScalar maxScalars)
    (items : List (Fin maxScalars)) (hNotMem : target ∉ items)
    (acc : Vector Binary64 scalarBuckets × Vector Binary64 scalarBuckets) :
    items.foldl
      (fun a idx =>
        if ((Vector.replicate maxScalars false).set target.val true target.isLt).get idx = true then
          let b : Fin scalarBuckets := ⟨idx.val % scalarBuckets, Nat.mod_lt _ hPos⟩
          let valSum := (a.1.get b).add (Conversion.widen (scalars.get idx).value)
          let maskSum := (a.2.get b).add PortableTrig.one64
          (a.1.set b.val valSum b.isLt, a.2.set b.val maskSum b.isLt)
        else a) acc = acc := by
  induction items generalizing acc with
  | nil => rfl
  | cons x rest ih =>
    rw [List.foldl_cons]
    have hNe : target.val ≠ x.val := fun hEq =>
      hNotMem (by rw [Fin.ext hEq]; exact List.mem_cons_self)
    have hF :
        ((Vector.replicate maxScalars false).set target.val true target.isLt).get x = false := by
      change
        ((Vector.replicate maxScalars false).set target.val true target.isLt)[x.val]'x.isLt = false
      rw [Vector.getElem_set_ne _ _ hNe]
      exact Vector.getElem_replicate x.isLt
    rw [hF]
    exact ih (fun hIn => hNotMem (List.mem_cons_of_mem _ hIn)) acc

private theorem foldl_scalar_single_nodup {maxScalars : Nat} (scalarBuckets : Nat)
    (hPos : 0 < scalarBuckets) (target : Fin maxScalars) (scalars : Vector UnitScalar maxScalars)
    (items : List (Fin maxScalars)) (hNodup : items.Nodup) (hMem : target ∈ items)
    (acc : Vector Binary64 scalarBuckets × Vector Binary64 scalarBuckets) :
    let b : Fin scalarBuckets := ⟨target.val % scalarBuckets, Nat.mod_lt _ hPos⟩
    items.foldl
      (fun a idx =>
        if ((Vector.replicate maxScalars false).set target.val true target.isLt).get idx = true then
          let b' : Fin scalarBuckets := ⟨idx.val % scalarBuckets, Nat.mod_lt _ hPos⟩
          let valSum := (a.1.get b').add (Conversion.widen (scalars.get idx).value)
          let maskSum := (a.2.get b').add PortableTrig.one64
          (a.1.set b'.val valSum b'.isLt, a.2.set b'.val maskSum b'.isLt)
        else a) acc =
      (acc.1.set b.val ((acc.1.get b).add (Conversion.widen (scalars.get target).value)) b.isLt,
       acc.2.set b.val ((acc.2.get b).add PortableTrig.one64) b.isLt) := by
  dsimp only
  induction items generalizing acc with
  | nil => exact nomatch hMem
  | cons x rest ih =>
    rw [List.foldl_cons]
    obtain ⟨hNotIn, hRestNodup⟩ := List.nodup_cons.mp hNodup
    rcases List.mem_cons.mp hMem with rfl | hInRest
    · have hT :
          ((Vector.replicate maxScalars false).set target.val true target.isLt).get target =
            true := by
        change ((Vector.replicate maxScalars false).set
          target.val true target.isLt)[target.val]'target.isLt = true
        exact Vector.getElem_set_self target.isLt
      rw [hT]
      simp only [↓reduceIte]
      exact foldl_scalar_single_of_not_mem scalarBuckets hPos target scalars rest hNotIn _
    · have hNe : target.val ≠ x.val := fun hEq => hNotIn (Fin.ext hEq ▸ hInRest)
      have hF :
          ((Vector.replicate maxScalars false).set target.val true target.isLt).get x = false := by
        change ((Vector.replicate maxScalars false).set
          target.val true target.isLt)[x.val]'x.isLt = false
        rw [Vector.getElem_set_ne _ _ hNe]
        exact Vector.getElem_replicate x.isLt
      rw [hF]
      exact ih hRestNodup hInRest acc

private theorem narrowTanh64_zero_add_one_ne_zero :
    narrowTanh64 (PortableTrig.zero64.add PortableTrig.one64) ≠
      narrowTanh64 PortableTrig.zero64 := by
  have hEq : PortableTrig.zero64.add PortableTrig.one64 = PortableTrig.one64 := by decide
  rw [hEq]
  refine narrowTanh64_ne_zero_of_abs_ge_quarter PortableTrig.one64 (by decide) ?_
  have hNum : numerical64 PortableTrig.one64 = 1 := by
    change (1 : ℚ) * ((2 ^ 52 : Nat) : ℚ) * (2 : ℚ) ^ (-52 : Int) = 1
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, mul_assoc, ← zpow_add₀ two_ne_zero]
    exact mul_one 1
  rw [hNum, abs_one]
  exact (div_le_one (Nat.cast_pos.mpr (by decide : 0 < 4))).mpr (Nat.cast_le.mpr (by decide))

private theorem narrowTanh64_zero_add_widen_one_ne_zero :
    narrowTanh64 (PortableTrig.zero64.add (Conversion.widen Binary32.one)) ≠
      narrowTanh64 (PortableTrig.zero64.add (Conversion.widen Binary32.zero)) := by
  have h1 : PortableTrig.zero64.add (Conversion.widen Binary32.one) = PortableTrig.one64 := by
    decide
  have h0 : PortableTrig.zero64.add (Conversion.widen Binary32.zero) = PortableTrig.zero64 := by
    decide
  rw [h1, h0]
  have hEq : PortableTrig.zero64.add PortableTrig.one64 = PortableTrig.one64 := by decide
  rw [← hEq]
  exact narrowTanh64_zero_add_one_ne_zero

theorem v2EncodeObs_scalarMask_nonBlind {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (idx : Fin maxScalars) (val : UnitScalar) :
    encodeObs cfg (singleScalarObs (maxTokens := maxTokens) idx val) ≠
      encodeObs cfg (emptyObs maxTokens maxScalars) := by
  intro hEq
  let b : Fin cfg.scalarBuckets := ⟨idx.val % cfg.scalarBuckets, Nat.mod_lt _ cfg.scalarBucketsPos⟩
  have hCoord := congrArg (fun v : Vector UnitScalar cfg.obsDim =>
    v.get ⟨cfg.tokenBuckets + cfg.scalarBuckets + b.val, by unfold AgentConfig.obsDim; omega⟩) hEq
  rw [encodeObs_get_scalarMask cfg (singleScalarObs idx val) b,
    encodeObs_get_scalarMask cfg (emptyObs maxTokens maxScalars) b] at hCoord
  have hEmptyMask :
      (accumScalarsVal cfg.scalarBuckets cfg.scalarBucketsPos
        (emptyObs maxTokens maxScalars).scalars
        (emptyObs maxTokens maxScalars).scalarMask).2.get b =
      PortableTrig.zero64 := by
    unfold accumScalarsVal emptyObs AcornVerif.V2.AgentV2Sensitivity.emptyObs
    rw [foldl_scalar_allFalse cfg.scalarBuckets cfg.scalarBucketsPos]
    change (Vector.replicate cfg.scalarBuckets PortableTrig.zero64)[b.val]'b.isLt = _
    exact Vector.getElem_replicate b.isLt
  have hSingleMask :
      (accumScalarsVal cfg.scalarBuckets cfg.scalarBucketsPos
        (singleScalarObs (maxTokens := maxTokens) idx val).scalars
        (singleScalarObs (maxTokens := maxTokens) idx val).scalarMask).2.get b =
      PortableTrig.zero64.add PortableTrig.one64 := by
    unfold accumScalarsVal singleScalarObs AcornVerif.V2.AgentV2Sensitivity.singleScalarObs
    rw [foldl_scalar_single_nodup cfg.scalarBuckets cfg.scalarBucketsPos idx _ _
      (List.nodup_finRange maxScalars) (List.mem_finRange idx)]
    have hRep : (Vector.replicate cfg.scalarBuckets PortableTrig.zero64).get b =
        PortableTrig.zero64 := by
      change (Vector.replicate cfg.scalarBuckets PortableTrig.zero64)[b.val]'b.isLt = _
      exact Vector.getElem_replicate b.isLt
    change ((Vector.replicate cfg.scalarBuckets PortableTrig.zero64).set b.val
      ((Vector.replicate cfg.scalarBuckets PortableTrig.zero64).get b |>.add
        PortableTrig.one64) b.isLt)[b.val]'b.isLt = _
    rw [Vector.getElem_set_self, hRep]
  rw [hSingleMask, hEmptyMask] at hCoord
  exact narrowTanh64_zero_add_one_ne_zero hCoord

theorem v2EncodeObs_scalarVal_nonBlind {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (idx : Fin maxScalars) :
    encodeObs cfg (singleScalarObs (maxTokens := maxTokens) idx ⟨Binary32.one, by decide⟩) ≠
      encodeObs cfg (singleScalarObs (maxTokens := maxTokens) idx ⟨Binary32.zero, by decide⟩) := by
  intro hEq
  let b : Fin cfg.scalarBuckets := ⟨idx.val % cfg.scalarBuckets, Nat.mod_lt _ cfg.scalarBucketsPos⟩
  have hCoord := congrArg (fun v : Vector UnitScalar cfg.obsDim =>
    v.get ⟨cfg.tokenBuckets + b.val, by unfold AgentConfig.obsDim; omega⟩) hEq
  rw [encodeObs_get_scalarVal cfg (singleScalarObs idx ⟨Binary32.one, by decide⟩) b,
    encodeObs_get_scalarVal cfg (singleScalarObs idx ⟨Binary32.zero, by decide⟩) b] at hCoord
  have hVal : ∀ v : UnitScalar,
      (accumScalarsVal cfg.scalarBuckets cfg.scalarBucketsPos
        (singleScalarObs (maxTokens := maxTokens) idx v).scalars
        (singleScalarObs (maxTokens := maxTokens) idx v).scalarMask).1.get b =
      PortableTrig.zero64.add (Conversion.widen v.value) := by
    intro v
    unfold accumScalarsVal singleScalarObs AcornVerif.V2.AgentV2Sensitivity.singleScalarObs
    rw [foldl_scalar_single_nodup cfg.scalarBuckets cfg.scalarBucketsPos idx _ _
      (List.nodup_finRange maxScalars) (List.mem_finRange idx)]
    have hRep : (Vector.replicate cfg.scalarBuckets PortableTrig.zero64).get b =
        PortableTrig.zero64 := by
      change (Vector.replicate cfg.scalarBuckets PortableTrig.zero64)[b.val]'b.isLt = _
      exact Vector.getElem_replicate b.isLt
    have hSetV : ((Vector.replicate maxScalars ⟨Binary32.zero, by decide⟩).set
        idx.val v idx.isLt).get idx = v := by
      change ((Vector.replicate maxScalars ⟨Binary32.zero, by decide⟩).set
        idx.val v idx.isLt)[idx.val]'idx.isLt = v
      exact Vector.getElem_set_self idx.isLt
    change ((Vector.replicate cfg.scalarBuckets PortableTrig.zero64).set b.val
      ((Vector.replicate cfg.scalarBuckets PortableTrig.zero64).get b |>.add
        (Conversion.widen
          (((Vector.replicate maxScalars ⟨Binary32.zero, by decide⟩).set
            idx.val v idx.isLt).get idx).value))
      b.isLt)[b.val]'b.isLt = _
    rw [Vector.getElem_set_self, hRep, hSetV]
  rw [hVal ⟨Binary32.one, by decide⟩, hVal ⟨Binary32.zero, by decide⟩] at hCoord
  exact narrowTanh64_zero_add_widen_one_ne_zero hCoord

theorem v2Envelope_maxStateBytes_eq (w : WireInterface) :
    (v2WireFactory.envelope w).maxStateBytes.toNat =
      v2MaxEnvelopeBytes (AgentConfig.forWire w) := by
  have hLt := v2MaxEnvelopeBytes_lt_u64 (AgentConfig.forWire w)
  rw [v2WireFactory_envelope_eq]
  simp only [v2Envelope, Nat.toUInt64, UInt64.toNat_ofNat_of_lt' hLt]

theorem v2Envelope_maxStepWorkUnits_eq (w : WireInterface) :
    (v2WireFactory.envelope w).maxStepWorkUnits.toNat =
      v2StepUnitWorkBound (AgentConfig.forWire w) w.iface.maxTokens w.iface.maxScalars := by
  have hLt := v2StepUnitWorkBound_lt_u64 w
  rw [v2WireFactory_envelope_eq]
  simp only [v2Envelope, Nat.toUInt64, UInt64.toNat_ofNat_of_lt' hLt]

theorem v2WireFactory_envelope_stateBytes_sound (w : WireInterface) (state : WireState w) :
    (encodeState (AgentConfig.forWire w) state).length ≤
      (v2WireFactory.envelope w).maxStateBytes.toNat := by
  rw [v2Envelope_maxStateBytes_eq w]
  exact encodeState_length_le_maxEnvelopeBytes (AgentConfig.forWire w) state

theorem v2WireFactory_envelope_stepWork_sound (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface) :
    (stepCosted (AgentConfig.forWire w) state percept.obs percept.reward
      percept.available percept.signals).Within (fun _ => 1)
      (v2WireFactory.envelope w).maxStepWorkUnits.toNat := by
  rw [v2Envelope_maxStepWorkUnits_eq w]
  exact v2StepCosted_within_linear (AgentConfig.forWire w) state
    percept.obs percept.reward percept.available percept.signals

theorem v2Default_compact_paramCount (maxActions : Word.Count)
    (hBound : maxActions.word.toNat ≤ maxAgentActions) :
    (AgentConfig.default maxActions hBound).paramCount =
      1225 + 379 * maxActions.word.toNat :=
  AgentConfig.default_compact_paramCount maxActions hBound

theorem v2EncodeAndForward_token_sensitive {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (hAct : cfg.trunkCfg.activation = .tanh) (seed : UInt64)
    (hTok : 0 < maxTokens) (word : Features.SensorWord) :
    let fwdTok := (encodeAndForwardCosted cfg (State.initial cfg seed)
      (singleTokenObs (maxScalars := maxScalars) hTok word)).val
    let fwdEmpty := (encodeAndForwardCosted cfg (State.initial cfg seed)
      (emptyObs maxTokens maxScalars)).val
    (1 / 256 : ℚ) ≤ |numerical32 (fwdTok.zLatent.get ⟨0, cfg.latentDimPos⟩).value| ∧
      fwdTok.zLatent ≠ fwdEmpty.zLatent :=
  AcornVerif.V2.AgentV2Sensitivity.encodeAndForward_token_sensitive cfg hAct seed hTok word

theorem v2WireStep_token_sensitive (w : WireInterface) (hTok : 0 < w.iface.maxTokens)
    (seed : UInt64) (word : Features.SensorWord) (reward : Binary32)
    (mask : ActionMask w.iface.maxActions) (signals : Vector Binary32 w.iface.signalCount) :
    let s0 := v2WireFactory.init w seed
    let pEmpty : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, mask, reward, signals⟩
    let pTok : PolyPercept w.iface :=
      ⟨singleTokenObs (maxScalars := w.iface.maxScalars) hTok word, mask, reward, signals⟩
    let outEmpty := v2WireFactory.step w s0 pEmpty
    let outTok := v2WireFactory.step w s0 pTok
    outTok.2.prevStep.map (·.latent) ≠ outEmpty.2.prevStep.map (·.latent) ∧
      outTok.2.control ≠ outEmpty.2.control :=
  AcornVerif.V2.AgentV2Sensitivity.wireStep_token_sensitive w hTok seed word reward mask signals

theorem v2OptionPolicy_zero_on_illegal (cfg : AgentConfig) (mask : ActionMask cfg.maxActions)
    (opt : Fin cfg.optionCount) (z : LatentVec cfg.latentDim)
    (a : Fin cfg.maxActions.word.toNat) (hIll : mask.allowed[a] = false) :
    (v2OptionPolicy cfg mask opt z).get a = zeroUnit := by
  have hLeg := v2OptionTargetAction_legal cfg mask opt
  have hNe : a.val ≠ (v2OptionTargetAction cfg mask opt).val := by
    intro hEq
    have hFin : a = v2OptionTargetAction cfg mask opt := Fin.ext hEq
    have hAllowEq : mask.allowed[a] = mask.allowed[v2OptionTargetAction cfg mask opt] := by
      cases hFin; rfl
    rw [hIll, hLeg] at hAllowEq
    exact Bool.noConfusion hAllowEq
  unfold v2OptionPolicy v2OptionPolicyWithFallback
  change (Vector.ofFn (fun x : Fin cfg.maxActions.word.toNat =>
    if x.val = (v2OptionTargetAction cfg mask opt).val then oneUnit else zeroUnit))[a.val]'a.isLt =
    zeroUnit
  rw [Vector.getElem_ofFn, ite_eq_right hNe]

theorem v2OptionPolicy_legal_support (cfg : AgentConfig) (mask : ActionMask cfg.maxActions)
    (opt : Fin cfg.optionCount) (z : LatentVec cfg.latentDim) :
    let target := v2OptionTargetAction cfg mask opt
    mask.allowed[target] = true ∧ (v2OptionPolicy cfg mask opt z).get target = oneUnit ∧
      ∀ a : Fin cfg.maxActions.word.toNat, a ≠ target →
        (v2OptionPolicy cfg mask opt z).get a = zeroUnit := by
  refine ⟨v2OptionTargetAction_legal cfg mask opt, ?_, fun a hNe => ?_⟩
  · unfold v2OptionPolicy v2OptionPolicyWithFallback
    let tgt := v2OptionTargetAction cfg mask opt
    change (Vector.ofFn (fun x : Fin cfg.maxActions.word.toNat =>
      if x.val = tgt.val then oneUnit else zeroUnit))[tgt.val]'tgt.isLt = oneUnit
    rw [Vector.getElem_ofFn, ite_eq_left rfl]
  · have hNeV : a.val ≠ (v2OptionTargetAction cfg mask opt).val := fun h => hNe (Fin.ext h)
    unfold v2OptionPolicy v2OptionPolicyWithFallback
    let tgt := v2OptionTargetAction cfg mask opt
    change (Vector.ofFn (fun x : Fin cfg.maxActions.word.toNat =>
      if x.val = tgt.val then oneUnit else zeroUnit))[a.val]'a.isLt = zeroUnit
    rw [Vector.getElem_ofFn, ite_eq_right hNeV]

theorem v2DefaultActionBonus_zero_on_illegal (cfg : AgentConfig)
    (planner : SmdpPlannerState cfg.plannerConfig) (z : LatentVec cfg.latentDim)
    (mask : ActionMask cfg.maxActions) (vec : Vector Binary32 cfg.maxActions.word.toNat)
    (hSome : (defaultActionBonusCosted cfg planner z mask).val = some vec)
    (a : Fin cfg.maxActions.word.toNat) (hIll : mask.allowed[a] = false) :
    vec.get a = Binary32.zero :=
  defaultActionBonus_zero_on_illegal cfg planner z mask vec hSome a hIll

theorem v2Choose_actionBonus_and_blend_eq {maxTokens maxScalars signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg) (obs : StructuredObs maxTokens maxScalars)
    (reward : Binary32) (mask : ActionMask cfg.maxActions)
    (signals : Vector Binary32 signalCount) :
    let fwd := (encodeAndForwardCosted cfg state obs).val
    let sarsa := (state.control.predictAllCosted fwd.controlFeats).val
    let plan := (plannerActionValuesCosted cfg state.planner fwd.zLatent).val
    let hook := (defaultActionBonusCosted cfg state.planner fwd.zLatent mask).val
    let blend := (blendActionValuesCosted sarsa plan hook).val
    (state.planner.track = .idle →
      hook = none ∧
      ∀ a : Fin cfg.maxActions.word.toNat,
        blend.get a = Conversion.narrow
          (half64.mul ((Conversion.widen (sarsa.get a)).add (Conversion.widen (plan.get a))))) ∧
    (∀ opt : Fin cfg.optionCount, state.planner.track = .executing opt.val →
      hook = some (Vector.ofFn fun a : Fin cfg.maxActions.word.toNat =>
        if a.val = (v2OptionTargetAction cfg mask opt).val then
          Conversion.narrow (execOptionBonusWeight64.mul
            (Conversion.widen ((state.planner.optionValues.get opt).eval fwd.zLatent).value))
        else Binary32.zero) ∧
      ∀ a : Fin cfg.maxActions.word.toNat,
        blend.get a = Conversion.narrow
          ((half64.mul ((Conversion.widen (sarsa.get a)).add (Conversion.widen (plan.get a)))).add
            (Conversion.widen (if a.val = (v2OptionTargetAction cfg mask opt).val then
              Conversion.narrow (execOptionBonusWeight64.mul
                (Conversion.widen ((state.planner.optionValues.get opt).eval fwd.zLatent).value))
            else Binary32.zero)))) ∧
    (∀ opt : Fin cfg.optionCount, state.planner.track = .following opt.val →
      hook = some (Vector.ofFn fun a : Fin cfg.maxActions.word.toNat =>
        if a.val = (v2OptionTargetAction cfg mask opt).val then
          Conversion.narrow (followOptionBonusWeight64.mul
            (Conversion.widen ((state.planner.optionValues.get opt).eval fwd.zLatent).value))
        else Binary32.zero) ∧
      ∀ a : Fin cfg.maxActions.word.toNat,
        blend.get a = Conversion.narrow
          ((half64.mul ((Conversion.widen (sarsa.get a)).add (Conversion.widen (plan.get a)))).add
            (Conversion.widen (if a.val = (v2OptionTargetAction cfg mask opt).val then
              Conversion.narrow (followOptionBonusWeight64.mul
                (Conversion.widen ((state.planner.optionValues.get opt).eval fwd.zLatent).value))
            else Binary32.zero)))) ∧
    (∀ vec a, hook = some vec → mask.allowed[a] = false → vec.get a = Binary32.zero) ∧
    (step cfg state obs reward mask signals).1 =
      (Acorn.RealSwiftTd.selectMaskedAction blend mask state.control.epsilon
        cfg.sarsaCfg.targetEpsilon state.controlRng.val).1.action :=
  choose_actionBonus_and_blend_eq cfg state obs reward mask signals

theorem v2Choose_optionValue_readout_causal {maxTokens maxScalars signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg) (obs : StructuredObs maxTokens maxScalars)
    (reward : Binary32) (mask : ActionMask cfg.maxActions)
    (signals : Vector Binary32 signalCount) (opt : Fin cfg.optionCount)
    (hTrack : state.planner.track = .executing opt.val ∨
      state.planner.track = .following opt.val) :
    let fwd := (encodeAndForwardCosted cfg state obs).val
    let sarsa := (state.control.predictAllCosted fwd.controlFeats).val
    let plan := (plannerActionValuesCosted cfg state.planner fwd.zLatent).val
    let hook := (defaultActionBonusCosted cfg state.planner fwd.zLatent mask).val
    let blend := (blendActionValuesCosted sarsa plan hook).val
    let aT := v2OptionTargetAction cfg mask opt
    let wTrack := if state.planner.track = .executing opt.val
      then execOptionBonusWeight64 else followOptionBonusWeight64
    mask.allowed[aT] = true ∧
    blend.get aT = Conversion.narrow
      ((half64.mul ((Conversion.widen (sarsa.get aT)).add (Conversion.widen (plan.get aT)))).add
        (Conversion.widen (Conversion.narrow (wTrack.mul
          (Conversion.widen ((state.planner.optionValues.get opt).eval fwd.zLatent).value))))) ∧
    (∀ a : Fin cfg.maxActions.word.toNat, a ≠ aT →
      blend.get a = Conversion.narrow
        ((half64.mul ((Conversion.widen (sarsa.get a)).add (Conversion.widen (plan.get a)))).add
          (Conversion.widen Binary32.zero))) ∧
    (state.controlRng.val.nextF64.1.less (Conversion.widen state.control.epsilon.value) = false →
      (blend.get aT).Finite →
      Acorn.RealSwiftTd.b32LessOrEqual
        ((blend.get aT).sub Acorn.RealSwiftTd.tieWindow) (blend.get aT) = true →
      (∀ a : Fin cfg.maxActions.word.toNat, mask.allowed[a] = true → a ≠ aT →
        (blend.get a).Finite ∧ (blend.get a).less (blend.get aT) = true ∧
        Acorn.RealSwiftTd.b32LessOrEqual
          ((blend.get aT).sub Acorn.RealSwiftTd.tieWindow) (blend.get a) = false) →
      (step cfg state obs reward mask signals).1 = aT) ∧
    (∀ (top : Binary32),
      state.controlRng.val.nextF64.1.less (Conversion.widen state.control.epsilon.value) = false →
      top.Finite →
      Acorn.RealSwiftTd.b32LessOrEqual (top.sub Acorn.RealSwiftTd.tieWindow) top = true →
      (∀ a : Fin cfg.maxActions.word.toNat, mask.allowed[a] = true →
        blend.get a = top ∨ ((blend.get a).Finite ∧ (blend.get a).less top = true)) →
      (∃ a : Fin cfg.maxActions.word.toNat, mask.allowed[a] = true ∧ blend.get a = top) →
      Acorn.RealSwiftTd.b32LessOrEqual (top.sub Acorn.RealSwiftTd.tieWindow) (blend.get aT) =
        false →
      (step cfg state obs reward mask signals).1 ≠ aT) :=
  choose_optionValue_readout_causal cfg state obs reward mask signals opt hTrack

theorem v2WireStep_optionValues_causal_action_change (w : WireInterface)
    (hAct6 : 6 ≤ w.iface.maxActions.word.toNat) (seed : UInt64)
    (hNoExplore : (coldStartStep3Rng w.iface.maxActions seed).nextF64.1.less
      (Conversion.widen Acorn.RealSwiftTd.defaultSarsaConfig.initialEpsilon.value) = false)
    (reward : Binary32) (signals : Vector Binary32 w.iface.signalCount) :
    let p0 : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, maskOnly0, Binary32.zero, signals⟩
    let pPos : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, maskOnly0, Binary32.one, signals⟩
    let pNeg : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, maskOnly0, Binary32.one.negate, signals⟩
    let pQuery : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, maskPair45 hAct6, reward, signals⟩
    let s0 := (v2WireFactory.step w (v2WireFactory.init w seed) p0).2
    let s2Pos := (v2WireFactory.step w (v2WireFactory.step w s0 pPos).2 pPos).2
    let s2Neg := (v2WireFactory.step w (v2WireFactory.step w s0 pNeg).2 pNeg).2
    (∃ optPos : Fin 4, s2Pos.planner.track = .executing optPos.val ∧
      (1 / 65536 : ℚ) ≤ numerical32
        ((s2Pos.planner.optionValues.get optPos).eval (Vector.replicate 16 zeroLatent)).value) ∧
    (∃ optNeg : Fin 4, s2Neg.planner.track = .executing optNeg.val ∧
      numerical32
        ((s2Neg.planner.optionValues.get optNeg).eval (Vector.replicate 16 zeroLatent)).value ≤
        -(1 / 65536 : ℚ)) ∧
    s2Pos.controlRng = s2Neg.controlRng ∧
    (∀ a : Fin w.iface.maxActions.word.toNat, a.val = 4 ∨ a.val = 5 →
      numerical32 ((s2Pos.control.heads.get a).predictCosted
        (zeroBiasFeatures (AgentConfig.forWire w))).val = 0 ∧
      numerical32 ((s2Neg.control.heads.get a).predictCosted
        (zeroBiasFeatures (AgentConfig.forWire w))).val = 0 ∧
      s2Pos.planner.actionValues.get a = LinearHead.initial 16 ∧
      s2Neg.planner.actionValues.get a = LinearHead.initial 16) ∧
    (v2WireFactory.step w s2Pos pQuery).1.val = 4 ∧
    (v2WireFactory.step w s2Neg pQuery).1.val = 5 ∧
    (v2WireFactory.step w s2Pos pQuery).1 ≠ (v2WireFactory.step w s2Neg pQuery).1 :=
  coldStart_optionValues_causal_action_change w hAct6 seed hNoExplore reward signals

theorem v2WireStep_track_causal_action_change (w : WireInterface)
    (hAct6 : 6 ≤ w.iface.maxActions.word.toNat) (seed : UInt64)
    (hNoExplore : (coldStartStep3Rng w.iface.maxActions seed).nextF64.1.less
      (Conversion.widen Acorn.RealSwiftTd.defaultSarsaConfig.initialEpsilon.value) = false)
    (reward : Binary32) (signals : Vector Binary32 w.iface.signalCount) :
    let p0 : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, maskOnly0, Binary32.zero, signals⟩
    let pRew (r : Binary32) : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, maskOnly0, r, signals⟩
    let pQuery : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, maskPair45 hAct6, reward, signals⟩
    ∃ (rStep : Binary32) (opt : Fin 4),
      (rStep = Binary32.one ∨ rStep = Binary32.one.negate) ∧
      let s0 := (v2WireFactory.step w (v2WireFactory.init w seed) p0).2
      let s1 := (v2WireFactory.step w s0 (pRew rStep)).2
      let sExec := (v2WireFactory.step w s1 (pRew rStep)).2
      let sIdle : WireState w :=
        { sExec with planner := { sExec.planner with track := .idle, trackValid := trivial } }
      sExec.planner.track = .executing opt.val ∧
      (v2WireFactory.step w sExec pQuery).1 ≠ (v2WireFactory.step w sIdle pQuery).1 :=
  coldStart_track_causal_action_change w hAct6 seed hNoExplore reward signals

theorem v2WireStep_coldStart_sixAction_causal_witness (reward : Binary32) :
    let p0 : PolyPercept sixActionWireInterface.iface :=
      ⟨emptyObs 0 0, maskOnly0, Binary32.zero, #v[]⟩
    let pPos : PolyPercept sixActionWireInterface.iface :=
      ⟨emptyObs 0 0, maskOnly0, Binary32.one, #v[]⟩
    let pNeg : PolyPercept sixActionWireInterface.iface :=
      ⟨emptyObs 0 0, maskOnly0, Binary32.one.negate, #v[]⟩
    let pQuery : PolyPercept sixActionWireInterface.iface :=
      ⟨emptyObs 0 0, maskPair45 (by decide), reward, #v[]⟩
    let s0 := (v2WireFactory.step sixActionWireInterface
      (v2WireFactory.init sixActionWireInterface 0) p0).2
    let s2Pos := (v2WireFactory.step sixActionWireInterface
      (v2WireFactory.step sixActionWireInterface s0 pPos).2 pPos).2
    let s2Neg := (v2WireFactory.step sixActionWireInterface
      (v2WireFactory.step sixActionWireInterface s0 pNeg).2 pNeg).2
    (v2WireFactory.step sixActionWireInterface s2Pos pQuery).1.val = 4 ∧
    (v2WireFactory.step sixActionWireInterface s2Neg pQuery).1.val = 5 ∧
    (∃ (rStep : Binary32) (opt : Fin 4),
      (rStep = Binary32.one ∨ rStep = Binary32.one.negate) ∧
      let pR : PolyPercept sixActionWireInterface.iface :=
        ⟨emptyObs 0 0, maskOnly0, rStep, #v[]⟩
      let sExec := (v2WireFactory.step sixActionWireInterface
        (v2WireFactory.step sixActionWireInterface s0 pR).2 pR).2
      let sIdle : WireState sixActionWireInterface :=
        { sExec with planner := { sExec.planner with track := .idle, trackValid := trivial } }
      sExec.planner.track = .executing opt.val ∧
      (v2WireFactory.step sixActionWireInterface sExec pQuery).1 ≠
        (v2WireFactory.step sixActionWireInterface sIdle pQuery).1) :=
  coldStart_sixAction_causal_witness reward

def AgentV2CoreCertified : Prop :=
  (∀ (w : WireInterface) (state : WireState w) (percept : PolyPercept w.iface),
    PolyAction.Legal percept.available (v2WireFactory.step w state percept).1) ∧
  (∀ (w : WireInterface) (state : WireState w) (percept : PolyPercept w.iface),
    (encodeState (AgentConfig.forWire w) state).length ≤
      (v2WireFactory.envelope w).maxStateBytes.toNat ∧
    (stepCosted (AgentConfig.forWire w) state percept.obs percept.reward
      percept.available percept.signals).Within (fun _ => 1)
      (v2WireFactory.envelope w).maxStepWorkUnits.toNat) ∧
  (∀ (W : WorldInterface.World) (cfg : AgentConfig) (seed : UInt64)
      (maxTokens maxScalars signalCount : Nat)
      (adapter : V2WorldAdapter W cfg maxTokens maxScalars signalCount),
    OneStream.oneStream.Meets (v2OneStreamLearner W cfg seed adapter)) ∧
  (∀ (cfg : AgentConfig) (s : State cfg),
    resumeState cfg s = s ∧
      decodeState cfg (encodeState cfg s) = .ok s ∧
      ¬ (s.optionTrack.isExecuting = true ∧ s.optionTrack.isFollowing = true) ∧
      s.optionTrack.Valid cfg.optionCount) ∧
  (∀ (cfg : AgentConfig), (v2EnvelopeFormat cfg).Exact) ∧
  (∀ (cfg : AgentConfig) (maxTokens maxScalars signalCount : Nat)
      (state : State cfg) (obs : StructuredObs maxTokens maxScalars) (reward : Binary32)
      (mask : ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount),
    (stepCosted cfg state obs reward mask signals).Within (fun _ => 1)
      (v2StepUnitWorkBound cfg maxTokens maxScalars) ∧
      0 < (step cfg state obs reward mask signals).2.2.backupsExecuted) ∧
  (∀ (cfg : AgentConfig) (maxTokens maxScalars : Nat) (hTok : 0 < maxTokens)
      (word : Features.SensorWord),
    encodeObs cfg (singleTokenObs (maxScalars := maxScalars) hTok word) ≠
      encodeObs cfg (emptyObs maxTokens maxScalars)) ∧
  (∀ (maxActions : Word.Count) (hBound : maxActions.word.toNat ≤ maxAgentActions),
    (AgentConfig.default maxActions hBound).paramCount =
      1225 + 379 * maxActions.word.toNat) ∧
  (∀ (cfg : AgentConfig), cfg.trunkCfg.activation = .tanh →
    ∀ (seed : UInt64) (maxTokens maxScalars : Nat) (hTok : 0 < maxTokens)
      (word : Features.SensorWord),
    let fwdTok := (encodeAndForwardCosted cfg (State.initial cfg seed)
      (singleTokenObs (maxScalars := maxScalars) hTok word)).val
    let fwdEmpty := (encodeAndForwardCosted cfg (State.initial cfg seed)
      (emptyObs maxTokens maxScalars)).val
    (1 / 256 : ℚ) ≤ |numerical32 (fwdTok.zLatent.get ⟨0, cfg.latentDimPos⟩).value| ∧
      fwdTok.zLatent ≠ fwdEmpty.zLatent) ∧
  (∀ (w : WireInterface) (hTok : 0 < w.iface.maxTokens) (seed : UInt64)
      (word : Features.SensorWord) (reward : Binary32) (mask : ActionMask w.iface.maxActions)
      (signals : Vector Binary32 w.iface.signalCount),
    let s0 := v2WireFactory.init w seed
    let pEmpty : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, mask, reward, signals⟩
    let pTok : PolyPercept w.iface :=
      ⟨singleTokenObs (maxScalars := w.iface.maxScalars) hTok word, mask, reward, signals⟩
    let outEmpty := v2WireFactory.step w s0 pEmpty
    let outTok := v2WireFactory.step w s0 pTok
    outTok.2.prevStep.map (·.latent) ≠ outEmpty.2.prevStep.map (·.latent) ∧
      outTok.2.control ≠ outEmpty.2.control) ∧
  (∀ (cfg : AgentConfig) (mask : ActionMask cfg.maxActions) (opt : Fin cfg.optionCount)
      (z : LatentVec cfg.latentDim) (a : Fin cfg.maxActions.word.toNat),
    mask.allowed[a] = false → (v2OptionPolicy cfg mask opt z).get a = zeroUnit) ∧
  (∀ {maxTokens maxScalars signalCount : Nat} (cfg : AgentConfig) (state : State cfg)
      (obs : StructuredObs maxTokens maxScalars) (reward : Binary32)
      (mask : ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount),
    let fwd := (encodeAndForwardCosted cfg state obs).val
    let sarsa := (state.control.predictAllCosted fwd.controlFeats).val
    let plan := (plannerActionValuesCosted cfg state.planner fwd.zLatent).val
    let hook := (defaultActionBonusCosted cfg state.planner fwd.zLatent mask).val
    let blend := (blendActionValuesCosted sarsa plan hook).val
    (state.planner.track = .idle →
      hook = none ∧
      ∀ a : Fin cfg.maxActions.word.toNat,
        blend.get a = Conversion.narrow
          (half64.mul ((Conversion.widen (sarsa.get a)).add (Conversion.widen (plan.get a))))) ∧
    (∀ opt : Fin cfg.optionCount, state.planner.track = .executing opt.val →
      hook = some (Vector.ofFn fun a : Fin cfg.maxActions.word.toNat =>
        if a.val = (v2OptionTargetAction cfg mask opt).val then
          Conversion.narrow (execOptionBonusWeight64.mul
            (Conversion.widen ((state.planner.optionValues.get opt).eval fwd.zLatent).value))
        else Binary32.zero) ∧
      ∀ a : Fin cfg.maxActions.word.toNat,
        blend.get a = Conversion.narrow
          ((half64.mul ((Conversion.widen (sarsa.get a)).add (Conversion.widen (plan.get a)))).add
            (Conversion.widen (if a.val = (v2OptionTargetAction cfg mask opt).val then
              Conversion.narrow (execOptionBonusWeight64.mul
                (Conversion.widen ((state.planner.optionValues.get opt).eval fwd.zLatent).value))
            else Binary32.zero)))) ∧
    (∀ opt : Fin cfg.optionCount, state.planner.track = .following opt.val →
      hook = some (Vector.ofFn fun a : Fin cfg.maxActions.word.toNat =>
        if a.val = (v2OptionTargetAction cfg mask opt).val then
          Conversion.narrow (followOptionBonusWeight64.mul
            (Conversion.widen ((state.planner.optionValues.get opt).eval fwd.zLatent).value))
        else Binary32.zero) ∧
      ∀ a : Fin cfg.maxActions.word.toNat,
        blend.get a = Conversion.narrow
          ((half64.mul ((Conversion.widen (sarsa.get a)).add (Conversion.widen (plan.get a)))).add
            (Conversion.widen (if a.val = (v2OptionTargetAction cfg mask opt).val then
              Conversion.narrow (followOptionBonusWeight64.mul
                (Conversion.widen ((state.planner.optionValues.get opt).eval fwd.zLatent).value))
            else Binary32.zero)))) ∧
    (∀ vec a, hook = some vec → mask.allowed[a] = false → vec.get a = Binary32.zero) ∧
    (step cfg state obs reward mask signals).1 =
      (Acorn.RealSwiftTd.selectMaskedAction blend mask state.control.epsilon
        cfg.sarsaCfg.targetEpsilon state.controlRng.val).1.action) ∧
  (∀ {maxTokens maxScalars signalCount : Nat} (cfg : AgentConfig) (state : State cfg)
      (obs : StructuredObs maxTokens maxScalars) (reward : Binary32)
      (mask : ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount)
      (opt : Fin cfg.optionCount),
    state.planner.track = .executing opt.val ∨ state.planner.track = .following opt.val →
    let fwd := (encodeAndForwardCosted cfg state obs).val
    let sarsa := (state.control.predictAllCosted fwd.controlFeats).val
    let plan := (plannerActionValuesCosted cfg state.planner fwd.zLatent).val
    let hook := (defaultActionBonusCosted cfg state.planner fwd.zLatent mask).val
    let blend := (blendActionValuesCosted sarsa plan hook).val
    let aT := v2OptionTargetAction cfg mask opt
    let wTrack := if state.planner.track = .executing opt.val
      then execOptionBonusWeight64 else followOptionBonusWeight64
    mask.allowed[aT] = true ∧
    blend.get aT = Conversion.narrow
      ((half64.mul ((Conversion.widen (sarsa.get aT)).add (Conversion.widen (plan.get aT)))).add
        (Conversion.widen (Conversion.narrow (wTrack.mul
          (Conversion.widen ((state.planner.optionValues.get opt).eval fwd.zLatent).value))))) ∧
    (∀ a : Fin cfg.maxActions.word.toNat, a ≠ aT →
      blend.get a = Conversion.narrow
        ((half64.mul ((Conversion.widen (sarsa.get a)).add (Conversion.widen (plan.get a)))).add
          (Conversion.widen Binary32.zero))) ∧
    (state.controlRng.val.nextF64.1.less (Conversion.widen state.control.epsilon.value) = false →
      (blend.get aT).Finite →
      Acorn.RealSwiftTd.b32LessOrEqual
        ((blend.get aT).sub Acorn.RealSwiftTd.tieWindow) (blend.get aT) = true →
      (∀ a : Fin cfg.maxActions.word.toNat, mask.allowed[a] = true → a ≠ aT →
        (blend.get a).Finite ∧ (blend.get a).less (blend.get aT) = true ∧
        Acorn.RealSwiftTd.b32LessOrEqual
          ((blend.get aT).sub Acorn.RealSwiftTd.tieWindow) (blend.get a) = false) →
      (step cfg state obs reward mask signals).1 = aT) ∧
    (∀ (top : Binary32),
      state.controlRng.val.nextF64.1.less (Conversion.widen state.control.epsilon.value) = false →
      top.Finite →
      Acorn.RealSwiftTd.b32LessOrEqual (top.sub Acorn.RealSwiftTd.tieWindow) top = true →
      (∀ a : Fin cfg.maxActions.word.toNat, mask.allowed[a] = true →
        blend.get a = top ∨ ((blend.get a).Finite ∧ (blend.get a).less top = true)) →
      (∃ a : Fin cfg.maxActions.word.toNat, mask.allowed[a] = true ∧ blend.get a = top) →
      Acorn.RealSwiftTd.b32LessOrEqual (top.sub Acorn.RealSwiftTd.tieWindow) (blend.get aT) =
        false →
      (step cfg state obs reward mask signals).1 ≠ aT)) ∧
  (∀ (w : WireInterface) (hAct6 : 6 ≤ w.iface.maxActions.word.toNat) (seed : UInt64),
      (coldStartStep3Rng w.iface.maxActions seed).nextF64.1.less
        (Conversion.widen Acorn.RealSwiftTd.defaultSarsaConfig.initialEpsilon.value) = false →
      ∀ (reward : Binary32) (signals : Vector Binary32 w.iface.signalCount),
    let p0 : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, maskOnly0, Binary32.zero, signals⟩
    let pPos : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, maskOnly0, Binary32.one, signals⟩
    let pNeg : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, maskOnly0, Binary32.one.negate, signals⟩
    let pQuery : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, maskPair45 hAct6, reward, signals⟩
    let s0 := (v2WireFactory.step w (v2WireFactory.init w seed) p0).2
    let s2Pos := (v2WireFactory.step w (v2WireFactory.step w s0 pPos).2 pPos).2
    let s2Neg := (v2WireFactory.step w (v2WireFactory.step w s0 pNeg).2 pNeg).2
    (∃ optPos : Fin 4, s2Pos.planner.track = .executing optPos.val ∧
      (1 / 65536 : ℚ) ≤ numerical32
        ((s2Pos.planner.optionValues.get optPos).eval (Vector.replicate 16 zeroLatent)).value) ∧
    (∃ optNeg : Fin 4, s2Neg.planner.track = .executing optNeg.val ∧
      numerical32
        ((s2Neg.planner.optionValues.get optNeg).eval (Vector.replicate 16 zeroLatent)).value ≤
        -(1 / 65536 : ℚ)) ∧
    s2Pos.controlRng = s2Neg.controlRng ∧
    (∀ a : Fin w.iface.maxActions.word.toNat, a.val = 4 ∨ a.val = 5 →
      numerical32 ((s2Pos.control.heads.get a).predictCosted
        (zeroBiasFeatures (AgentConfig.forWire w))).val = 0 ∧
      numerical32 ((s2Neg.control.heads.get a).predictCosted
        (zeroBiasFeatures (AgentConfig.forWire w))).val = 0 ∧
      s2Pos.planner.actionValues.get a = LinearHead.initial 16 ∧
      s2Neg.planner.actionValues.get a = LinearHead.initial 16) ∧
    (v2WireFactory.step w s2Pos pQuery).1.val = 4 ∧
    (v2WireFactory.step w s2Neg pQuery).1.val = 5 ∧
    (v2WireFactory.step w s2Pos pQuery).1 ≠ (v2WireFactory.step w s2Neg pQuery).1) ∧
  (∀ (w : WireInterface) (hAct6 : 6 ≤ w.iface.maxActions.word.toNat) (seed : UInt64),
      (coldStartStep3Rng w.iface.maxActions seed).nextF64.1.less
        (Conversion.widen Acorn.RealSwiftTd.defaultSarsaConfig.initialEpsilon.value) = false →
      ∀ (reward : Binary32) (signals : Vector Binary32 w.iface.signalCount),
    let p0 : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, maskOnly0, Binary32.zero, signals⟩
    let pRew (r : Binary32) : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, maskOnly0, r, signals⟩
    let pQuery : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, maskPair45 hAct6, reward, signals⟩
    ∃ (rStep : Binary32) (opt : Fin 4),
      (rStep = Binary32.one ∨ rStep = Binary32.one.negate) ∧
      let s0 := (v2WireFactory.step w (v2WireFactory.init w seed) p0).2
      let s1 := (v2WireFactory.step w s0 (pRew rStep)).2
      let sExec := (v2WireFactory.step w s1 (pRew rStep)).2
      let sIdle : WireState w :=
        { sExec with planner := { sExec.planner with track := .idle, trackValid := trivial } }
      sExec.planner.track = .executing opt.val ∧
      (v2WireFactory.step w sExec pQuery).1 ≠ (v2WireFactory.step w sIdle pQuery).1) ∧
  (∀ reward : Binary32,
    let p0 : PolyPercept sixActionWireInterface.iface :=
      ⟨emptyObs 0 0, maskOnly0, Binary32.zero, #v[]⟩
    let pPos : PolyPercept sixActionWireInterface.iface :=
      ⟨emptyObs 0 0, maskOnly0, Binary32.one, #v[]⟩
    let pNeg : PolyPercept sixActionWireInterface.iface :=
      ⟨emptyObs 0 0, maskOnly0, Binary32.one.negate, #v[]⟩
    let pQuery : PolyPercept sixActionWireInterface.iface :=
      ⟨emptyObs 0 0, maskPair45 (by decide), reward, #v[]⟩
    let s0 := (v2WireFactory.step sixActionWireInterface
      (v2WireFactory.init sixActionWireInterface 0) p0).2
    let s2Pos := (v2WireFactory.step sixActionWireInterface
      (v2WireFactory.step sixActionWireInterface s0 pPos).2 pPos).2
    let s2Neg := (v2WireFactory.step sixActionWireInterface
      (v2WireFactory.step sixActionWireInterface s0 pNeg).2 pNeg).2
    (v2WireFactory.step sixActionWireInterface s2Pos pQuery).1.val = 4 ∧
    (v2WireFactory.step sixActionWireInterface s2Neg pQuery).1.val = 5 ∧
    (∃ (rStep : Binary32) (opt : Fin 4),
      (rStep = Binary32.one ∨ rStep = Binary32.one.negate) ∧
      let pR : PolyPercept sixActionWireInterface.iface :=
        ⟨emptyObs 0 0, maskOnly0, rStep, #v[]⟩
      let sExec := (v2WireFactory.step sixActionWireInterface
        (v2WireFactory.step sixActionWireInterface s0 pR).2 pR).2
      let sIdle : WireState sixActionWireInterface :=
        { sExec with planner := { sExec.planner with track := .idle, trackValid := trivial } }
      sExec.planner.track = .executing opt.val ∧
      (v2WireFactory.step sixActionWireInterface sExec pQuery).1 ≠
        (v2WireFactory.step sixActionWireInterface sIdle pQuery).1))

theorem agentV2Core_certified : AgentV2CoreCertified :=
  ⟨v2WireFactory_legal,
   fun w state percept =>
     ⟨v2WireFactory_envelope_stateBytes_sound w state,
      v2WireFactory_envelope_stepWork_sound w state percept⟩,
   fun W cfg seed _ _ _ adapter => v2Learner_meets_oneStream W cfg seed adapter,
   fun cfg s => ⟨v2ResumeState_roundtrip cfg s, v2Envelope_roundtrip cfg s,
     v2State_optionTrack_exclusive cfg s⟩,
   v2Envelope_exact,
   fun cfg _ _ _ state obs reward mask signals =>
     ⟨v2StepCosted_within_linear cfg state obs reward mask signals,
      v2Step_backups_pos cfg state obs reward mask signals⟩,
   fun cfg _ _ hTok word => v2EncodeObs_token_nonBlind cfg hTok word,
   v2Default_compact_paramCount,
   fun cfg hAct seed _ _ hTok word => v2EncodeAndForward_token_sensitive cfg hAct seed hTok word,
   v2WireStep_token_sensitive,
   v2OptionPolicy_zero_on_illegal,
   fun cfg state obs reward mask signals =>
     v2Choose_actionBonus_and_blend_eq cfg state obs reward mask signals,
   fun cfg state obs reward mask signals opt hTrack =>
     v2Choose_optionValue_readout_causal cfg state obs reward mask signals opt hTrack,
   v2WireStep_optionValues_causal_action_change,
   v2WireStep_track_causal_action_change,
   v2WireStep_coldStart_sixAction_causal_witness⟩

end AcornVerif.V2.AgentV2Core
