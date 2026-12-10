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
import AcornVerif.PortableExpError
import AcornVerif.PortableLnError

@[expose] public section

namespace AcornVerif.V2.AgentV2Core

open Acorn Acorn.Checkpoint Acorn.Poly Acorn.Wire Acorn.V2.Agent Acorn.V2.LatentActionModel
  Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner AcornVerif.Intent AcornVerif.CurrentFloat
  AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder AcornVerif.CurrentRounding
  AcornVerif.PortableErrorBase AcornVerif.PortableActivationError
  AcornVerif.V2.AgentV2SensitivityColdCtrl AcornVerif.V2.AgentV2SensitivityColdStart
open Float.Model (Format UnpackedFloat)

theorem v2StepWithHook_legal {HookState : Type} {maxTokens maxScalars signalCount : Nat}
    (cfg : AgentConfig) (hook : SmdpHook cfg HookState) (state : State cfg)
    (hookState : HookState) (obs : StructuredObs maxTokens maxScalars)
    (reward : Binary32) (mask : ActionMask cfg.maxActions)
    (signals : Vector Binary32 signalCount) :
    mask.allowed[(stepWithHook cfg hook state hookState obs reward mask signals).1]'
      (stepWithHook cfg hook state hookState obs reward mask signals).1.isLt = true := by
  obtain ⟨blendedVals, hEq⟩ := chooseWithHook_action_exists_select cfg hook state hookState obs mask
  have hAct : (stepWithHook cfg hook state hookState obs reward mask signals).1 =
      (Acorn.RealSwiftTd.selectMaskedAction blendedVals mask
        state.control.epsilon cfg.sarsaCfg.targetEpsilon state.controlRng.val).1.action := by
    rw [stepWithHook_action_eq_choose, hEq]
  have hCongr :
      ∀ x y : Fin cfg.maxActions.word.toNat, x = y →
        mask.allowed[x]'x.isLt = mask.allowed[y]'y.isLt := by
    rintro x _ rfl; rfl
  rw [hCongr _ _ hAct]
  exact AcornVerif.V2.RealSwiftTd.selectMaskedAction_legal blendedVals mask
    state.control.epsilon cfg.sarsaCfg.targetEpsilon state.controlRng.val

theorem v2Step_legal {maxTokens maxScalars signalCount : Nat} (cfg : AgentConfig)
    (state : State cfg) (obs : StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount) :
    mask.allowed[(step cfg state obs reward mask signals).1]'
      (step cfg state obs reward mask signals).1.isLt = true := by
  obtain ⟨blendedVals, hEq⟩ := step_action_exists_select cfg state obs reward mask signals
  have hCongr :
      ∀ x y : Fin cfg.maxActions.word.toNat, x = y →
        mask.allowed[x]'x.isLt = mask.allowed[y]'y.isLt := by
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
  cases track <;> rintro ⟨h1, h2⟩ <;> first | exact Bool.noConfusion h1 | exact Bool.noConfusion h2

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

private theorem defaultActionBonusWork_unit_le (cfg : AgentConfig) :
    defaultActionBonusWork cfg (fun _ => 1) ≤ 10 * cfg.modelParamCount + 24 := by
  dsimp only [defaultActionBonusWork]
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
    | cons _ _ => exact nomatch h
  | n + 1, xs, h => by
    unfold v2ByteListsUpTo
    rw [List.mem_append]
    by_cases hEq : xs.length = n + 1
    · right
      rw [← hEq]
      exact mem_v2ByteListsOfLength xs
    · left
      exact mem_v2ByteListsUpTo n xs (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hEq))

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
    (hAvail : ∀ s o a, (adapter.maskOf o).allowed[a]'a.isLt = true →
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
  let bodyEnc := (stateBodyFormat cfg).encode (stateBodyOf state)
  let payload := bodyEnc ++ List.replicate 32 0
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
    simp only [payload, bodyEnc, List.append_assoc, hBodyDec, hZeroDec, bind, Option.bind]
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
  have h := hRaw []; rwa [List.append_nil] at h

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
  let rtuEnc := (Acorn.DiagonalRtu.linearCheckpointFormat cfg.rtuUnits cfg.obsDim).encode
    (state.rtuParams, state.rtuState)
  let trunkBodyEnc :=
    (Acorn.CompactTrunk.trunkStateBodyFormat cfg.trunkShape).encode
      (Acorn.CompactTrunk.trunkStateBody state.trunk)
  let badTrunkEnc := trunkBodyEnc ++ List.replicate 32 0
  let restEnc :=
    ((stateMidFormat cfg).pair (Format.option (prevStepFormat cfg))).encode
      ((state.control, state.planner), state.prevStep) ++
      Acorn.CompactTrunk.xoshiroFormat.encode state.controlRng
  let payload := rtuEnc ++ badTrunkEnc ++ restEnc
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
    simp only [restEnc, List.length_append, List.length_replicate, hXLen, Nat.add_assoc]
  have hPayLe : payload.length ≤ (v2EnvelopeSpec cfg).maxPayloadBytes := by
    rw [hPayEq]
    exact (stateFormat_boundedExact cfg).encodedBounded state
  refine ⟨hRaw, decodeState_invalidPayload_of_none cfg payload hPayLe ?_⟩
  have h := hRaw []; rwa [List.append_nil] at h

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
  let badRtuEnc := words.flatMap Acorn.DiagonalRtu.binary32Format.encode
  let tailEnc :=
    (Acorn.CompactTrunk.trunkStateFormat cfg.trunkShape).encode state.trunk ++
      ((stateMidFormat cfg).pair (Format.option (prevStepFormat cfg))).encode
        ((state.control, state.planner), state.prevStep) ++
      Acorn.CompactTrunk.xoshiroFormat.encode state.controlRng
  let payload := badRtuEnc ++ tailEnc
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
      rw [hB, Nat.mul_succ, Nat.add_comm]
  have hBadLe : badRtuEnc.length ≤
      Acorn.DiagonalRtu.linearCheckpointMaxBytes cfg.rtuUnits cfg.obsDim := by
    unfold Acorn.DiagonalRtu.linearCheckpointMaxBytes
    rw [show badRtuEnc.length = 4 * words.length from hWordLen words, hLen]
  have hPayLe : payload.length ≤ (v2EnvelopeSpec cfg).maxPayloadBytes :=
    stateFormat_replace_rtu_bounded cfg state badRtuEnc hBadLe
  refine ⟨hRaw, decodeState_invalidPayload_of_none cfg payload hPayLe ?_⟩
  have h := hRaw []; rwa [List.append_nil] at h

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

private theorem narrowTanh64_ne_zero_of_abs_ge_half (x : Binary64) (hFin : x.Finite)
    (hxAbsQ : (1 / 2 : ℚ) ≤ |numerical64 x|) :
    narrowTanh64 x ≠ narrowTanh64 PortableTrig.zero64 := by
  have hxAbsR : (1 / 2 : ℝ) ≤ |(numerical64 x : ℝ)| := by
    have hCast := Rat.cast_le (K := ℝ).mpr hxAbsQ
    rwa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_abs] at hCast
  obtain ⟨hyFin, hyLo, hyHi, hyErr⟩ :=
    AcornVerif.V2.DiagonalRtu.tanhWide64_finite_bounds_and_error x hFin
  let y := PortableTrig.tanhWide64 x
  have hTanhLo : (3 / 8 : ℝ) ≤ |realTanh (numerical64 x : ℝ)| :=
    AcornVerif.V2.AgentV2SensitivityTrunk.realTanh_abs_ge_three_eighths _ hxAbsR
  have hyAbsR : ((3 / 8 - 3 / 100000000 : ℚ) : ℝ) ≤ |(numerical64 y : ℝ)| := by
    simp only [Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat]
    exact (sub_le_sub_right hTanhLo _).trans
      (sub_le_comm.mp ((abs_sub_abs_le_abs_sub (realTanh (numerical64 x : ℝ))
        (numerical64 y : ℝ)).trans (by rw [abs_sub_comm]; exact hyErr)))
  have hyAbsQ : (3 / 8 : ℚ) - 3 / 100000000 ≤ |numerical64 y| :=
    Rat.cast_le (K := ℝ).mp (by rw [Rat.cast_abs]; exact hyAbsR)
  have hN := AcornVerif.V2.AgentV2SensitivityFloat.narrow_error_of_abs_le y hyFin
    ((abs_le.mpr ⟨hyLo, hyHi⟩).trans (Nat.cast_le.mpr (Nat.le_of_ble_eq_true rfl)))
  have hNR := narrow_roundNearestEven y hyFin hN.1
  have hNLo : (-1 : ℚ) ≤ numerical32 (Conversion.narrow y) := Rat.cast_le (K := ℝ).mp (by
    rw [hNR, Rat.cast_neg, Rat.cast_one,
      ← AcornVerif.V2.AgentV2SensitivityFloat.roundNearestEven_binary32_negOne]
    exact roundNearestEven_mono Format.binary32
      (by have h := Rat.cast_le (K := ℝ).mpr hyLo; rwa [Rat.cast_neg, Rat.cast_one] at h))
  have hNHi : numerical32 (Conversion.narrow y) ≤ 1 := Rat.cast_le (K := ℝ).mp (by
    rw [hNR, Rat.cast_one, ← AcornVerif.V2.RealSwiftTd.roundNearestEven_binary32_one]
    exact roundNearestEven_mono Format.binary32
      (by have h := Rat.cast_le (K := ℝ).mpr hyHi; rwa [Rat.cast_one] at h))
  have hCont := AcornVerif.V2.AgentV2SensitivityFloat.unitSigned_contains_of_bounds
    (Conversion.narrow y) hN.1 hNLo hNHi
  have hnAbs : (3 / 8 : ℚ) - 3 / 100000000 - 1 / 1048576 ≤
      |numerical32 (Conversion.narrow y)| :=
    (sub_le_sub_right hyAbsQ _).trans
      (sub_le_comm.mp ((abs_sub_abs_le_abs_sub (numerical64 y)
        (numerical32 (Conversion.narrow y))).trans (by rw [abs_sub_comm]; exact hN.2)))
  intro hEq
  have hValEq : (narrowTanh64 x).value = Binary32.zero := by
    rw [hEq, AcornVerif.V2.AgentV2SensitivityFloat.narrowTanh64_zero_eq]; rfl
  have hProj : (narrowTanh64 x).value = Conversion.narrow y :=
    unitSigned.saturate_identity (Conversion.narrow y) hCont
  rw [hProj] at hValEq
  rw [hValEq, AcornVerif.V2.RealSwiftTd.binary32_zero_numerical, abs_zero] at hnAbs
  have hPos : (0 : ℚ) < (3 / 8 : ℚ) - 3 / 100000000 - 1 / 1048576 := by decide +kernel
  exact not_lt_of_ge hnAbs hPos

private theorem narrowTanh64_tokenContrib_ne_zero (word : Features.SensorWord) :
    narrowTanh64 (PortableTrig.zero64.add (tokenContribution64 word)) ≠
      narrowTanh64 PortableTrig.zero64 := by
  obtain ⟨hcFin, hcLo, hcHi⟩ :=
    AcornVerif.V2.AgentV2SensitivityFloat.tokenContribution64_bounds word
  have hAdd := AcornVerif.V2.AgentV2SensitivityFloat.b64_add_zero_l _ _
    AcornVerif.V2.AgentV2SensitivityFloat.b64_zero_fin hcFin
    AcornVerif.V2.AgentV2SensitivityFloat.b64_zero_num
    (hcHi.trans (Nat.cast_le.mpr (Nat.le_of_ble_eq_true rfl)))
  exact narrowTanh64_ne_zero_of_abs_ge_half _ hAdd.1 (by rw [hAdd.2]; exact hcLo)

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
  have hAdd := AcornVerif.V2.AgentV2SensitivityFloat.b64_add_zero_l _ _
    AcornVerif.V2.AgentV2SensitivityFloat.b64_zero_fin
    AcornVerif.V2.AgentV2SensitivityFloat.b64_one_fin
    AcornVerif.V2.AgentV2SensitivityFloat.b64_zero_num
    (by
      rw [AcornVerif.V2.AgentV2SensitivityFloat.b64_one_num, abs_one]
      exact Nat.cast_le.mpr (Nat.le_of_ble_eq_true rfl))
  refine narrowTanh64_ne_zero_of_abs_ge_half _ hAdd.1 ?_
  rw [hAdd.2, AcornVerif.V2.AgentV2SensitivityFloat.b64_one_num, abs_one]
  exact (div_le_one zero_lt_two).mpr one_le_two

private theorem narrowTanh64_zero_add_widen_one_ne_zero :
    narrowTanh64 (PortableTrig.zero64.add (Conversion.widen Binary32.one)) ≠
      narrowTanh64 (PortableTrig.zero64.add (Conversion.widen Binary32.zero)) := by
  have h1 : Conversion.widen Binary32.one = PortableTrig.one64 := by decide
  have h0 : PortableTrig.zero64.add (Conversion.widen Binary32.zero) = PortableTrig.zero64 := by
    decide
  rw [h1, h0]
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
    rw [AcornVerif.V2.AgentV2SensitivityFloat.foldl_scalar_allFalse
      cfg.scalarBuckets cfg.scalarBucketsPos]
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
    (a : Fin cfg.maxActions.word.toNat) (hIll : mask.allowed[a]'a.isLt = false) :
    (v2OptionPolicy cfg mask opt z).get a = zeroUnit := by
  let target := v2OptionTargetAction cfg mask opt
  have hLeg : mask.allowed[target]'target.isLt = true := v2OptionTargetAction_legal cfg mask opt
  have hNe : a.val ≠ target.val := by
    intro hEq
    have hFin : a = target := Fin.ext hEq
    have hAllowEq : mask.allowed[a]'a.isLt = mask.allowed[target]'target.isLt := by
      rw [hFin]
    rw [hIll, hLeg] at hAllowEq
    exact Bool.noConfusion hAllowEq
  unfold v2OptionPolicy v2OptionPolicyWithFallback
  change (Vector.ofFn (fun x : Fin cfg.maxActions.word.toNat =>
    if x.val = target.val then oneUnit else zeroUnit))[a.val]'a.isLt = zeroUnit
  rw [Vector.getElem_ofFn, ite_eq_right hNe]

theorem v2OptionPolicy_legal_support (cfg : AgentConfig) (mask : ActionMask cfg.maxActions)
    (opt : Fin cfg.optionCount) (z : LatentVec cfg.latentDim) :
    let target := v2OptionTargetAction cfg mask opt
    mask.allowed[target]'target.isLt = true ∧ (v2OptionPolicy cfg mask opt z).get target = oneUnit ∧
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

theorem v2DefaultActionBonus_eq_none (cfg : AgentConfig)
    (planner : SmdpPlannerState cfg.plannerConfig) (z : LatentVec cfg.latentDim)
    (mask : ActionMask cfg.maxActions) :
    (defaultActionBonusCosted cfg planner z mask).val = none :=
  defaultActionBonus_eq_none cfg planner z mask

theorem v2Choose_actionBonus_and_blend_eq {maxTokens maxScalars signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg) (obs : StructuredObs maxTokens maxScalars)
    (reward : Binary32) (mask : ActionMask cfg.maxActions)
    (signals : Vector Binary32 signalCount) :
    let fwd := (encodeAndForwardCosted cfg state obs).val
    let sarsa := (state.control.predictAllCosted fwd.controlFeats).val
    let plan := (plannerActionValuesCosted cfg state.planner fwd.zLatent).val
    let hook := (defaultActionBonusCosted cfg state.planner fwd.zLatent mask).val
    let blend := (blendActionValuesCosted sarsa plan hook).val
    hook = none ∧
    (∀ a : Fin cfg.maxActions.word.toNat,
      blend.get a = Conversion.narrow
        (half64.mul ((Conversion.widen (sarsa.get a)).add (Conversion.widen (plan.get a))))) ∧
    (step cfg state obs reward mask signals).1 =
      (Acorn.RealSwiftTd.selectMaskedAction blend mask state.control.epsilon
        cfg.sarsaCfg.targetEpsilon state.controlRng.val).1.action :=
  choose_actionBonus_and_blend_eq cfg state obs reward mask signals

theorem v2Choose_step_action_track_invariant {maxTokens maxScalars signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg) (obs : StructuredObs maxTokens maxScalars)
    (reward : Binary32) (mask : ActionMask cfg.maxActions)
    (signals : Vector Binary32 signalCount) (tr : OptionTrack) (hTr : tr.Valid cfg.optionCount)
    (optVals : Vector (LinearHead cfg.latentDim) cfg.optionCount) :
    let state' : State cfg :=
      { state with
        planner := { state.planner with
          track := tr, trackValid := hTr, optionValues := optVals } }
    (step cfg state' obs reward mask signals).1 =
      (step cfg state obs reward mask signals).1 :=
  choose_step_action_track_invariant cfg state obs reward mask signals tr hTr optVals

theorem v2WireStep_coldStart_optionValues_no_oddStep_hijack (w : WireInterface)
    (hAct6 : 6 ≤ w.iface.maxActions.word.toNat) (seed : UInt64)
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
    let sIdlePos : WireState w :=
      { s2Pos with planner := { s2Pos.planner with track := .idle, trackValid := trivial } }
    let sIdleNeg : WireState w :=
      { s2Neg with planner := { s2Neg.planner with track := .idle, trackValid := trivial } }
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
    (v2WireFactory.step w s2Pos pQuery).1 = (v2WireFactory.step w s2Neg pQuery).1 ∧
    (v2WireFactory.step w s2Pos pQuery).1 = (v2WireFactory.step w sIdlePos pQuery).1 ∧
    (v2WireFactory.step w s2Neg pQuery).1 = (v2WireFactory.step w sIdleNeg pQuery).1 :=
  coldStart_optionValues_no_oddStep_hijack w hAct6 seed reward signals

theorem v2WireStep_coldStart_sixAction_no_hijack_witness (reward : Binary32) :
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
    let sIdlePos : WireState sixActionWireInterface :=
      { s2Pos with planner := { s2Pos.planner with track := .idle, trackValid := trivial } }
    let sIdleNeg : WireState sixActionWireInterface :=
      { s2Neg with planner := { s2Neg.planner with track := .idle, trackValid := trivial } }
    (v2WireFactory.step sixActionWireInterface s2Pos pQuery).1 =
      (v2WireFactory.step sixActionWireInterface s2Neg pQuery).1 ∧
    (v2WireFactory.step sixActionWireInterface s2Pos pQuery).1 =
      (v2WireFactory.step sixActionWireInterface sIdlePos pQuery).1 ∧
    (v2WireFactory.step sixActionWireInterface s2Neg pQuery).1 =
      (v2WireFactory.step sixActionWireInterface sIdleNeg pQuery).1 :=
  coldStart_sixAction_no_hijack_witness reward

private def v2InitialNuLogTarget (k : Nat) : ℚ :=
  match k with
  | 0 => 3 / 2
  | 1 => 1
  | 2 => 1 / 2
  | 3 => 1 / 4
  | 4 => -(1 / 2)
  | 5 => -1
  | 6 => -(3 / 2)
  | _ => -(5 / 2)

private theorem v2InitialNuLog_facts :
    (∀ k : Fin 8, numerical32 (v2InitialNuLog k.val).value = v2InitialNuLogTarget k.val) ∧
    (∀ k : Fin 8, v2InitialNuLogTarget k.val ≠ 0) ∧
    (∀ k1 k2 : Fin 8, k1.val < k2.val →
      v2InitialNuLogTarget k2.val < v2InitialNuLogTarget k1.val) := by
  decide +kernel

private theorem v2InitialNuLog_num_eq (u : Fin 8) :
    numerical32 (v2InitialNuLog u.val).value =
      match u.val with
      | 0 => 3 / 2
      | 1 => 1
      | 2 => 1 / 2
      | 3 => 1 / 4
      | 4 => -(1 / 2)
      | 5 => -1
      | 6 => -(3 / 2)
      | _ => -(5 / 2) :=
  v2InitialNuLog_facts.1 u

private theorem v2InitialNuLog_ne_zero (u : Fin 8) :
    numerical32 (v2InitialNuLog u.val).value ≠ 0 := by
  rw [v2InitialNuLog_facts.1 u]
  exact v2InitialNuLog_facts.2.1 u

private theorem v2InitialNuLog_strictAnti (u1 u2 : Fin 8) (hLt : u1.val < u2.val) :
    numerical32 (v2InitialNuLog u2.val).value <
      numerical32 (v2InitialNuLog u1.val).value := by
  rw [v2InitialNuLog_facts.1 u1, v2InitialNuLog_facts.1 u2]
  exact v2InitialNuLog_facts.2.2 u1 u2 hLt

theorem v2InitialRtu_multiTimescale (cfg : AgentConfig) (seed : UInt64)
    (h8 : cfg.rtuUnits = 8) :
    (∀ u : Fin cfg.rtuUnits,
      (State.initial cfg seed).rtuParams.nuLog.get u = v2InitialNuLog u.val) ∧
    (∀ u : Fin cfg.rtuUnits,
      numerical32 ((State.initial cfg seed).rtuParams.nuLog.get u).value ≠ 0) ∧
    (∀ u1 u2 : Fin cfg.rtuUnits, u1.val < u2.val →
      numerical32 ((State.initial cfg seed).rtuParams.nuLog.get u2).value <
        numerical32 ((State.initial cfg seed).rtuParams.nuLog.get u1).value) ∧
    numerical32 ((State.initial cfg seed).rtuParams.nuLog.get ⟨0, by omega⟩).value = 3 / 2 ∧
    numerical32 ((State.initial cfg seed).rtuParams.nuLog.get ⟨7, by omega⟩).value = -(5 / 2) := by
  have hGet := State.initial_rtuParams_nuLog cfg seed
  refine ⟨hGet, fun u => ?_, fun u1 u2 hLt => ?_, ?_, ?_⟩
  · rw [hGet u]; exact v2InitialNuLog_ne_zero ⟨u.val, by omega⟩
  · rw [hGet u1, hGet u2]
    exact v2InitialNuLog_strictAnti ⟨u1.val, by omega⟩ ⟨u2.val, by omega⟩ hLt
  · rw [hGet ⟨0, by omega⟩]; exact v2InitialNuLog_num_eq ⟨0, by decide⟩
  · rw [hGet ⟨7, by omega⟩]; exact v2InitialNuLog_num_eq ⟨7, by decide⟩

private theorem defaultControl_eta_eq :
    Acorn.RealSwiftTd.defaultControlConfig.eta = ⟨Acorn.Constants.eta01Bits⟩ := by
  dsimp only [Acorn.RealSwiftTd.defaultControlConfig]

private theorem defaultControl_betaMax_eq :
    Acorn.RealSwiftTd.defaultControlConfig.betaRange.upper =
      Portable.ln Acorn.RealSwiftTd.defaultControlConfig.eta := by
  dsimp only [Acorn.RealSwiftTd.defaultControlConfig]

private theorem q_le_r_core {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) :=
  (Rat.cast_le (K := ℝ)).mpr h

private theorem r_zpow2_core (k : Int) : (((2 : ℚ) ^ k : ℚ) : ℝ) = (2 : ℝ) ^ k :=
  (Rat.cast_zpow (2 : ℚ) k).trans (congrArg (· ^ k) (Rat.cast_ofNat (α := ℝ) 2))

private theorem core_capAlpha_rat_facts :
    numerical32 (⟨Acorn.Constants.eta01Bits⟩ : Binary32) = 13421773 / 134217728 ∧
    (0 : ℚ) < 13421773 / 134217728 ∧
    (2 : ℚ) ^ (-4 : Int) ≤ 13421773 / 134217728 ∧
    (13421773 / 134217728 : ℚ) ≤ (2 : ℚ) ^ (-3 : Int) ∧
    (1 / 2 : ℚ) ≤ 6931471805 / 10000000000 ∧
    (6931471806 / 10000000000 : ℚ) ≤ 1 ∧
    (2 : ℚ) ^ (2 : Int) = 4 ∧
    (1 / 2 : ℚ) + (2 : ℚ) ^ (-15 : Int) ≤ 1 ∧
    (2 : ℚ) ^ (-21 : Int) ≤ 3 / 2 ∧
    (2 : ℚ) ^ (-21 : Int) ≤ 1 / 2 ∧
    (2 : ℚ) ^ (-3 : Int) * (2 * (2 : ℚ) ^ (-21 : Int)) ≤ (2 : ℚ) ^ (-23 : Int) ∧
    (2 : ℚ) ^ (-3 : Int) + (2 : ℚ) ^ (-23 : Int) ≤ (2 : ℚ) ^ (-2 : Int) ∧
    (2 : ℚ) ^ (-25 : Int) + (2 : ℚ) ^ (-23 : Int) ≤ 1 / 1000000 ∧
    |(13421773 / 134217728 : ℚ)| ≤ 1 / 8 ∧
    (1 / 1000000 : ℚ) + 1 / 8 ≤ 1 ∧
    (1 : ℚ) ≤ 8 ∧
    |(1 : ℚ)| ≤ 8 := by
  decide +kernel

private theorem defaultControl_capAlpha_spec :
    let e : Binary32 := ⟨Acorn.Constants.eta01Bits⟩
    let capAlpha := Portable.exp (Portable.ln e)
    capAlpha.Finite ∧
    ((Conversion.widen capAlpha).mul
      ((Conversion.widen Binary32.one).mul (Conversion.widen Binary32.one))).Finite ∧
    numerical64 ((Conversion.widen capAlpha).mul
      ((Conversion.widen Binary32.one).mul (Conversion.widen Binary32.one))) =
      numerical32 capAlpha ∧
    |numerical32 capAlpha - numerical32 e| ≤ 1 / 1000000 := by
  intro e capAlpha
  obtain ⟨heVal, hQPos, hQLo, hQHi, hQL2Lo, hQL2Hi, hQ4, hQC15, hQ21_32, hQ21_12,
    hQMul23, hQAdd2, hQTot, hQEAbs, hQCap1, hQ1Le8, hQAbs1Le8⟩ := core_capAlpha_rat_facts
  have heF : e.Finite := by decide
  have hePos : (0 : ℚ) < numerical32 e := by rw [heVal]; exact hQPos
  have hLn := AcornVerif.PortableLnError.ln_error e heF hePos
  have hL2 := AcornVerif.PortableExpError.log2_bounds
  have heLoR : (2 : ℝ) ^ (-4 : Int) ≤ (numerical32 e : ℝ) := by
    rw [heVal, ← r_zpow2_core (-4)]; exact q_le_r_core hQLo
  have heHiR : (numerical32 e : ℝ) ≤ (2 : ℝ) ^ (-3 : Int) := by
    rw [heVal, ← r_zpow2_core (-3)]; exact q_le_r_core hQHi
  have hLogLo : -4 * Real.log 2 ≤ Real.log (numerical32 e : ℝ) := by
    have h := Real.log_le_log (zpow_pos zero_lt_two (-4)) heLoR
    rwa [Real.log_zpow, Int.cast_neg, Int.cast_ofNat] at h
  have hLogHi : Real.log (numerical32 e : ℝ) ≤ -3 * Real.log 2 := by
    have h := Real.log_le_log (Rat.cast_pos.mpr hePos) heHiR
    rwa [Real.log_zpow, Int.cast_neg, Int.cast_ofNat] at h
  have hLog2Lo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := q_le_r_core hQL2Lo
    rw [Rat.cast_div, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_ofNat,
      Rat.cast_ofNat] at h
    exact h.trans hL2.1.le
  have hLog2Hi : Real.log 2 ≤ 1 := by
    have h := q_le_r_core hQL2Hi
    rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat, Rat.cast_one] at h
    exact hL2.2.le.trans h
  have hLogAbs : |Real.log (numerical32 e : ℝ)| ≤ (2 : ℝ) ^ (2 : Int) := by
    have h4 : (2 : ℝ) ^ (2 : Int) = 4 := by rw [← r_zpow2_core 2, hQ4, Rat.cast_ofNat]
    rw [abs_le, h4]
    exact ⟨by
        have hM := mul_le_mul_of_nonpos_left hLog2Hi (neg_nonpos.mpr (Nat.cast_nonneg 4))
        rw [mul_one] at hM; exact hM.trans hLogLo,
      hLogHi.trans ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg 3))
        ((div_nonneg zero_le_one zero_le_two).trans hLog2Lo)).trans (Nat.cast_nonneg 4))⟩
  have hUlpLog : ulp Format.binary32 (Real.log (numerical32 e : ℝ)) ≤ (2 : ℝ) ^ (-21 : Int) := by
    have h1 := ulp_mono Format.binary32 (abs_nonneg _) hLogAbs
    rw [ulp_abs, ulp_zpow] at h1
    have hT : Format.binary32.targetExponent ((2 : Int) + 1) = (-21 : Int) := by decide
    rwa [hT] at h1
  have hC15 : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) ≤ 1 := by
    have h := q_le_r_core hQC15
    rwa [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, r_zpow2_core] at h
  have hLnErr : |(numerical32 (Portable.ln e) : ℝ) - Real.log (numerical32 e : ℝ)| ≤
      (2 : ℝ) ^ (-21 : Int) :=
    hLn.2.1.trans ((mul_le_mul_of_nonneg_right hC15
      (ulp_pos Format.binary32 _).le).trans (by rw [one_mul]; exact hUlpLog))
  have hLnNonpos : numerical32 (Portable.ln e) ≤ 0 := by
    apply Rat.cast_le (K := ℝ).mp
    rw [Rat.cast_zero]
    have h1 := sub_le_iff_le_add'.mp (abs_le.mp hLnErr).2
    have h3 : Real.log (numerical32 e : ℝ) ≤ -(3 / 2 : ℝ) := by
      have hM : (-3 : ℝ) * Real.log 2 ≤ (-3 : ℝ) * (1 / 2) :=
        mul_le_mul_of_nonpos_left hLog2Lo (neg_nonpos.mpr (show (0 : ℝ) ≤ 3 from Nat.cast_nonneg 3))
      rw [neg_mul 3 (1 / 2), mul_one_div] at hM; exact hLogHi.trans hM
    have h21 : (2 : ℝ) ^ (-21 : Int) ≤ 3 / 2 := by
      have h := q_le_r_core hQ21_32
      rwa [r_zpow2_core, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at h
    exact h1.trans ((add_le_add h3 h21).trans (le_of_eq (neg_add_cancel (3 / 2 : ℝ))))
  have hExp := AcornVerif.PortableExpError.exp_admitted_error (Portable.ln e) hLn.1 hLnNonpos
  set δ : ℝ := (numerical32 (Portable.ln e) : ℝ) - Real.log (numerical32 e : ℝ)
  have hδAbs : |δ| ≤ (2 : ℝ) ^ (-21 : Int) := hLnErr
  have hExpSplit : Real.exp (numerical32 (Portable.ln e) : ℝ) =
      (numerical32 e : ℝ) * Real.exp δ := by
    rw [← add_sub_cancel (Real.log (numerical32 e : ℝ)) (numerical32 (Portable.ln e) : ℝ),
      Real.exp_add, Real.exp_log (Rat.cast_pos.mpr hePos)]
  have hExpδ : |Real.exp δ - 1| ≤ 2 * |δ| := by
    have hδHalf : |δ| ≤ 1 / 2 := by
      have h := q_le_r_core hQ21_12
      rw [r_zpow2_core, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
      exact hδAbs.trans h
    refine abs_le.mpr ⟨(neg_le_neg (le_mul_of_one_le_left (abs_nonneg δ) one_le_two)).trans
        ((neg_abs_le δ).trans (le_sub_iff_add_le.mpr (Real.add_one_le_exp δ))), ?_⟩
    have h1mPos : 0 < 1 - δ :=
      sub_pos.mpr (lt_of_le_of_lt ((le_abs_self δ).trans hδHalf) one_half_lt_one)
    have hInv : Real.exp δ ≤ (1 - δ)⁻¹ := by
      rw [show Real.exp δ = (Real.exp (-δ))⁻¹ by rw [Real.exp_neg, inv_inv]]
      exact (inv_le_inv₀ (Real.exp_pos (-δ)) h1mPos).mpr
        (by rw [sub_eq_add_neg, add_comm]; exact Real.add_one_le_exp (-δ))
    have hProd : 1 ≤ (1 - δ) * (1 + 2 * |δ|) := by
      have hStep1 := mul_le_mul_of_nonneg_right (sub_le_sub_left (le_abs_self δ) 1)
        (add_nonneg zero_le_one (mul_nonneg zero_le_two (abs_nonneg δ)))
      have hEq : (1 - |δ|) * (1 + 2 * |δ|) = 1 + |δ| * (1 - 2 * |δ|) := by
        rw [sub_mul, one_mul, mul_add, mul_one, mul_sub, mul_one, ← sub_sub, add_sub_assoc,
          two_mul |δ|, add_sub_cancel_right, add_sub_assoc]
      have h2Le1 : 2 * |δ| ≤ 1 := by
        have h := mul_le_mul_of_nonneg_left hδHalf zero_le_two
        rwa [mul_one_div_cancel two_ne_zero] at h
      exact (le_add_of_nonneg_right (mul_nonneg (abs_nonneg δ) (sub_nonneg.mpr h2Le1))).trans
        (hEq ▸ hStep1)
    exact sub_le_iff_le_add'.mpr (hInv.trans ((inv_le_iff_one_le_mul₀' h1mPos).mpr hProd))
  have hExpRealDiff : |Real.exp (numerical32 (Portable.ln e) : ℝ) - (numerical32 e : ℝ)| ≤
      (2 : ℝ) ^ (-23 : Int) := by
    rw [hExpSplit, show (numerical32 e : ℝ) * Real.exp δ - (numerical32 e : ℝ) =
      (numerical32 e : ℝ) * (Real.exp δ - 1) by rw [mul_sub, mul_one],
      abs_mul, abs_of_pos (Rat.cast_pos.mpr hePos)]
    have h1 := mul_le_mul heHiR (hExpδ.trans (mul_le_mul_of_nonneg_left hδAbs zero_le_two))
      (abs_nonneg _) (zpow_nonneg zero_le_two _)
    have hC : (2 : ℝ) ^ (-3 : Int) * (2 * (2 : ℝ) ^ (-21 : Int)) ≤ (2 : ℝ) ^ (-23 : Int) := by
      have h := q_le_r_core hQMul23
      rwa [Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat,
        r_zpow2_core, r_zpow2_core, r_zpow2_core] at h
    exact h1.trans hC
  have hExpAbs : |Real.exp (numerical32 (Portable.ln e) : ℝ)| ≤ (2 : ℝ) ^ (-2 : Int) := by
    rw [abs_of_pos (Real.exp_pos _)]
    have hP2 : (2 : ℝ) ^ (-3 : Int) + (2 : ℝ) ^ (-23 : Int) ≤ (2 : ℝ) ^ (-2 : Int) := by
      have h := q_le_r_core hQAdd2
      rwa [Rat.cast_add, r_zpow2_core, r_zpow2_core, r_zpow2_core] at h
    exact (sub_le_iff_le_add'.mp (abs_le.mp hExpRealDiff).2).trans
      ((add_le_add heHiR le_rfl).trans hP2)
  have hUlpExp : ulp Format.binary32 (Real.exp (numerical32 (Portable.ln e) : ℝ)) ≤
      (2 : ℝ) ^ (-25 : Int) := by
    have h1 := ulp_mono Format.binary32 (abs_nonneg _) hExpAbs
    rw [ulp_abs, ulp_zpow] at h1
    have hT : Format.binary32.targetExponent ((-2 : Int) + 1) = (-25 : Int) := by decide
    rwa [hT] at h1
  have hExpErr : |(numerical32 capAlpha : ℝ) - Real.exp (numerical32 (Portable.ln e) : ℝ)| ≤
      (2 : ℝ) ^ (-25 : Int) :=
    hExp.2.1.trans ((mul_le_mul_of_nonneg_right hC15
      (ulp_pos Format.binary32 _).le).trans (by rw [one_mul]; exact hUlpExp))
  have hTot : |numerical32 capAlpha - numerical32 e| ≤ 1 / 1000000 := by
    apply Rat.cast_le (K := ℝ).mp
    rw [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    have hTri := abs_add_le
      ((numerical32 capAlpha : ℝ) - Real.exp (numerical32 (Portable.ln e) : ℝ))
      (Real.exp (numerical32 (Portable.ln e) : ℝ) - (numerical32 e : ℝ))
    rw [sub_add_sub_cancel] at hTri
    have hC : (2 : ℝ) ^ (-25 : Int) + (2 : ℝ) ^ (-23 : Int) ≤ 1 / 1000000 := by
      have h := q_le_r_core hQTot
      rwa [Rat.cast_add, r_zpow2_core, r_zpow2_core,
        Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
    exact hTri.trans ((add_le_add hExpErr hExpRealDiff).trans hC)
  have hOneMul : (Conversion.widen Binary32.one).mul (Conversion.widen Binary32.one) =
      Conversion.widen Binary32.one := by decide
  have hOneF : (Conversion.widen Binary32.one).Finite := by decide
  have hOneN : numerical64 (Conversion.widen Binary32.one) = 1 := by
    rw [numerical_widen_exact Binary32.one AcornVerif.V2.RealSwiftTd.binary32_one_finite,
      AcornVerif.V2.RealSwiftTd.binary32_one_numerical]
  have hCapW := Conversion.widen_finite capAlpha hExp.1
  have hCapWN := numerical_widen_exact capAlpha hExp.1
  have hCapAbs : |numerical32 capAlpha| ≤ 1 := by
    have hEAbs : |numerical32 e| ≤ 1 / 8 := by rw [heVal]; exact hQEAbs
    have hTri := abs_add_le (numerical32 capAlpha - numerical32 e) (numerical32 e)
    rw [sub_add_cancel] at hTri
    exact hTri.trans ((add_le_add hTot hEAbs).trans hQCap1)
  have hMulF : ((Conversion.widen capAlpha).mul (Conversion.widen Binary32.one)).Finite :=
    (AcornVerif.V2.AgentV2SensitivityColdFloat.b64_mul_err_8
      (Conversion.widen capAlpha) (Conversion.widen Binary32.one) hCapW hOneF
      (by rw [hCapWN]; exact hCapAbs.trans hQ1Le8)
      (by rw [hOneN]; exact hQAbs1Le8)).1
  have hMulN : numerical64 ((Conversion.widen capAlpha).mul (Conversion.widen Binary32.one)) =
      numerical32 capAlpha := by
    apply Rat.cast_injective (α := ℝ)
    rw [binary64_mul_roundNearestEven _ _ hCapW hOneF hMulF, hCapWN, hOneN,
      Rat.cast_one, mul_one, ← hCapWN, roundNearestEven_exact64 _ hCapW, hCapWN]
  rw [hOneMul]
  exact ⟨hExp.1, hMulF, hMulN, hTot⟩

theorem v2Control_betaMax_eq_ln_eta {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (hSarsa : cfg.sarsaCfg = Acorn.RealSwiftTd.defaultSarsaConfig)
    (state : State cfg) (obs : StructuredObs maxTokens maxScalars) :
    let td := cfg.sarsaCfg.td
    let biasIdx : Fin cfg.controlDim := ⟨cfg.latentDim, by unfold AgentConfig.controlDim; omega⟩
    let feats := (encodeAndForwardCosted cfg state obs).val.controlFeats
    let fBias := Conversion.widen (feats.get biasIdx)
    let capAlpha := Portable.exp td.betaRange.upper
    td.eta = ⟨Acorn.Constants.eta01Bits⟩ ∧
    td.betaRange.upper = Portable.ln td.eta ∧
    feats.get biasIdx = Binary32.one ∧
    ((Conversion.widen capAlpha).mul (fBias.mul fBias)).Finite ∧
    numerical64 ((Conversion.widen capAlpha).mul (fBias.mul fBias)) = numerical32 capAlpha ∧
    |numerical32 capAlpha - numerical32 td.eta| ≤ 1 / 1000000 := by
  intro td biasIdx feats fBias capAlpha
  have hTd : td = Acorn.RealSwiftTd.defaultControlConfig := by
    dsimp only [td]; rw [hSarsa]; dsimp only [Acorn.RealSwiftTd.defaultSarsaConfig]
  have hBias : feats.get biasIdx = Binary32.one := by
    dsimp only [feats, biasIdx]
    rw [encodeAndForward_controlFeats_eq]
    exact buildControlFeatures_bias_one cfg _
  have hEta : td.eta = ⟨Acorn.Constants.eta01Bits⟩ := hTd ▸ defaultControl_eta_eq
  have hBeta : td.betaRange.upper = Portable.ln td.eta := hTd ▸ defaultControl_betaMax_eq
  have hSpec := defaultControl_capAlpha_spec
  dsimp only at hSpec
  have hCapEq : capAlpha = Portable.exp (Portable.ln ⟨Acorn.Constants.eta01Bits⟩) := by
    dsimp only [capAlpha]; rw [hBeta, hEta]
  refine ⟨hEta, hBeta, hBias, ?_, ?_, ?_⟩
  · dsimp only [fBias]; rw [hBias, hCapEq]; exact hSpec.2.1
  · dsimp only [fBias]; rw [hBias, hCapEq]; exact hSpec.2.2.1
  · rw [hCapEq, hEta]; exact hSpec.2.2.2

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
    mask.allowed[a]'a.isLt = false → (v2OptionPolicy cfg mask opt z).get a = zeroUnit) ∧
  (∀ {maxTokens maxScalars signalCount : Nat} (cfg : AgentConfig) (state : State cfg)
      (obs : StructuredObs maxTokens maxScalars) (reward : Binary32)
      (mask : ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount),
    let fwd := (encodeAndForwardCosted cfg state obs).val
    let sarsa := (state.control.predictAllCosted fwd.controlFeats).val
    let plan := (plannerActionValuesCosted cfg state.planner fwd.zLatent).val
    let hook := (defaultActionBonusCosted cfg state.planner fwd.zLatent mask).val
    let blend := (blendActionValuesCosted sarsa plan hook).val
    hook = none ∧
    (∀ a : Fin cfg.maxActions.word.toNat,
      blend.get a = Conversion.narrow
        (half64.mul ((Conversion.widen (sarsa.get a)).add (Conversion.widen (plan.get a))))) ∧
    (step cfg state obs reward mask signals).1 =
      (Acorn.RealSwiftTd.selectMaskedAction blend mask state.control.epsilon
        cfg.sarsaCfg.targetEpsilon state.controlRng.val).1.action) ∧
  (∀ {maxTokens maxScalars signalCount : Nat} (cfg : AgentConfig) (state : State cfg)
      (obs : StructuredObs maxTokens maxScalars) (reward : Binary32)
      (mask : ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount)
      (tr : OptionTrack) (hTr : tr.Valid cfg.optionCount)
      (optVals : Vector (LinearHead cfg.latentDim) cfg.optionCount),
    let state' : State cfg :=
      { state with
        planner := { state.planner with
          track := tr, trackValid := hTr, optionValues := optVals } }
    (step cfg state' obs reward mask signals).1 =
      (step cfg state obs reward mask signals).1) ∧
  (∀ (w : WireInterface) (hAct6 : 6 ≤ w.iface.maxActions.word.toNat) (seed : UInt64)
      (reward : Binary32) (signals : Vector Binary32 w.iface.signalCount),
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
    let sIdlePos : WireState w :=
      { s2Pos with planner := { s2Pos.planner with track := .idle, trackValid := trivial } }
    let sIdleNeg : WireState w :=
      { s2Neg with planner := { s2Neg.planner with track := .idle, trackValid := trivial } }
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
    (v2WireFactory.step w s2Pos pQuery).1 = (v2WireFactory.step w s2Neg pQuery).1 ∧
    (v2WireFactory.step w s2Pos pQuery).1 = (v2WireFactory.step w sIdlePos pQuery).1 ∧
    (v2WireFactory.step w s2Neg pQuery).1 = (v2WireFactory.step w sIdleNeg pQuery).1) ∧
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
    let sIdlePos : WireState sixActionWireInterface :=
      { s2Pos with planner := { s2Pos.planner with track := .idle, trackValid := trivial } }
    let sIdleNeg : WireState sixActionWireInterface :=
      { s2Neg with planner := { s2Neg.planner with track := .idle, trackValid := trivial } }
    (v2WireFactory.step sixActionWireInterface s2Pos pQuery).1 =
      (v2WireFactory.step sixActionWireInterface s2Neg pQuery).1 ∧
    (v2WireFactory.step sixActionWireInterface s2Pos pQuery).1 =
      (v2WireFactory.step sixActionWireInterface sIdlePos pQuery).1 ∧
    (v2WireFactory.step sixActionWireInterface s2Neg pQuery).1 =
      (v2WireFactory.step sixActionWireInterface sIdleNeg pQuery).1) ∧
  (∀ (cfg : AgentConfig) (seed : UInt64) (h8 : cfg.rtuUnits = 8),
    (∀ u : Fin cfg.rtuUnits,
      (State.initial cfg seed).rtuParams.nuLog.get u = v2InitialNuLog u.val) ∧
    (∀ u : Fin cfg.rtuUnits,
      numerical32 ((State.initial cfg seed).rtuParams.nuLog.get u).value ≠ 0) ∧
    (∀ u1 u2 : Fin cfg.rtuUnits, u1.val < u2.val →
      numerical32 ((State.initial cfg seed).rtuParams.nuLog.get u2).value <
        numerical32 ((State.initial cfg seed).rtuParams.nuLog.get u1).value) ∧
    numerical32 ((State.initial cfg seed).rtuParams.nuLog.get ⟨0, by omega⟩).value = 3 / 2 ∧
    numerical32 ((State.initial cfg seed).rtuParams.nuLog.get ⟨7, by omega⟩).value = -(5 / 2)) ∧
  (∀ {maxTokens maxScalars : Nat} (cfg : AgentConfig),
    cfg.sarsaCfg = Acorn.RealSwiftTd.defaultSarsaConfig →
    ∀ (state : State cfg) (obs : StructuredObs maxTokens maxScalars),
    let td := cfg.sarsaCfg.td
    let biasIdx : Fin cfg.controlDim := ⟨cfg.latentDim, by unfold AgentConfig.controlDim; omega⟩
    let feats := (encodeAndForwardCosted cfg state obs).val.controlFeats
    let fBias := Conversion.widen (feats.get biasIdx)
    let capAlpha := Portable.exp td.betaRange.upper
    td.eta = ⟨Acorn.Constants.eta01Bits⟩ ∧
    td.betaRange.upper = Portable.ln td.eta ∧
    feats.get biasIdx = Binary32.one ∧
    ((Conversion.widen capAlpha).mul (fBias.mul fBias)).Finite ∧
    numerical64 ((Conversion.widen capAlpha).mul (fBias.mul fBias)) = numerical32 capAlpha ∧
    |numerical32 capAlpha - numerical32 td.eta| ≤ 1 / 1000000)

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
   fun cfg state obs reward mask signals tr hTr optVals =>
     v2Choose_step_action_track_invariant cfg state obs reward mask signals tr hTr optVals,
   v2WireStep_coldStart_optionValues_no_oddStep_hijack,
   v2WireStep_coldStart_sixAction_no_hijack_witness,
   v2InitialRtu_multiTimescale,
   fun cfg hSarsa state obs => v2Control_betaMax_eq_ln_eta cfg hSarsa state obs⟩

end AcornVerif.V2.AgentV2Core
