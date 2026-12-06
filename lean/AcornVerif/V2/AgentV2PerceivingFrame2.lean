module

public import AcornVerif.V2.AgentV2Core
public import AcornVerif.V2.AgentV2PerceivingFrame2Rep
public import AcornVerif.V2.AgentV2PerceivingFrame2Dot
public import AcornVerif.V2.AgentV2PerceivingFrame2Sarsa
public import AcornVerif.V2.AgentV2PerceivingFrame2Plan
public import AcornVerif.V2.AgentV2PerceivingFrame2Worlds

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2

open Acorn Acorn.Features Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.RealSwiftTd Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner
open Acorn.V2.SmdpOptionPlanner Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.Targets.TrackBRung
open AcornVerif.V2.RealSwiftTd
open AcornVerif.V2.AgentV2Core AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.AgentV2Frame2Float
open AcornVerif.V2.AgentV2SensitivityFloat
open AcornVerif.V2.AgentV2Sensitivity (encodeAndForward_zeroLatent_of_emptyObs)
open AcornVerif.V2.AgentV2PerceivingFrame2Rep AcornVerif.V2.AgentV2PerceivingFrame2Dot
open AcornVerif.V2.AgentV2PerceivingFrame2SarsaSlots AcornVerif.V2.AgentV2PerceivingFrame2Sarsa
open AcornVerif.V2.AgentV2PerceivingFrame2PlanAux AcornVerif.V2.AgentV2PerceivingFrame2PlanPrefix
open AcornVerif.V2.AgentV2PerceivingFrame2PlanPrefix2 AcornVerif.V2.AgentV2PerceivingFrame2PlanNoCue
open AcornVerif.V2.AgentV2PerceivingFrame2Plan AcornVerif.V2.AgentV2PerceivingFrame2Select
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.Intent.Decisions AcornVerif.Intent.Frame2.Linkage
open AcornVerif.Intent.Frame2Implementation

theorem encodeAndForward_nextRtuState_eq_of_fields {maxTokens maxScalars : Nat}
    (cfg : AgentConfig) (s1 s2 : State cfg) (obs : StructuredObs maxTokens maxScalars)
    (hRP : s1.rtuParams = s2.rtuParams) (hRS : s1.rtuState = s2.rtuState) :
    (encodeAndForwardCosted cfg s1 obs).val.nextRtuState =
      (encodeAndForwardCosted cfg s2 obs).val.nextRtuState := by
  rw [encodeAndForward_nextRtuState_eq, encodeAndForward_nextRtuState_eq,
    encodeAndRtu_nextRtuState_eq, encodeAndRtu_nextRtuState_eq, hRP, hRS]

theorem encodeAndForward_zLatent_eq_of_fields {maxTokens maxScalars : Nat}
    (cfg : AgentConfig) (s1 s2 : State cfg) (obs : StructuredObs maxTokens maxScalars)
    (hRP : s1.rtuParams = s2.rtuParams) (hRS : s1.rtuState = s2.rtuState)
    (hWI : s1.trunk.wIn = s2.trunk.wIn) (hWO : s1.trunk.wOut = s2.trunk.wOut)
    (hBH : s1.trunk.bHidden = s2.trunk.bHidden) (hBO : s1.trunk.bOut = s2.trunk.bOut) :
    (encodeAndForwardCosted cfg s1 obs).val.zLatent =
      (encodeAndForwardCosted cfg s2 obs).val.zLatent := by
  have hRtuFeats : (encodeAndRtuCosted cfg s1 obs).val.1 =
      (encodeAndRtuCosted cfg s2 obs).val.1 := by
    apply Vector.ext; intro i hi
    change ((encodeAndRtuCosted cfg s1 obs).val.1).get ⟨i, hi⟩ =
      ((encodeAndRtuCosted cfg s2 obs).val.1).get ⟨i, hi⟩
    rw [encodeAndRtu_feats_get, encodeAndRtu_feats_get, hRP, hRS]
  apply Vector.ext; intro k hk
  change (encodeAndForwardCosted cfg s1 obs).val.zLatent.get ⟨k, hk⟩ =
    (encodeAndForwardCosted cfg s2 obs).val.zLatent.get ⟨k, hk⟩
  rw [encodeAndForward_zLatent_get, encodeAndForward_zLatent_get, hRtuFeats]
  unfold Acorn.CompactTrunk.forwardWithCache
  rw [hWI, hWO, hBH, hBO]

theorem zeroBiasFeatures_featsZeroLatent : FeatsZeroLatent (zeroBiasFeatures probeCfg) :=
  ⟨fun j => by
    have h0 := zeroBiasFeatures_latent_zero probeCfg j
    refine ⟨h0.symm ▸ (by decide : Binary32.zero.Finite), ?_⟩
    change numerical32
      ((zeroBiasFeatures probeCfg).get ⟨j.val, by change j.val < 17; omega⟩) = 0
    rw [h0]; exact binary32_zero_numerical,
   zeroBiasFeatures_bias_one probeCfg⟩

theorem encodeAndForward_controlFeats_bounded {maxTokens maxScalars : Nat}
    (s : State probeCfg) (obs : StructuredObs maxTokens maxScalars) :
    FeatsBounded (encodeAndForwardCosted probeCfg s obs).val.controlFeats := by
  rw [encodeAndForward_controlFeats_eq]
  have hB := buildControlFeatures_bounded probeCfg rfl
    (encodeAndForwardCosted probeCfg s obs).val.zLatent
  have hEq : (Vector.ofFn fun i : Fin 17 =>
      (buildControlFeatures probeCfg (encodeAndForwardCosted probeCfg s obs).val.zLatent).get
        ⟨i.val, by change i.val < 17; omega⟩) =
      buildControlFeatures probeCfg (encodeAndForwardCosted probeCfg s obs).val.zLatent := by
    apply Vector.ext; intro i hi
    simp only [Vector.getElem_ofFn]; rfl
  rwa [hEq] at hB

theorem sarsa_step_eps_eq {cfg : RealSwiftSarsaConfig} {d : Nat} {maxA : Word.Count}
    (s : RealSwiftSarsaState cfg d maxA) (inp : ControlStepInput d maxA) :
    (s.step inp).1.epsilon = s.epsilon := by
  simp only [RealSwiftSarsaState.step, RealSwiftSarsaState.stepCosted,
    CostedWith.bind_val, CostedWith.op_val]

theorem probeCfg_trunk_decZero :
    (Conversion.widen probeCfg.trunkCfg.traceDecay.value).mul
      (Conversion.widen Acorn.CompactTrunk.zeroWeight.value) = PortableTrig.zero64 := by
  decide

theorem updateTrunkAndRtu_preserves_probeCfg (seed : UInt64) (maxAge : Nat) (hAge : maxAge ≤ 90)
    (state : State probeCfg) (prev : PrevStep probeCfg) (tdError : Binary32)
    (hRP : state.rtuParams = (State.initial probeCfg seed).rtuParams)
    (hTrunkInv : TrunkWeightsAndZeroTraces (State.initial probeCfg seed).trunk state.trunk maxAge)
    (hW : ∀ k : Fin 16,
      let w := ((state.control.heads.get prev.action).slots.get
        ⟨k.val, by change k.val < 17; omega⟩).weight.value
      w.Finite ∧ numerical32 w = 0) :
    let res := (updateTrunkAndRtuCosted probeCfg state prev tdError).val
    res.1 = (State.initial probeCfg seed).rtuParams ∧
      TrunkWeightsAndZeroTraces (State.initial probeCfg seed).trunk res.2 (maxAge + 1) := by
  have hRes := updateTrunkAndRtu_preserves_of_zeroWeights probeCfg rfl (by decide)
    probeCfg_trunk_decZero (State.initial probeCfg seed).trunk maxAge hAge state prev tdError
    hTrunkInv (initial_trunkWeightsNonZero probeCfg seed)
    (hRP.symm ▸ initial_rtuParamsNonZero probeCfg seed) hW
  exact ⟨hRes.1.trans hRP, hRes.2⟩

private theorem selectMaskedAction_rng_advance_perc
    (values : Vector Binary32 probeCfg.maxActions.word.toNat)
    (mask : ActionMask perceivingProbeInterface.maxActions)
    (beh tgt : Bounded32 Acorn.Poly.unitInterval) (rng : Rng.Xoshiro256) :
    (selectMaskedAction values mask beh tgt rng).2 = Rng.advance 3 rng :=
  selectMaskedAction_rng_advance2 values mask beh tgt rng

theorem wireFactoryPolyAgent_perceiving_act_eq (seed : UInt64)
    (m : WireState perceivingProbeWireInterface) (p : PolyPercept perceivingProbeInterface) :
    (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface seed).act m p =
      ((step probeCfg m p.obs p.reward p.available p.signals).1,
       (step probeCfg m p.obs p.reward p.available p.signals).2.1) := by
  have h1 := wireFactoryPolyAgent_act_eq v2WireFactory perceivingProbeWireInterface seed
    (v2WireFactory_legal perceivingProbeWireInterface) m p
  exact h1.trans ((v2WireFactory_step_eq perceivingProbeWireInterface m p).trans
    (v2WireStep_eq_step perceivingProbeWireInterface m p))

theorem wireFactoryPolyAgent_perceiving_act_fst (seed : UInt64)
    (m : WireState perceivingProbeWireInterface) (p : PolyPercept perceivingProbeInterface) :
    ((wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface seed).act m p).1 =
      (step probeCfg m p.obs p.reward p.available p.signals).1 :=
  congrArg Prod.fst (wireFactoryPolyAgent_perceiving_act_eq seed m p)

theorem wireFactoryPolyAgent_perceiving_act_snd (seed : UInt64)
    (m : WireState perceivingProbeWireInterface) (p : PolyPercept perceivingProbeInterface) :
    ((wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface seed).act m p).2 =
      (step probeCfg m p.obs p.reward p.available p.signals).2.1 :=
  congrArg Prod.snd (wireFactoryPolyAgent_perceiving_act_eq seed m p)

structure PerceivingT2Inv (seed : UInt64) (t1' a0 a1 : Fin 2) (s : ℚ)
    (inp0 inp1 : ControlStepInput probeCfg.controlDim probeCfg.maxActions)
    (m2 : State probeCfg) : Prop where
  hNe : a1 ≠ a0
  hS : (a0 = t1' ∧ s = 1) ∨ (a0 ≠ t1' ∧ s = -1)
  hF0 : FeatsZeroLatent inp0.features
  hF1 : FeatsZeroLatent inp1.features
  hR0F : inp0.reward.Finite
  hR0 : |numerical32 inp0.reward| ≤ 0
  hR1F : inp1.reward.Finite
  hR1 : |numerical32 inp1.reward| ≤ 32
  ctrlEq : m2.control = (((RealSwiftSarsaState.initial defaultSarsaConfig 17
    ⟨2, by decide⟩).step inp0).1.step inp1).1
  epsEq : m2.control.epsilon = defaultSarsaConfig.initialEpsilon
  rngEq : m2.controlRng.val = Rng.advance 6 (v2SeedToRng seed)
  rtuPEq : m2.rtuParams = (State.initial probeCfg seed).rtuParams
  rtuZero : RtuZeroHidden m2.rtuState
  trunkInv : TrunkWeightsAndZeroTraces (State.initial probeCfg seed).trunk m2.trunk 1
  planP2 : PrefixP2 a0 a1 probeZeroLatent s 30 m2.planner
  trackIdle : m2.planner.track = .idle
  prevEq : ∃ rf, m2.prevStep =
    some ⟨rf, probeZeroLatent, a1, oneUnit, oneUnit,
      v2OptionTargetProbs probeCfg (singletonMask2 a1) a1⟩

private theorem step_uniform_projection_exists_of {maxTokens maxScalars signalCount : Nat}
    (state : State probeCfg) (obs : StructuredObs maxTokens maxScalars)
    (reward : Binary32) (mask : ActionMask probeCfg.maxActions)
    (signals : Vector Binary32 signalCount)
    (fwd : ForwardOutput probeCfg)
    (hFwd : fwd = (encodeAndForwardCosted probeCfg state obs).val)
    (hookVals : Option (Vector Binary32 probeCfg.maxActions.word.toNat))
    (hHook : hookVals = (defaultActionBonusCosted probeCfg state.planner fwd.zLatent mask).val)
    (sarsaVals : Vector Binary32 probeCfg.maxActions.word.toNat)
    (hSarsa : sarsaVals = (state.control.predictAllCosted fwd.controlFeats).val)
    (planVals : Vector Binary32 probeCfg.maxActions.word.toNat)
    (hPlan : planVals = (plannerActionValuesCosted probeCfg state.planner fwd.zLatent).val)
    (blendedVals : Vector Binary32 probeCfg.maxActions.word.toNat)
    (hBlend : blendedVals = (blendActionValuesCosted sarsaVals planVals hookVals).val)
    (sel : ActionSelection probeCfg.maxActions × Rng.Xoshiro256)
    (hSel : sel = selectMaskedAction blendedVals mask state.control.epsilon
      probeCfg.sarsaCfg.targetEpsilon state.controlRng.val)
    (tgt : UnitProb)
    (hTgt : tgt = (sarsaTargetProbRawCosted sarsaVals mask
      probeCfg.sarsaCfg.targetEpsilon sel.1.action).val) :
    ∃ (fwd' : ForwardOutput probeCfg)
      (hook' : Option (Vector Binary32 probeCfg.maxActions.word.toNat))
      (sarsa' plan' blend' : Vector Binary32 probeCfg.maxActions.word.toNat)
      (sel' : ActionSelection probeCfg.maxActions × Rng.Xoshiro256)
      (tgt' : UnitProb)
      (inp' : ControlStepInput probeCfg.controlDim probeCfg.maxActions),
      fwd' = (encodeAndForwardCosted probeCfg state obs).val ∧
      hook' = (defaultActionBonusCosted probeCfg state.planner fwd'.zLatent mask).val ∧
      sarsa' = (state.control.predictAllCosted fwd'.controlFeats).val ∧
      plan' = (plannerActionValuesCosted probeCfg state.planner fwd'.zLatent).val ∧
      blend' = (blendActionValuesCosted sarsa' plan' hook').val ∧
      sel' = selectMaskedAction blend' mask state.control.epsilon
        probeCfg.sarsaCfg.targetEpsilon state.controlRng.val ∧
      tgt' = (sarsaTargetProbRawCosted sarsa' mask probeCfg.sarsaCfg.targetEpsilon
        sel'.1.action).val ∧
      inp'.features = fwd'.controlFeats ∧
      inp'.reward = reward ∧
      (step probeCfg state obs reward mask signals).1 = sel'.1.action ∧
      (step probeCfg state obs reward mask signals).2.1.control = (state.control.step inp').1 ∧
      (step probeCfg state obs reward mask signals).2.1.controlRng.val = sel'.2 ∧
      (step probeCfg state obs reward mask signals).2.1.prevStep =
        some ⟨fwd'.rtuFeatsFinite, fwd'.zLatent, sel'.1.action, sel'.1.behaviorProb, tgt',
          v2OptionTargetProbs probeCfg mask sel'.1.action⟩ ∧
      (state.prevStep = none → (step probeCfg state obs reward mask signals).2.1.trunk =
        state.trunk) := by
  have hP := step_uniform_projection_of probeCfg state obs reward mask signals
    fwd hFwd.symm hookVals hHook.symm sarsaVals hSarsa.symm planVals hPlan.symm
    blendedVals hBlend.symm sel hSel.symm tgt hTgt.symm
  exact ⟨fwd, hookVals, sarsaVals, planVals, blendedVals, sel, tgt,
    { features := fwd.controlFeats, mask := mask, action := sel.1.action, reward := reward,
      gamma := probeCfg.sarsaCfg.td.gamma.value, targetProb := tgt.value,
      behaviorProb := sel.1.behaviorProb.value },
    hFwd, hHook, hSarsa, hPlan, hBlend, hSel, hTgt, rfl, rfl,
    hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.2⟩

theorem step_uniform_projection_exists {maxTokens maxScalars signalCount : Nat}
    (state : State probeCfg) (obs : StructuredObs maxTokens maxScalars)
    (reward : Binary32) (mask : ActionMask probeCfg.maxActions)
    (signals : Vector Binary32 signalCount) :
    ∃ (fwd : ForwardOutput probeCfg)
      (hook : Option (Vector Binary32 probeCfg.maxActions.word.toNat))
      (sarsa plan blend : Vector Binary32 probeCfg.maxActions.word.toNat)
      (sel : ActionSelection probeCfg.maxActions × Rng.Xoshiro256)
      (tgt : UnitProb)
      (inp : ControlStepInput probeCfg.controlDim probeCfg.maxActions),
      fwd = (encodeAndForwardCosted probeCfg state obs).val ∧
      hook = (defaultActionBonusCosted probeCfg state.planner fwd.zLatent mask).val ∧
      sarsa = (state.control.predictAllCosted fwd.controlFeats).val ∧
      plan = (plannerActionValuesCosted probeCfg state.planner fwd.zLatent).val ∧
      blend = (blendActionValuesCosted sarsa plan hook).val ∧
      sel = selectMaskedAction blend mask state.control.epsilon
        probeCfg.sarsaCfg.targetEpsilon state.controlRng.val ∧
      tgt = (sarsaTargetProbRawCosted sarsa mask probeCfg.sarsaCfg.targetEpsilon
        sel.1.action).val ∧
      inp.features = fwd.controlFeats ∧
      inp.reward = reward ∧
      (step probeCfg state obs reward mask signals).1 = sel.1.action ∧
      (step probeCfg state obs reward mask signals).2.1.control = (state.control.step inp).1 ∧
      (step probeCfg state obs reward mask signals).2.1.controlRng.val = sel.2 ∧
      (step probeCfg state obs reward mask signals).2.1.prevStep =
        some ⟨fwd.rtuFeatsFinite, fwd.zLatent, sel.1.action, sel.1.behaviorProb, tgt,
          v2OptionTargetProbs probeCfg mask sel.1.action⟩ ∧
      (state.prevStep = none → (step probeCfg state obs reward mask signals).2.1.trunk =
        state.trunk) :=
  step_uniform_projection_exists_of state obs reward mask signals
    _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl

theorem step_some_transitions_exists {maxTokens maxScalars signalCount : Nat}
    (state : State probeCfg) (prev : PrevStep probeCfg) (hSome : state.prevStep = some prev)
    (obs : StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : ActionMask probeCfg.maxActions) (signals : Vector Binary32 signalCount) :
    ∃ (tdErr : Binary32) (trEv : TrackEvent probeCfg.plannerConfig.model.optionCount),
      (step probeCfg state obs reward mask signals).2.1.rtuParams =
        (updateTrunkAndRtuCosted probeCfg state prev tdErr).val.1 ∧
      (step probeCfg state obs reward mask signals).2.1.trunk =
        (updateTrunkAndRtuCosted probeCfg state prev tdErr).val.2 ∧
      (step probeCfg state obs reward mask signals).2.1.rtuState =
        (encodeAndForwardCosted probeCfg state obs).val.nextRtuState ∧
      (step probeCfg state obs reward mask signals).2.1.planner =
        (smdpLearnAndPlan state.planner (v2OptionPolicy probeCfg mask)
          { prevLatent := prev.latent
            action := prev.action
            reward := Bounded32.project rewardRange reward
            nextLatent := (encodeAndForwardCosted probeCfg state obs).val.zLatent
            behaviorProb := prev.behaviorProb
            targetProb := prev.targetProb
            optionTargetProbs := prev.optionTargetProbs
            optionTermProbs := v2OptionTermProbs probeCfg
            optionNextPolicies := v2OptionNextPolicies probeCfg mask
              (encodeAndForwardCosted probeCfg state obs).val.zLatent
            gvfTargetProbs := Vector.replicate 4 prev.targetProb
            externalCumulants := (extractExternalCumulantsCosted probeCfg signals).val
            trackEvent := trEv }).1 := by
  have hS := step_some_transitions probeCfg state prev hSome obs reward mask signals
  obtain ⟨trEv, hPl⟩ := hS.2
  have hRP := step_rtuParams_some probeCfg state prev hSome obs reward mask signals
  have hRS := step_rtuState_eq probeCfg state obs reward mask signals
  exact ⟨_, trEv, hRP, hS.1, hRS, hPl⟩

private theorem perceiving_v2_t0_step_of (seed : UInt64) (t1 : Fin 2) (hasCue : Bool)
    (π : ActionPerm perceivingProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingProbeInterface)
    (m0 : State probeCfg) (hm0 : m0 = State.initial probeCfg seed)
    (p0 : PolyPercept perceivingProbeInterface)
    (hp0Eq : p0 = (permutePolyWorld π (relabelPolyWorld σ
      (perceivingProbeWorld (t1, hasCue)))).percept perceivingProbeStart)
    (a0 : Fin 2) (m1 : State probeCfg)
    (hAct0 : a0 = (step probeCfg m0 p0.obs p0.reward p0.available p0.signals).1)
    (hM1Eq : m1 = (step probeCfg m0 p0.obs p0.reward p0.available p0.signals).2.1) :
    ∃ (inp0 : ControlStepInput probeCfg.controlDim probeCfg.maxActions)
      (rf0 : Vector Acorn.DiagonalRtu.Finite32 probeCfg.rtuFeatureDim) (beh0 tgt0 : UnitProb)
      (opt0 : Fin probeCfg.optionCount),
      FeatsZeroLatent inp0.features ∧ inp0.reward.Finite ∧ |numerical32 inp0.reward| ≤ 0 ∧
      m1.control = ((RealSwiftSarsaState.initial defaultSarsaConfig 17
        ⟨2, by decide⟩).step inp0).1 ∧
      m1.control.epsilon = defaultSarsaConfig.initialEpsilon ∧
      m1.controlRng.val = Rng.advance 3 (v2SeedToRng seed) ∧
      m1.rtuParams = (State.initial probeCfg seed).rtuParams ∧
      RtuZeroHidden m1.rtuState ∧
      TrunkWeightsAndZeroTraces (State.initial probeCfg seed).trunk m1.trunk 0 ∧
      PrefixP1 a0 probeZeroLatent m1.planner ∧
      m1.planner.track = .executing opt0.val ∧
      m1.prevStep = some ⟨rf0, probeZeroLatent, a0, beh0, tgt0,
        v2OptionTargetProbs probeCfg (ActionMask.all probeCfg.maxActions) a0⟩ := by
  have hp0 : p0 = perceivingProbePercept perceivingEmptyObs
      (ActionMask.all perceivingProbeInterface.maxActions) Binary32.zero := by
    rw [hp0Eq]
    change permutePolyPercept π (relabelPolyPercept σ (perceivingProbePercept perceivingEmptyObs
      (ActionMask.all perceivingProbeInterface.maxActions) Binary32.zero)) = _
    rw [relabelPolyPercept_perceiving, relabelStructuredObs_perceivingEmpty,
      permutePolyPercept_perceiving, permuteActionMask_all_eq]
  have hRew0 : p0.reward = Binary32.zero := congrArg PolyPercept.reward hp0
  have hMask0 : p0.available = ActionMask.all probeCfg.maxActions :=
    congrArg PolyPercept.available hp0
  have hRtuZ0 : RtuZeroHidden m0.rtuState := hm0 ▸ State.initial_rtuZeroHidden probeCfg seed
  have hTrZ0 : TrunkZeroBias m0.trunk := hm0 ▸ State.initial_trunkZeroBias probeCfg seed
  have hNone0 : m0.prevStep = none := hm0 ▸ State.initial_prevStep probeCfg seed
  have hM0Ctrl : m0.control =
      RealSwiftSarsaState.initial defaultSarsaConfig 17 ⟨2, by decide⟩ :=
    hm0 ▸ State.initial_control probeCfg seed
  have hM0Plan : m0.planner = SmdpPlannerState.initial probeCfg.plannerConfig :=
    hm0 ▸ State.initial_planner probeCfg seed
  have hM0Rng : m0.controlRng.val = v2SeedToRng seed :=
    hm0 ▸ State.initial_controlRng probeCfg seed
  have hFwd0 := encodeAndForward_zeroLatent_of_emptyObs probeCfg rfl m0 hRtuZ0 hTrZ0
    p0.obs (by rw [hp0]; rfl)
  obtain ⟨fwd0, _, _, _, _, sel0, tgt0, inp0, hFwd0Eq, _, _, _, _, hSel0, _, hInF0, hInR0,
    hStepA0, hStepC0, hStepRng0, hStepPrev0, hStepTr0⟩ :=
    step_uniform_projection_exists m0 p0.obs p0.reward p0.available p0.signals
  obtain ⟨tr0, hTr0, hPl0Eq⟩ :=
    step_planner_none probeCfg m0 hNone0 p0.obs p0.reward p0.available p0.signals
  obtain ⟨opt0, hOpt0⟩ := step_track_idle_to_exec m0 (by rw [hM0Plan]; rfl)
    p0.obs p0.reward p0.available p0.signals
  have hRtuP0 := step_rtuParams_none probeCfg m0 hNone0 p0.obs p0.reward p0.available p0.signals
  have hRtuS0 := step_rtuState_eq probeCfg m0 p0.obs p0.reward p0.available p0.signals
  have hZ0Eq : fwd0.zLatent = probeZeroLatent := by rw [hFwd0Eq]; exact hFwd0.1
  have hA0Sel : sel0.1.action = a0 := hStepA0.symm.trans hAct0.symm
  refine ⟨inp0, fwd0.rtuFeatsFinite, sel0.1.behaviorProb, tgt0, opt0,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hInF0, hFwd0Eq, hFwd0.2.1]; exact zeroBiasFeatures_featsZeroLatent
  · rw [hInR0, hRew0]; exact binary32_zero_finite
  · rw [hInR0, hRew0, binary32_zero_numerical, abs_zero]
  · rw [hM1Eq, hStepC0, hM0Ctrl]; rfl
  · rw [hM1Eq, hStepC0, sarsa_step_eps_eq, hM0Ctrl]; rfl
  · rw [hM1Eq, hStepRng0, hSel0, selectMaskedAction_rng_advance_perc, hM0Rng]
  · rw [hM1Eq, hRtuP0, hm0]
  · rw [hM1Eq, hRtuS0]; exact hFwd0.2.2
  · rw [hM1Eq, hStepTr0 hNone0, hm0]
    exact trunkWeightsAndZeroTraces_initial probeCfg seed
  · rw [hM1Eq, hPl0Eq, hM0Plan, hFwd0.1, ← hAct0]
    exact planner_t0_step a0 probeZeroLatent probeZeroLatent_zero p0.available tr0 hTr0
  · rw [hM1Eq]; exact hOpt0
  · rw [hM1Eq, hStepPrev0, hZ0Eq, hA0Sel, hMask0]

private theorem loop_one_eq_of {I : PolyInterface}
    (W : PolyWorld I) (A : PolyAgent I) (s0 : W.State) (m0 : A.Memory) (hm0 : A.initial = m0)
    (out : PolyAction I × A.Memory) (hOut : A.act m0 (W.percept s0) = out) :
    PolyKernel.loop W A s0 1 = (W.step s0 out.1, out.2) := by
  change (W.step s0 (A.act A.initial (W.percept s0)).1,
    (A.act A.initial (W.percept s0)).2) = _
  rw [hm0, hOut]

private theorem perceiving_v2_t0_step_core (seed : UInt64) (t1 : Fin 2) (hasCue : Bool)
    (π : ActionPerm perceivingProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingProbeInterface)
    (m0 : State probeCfg)
    (hm0Ag : (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface seed).initial = m0)
    (hm0 : m0 = State.initial probeCfg seed) :
    let W' := permutePolyWorld π (relabelPolyWorld σ (perceivingProbeWorld (t1, hasCue)))
    let ag := wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface seed
    let pair1 := PolyKernel.loop W' ag perceivingProbeStart 1
    let m1 : State probeCfg := pair1.2
    ∃ (a0 : Fin 2) (inp0 : ControlStepInput probeCfg.controlDim probeCfg.maxActions)
      (rf0 : Vector Acorn.DiagonalRtu.Finite32 probeCfg.rtuFeatureDim) (beh0 tgt0 : UnitProb)
      (opt0 : Fin probeCfg.optionCount),
      pair1.1 = (1, π.invFun a0) ∧
      FeatsZeroLatent inp0.features ∧ inp0.reward.Finite ∧ |numerical32 inp0.reward| ≤ 0 ∧
      m1.control = ((RealSwiftSarsaState.initial defaultSarsaConfig 17
        ⟨2, by decide⟩).step inp0).1 ∧
      m1.control.epsilon = defaultSarsaConfig.initialEpsilon ∧
      m1.controlRng.val = Rng.advance 3 (v2SeedToRng seed) ∧
      m1.rtuParams = (State.initial probeCfg seed).rtuParams ∧
      RtuZeroHidden m1.rtuState ∧
      TrunkWeightsAndZeroTraces (State.initial probeCfg seed).trunk m1.trunk 0 ∧
      PrefixP1 a0 probeZeroLatent m1.planner ∧
      m1.planner.track = .executing opt0.val ∧
      m1.prevStep = some ⟨rf0, probeZeroLatent, a0, beh0, tgt0,
        v2OptionTargetProbs probeCfg (ActionMask.all probeCfg.maxActions) a0⟩ := by
  intro W' ag pair1 m1
  let p0 := W'.percept perceivingProbeStart
  let out0 := ag.act m0 p0
  have hPair1 : pair1 = (W'.step perceivingProbeStart out0.1, out0.2) :=
    loop_one_eq_of W' ag perceivingProbeStart m0 hm0Ag out0 rfl
  have hA0 : out0.1 = (step probeCfg m0 p0.obs p0.reward p0.available p0.signals).1 :=
    wireFactoryPolyAgent_perceiving_act_fst seed m0 p0
  have hM1 : m1 = (step probeCfg m0 p0.obs p0.reward p0.available p0.signals).2.1 :=
    (congrArg Prod.snd hPair1).trans (wireFactoryPolyAgent_perceiving_act_snd seed m0 p0)
  obtain ⟨inp0, rf0, beh0, tgt0, opt0, hRest⟩ :=
    perceiving_v2_t0_step_of seed t1 hasCue π σ m0 hm0 p0 rfl out0.1 m1 hA0 hM1
  exact ⟨out0.1, inp0, rf0, beh0, tgt0, opt0, congrArg Prod.fst hPair1, hRest⟩

private theorem perceiving_v2_t0_step (seed : UInt64) (t1 : Fin 2) (hasCue : Bool)
    (π : ActionPerm perceivingProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingProbeInterface) :
    let W' := permutePolyWorld π (relabelPolyWorld σ (perceivingProbeWorld (t1, hasCue)))
    let ag := wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface seed
    let pair1 := PolyKernel.loop W' ag perceivingProbeStart 1
    let m1 : State probeCfg := pair1.2
    ∃ (a0 : Fin 2) (inp0 : ControlStepInput probeCfg.controlDim probeCfg.maxActions)
      (rf0 : Vector Acorn.DiagonalRtu.Finite32 probeCfg.rtuFeatureDim) (beh0 tgt0 : UnitProb)
      (opt0 : Fin probeCfg.optionCount),
      pair1.1 = (1, π.invFun a0) ∧
      FeatsZeroLatent inp0.features ∧ inp0.reward.Finite ∧ |numerical32 inp0.reward| ≤ 0 ∧
      m1.control = ((RealSwiftSarsaState.initial defaultSarsaConfig 17
        ⟨2, by decide⟩).step inp0).1 ∧
      m1.control.epsilon = defaultSarsaConfig.initialEpsilon ∧
      m1.controlRng.val = Rng.advance 3 (v2SeedToRng seed) ∧
      m1.rtuParams = (State.initial probeCfg seed).rtuParams ∧
      RtuZeroHidden m1.rtuState ∧
      TrunkWeightsAndZeroTraces (State.initial probeCfg seed).trunk m1.trunk 0 ∧
      PrefixP1 a0 probeZeroLatent m1.planner ∧
      m1.planner.track = .executing opt0.val ∧
      m1.prevStep = some ⟨rf0, probeZeroLatent, a0, beh0, tgt0,
        v2OptionTargetProbs probeCfg (ActionMask.all probeCfg.maxActions) a0⟩ :=
  perceiving_v2_t0_step_core seed t1 hasCue π σ (State.initial probeCfg seed)
    (v2WireFactory_init_eq perceivingProbeWireInterface seed) rfl

private theorem perceiving_v2_t1_step_of (seed : UInt64) (t1 : Fin 2) (hasCue : Bool)
    (π : ActionPerm perceivingProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingProbeInterface)
    (m1 : State probeCfg) (a0 : Fin 2)
    (inp0 : ControlStepInput probeCfg.controlDim probeCfg.maxActions)
    (rf0 : Vector Acorn.DiagonalRtu.Finite32 probeCfg.rtuFeatureDim) (beh0 tgt0 : UnitProb)
    (opt0 : Fin probeCfg.optionCount)
    (hF0 : FeatsZeroLatent inp0.features) (hR0F : inp0.reward.Finite)
    (hR0 : |numerical32 inp0.reward| ≤ 0)
    (hCtrl1 : m1.control = ((RealSwiftSarsaState.initial defaultSarsaConfig 17
      ⟨2, by decide⟩).step inp0).1)
    (hEps1 : m1.control.epsilon = defaultSarsaConfig.initialEpsilon)
    (hRng1 : m1.controlRng.val = Rng.advance 3 (v2SeedToRng seed))
    (hRtuP1 : m1.rtuParams = (State.initial probeCfg seed).rtuParams)
    (hRtuZ1 : RtuZeroHidden m1.rtuState)
    (hTrunk1 : TrunkWeightsAndZeroTraces (State.initial probeCfg seed).trunk m1.trunk 0)
    (hPlan1 : PrefixP1 a0 probeZeroLatent m1.planner)
    (hTrack1 : m1.planner.track = .executing opt0.val)
    (hPrev1 : m1.prevStep = some ⟨rf0, probeZeroLatent, a0, beh0, tgt0,
      v2OptionTargetProbs probeCfg (ActionMask.all probeCfg.maxActions) a0⟩)
    (p1 : PolyPercept perceivingProbeInterface)
    (hp1Eq : p1 = (permutePolyWorld π (relabelPolyWorld σ
      (perceivingProbeWorld (t1, hasCue)))).percept (1, π.invFun a0))
    (m2 : State probeCfg)
    (hM2Eq : m2 = (step probeCfg m1 p1.obs p1.reward p1.available p1.signals).2.1) :
    ∃ (s : ℚ) (inp1 : ControlStepInput probeCfg.controlDim probeCfg.maxActions),
      PerceivingT2Inv seed (π.toFun t1) a0 (otherFin2 a0) s inp0 inp1 m2 := by
  let t1' : Fin 2 := π.toFun t1
  let s0 : Fin 2 := π.invFun a0
  have hIff : (s0 = t1) ↔ (a0 = t1') := by
    constructor
    · intro h; dsimp only [t1']; rw [← h]; exact (π.right_inv a0).symm
    · intro h; dsimp only [s0]; rw [h]; exact π.left_inv t1
  have hp1 : p1 = perceivingProbePercept perceivingEmptyObs
      (singletonMask2 (otherFin2 a0)) (if a0 = t1' then b32_30 else b32_neg30) := by
    rw [hp1Eq]
    let mask1Raw : ActionMask perceivingProbeInterface.maxActions := singletonMask2 (otherFin2 s0)
    change permutePolyPercept π (relabelPolyPercept σ (perceivingProbePercept perceivingEmptyObs
      mask1Raw (if s0 = t1 then b32_30 else b32_neg30))) = _
    rw [relabelPolyPercept_perceiving, relabelStructuredObs_perceivingEmpty,
      permutePolyPercept_perceiving]
    have hM1 : permuteActionMask π mask1Raw = singletonMask2 (otherFin2 a0) :=
      permuteActionMask_singleton2_other π a0
    rw [hM1]
    congr 1
    by_cases h : a0 = t1'
    · simp only [h, ↓reduceIte, hIff.mpr h]
    · have hN : ¬ s0 = t1 := fun h1 => h (hIff.mp h1)
      simp only [h, hN, ↓reduceIte]
  have hMask1 : p1.available = singletonMask2 (otherFin2 a0) := congrArg PolyPercept.available hp1
  have hRew1 : p1.reward = if a0 = t1' then b32_30 else b32_neg30 :=
    congrArg PolyPercept.reward hp1
  have hObs1 : p1.obs = AgentV2SensitivityFloat.emptyObs 1 0 := by rw [hp1]; rfl
  have hFwd1 := encodeAndForward_zeroLatent_of_emptyObs probeCfg rfl m1 hRtuZ1
    (trunkWeightsAndZeroTraces_zeroBias hTrunk1) p1.obs hObs1
  obtain ⟨fwd1, _, sarsa1, _, blend1, sel1, tgt1, inp1, hFwd1Eq, _, _, _, _, hSel1Eq, hTgt1Eq,
    hInF1, hInR1, _, hStepC1, hStepRng1, hStepPrev1, _⟩ :=
    step_uniform_projection_exists m1 p1.obs p1.reward p1.available p1.signals
  have hSel1 := selectMaskedAction_singleton2_exact blend1 sarsa1 (otherFin2 a0) m1.controlRng.val
  let prev1 : PrevStep probeCfg :=
    ⟨rf0, probeZeroLatent, a0, beh0, tgt0,
      v2OptionTargetProbs probeCfg (ActionMask.all probeCfg.maxActions) a0⟩
  obtain ⟨tdErr1, trEv1, hRtuP1', hTrkUpd1, hRtuS1', hPl1Eq⟩ :=
    step_some_transitions_exists m1 prev1 hPrev1 p1.obs p1.reward p1.available p1.signals
  have hTrk1' := step_track_exec_to_idle m1 opt0 hTrack1 p1.obs p1.reward p1.available p1.signals
  have hSarsaZero := (perceiving_sarsa_t0_to_t4 inp0 inp0 inp0 inp0 hF0 hF0
    (featsZeroLatent_bounded hF0) (featsZeroLatent_bounded hF0)
    hR0F hR0 hR0F (by linarith only [hR0]) hR0F hR0 hR0F (by linarith only [hR0])).1
  have hM1W : ∀ k : Fin 16,
      let w := ((m1.control.heads.get prev1.action).slots.get
        ⟨k.val, by change k.val < 17; omega⟩).weight.value
      w.Finite ∧ numerical32 w = 0 := fun k => by
    change ((m1.control.heads.get a0).slots.get ⟨k.val, _⟩).weight.value.Finite ∧
      numerical32 ((m1.control.heads.get a0).slots.get ⟨k.val, _⟩).weight.value = 0
    rw [hCtrl1]
    exact hSarsaZero _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) a0 k
  have hUpd1 := updateTrunkAndRtu_preserves_probeCfg seed 0 (by decide) m1 prev1 tdErr1
    hRtuP1 hTrunk1 hM1W
  set s : ℚ := if a0 = t1' then 1 else -1
  have hS : (a0 = t1' ∧ s = 1) ∨ (a0 ≠ t1' ∧ s = -1) := by
    by_cases h : a0 = t1'
    · exact Or.inl ⟨h, by simp [s, h]⟩
    · exact Or.inr ⟨h, by simp [s, h]⟩
  have hSOr : s = 1 ∨ s = -1 := by
    rcases hS with ⟨_, h⟩ | ⟨_, h⟩ <;> [left; right] <;> exact h
  have hR1Fin : p1.reward.Finite := by
    rw [hRew1]; split_ifs <;> [exact b32_30_finite; exact b32_neg30_finite]
  have hR1Num : numerical32 p1.reward = s * 30 := by
    rw [hRew1]; by_cases h : a0 = t1' <;> simp [s, h, b32_30_num, b32_neg30_num]
  have hR1Abs : |numerical32 p1.reward| ≤ 32 := by
    rw [hR1Num]; rcases hSOr with h1 | h1 <;> (rw [h1]; norm_num)
  have hProjR1 : numerical32 (Bounded32.project rewardRange p1.reward).value = s * 30 :=
    (project_rewardRange_num p1.reward hR1Fin (by linarith only [hR1Abs])).trans hR1Num
  have hZ1Eq : fwd1.zLatent = probeZeroLatent := by rw [hFwd1Eq]; exact hFwd1.1
  have hA1Sel : sel1.1.action = otherFin2 a0 := by
    rw [hSel1Eq, hEps1, hMask1]; exact hSel1.1
  have hB1Sel : sel1.1.behaviorProb = oneUnit := by
    rw [hSel1Eq, hEps1, hMask1]; exact hSel1.2.1
  have hT1Sel : tgt1 = oneUnit := by
    rw [hTgt1Eq, hA1Sel, hMask1]; exact hSel1.2.2.2.2
  refine ⟨s, inp1, ⟨otherFin2_ne a0, hS, hF0, ?_, hR0F, hR0, hInR1.symm ▸ hR1Fin,
    hInR1.symm ▸ hR1Abs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hInF1, hFwd1Eq, hFwd1.2.1]; exact zeroBiasFeatures_featsZeroLatent
  · rw [hM2Eq, hStepC1, hCtrl1]; rfl
  · rw [hM2Eq, hStepC1, sarsa_step_eps_eq, hEps1]
  · rw [hM2Eq, hStepRng1, hSel1Eq, selectMaskedAction_rng_advance_perc, hRng1, ← Rng.advance_add]
  · rw [hM2Eq, hRtuP1']; exact hUpd1.1
  · rw [hM2Eq, hRtuS1']; exact hFwd1.2.2
  · rw [hM2Eq, hTrkUpd1]; exact hUpd1.2
  · rw [hM2Eq, hPl1Eq, hFwd1.1]
    exact planner_t1_step m1.planner a0 (otherFin2 a0) (otherFin2_ne a0) probeZeroLatent
      probeZeroLatent probeZeroLatent_zero hPlan1 p1.available
      (Bounded32.project rewardRange p1.reward) s 30 hSOr (by norm_num) (by norm_num) hProjR1
      beh0 tgt0 _ _ trEv1
  · rw [hM2Eq]; exact hTrk1'
  · refine ⟨fwd1.rtuFeatsFinite, ?_⟩
    rw [hM2Eq, hStepPrev1, hZ1Eq, hA1Sel, hB1Sel, hT1Sel, hMask1]

private theorem perceiving_v2_t1_step (seed : UInt64) (t1 : Fin 2) (hasCue : Bool)
    (π : ActionPerm perceivingProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingProbeInterface)
    (m1 : State probeCfg) (a0 : Fin 2)
    (inp0 : ControlStepInput probeCfg.controlDim probeCfg.maxActions)
    (rf0 : Vector Acorn.DiagonalRtu.Finite32 probeCfg.rtuFeatureDim) (beh0 tgt0 : UnitProb)
    (opt0 : Fin probeCfg.optionCount)
    (hF0 : FeatsZeroLatent inp0.features) (hR0F : inp0.reward.Finite)
    (hR0 : |numerical32 inp0.reward| ≤ 0)
    (hCtrl1 : m1.control = ((RealSwiftSarsaState.initial defaultSarsaConfig 17
      ⟨2, by decide⟩).step inp0).1)
    (hEps1 : m1.control.epsilon = defaultSarsaConfig.initialEpsilon)
    (hRng1 : m1.controlRng.val = Rng.advance 3 (v2SeedToRng seed))
    (hRtuP1 : m1.rtuParams = (State.initial probeCfg seed).rtuParams)
    (hRtuZ1 : RtuZeroHidden m1.rtuState)
    (hTrunk1 : TrunkWeightsAndZeroTraces (State.initial probeCfg seed).trunk m1.trunk 0)
    (hPlan1 : PrefixP1 a0 probeZeroLatent m1.planner)
    (hTrack1 : m1.planner.track = .executing opt0.val)
    (hPrev1 : m1.prevStep = some ⟨rf0, probeZeroLatent, a0, beh0, tgt0,
      v2OptionTargetProbs probeCfg (ActionMask.all probeCfg.maxActions) a0⟩) :
    let W' := permutePolyWorld π (relabelPolyWorld σ (perceivingProbeWorld (t1, hasCue)))
    let ag := wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface seed
    let p1 := W'.percept (1, π.invFun a0)
    let out1 := ag.act m1 p1
    ∃ (s : ℚ) (inp1 : ControlStepInput probeCfg.controlDim probeCfg.maxActions),
      W'.step (1, π.invFun a0) out1.1 = (2, π.invFun a0) ∧
        PerceivingT2Inv seed (π.toFun t1) a0 (otherFin2 a0) s inp0 inp1 out1.2 := by
  intro W' ag p1 out1
  have hM2 : out1.2 = (step probeCfg m1 p1.obs p1.reward p1.available p1.signals).2.1 :=
    congrArg Prod.snd (wireFactoryPolyAgent_perceiving_act_eq seed m1 p1)
  obtain ⟨s, inp1, hInv⟩ := perceiving_v2_t1_step_of seed t1 hasCue π σ m1 a0 inp0 rf0 beh0
    tgt0 opt0 hF0 hR0F hR0 hCtrl1 hEps1 hRng1 hRtuP1 hRtuZ1 hTrunk1 hPlan1 hTrack1 hPrev1 p1 rfl
    out1.2 hM2
  exact ⟨s, inp1, rfl, hInv⟩

private theorem perceiving_v2_t2_step_of (seed : UInt64) (t1 : Fin 2) (hasCue : Bool)
    (π : ActionPerm perceivingProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingProbeInterface)
    (hNoExp2 : seedExploresAt 2 v2SeedToRng seed = false)
    (a0 a1 : Fin 2) (s : ℚ)
    (inp0 inp1 : ControlStepInput probeCfg.controlDim probeCfg.maxActions)
    (m2 : State probeCfg) (hInv : PerceivingT2Inv seed (π.toFun t1) a0 a1 s inp0 inp1 m2)
    (p2 : PolyPercept perceivingProbeInterface)
    (hp2Eq : p2 = (permutePolyWorld π (relabelPolyWorld σ
      (perceivingProbeWorld (t1, hasCue)))).percept (2, π.invFun a0))
    (m3 : State probeCfg)
    (hM3Eq : m3 = (step probeCfg m2 p2.obs p2.reward p2.available p2.signals).2.1) :
    let fwd2 := (encodeAndForwardCosted probeCfg m2 p2.obs).val
    ∃ (inp2 : ControlStepInput probeCfg.controlDim probeCfg.maxActions) (beh2 tgt2 : UnitProb)
      (opt2 : Fin probeCfg.optionCount),
      FeatsBounded inp2.features ∧ inp2.reward.Finite ∧ |numerical32 inp2.reward| ≤ 0 ∧
      m3.control = (m2.control.step inp2).1 ∧
      m3.control.epsilon = defaultSarsaConfig.initialEpsilon ∧
      m3.controlRng.val = Rng.advance 9 (v2SeedToRng seed) ∧
      m3.rtuParams = (State.initial probeCfg seed).rtuParams ∧
      m3.rtuState = fwd2.nextRtuState ∧
      TrunkWeightsAndZeroTraces (State.initial probeCfg seed).trunk m3.trunk 2 ∧
      PrefixP3 a0 a1 probeZeroLatent probeZeroLatent s 30 m3.planner ∧
      m3.planner.track = .executing opt2.val ∧
      m3.prevStep = some ⟨fwd2.rtuFeatsFinite, fwd2.zLatent, π.toFun t1, beh2, tgt2,
        v2OptionTargetProbs probeCfg (ActionMask.all probeCfg.maxActions) (π.toFun t1)⟩ := by
  let t1' : Fin 2 := π.toFun t1
  have hp2 : p2 = perceivingProbePercept
      (if hasCue then perceivingCueObs (relabelSensorWord σ perceivingCueToken)
       else perceivingEmptyObs)
      (ActionMask.all perceivingProbeInterface.maxActions) Binary32.zero := by
    rw [hp2Eq]
    change permutePolyPercept π (relabelPolyPercept σ (perceivingProbePercept
      (if hasCue then perceivingCueObs perceivingCueToken else perceivingEmptyObs)
      (ActionMask.all perceivingProbeInterface.maxActions) Binary32.zero)) = _
    rw [relabelPolyPercept_perceiving]
    cases hasCue
    · simp only [Bool.false_eq_true, ↓reduceIte, relabelStructuredObs_perceivingEmpty]
      rw [permutePolyPercept_perceiving, permuteActionMask_all_eq]
    · simp only [↓reduceIte, relabelStructuredObs_perceivingCue]
      rw [permutePolyPercept_perceiving, permuteActionMask_all_eq]
  have hMask2 : p2.available = ActionMask.all probeCfg.maxActions :=
    congrArg PolyPercept.available hp2
  have hRew2 : p2.reward = Binary32.zero := congrArg PolyPercept.reward hp2
  obtain ⟨fwd2, hook2, sarsa2, plan2, blend2, sel2, tgt2, inp2, hFwd2Eq, hHook2Eq, hSarsa2Eq,
    hPlan2Eq, hBlend2Eq, hSel2Eq, _, hInF2, hInR2, _, hStepC2, hStepRng2, hStepPrev2, _⟩ :=
    step_uniform_projection_exists m2 p2.obs p2.reward p2.available p2.signals
  have hSarsa01 := perceiving_sarsa_t0_to_t4 inp0 inp1 inp0 inp0
    hInv.hF0 hInv.hF1 (featsZeroLatent_bounded hInv.hF0) (featsZeroLatent_bounded hInv.hF0)
    hInv.hR0F hInv.hR0 hInv.hR1F hInv.hR1 hInv.hR0F hInv.hR0
    hInv.hR0F (by linarith only [hInv.hR0])
  have hFB2 : FeatsBounded fwd2.controlFeats := by
    rw [hFwd2Eq]; exact encodeAndForward_controlFeats_bounded m2 p2.obs
  have hSV2 : ∀ a : Fin 2, (sarsa2.get a).Finite ∧ |numerical32 (sarsa2.get a)| ≤ 3 / 1000 :=
    fun a => by rw [hSarsa2Eq]; exact hInv.ctrlEq.symm ▸ hSarsa01.2.1 fwd2.controlFeats hFB2 a
  have hPG2 := planner_t2_perceiving_gap m2.planner a0 a1 t1' hInv.hNe
    probeZeroLatent fwd2.zLatent s hInv.hS hInv.planP2
  have hPVF2 : ∀ a : Fin 2, (plan2.get a).Finite := fun a => by
    rw [hPlan2Eq, plannerActionValues_get probeCfg m2.planner fwd2.zLatent a]
    exact ((m2.planner.actionValues.get a).eval fwd2.zLatent).legal.1
  have hPVB2 : ∀ a : Fin 2, |numerical32 (plan2.get a)| ≤ 1 := fun a => by
    rw [hPlan2Eq, plannerActionValues_get probeCfg m2.planner fwd2.zLatent a]; exact hPG2.2 a
  have hPGap2 : (25 / 100 : ℚ) ≤
      numerical32 (plan2.get t1') - numerical32 (plan2.get (otherFin2 t1')) := by
    rw [hPlan2Eq, plannerActionValues_get probeCfg m2.planner fwd2.zLatent t1',
      plannerActionValues_get probeCfg m2.planner fwd2.zLatent (otherFin2 t1')]
    exact hPG2.1
  have hHook2 : hook2 = none :=
    hHook2Eq.trans (defaultActionBonus_idle probeCfg m2.planner fwd2.zLatent p2.available
      hInv.trackIdle)
  have hBlend2 := blended64_halfSum_gap sarsa2 plan2 t1' (3 / 1000) 1 (25 / 100)
    (by norm_num) (by norm_num) (by norm_num)
    (fun a => (hSV2 a).1) (fun a => (hSV2 a).2) hPVF2 hPVB2 hPGap2
  have hPick2 : sel2.1.action = t1' := by
    rw [hSel2Eq, hBlend2Eq, hHook2, hMask2, hInv.epsEq, hInv.rngEq]
    exact selectMaskedAction_twoArm_gap_picks _ t1' (hBlend2.1 t1').1 (hBlend2.1 (otherFin2 t1')).1
      (hBlend2.1 t1').2 hBlend2.2 defaultSarsaConfig.initialEpsilon defaultSarsaConfig.targetEpsilon
      (Rng.advance 6 (v2SeedToRng seed))
      (by simpa [seedExploresAt, defaultSarsaConfig_initialEpsilon_eq] using hNoExp2)
  obtain ⟨rf1, hPrev2⟩ := hInv.prevEq
  let prev2 : PrevStep probeCfg :=
    ⟨rf1, probeZeroLatent, a1, oneUnit, oneUnit,
      v2OptionTargetProbs probeCfg (singletonMask2 a1) a1⟩
  obtain ⟨tdErr2, trEv2, hRtuP2, hTrkUpd2, hRtuS2, hPl2Eq⟩ :=
    step_some_transitions_exists m2 prev2 hPrev2 p2.obs p2.reward p2.available p2.signals
  obtain ⟨opt2, hTrk2⟩ := step_track_idle_to_exec m2 hInv.trackIdle p2.obs p2.reward
    p2.available p2.signals
  have hM2W : ∀ k : Fin 16,
      let w := ((m2.control.heads.get prev2.action).slots.get
        ⟨k.val, by change k.val < 17; omega⟩).weight.value
      w.Finite ∧ numerical32 w = 0 := fun k => by
    change ((m2.control.heads.get a1).slots.get ⟨k.val, _⟩).weight.value.Finite ∧
      numerical32 ((m2.control.heads.get a1).slots.get ⟨k.val, _⟩).weight.value = 0
    rw [hInv.ctrlEq]
    exact hSarsa01.1 _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) a1 k
  have hUpd2 := updateTrunkAndRtu_preserves_probeCfg seed 1 (by decide) m2 prev2 tdErr2 hInv.rtuPEq
    hInv.trunkInv hM2W
  have hSOr : s = 1 ∨ s = -1 := by
    rcases hInv.hS with ⟨_, h⟩ | ⟨_, h⟩ <;> [left; right] <;> exact h
  have hProjR2 : numerical32 (Bounded32.project rewardRange p2.reward).value = 0 := by
    rw [hRew2, project_rewardRange_num Binary32.zero binary32_zero_finite
      (by rw [binary32_zero_numerical, abs_zero]; norm_num), binary32_zero_numerical]
  refine ⟨inp2, sel2.1.behaviorProb, tgt2, opt2, hInF2.symm ▸ hFB2, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [hInR2, hRew2]; exact binary32_zero_finite
  · rw [hInR2, hRew2, binary32_zero_numerical, abs_zero]
  · rw [hM3Eq, hStepC2]
  · rw [hM3Eq, hStepC2, sarsa_step_eps_eq, hInv.epsEq]
  · rw [hM3Eq, hStepRng2, hSel2Eq, selectMaskedAction_rng_advance_perc, hInv.rngEq,
      ← Rng.advance_add]
  · rw [hM3Eq, hRtuP2]; exact hUpd2.1
  · rw [hM3Eq, hRtuS2]
  · rw [hM3Eq, hTrkUpd2]; exact hUpd2.2
  · rw [hM3Eq, hPl2Eq]
    exact planner_t2_step m2.planner a0 a1 hInv.hNe probeZeroLatent probeZeroLatent
      (encodeAndForwardCosted probeCfg m2 p2.obs).val.zLatent probeZeroLatent_zero
      probeZeroLatent_zero s 30 hSOr (by norm_num) (by norm_num) hInv.planP2 p2.available
      (Bounded32.project rewardRange p2.reward) hProjR2 _ _ trEv2
  · rw [hM3Eq]; exact hTrk2
  · rw [hM3Eq, hStepPrev2, hFwd2Eq, hPick2, hMask2]

private theorem perceiving_v2_t2_step (seed : UInt64) (t1 : Fin 2) (hasCue : Bool)
    (π : ActionPerm perceivingProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingProbeInterface)
    (hNoExp2 : seedExploresAt 2 v2SeedToRng seed = false)
    (a0 a1 : Fin 2) (s : ℚ)
    (inp0 inp1 : ControlStepInput probeCfg.controlDim probeCfg.maxActions)
    (m2 : State probeCfg) (hInv : PerceivingT2Inv seed (π.toFun t1) a0 a1 s inp0 inp1 m2) :
    let W' := permutePolyWorld π (relabelPolyWorld σ (perceivingProbeWorld (t1, hasCue)))
    let ag := wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface seed
    let p2 := W'.percept (2, π.invFun a0)
    let out2 := ag.act m2 p2
    let fwd2 := (encodeAndForwardCosted probeCfg m2 p2.obs).val
    ∃ (inp2 : ControlStepInput probeCfg.controlDim probeCfg.maxActions) (beh2 tgt2 : UnitProb)
      (opt2 : Fin probeCfg.optionCount),
      W'.step (2, π.invFun a0) out2.1 = (3, π.invFun a0) ∧
      FeatsBounded inp2.features ∧ inp2.reward.Finite ∧ |numerical32 inp2.reward| ≤ 0 ∧
      out2.2.control = (m2.control.step inp2).1 ∧
      out2.2.control.epsilon = defaultSarsaConfig.initialEpsilon ∧
      out2.2.controlRng.val = Rng.advance 9 (v2SeedToRng seed) ∧
      out2.2.rtuParams = (State.initial probeCfg seed).rtuParams ∧
      out2.2.rtuState = fwd2.nextRtuState ∧
      TrunkWeightsAndZeroTraces (State.initial probeCfg seed).trunk out2.2.trunk 2 ∧
      PrefixP3 a0 a1 probeZeroLatent probeZeroLatent s 30 out2.2.planner ∧
      out2.2.planner.track = .executing opt2.val ∧
      out2.2.prevStep = some ⟨fwd2.rtuFeatsFinite, fwd2.zLatent, π.toFun t1, beh2, tgt2,
        v2OptionTargetProbs probeCfg (ActionMask.all probeCfg.maxActions) (π.toFun t1)⟩ := by
  intro W' ag p2 out2 _
  have hM3 : out2.2 = (step probeCfg m2 p2.obs p2.reward p2.available p2.signals).2.1 :=
    congrArg Prod.snd (wireFactoryPolyAgent_perceiving_act_eq seed m2 p2)
  obtain ⟨inp2, beh2, tgt2, opt2, hRest⟩ := perceiving_v2_t2_step_of seed t1 hasCue π σ
    hNoExp2 a0 a1 s inp0 inp1 m2 hInv p2 rfl out2.2 hM3
  exact ⟨inp2, beh2, tgt2, opt2, rfl, hRest⟩

private theorem perceiving_v2_t3_t4_of (seed : UInt64) (t1 : Fin 2) (hasCue : Bool)
    (π : ActionPerm perceivingProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingProbeInterface)
    (hNoExp4 : seedExploresAt 4 v2SeedToRng seed = false)
    (a0 a1 : Fin 2) (s : ℚ)
    (inp0 inp1 : ControlStepInput probeCfg.controlDim probeCfg.maxActions)
    (m2 m3 : State probeCfg) (hInv : PerceivingT2Inv seed (π.toFun t1) a0 a1 s inp0 inp1 m2)
    (inp2 : ControlStepInput probeCfg.controlDim probeCfg.maxActions) (beh2 tgt2 : UnitProb)
    (opt2 : Fin probeCfg.optionCount)
    (hF2 : FeatsBounded inp2.features) (hR2F : inp2.reward.Finite)
    (hR2 : |numerical32 inp2.reward| ≤ 0)
    (hCtrl3 : m3.control = (m2.control.step inp2).1)
    (hEps3 : m3.control.epsilon = defaultSarsaConfig.initialEpsilon)
    (hRng3 : m3.controlRng.val = Rng.advance 9 (v2SeedToRng seed))
    (hRtuP3 : m3.rtuParams = (State.initial probeCfg seed).rtuParams)
    (hRtuS3 : m3.rtuState = (encodeAndForwardCosted probeCfg m2
      (if hasCue then perceivingCueObs (relabelSensorWord σ perceivingCueToken)
       else perceivingEmptyObs)).val.nextRtuState)
    (hTrunk3 : TrunkWeightsAndZeroTraces (State.initial probeCfg seed).trunk m3.trunk 2)
    (hPlan3 : PrefixP3 a0 a1 probeZeroLatent probeZeroLatent s 30 m3.planner)
    (hTrack3 : m3.planner.track = .executing opt2.val)
    (hPrev3 : m3.prevStep = some ⟨(encodeAndForwardCosted probeCfg m2
        (if hasCue then perceivingCueObs (relabelSensorWord σ perceivingCueToken)
         else perceivingEmptyObs)).val.rtuFeatsFinite,
      (encodeAndForwardCosted probeCfg m2
        (if hasCue then perceivingCueObs (relabelSensorWord σ perceivingCueToken)
         else perceivingEmptyObs)).val.zLatent,
      π.toFun t1, beh2, tgt2,
      v2OptionTargetProbs probeCfg (ActionMask.all probeCfg.maxActions) (π.toFun t1)⟩)
    (p3 p4 : PolyPercept perceivingProbeInterface)
    (hp3Eq : p3 = (permutePolyWorld π (relabelPolyWorld σ
      (perceivingProbeWorld (t1, hasCue)))).percept (3, π.invFun a0))
    (hp4Eq : p4 = (permutePolyWorld π (relabelPolyWorld σ
      (perceivingProbeWorld (t1, hasCue)))).percept (4, π.invFun a0))
    (m4 : State probeCfg)
    (hM4Eq : m4 = (step probeCfg m3 p3.obs p3.reward p3.available p3.signals).2.1)
    (a4 : Fin 2)
    (hAct4 : a4 = (step probeCfg m4 p4.obs p4.reward p4.available p4.signals).1) :
    a4 = if hasCue then otherFin2 (π.toFun t1) else π.toFun t1 := by
  let t1' : Fin 2 := π.toFun t1
  let word : SensorWord := relabelSensorWord σ perceivingCueToken
  let obsC : StructuredObs 1 0 := if hasCue then perceivingCueObs word else perceivingEmptyObs
  have hp3 : p3 = perceivingProbePercept obsC
      (ActionMask.all perceivingProbeInterface.maxActions) b32_neg16 := by
    rw [hp3Eq]
    change permutePolyPercept π (relabelPolyPercept σ (perceivingProbePercept
      (if hasCue then perceivingCueObs perceivingCueToken else perceivingEmptyObs)
      (ActionMask.all perceivingProbeInterface.maxActions) b32_neg16)) = _
    rw [relabelPolyPercept_perceiving]
    cases hasCue
    · simp only [obsC, Bool.false_eq_true, ↓reduceIte, relabelStructuredObs_perceivingEmpty]
      rw [permutePolyPercept_perceiving, permuteActionMask_all_eq]
    · simp only [obsC, ↓reduceIte, relabelStructuredObs_perceivingCue, word]
      rw [permutePolyPercept_perceiving, permuteActionMask_all_eq]
  have hp4 : p4 = perceivingProbePercept obsC
      (ActionMask.all perceivingProbeInterface.maxActions) Binary32.zero := by
    rw [hp4Eq]
    change permutePolyPercept π (relabelPolyPercept σ (perceivingProbePercept
      (if hasCue then perceivingCueObs perceivingCueToken else perceivingEmptyObs)
      (ActionMask.all perceivingProbeInterface.maxActions) Binary32.zero)) = _
    rw [relabelPolyPercept_perceiving]
    cases hasCue
    · simp only [obsC, Bool.false_eq_true, ↓reduceIte, relabelStructuredObs_perceivingEmpty]
      rw [permutePolyPercept_perceiving, permuteActionMask_all_eq]
    · simp only [obsC, ↓reduceIte, relabelStructuredObs_perceivingCue, word]
      rw [permutePolyPercept_perceiving, permuteActionMask_all_eq]
  have hObs3 : p3.obs = obsC := congrArg PolyPercept.obs hp3
  have hRew3 : p3.reward = b32_neg16 := congrArg PolyPercept.reward hp3
  have hObs4 : p4.obs = obsC := congrArg PolyPercept.obs hp4
  have hMask4 : p4.available = ActionMask.all probeCfg.maxActions :=
    congrArg PolyPercept.available hp4
  obtain ⟨fwd3, _, _, _, _, sel3, _, inp3, hFwd3Eq, _, _, _, _, hSel3Eq, _, hInF3, hInR3,
    _, hStepC3, hStepRng3, _, _⟩ :=
    step_uniform_projection_exists m3 p3.obs p3.reward p3.available p3.signals
  let prev3 : PrevStep probeCfg :=
    ⟨(encodeAndForwardCosted probeCfg m2 obsC).val.rtuFeatsFinite,
      (encodeAndForwardCosted probeCfg m2 obsC).val.zLatent,
      t1', beh2, tgt2,
      v2OptionTargetProbs probeCfg (ActionMask.all probeCfg.maxActions) t1'⟩
  obtain ⟨tdErr3, trEv3, hRtuP3', hTrkUpd3, hRtuS3', hPl3Eq⟩ :=
    step_some_transitions_exists m3 prev3 hPrev3 p3.obs p3.reward p3.available p3.signals
  have hTrk4 : m4.planner.track = .idle := by
    rw [hM4Eq]
    exact step_track_exec_to_idle m3 opt2 hTrack3 p3.obs p3.reward p3.available p3.signals
  have hEps4 : m4.control.epsilon = defaultSarsaConfig.initialEpsilon := by
    rw [hM4Eq, hStepC3, sarsa_step_eps_eq, hEps3]
  have hRng4 : m4.controlRng.val = Rng.advance 12 (v2SeedToRng seed) := by
    rw [hM4Eq, hStepRng3, hSel3Eq, selectMaskedAction_rng_advance_perc, hRng3, ← Rng.advance_add]
  have hFB3 : FeatsBounded inp3.features := by
    rw [hInF3, hFwd3Eq]; exact encodeAndForward_controlFeats_bounded m3 p3.obs
  have hR3Fin : inp3.reward.Finite := by rw [hInR3, hRew3]; exact b32_neg16_finite
  have hR3Abs : |numerical32 inp3.reward| ≤ 16 := by
    rw [hInR3, hRew3, b32_neg16_num]; norm_num
  have hSarsaAll := perceiving_sarsa_t0_to_t4 inp0 inp1 inp2 inp3
    hInv.hF0 hInv.hF1 hF2 hFB3 hInv.hR0F hInv.hR0 hInv.hR1F hInv.hR1 hR2F hR2 hR3Fin hR3Abs
  have hM3W : ∀ k : Fin 16,
      let w := ((m3.control.heads.get prev3.action).slots.get
        ⟨k.val, by change k.val < 17; omega⟩).weight.value
      w.Finite ∧ numerical32 w = 0 := fun k => by
    change ((m3.control.heads.get t1').slots.get ⟨k.val, _⟩).weight.value.Finite ∧
      numerical32 ((m3.control.heads.get t1').slots.get ⟨k.val, _⟩).weight.value = 0
    rw [hCtrl3, hInv.ctrlEq]
    exact hSarsaAll.1 _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_self ..)))) t1' k
  have hUpd3 := updateTrunkAndRtu_preserves_probeCfg seed 2 (by decide) m3 prev3 tdErr3 hRtuP3
    hTrunk3 hM3W
  have hRtuP4 : m4.rtuParams = (State.initial probeCfg seed).rtuParams := by
    rw [hM4Eq, hRtuP3']; exact hUpd3.1
  have hTrunk4 : TrunkWeightsAndZeroTraces (State.initial probeCfg seed).trunk m4.trunk 3 := by
    rw [hM4Eq, hTrkUpd3]; exact hUpd3.2
  have hRtuS4 : m4.rtuState = (encodeAndForwardCosted probeCfg m3 obsC).val.nextRtuState := by
    rw [hM4Eq, hRtuS3', hObs3]; rfl
  have hProjR3 : numerical32 (Bounded32.project rewardRange p3.reward).value = -16 := by
    rw [hRew3, project_rewardRange_num b32_neg16 b32_neg16_finite
      (by rw [b32_neg16_num]; norm_num), b32_neg16_num]
  obtain ⟨fwd4, hook4, sarsa4, plan4, blend4, sel4, _, _, hFwd4Eq, hHook4Eq, hSarsa4Eq, hPlan4Eq,
    hBlend4Eq, hSel4Eq, _, _, _, hStepA4, _, _, _, _⟩ :=
    step_uniform_projection_exists m4 p4.obs p4.reward p4.available p4.signals
  have hFB4 : FeatsBounded fwd4.controlFeats := by
    rw [hFwd4Eq]; exact encodeAndForward_controlFeats_bounded m4 p4.obs
  have hC4 : m4.control = (((((RealSwiftSarsaState.initial defaultSarsaConfig 17
      ⟨2, by decide⟩).step inp0).1.step inp1).1.step inp2).1.step inp3).1 := by
    rw [hM4Eq, hStepC3, hCtrl3, hInv.ctrlEq]; rfl
  have hSV4 : ∀ a : Fin 2, (sarsa4.get a).Finite ∧ |numerical32 (sarsa4.get a)| ≤ 8 / 1000 :=
    fun a => by rw [hSarsa4Eq, hC4]; exact hSarsaAll.2.2 fwd4.controlFeats hFB4 a
  let win : Fin 2 := if hasCue then otherFin2 t1' else t1'
  have hPlan4Gap : (28 / 1000 : ℚ) ≤
      numerical32 (plan4.get win) - numerical32 (plan4.get (otherFin2 win)) ∧
      (∀ a : Fin 2, (plan4.get a).Finite ∧ |numerical32 (plan4.get a)| ≤ 5) := by
    have hPF : ∀ a : Fin 2, (plan4.get a).Finite := fun a => by
      rw [hPlan4Eq, plannerActionValues_get probeCfg m4.planner fwd4.zLatent a]
      exact ((m4.planner.actionValues.get a).eval _).legal.1
    cases hasCue
    · have hZ2 : (encodeAndForwardCosted probeCfg m2 obsC).val.zLatent = probeZeroLatent :=
        (encodeAndForward_zeroLatent_of_emptyObs probeCfg rfl m2 hInv.rtuZero
          (trunkWeightsAndZeroTraces_zeroBias hInv.trunkInv) obsC rfl).1
      have hNC := planner_t3_perceiving_noCue m3.planner a0 a1 t1' hInv.hNe
        probeZeroLatent probeZeroLatent (encodeAndForwardCosted probeCfg m2 obsC).val.zLatent
        (encodeAndForwardCosted probeCfg m3 p3.obs).val.zLatent fwd4.zLatent
        probeZeroLatent_zero probeZeroLatent_zero (hZ2 ▸ probeZeroLatent_zero)
        s hInv.hS hPlan3 p3.available (Bounded32.project rewardRange p3.reward) hProjR3
        beh2 tgt2 prev3.optionTargetProbs (extractExternalCumulantsCosted probeCfg p3.signals).val
        trEv3
      refine ⟨?_, fun a => ⟨hPF a, ?_⟩⟩
      · rw [hPlan4Eq, plannerActionValues_get probeCfg m4.planner fwd4.zLatent win,
          plannerActionValues_get probeCfg m4.planner fwd4.zLatent (otherFin2 win),
          hM4Eq, hPl3Eq]
        exact hNC.1
      · rw [hPlan4Eq, plannerActionValues_get probeCfg m4.planner fwd4.zLatent a, hM4Eq, hPl3Eq]
        exact le_trans (hNC.2 a) (by norm_num)
    · let s2 : State probeCfg :=
        { State.initial probeCfg seed with rtuState := m2.rtuState, trunk := m2.trunk }
      let s3 : State probeCfg :=
        { s2 with rtuState := (encodeAndForwardCosted probeCfg s2 obsC).val.nextRtuState }
      let s4 : State probeCfg :=
        { s2 with rtuState := (encodeAndForwardCosted probeCfg s3 obsC).val.nextRtuState }
      have hZ2Eq : (encodeAndForwardCosted probeCfg m2 obsC).val.zLatent =
          (encodeAndForwardCosted probeCfg s2 obsC).val.zLatent :=
        encodeAndForward_zLatent_eq_of_fields probeCfg m2 s2 obsC hInv.rtuPEq rfl rfl rfl rfl rfl
      have hRS2Eq : (encodeAndForwardCosted probeCfg m2 obsC).val.nextRtuState =
          (encodeAndForwardCosted probeCfg s2 obsC).val.nextRtuState :=
        encodeAndForward_nextRtuState_eq_of_fields probeCfg m2 s2 obsC hInv.rtuPEq rfl
      have hRS3Eq : (encodeAndForwardCosted probeCfg m3 obsC).val.nextRtuState =
          (encodeAndForwardCosted probeCfg s3 obsC).val.nextRtuState :=
        encodeAndForward_nextRtuState_eq_of_fields probeCfg m3 s3 obsC hRtuP3
          (hRtuS3.trans hRS2Eq)
      have hZ4Eq : fwd4.zLatent = (encodeAndForwardCosted probeCfg s4 obsC).val.zLatent := by
        rw [hFwd4Eq, hObs4]
        exact encodeAndForward_zLatent_eq_of_fields probeCfg m4 s4 obsC hRtuP4
          (hRtuS4.trans hRS3Eq)
          (hTrunk4.1.trans hInv.trunkInv.1.symm)
          (hTrunk4.2.2.1.trans hInv.trunkInv.2.2.1.symm)
          (hTrunk4.2.1.trans hInv.trunkInv.2.1.symm)
          (hTrunk4.2.2.2.1.trans hInv.trunkInv.2.2.2.1.symm)
      have hDotS := (perceiving_3step_latent_dot_lower (maxTokens := 1) (maxScalars := 0)
        probeCfg rfl seed (by decide) word m2.rtuState hInv.rtuZero m2.trunk
        hInv.trunkInv.1 hInv.trunkInv.2.2.1 hInv.trunkInv.2.1 hInv.trunkInv.2.2.2.1).1
      have hDot : (220 / 100 : ℚ) ≤ ((List.finRange 16).map fun i =>
          numerical32 ((encodeAndForwardCosted probeCfg m2 obsC).val.zLatent.get i).value *
            numerical32 (fwd4.zLatent.get i).value).sum := by
        rw [hZ2Eq, hZ4Eq]; exact hDotS
      have hWC := planner_t3_perceiving_withCue m3.planner a0 a1 t1' hInv.hNe
        probeZeroLatent probeZeroLatent (encodeAndForwardCosted probeCfg m2 obsC).val.zLatent
        (encodeAndForwardCosted probeCfg m3 p3.obs).val.zLatent fwd4.zLatent
        probeZeroLatent_zero probeZeroLatent_zero hDot s hInv.hS hPlan3 p3.available
        (Bounded32.project rewardRange p3.reward) hProjR3 beh2 tgt2 prev3.optionTargetProbs
        (extractExternalCumulantsCosted probeCfg p3.signals).val trEv3
      refine ⟨?_, fun a => ⟨hPF a, ?_⟩⟩
      · rw [hPlan4Eq, plannerActionValues_get probeCfg m4.planner fwd4.zLatent win,
          plannerActionValues_get probeCfg m4.planner fwd4.zLatent (otherFin2 win),
          hM4Eq, hPl3Eq]
        simp only [win, ↓reduceIte, otherFin2_other]
        exact le_trans (by norm_num) hWC.1
      · rw [hPlan4Eq, plannerActionValues_get probeCfg m4.planner fwd4.zLatent a, hM4Eq, hPl3Eq]
        exact hWC.2 a
  have hHook4 : hook4 = none :=
    hHook4Eq.trans (defaultActionBonus_idle probeCfg m4.planner fwd4.zLatent p4.available hTrk4)
  have hBlend4 := blended64_halfSum_gap sarsa4 plan4 win (8 / 1000) 5 (28 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
    (fun a => (hSV4 a).1) (fun a => (hSV4 a).2)
    (fun a => (hPlan4Gap.2 a).1) (fun a => (hPlan4Gap.2 a).2) hPlan4Gap.1
  rw [hAct4, hStepA4, hSel4Eq, hBlend4Eq, hHook4, hMask4, hEps4, hRng4]
  exact selectMaskedAction_twoArm_gap_picks _ win (hBlend4.1 win).1 (hBlend4.1 (otherFin2 win)).1
    (hBlend4.1 win).2 hBlend4.2 defaultSarsaConfig.initialEpsilon defaultSarsaConfig.targetEpsilon
    (Rng.advance 12 (v2SeedToRng seed))
    (by simpa [seedExploresAt, defaultSarsaConfig_initialEpsilon_eq] using hNoExp4)

private theorem perceiving_v2_t3_t4 (seed : UInt64) (t1 : Fin 2) (hasCue : Bool)
    (π : ActionPerm perceivingProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingProbeInterface)
    (hNoExp4 : seedExploresAt 4 v2SeedToRng seed = false)
    (a0 a1 : Fin 2) (s : ℚ)
    (inp0 inp1 : ControlStepInput probeCfg.controlDim probeCfg.maxActions)
    (m2 m3 : State probeCfg) (hInv : PerceivingT2Inv seed (π.toFun t1) a0 a1 s inp0 inp1 m2)
    (inp2 : ControlStepInput probeCfg.controlDim probeCfg.maxActions) (beh2 tgt2 : UnitProb)
    (opt2 : Fin probeCfg.optionCount)
    (hF2 : FeatsBounded inp2.features) (hR2F : inp2.reward.Finite)
    (hR2 : |numerical32 inp2.reward| ≤ 0)
    (hCtrl3 : m3.control = (m2.control.step inp2).1)
    (hEps3 : m3.control.epsilon = defaultSarsaConfig.initialEpsilon)
    (hRng3 : m3.controlRng.val = Rng.advance 9 (v2SeedToRng seed))
    (hRtuP3 : m3.rtuParams = (State.initial probeCfg seed).rtuParams)
    (hRtuS3 : m3.rtuState = (encodeAndForwardCosted probeCfg m2
      (if hasCue then perceivingCueObs (relabelSensorWord σ perceivingCueToken)
       else perceivingEmptyObs)).val.nextRtuState)
    (hTrunk3 : TrunkWeightsAndZeroTraces (State.initial probeCfg seed).trunk m3.trunk 2)
    (hPlan3 : PrefixP3 a0 a1 probeZeroLatent probeZeroLatent s 30 m3.planner)
    (hTrack3 : m3.planner.track = .executing opt2.val)
    (hPrev3 : m3.prevStep = some ⟨(encodeAndForwardCosted probeCfg m2
        (if hasCue then perceivingCueObs (relabelSensorWord σ perceivingCueToken)
         else perceivingEmptyObs)).val.rtuFeatsFinite,
      (encodeAndForwardCosted probeCfg m2
        (if hasCue then perceivingCueObs (relabelSensorWord σ perceivingCueToken)
         else perceivingEmptyObs)).val.zLatent,
      π.toFun t1, beh2, tgt2,
      v2OptionTargetProbs probeCfg (ActionMask.all probeCfg.maxActions) (π.toFun t1)⟩) :
    let W' := permutePolyWorld π (relabelPolyWorld σ (perceivingProbeWorld (t1, hasCue)))
    let ag := wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface seed
    let out3 := ag.act m3 (W'.percept (3, π.invFun a0))
    let a4 := (ag.act out3.2 (W'.percept (4, π.invFun a0))).1
    W'.step (3, π.invFun a0) out3.1 = (4, π.invFun a0) ∧
      a4 = if hasCue then otherFin2 (π.toFun t1) else π.toFun t1 := by
  intro W' ag out3 a4
  have hM4 : out3.2 = (step probeCfg m3 (W'.percept (3, π.invFun a0)).obs
      (W'.percept (3, π.invFun a0)).reward (W'.percept (3, π.invFun a0)).available
      (W'.percept (3, π.invFun a0)).signals).2.1 :=
    congrArg Prod.snd
      (wireFactoryPolyAgent_perceiving_act_eq seed m3 (W'.percept (3, π.invFun a0)))
  have hA4 : a4 = (step probeCfg out3.2 (W'.percept (4, π.invFun a0)).obs
      (W'.percept (4, π.invFun a0)).reward (W'.percept (4, π.invFun a0)).available
      (W'.percept (4, π.invFun a0)).signals).1 :=
    congrArg Prod.fst (wireFactoryPolyAgent_perceiving_act_eq seed out3.2
      (W'.percept (4, π.invFun a0)))
  exact ⟨rfl, perceiving_v2_t3_t4_of seed t1 hasCue π σ hNoExp4 a0 a1 s inp0 inp1 m2 m3 hInv
    inp2 beh2 tgt2 opt2 hF2 hR2F hR2 hCtrl3 hEps3 hRng3 hRtuP3 hRtuS3 hTrunk3 hPlan3 hTrack3
    hPrev3 _ _ rfl rfl out3.2 hM4 a4 hA4⟩

theorem v2WireFactory_perceiving_joint_solves (seed : UInt64)
    (hNoExp : seedExploresAt2Or4 v2SeedToRng seed = false)
    (idx : Fin 2 × Bool)
    (π : ActionPerm perceivingProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingProbeInterface) :
    (π.invFun (PolyKernel.actionAt
      (permutePolyWorld π (relabelPolyWorld σ (perceivingProbeWorld idx)))
      (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface seed)
      perceivingProbeStart 4)).val = (perceivingGoalAction idx).val := by
  rcases idx with ⟨t1, hasCue⟩
  have hNo2 : seedExploresAt 2 v2SeedToRng seed = false := by
    unfold seedExploresAt2Or4 at hNoExp; cases h : seedExploresAt 2 v2SeedToRng seed
    · rfl
    · simp [h] at hNoExp
  have hNo4 : seedExploresAt 4 v2SeedToRng seed = false := by
    unfold seedExploresAt2Or4 at hNoExp; cases h : seedExploresAt 4 v2SeedToRng seed
    · rfl
    · simp [h] at hNoExp
  set W' := permutePolyWorld π (relabelPolyWorld σ (perceivingProbeWorld (t1, hasCue)))
  set ag := wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface seed
  obtain ⟨a0, inp0, rf0, beh0, tgt0, opt0, hS1, hF0, hR0F, hR0, hC1, hE1, hRng1, hRP1, hRZ1,
    hT1, hP1, hTrk1, hPrev1⟩ := perceiving_v2_t0_step seed t1 hasCue π σ
  set m1 := (PolyKernel.loop W' ag perceivingProbeStart 1).2
  have hL1 : PolyKernel.loop W' ag perceivingProbeStart 1 = ((1, π.invFun a0), m1) :=
    Prod.ext hS1 rfl
  obtain ⟨s, inp1, hS2, hInv2⟩ := perceiving_v2_t1_step seed t1 hasCue π σ m1 a0 inp0 rf0 beh0
    tgt0 opt0 hF0 hR0F hR0 hC1 hE1 hRng1 hRP1 hRZ1 hT1 hP1 hTrk1 hPrev1
  set m2 := (ag.act m1 (W'.percept (1, π.invFun a0))).2
  have hL2 : PolyKernel.loop W' ag perceivingProbeStart 2 = ((2, π.invFun a0), m2) := by
    change PolyKernel.interact W' ag (PolyKernel.loop W' ag perceivingProbeStart 1) = _
    rw [hL1]; unfold PolyKernel.interact; exact Prod.ext hS2 rfl
  obtain ⟨inp2, beh2, tgt2, opt2, hS3, hF2, hR2F, hR2, hC3, hE3, hRng3, hRP3, hRS3, hT3,
    hP3, hTrk3, hPrev3⟩ := perceiving_v2_t2_step seed t1 hasCue π σ hNo2 a0 (otherFin2 a0) s
    inp0 inp1 m2 hInv2
  set m3 := (ag.act m2 (W'.percept (2, π.invFun a0))).2
  have hL3 : PolyKernel.loop W' ag perceivingProbeStart 3 = ((3, π.invFun a0), m3) := by
    change PolyKernel.interact W' ag (PolyKernel.loop W' ag perceivingProbeStart 2) = _
    rw [hL2]; unfold PolyKernel.interact; exact Prod.ext hS3 rfl
  have hObs2Eq : (W'.percept (2, π.invFun a0)).obs =
      (if hasCue then perceivingCueObs (relabelSensorWord σ perceivingCueToken)
       else perceivingEmptyObs) := by
    change (permutePolyPercept π (relabelPolyPercept σ (perceivingProbePercept
      (if hasCue then perceivingCueObs perceivingCueToken else perceivingEmptyObs)
      (ActionMask.all perceivingProbeInterface.maxActions) Binary32.zero))).obs = _
    rw [relabelPolyPercept_perceiving]
    cases hasCue
    · simp only [Bool.false_eq_true, ↓reduceIte, relabelStructuredObs_perceivingEmpty]
      rw [permutePolyPercept_perceiving]; rfl
    · simp only [↓reduceIte, relabelStructuredObs_perceivingCue]
      rw [permutePolyPercept_perceiving]; rfl
  rw [hObs2Eq] at hRS3 hPrev3
  have hT34 := perceiving_v2_t3_t4 seed t1 hasCue π σ hNo4 a0 (otherFin2 a0) s inp0 inp1
    m2 m3 hInv2 inp2 beh2 tgt2 opt2 hF2 hR2F hR2 hC3 hE3 hRng3 hRP3 hRS3 hT3 hP3 hTrk3 hPrev3
  set m4 := (ag.act m3 (W'.percept (3, π.invFun a0))).2
  have hL4 : PolyKernel.loop W' ag perceivingProbeStart 4 = ((4, π.invFun a0), m4) := by
    change PolyKernel.interact W' ag (PolyKernel.loop W' ag perceivingProbeStart 3) = _
    rw [hL3]; unfold PolyKernel.interact; exact Prod.ext hT34.1 rfl
  have hA4Eq : PolyKernel.actionAt W' ag perceivingProbeStart 4 =
      (ag.act m4 (W'.percept (4, π.invFun a0))).1 := by
    unfold PolyKernel.actionAt PolyKernel.memoryAt PolyKernel.perceptAt PolyKernel.stateAt
    rw [hL4]
    rfl
  rw [hA4Eq, hT34.2]
  cases hasCue
  · change (π.invFun (π.toFun t1)).val = t1.val
    exact congrArg Fin.val (π.left_inv t1)
  · change (π.invFun (otherFin2 (π.toFun t1))).val = (otherFin2 t1).val
    exact congrArg Fin.val
      ((actionPerm2_inv_other π (π.toFun t1)).trans (congrArg otherFin2 (π.left_inv t1)))

def v2PerceivingStepCosted (m : WireState perceivingProbeWireInterface)
    (p : PolyPercept perceivingProbeInterface) :
    AgentCosted
      (PolyAction perceivingProbeInterface × WireState perceivingProbeWireInterface) := do
  let res ← stepCosted probeCfg m p.obs p.reward p.available p.signals
  CostedWith.pure (res.1, res.2.1)

theorem v2PerceivingStepCosted_matches (m : WireState perceivingProbeWireInterface)
    (p : PolyPercept perceivingProbeInterface) :
    (v2PerceivingStepCosted m p).val =
      v2WireFactory.step perceivingProbeWireInterface m p := by
  unfold v2PerceivingStepCosted
  rw [CostedWith.bind_val, CostedWith.pure_val]
  have h1 := v2WireFactory_step_eq perceivingProbeWireInterface m p
  have h2 := v2WireStep_eq_step perceivingProbeWireInterface m p
  have h3 := step_eq_stepCosted_val (AgentConfig.forWire perceivingProbeWireInterface) m
    p.obs p.reward p.available p.signals
  exact (congrArg (fun r => (r.1, r.2.1)) h3.symm).trans (h1.trans h2).symm

theorem v2PerceivingStepCosted_within (κ : CostsOf AgentSite)
    (m : WireState perceivingProbeWireInterface) (p : PolyPercept perceivingProbeInterface) :
    (v2PerceivingStepCosted m p).Within κ (v2StepWork probeCfg 1 0 κ) := by
  change (v2PerceivingStepCosted m p).Within κ
    (v2StepWork probeCfg perceivingProbeInterface.maxTokens perceivingProbeInterface.maxScalars κ)
  unfold v2PerceivingStepCosted
  exact (CostedWith.bind_within_all
    (v2StepCosted_within probeCfg m p.obs p.reward p.available p.signals κ)
    fun _ => CostedWith.pure_within _ κ).mono (by omega)

def v2WirePerceivingEnvelope : AcornVerif.Intent.Frame2.ResourceEnvelope where
  maxBytes := max xoshiroLocalBounds.maxBytes
    (stateFormat_boundedExact probeCfg).bounds.maxBytes
  maxEncodeWork := max xoshiroLocalBounds.maxEncodeSteps
    (stateFormat_boundedExact probeCfg).bounds.maxEncodeSteps
  maxDecodeWork := max xoshiroLocalBounds.maxDecodeSteps
    (stateFormat_boundedExact probeCfg).bounds.maxDecodeSteps
  maxMemoryBytes := max xoshiroLocalBounds.maxHeapBytes
    (stateFormat_boundedExact probeCfg).bounds.maxHeapBytes
  maxWorkPerStep := (v2WireFactory.envelope perceivingProbeWireInterface).maxStepWorkUnits.toNat

private theorem v2WirePerceiving_work_le_env :
    v2StepWork probeCfg 1 0 (fun _ => 1) ≤
      (v2WireFactory.envelope perceivingProbeWireInterface).maxStepWorkUnits.toNat := by
  rw [v2Envelope_maxStepWorkUnits_eq]
  exact v2StepWork_unit_linear probeCfg 1 0

private def perceivingTrackBCandidate {Seed : Type} (toSeed : Seed → UInt64) :
    TrackBCandidate Seed perceivingProbeInterface where
  seeded :=
    ⟨fun s => wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface (toSeed s)⟩
  costSite := AgentSite
  codec _ := exactCodecOfBoundedSite AgentSite.visit (stateFormat_boundedExact probeCfg)
  actCosted _ m p := v2PerceivingStepCosted m p
  actMatches s m p := (v2PerceivingStepCosted_matches m p).trans
    (wireFactoryPolyAgent_act_eq v2WireFactory perceivingProbeWireInterface (toSeed s)
      (v2WireFactory_legal perceivingProbeWireInterface) m p).symm
  stepWork _ κ := v2StepWork probeCfg 1 0 κ
  stepWithin _ κ m p := v2PerceivingStepCosted_within κ m p

private def perceivingDetSpec : TrackBRungSpec Unit perceivingProbeInterface where
  scope := .monolithicTrackB
  task := perceivingProbeTask
  maxBytes := v2WirePerceivingEnvelope.maxBytes
  maxEncodeWork := v2WirePerceivingEnvelope.maxEncodeWork
  maxDecodeWork := v2WirePerceivingEnvelope.maxDecodeWork
  maxMemoryBytes := v2WirePerceivingEnvelope.maxMemoryBytes
  maxWorkPerStep := v2WirePerceivingEnvelope.maxWorkPerStep
  cutoff := 1
  freezeWindow := 2
  cutoffPos := by decide
  beforeHorizon := by decide
  requirePerceiving := true
  publicSolvers := perceivingProbePublicSolvers _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  constituents := perceivingProbeEmptyConstituents
  naiveWiring := perceivingProbeTrivialWiring _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)

private def perceivingHighProbSpec : TrackBHighProbSpec UInt64 perceivingProbeInterface where
  scope := .monolithicTrackB
  family := perceivingProbeClass
  spec := PolyHighProbSpec.ofPolyTask perceivingProbeTask defaultProbeSeedDist (1 / 4)
    (by norm_num) (by norm_num)
  maxBytes := v2WirePerceivingEnvelope.maxBytes
  maxEncodeWork := v2WirePerceivingEnvelope.maxEncodeWork
  maxDecodeWork := v2WirePerceivingEnvelope.maxDecodeWork
  maxMemoryBytes := v2WirePerceivingEnvelope.maxMemoryBytes
  maxWorkPerStep := v2WirePerceivingEnvelope.maxWorkPerStep
  cutoff := 1
  freezeWindow := 2
  cutoffPos := by decide
  beforeHorizon := by decide
  requirePerceiving := true
  publicSolvers := perceivingProbePublicSolvers _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  constituents := perceivingProbeEmptyConstituents
  naiveWiring := perceivingProbeTrivialWiring _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)

private def perceivingRegretSpec : TrackBExpectedRegretSpec UInt64 perceivingProbeInterface where
  scope := .monolithicTrackB
  family := perceivingProbeClass
  spec := perceivingProbeExpectedRegretSpec defaultProbeSeedDist (1 / 4)
  maxHorizon := 4
  maxBytes := v2WirePerceivingEnvelope.maxBytes
  maxEncodeWork := v2WirePerceivingEnvelope.maxEncodeWork
  maxDecodeWork := v2WirePerceivingEnvelope.maxDecodeWork
  maxMemoryBytes := v2WirePerceivingEnvelope.maxMemoryBytes
  maxWorkPerStep := v2WirePerceivingEnvelope.maxWorkPerStep
  cutoff := 1
  freezeWindow := 2
  cutoffPos := by decide
  beforeHorizon := by decide
  horizonActive := le_rfl
  requirePerceiving := true
  publicSolvers := perceivingProbePublicSolvers _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  constituents := perceivingProbeEmptyConstituents
  naiveWiring := perceivingProbeTrivialWiring _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)

theorem v2WireFactory_perceiving_meets_frame2_det :
    frame2Deliverable.record.Meets
      (perceivingWireFactoryDetView WireState v2WirePerceivingEnvelope 0 v2WireFactory) := by
  have hJoint : ∀ idx : Fin 2 × Bool,
      PolyJointRelabelTraceInvariant (perceivingProbeWorld idx) perceivingProbeStart
        (perceivingProbeTask.Goal idx)
        (perceivingTrackBCandidate (fun _ : Unit => (0 : UInt64))).seeded.agent :=
    fun idx π σ _ => v2WireFactory_perceiving_joint_solves 0 v2Seed0_noExplore24 idx π σ
  have hMeets : PolyDeterministicMeets perceivingProbeTask
      (perceivingTrackBCandidate (fun _ : Unit => (0 : UInt64))).seeded := by
    intro _ idx
    have hId := hJoint idx (ActionPerm.id perceivingProbeInterface.maxActions.word.toNat)
      (PolyObsRelabel.id perceivingProbeInterface) ()
    have hA4 :=
      (actionAt_permutePolyWorld_id
        (relabelPolyWorld (PolyObsRelabel.id perceivingProbeInterface) (perceivingProbeWorld idx))
        (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface 0)
        perceivingProbeStart 4).trans
      (actionAt_relabelPolyWorld_id (perceivingProbeWorld idx)
        (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface 0)
        perceivingProbeStart 4)
    change (PolyKernel.actionAt (perceivingProbeWorld idx)
      (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface 0)
      perceivingProbeStart 4).val = (perceivingGoalAction idx).val
    change ((ActionPerm.id perceivingProbeInterface.maxActions.word.toNat).invFun
      (PolyKernel.actionAt
        (permutePolyWorld (ActionPerm.id perceivingProbeInterface.maxActions.word.toNat)
          (relabelPolyWorld (PolyObsRelabel.id perceivingProbeInterface)
            (perceivingProbeWorld idx)))
        (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface 0)
        perceivingProbeStart 4)).val = (perceivingGoalAction idx).val at hId
    rw [show (ActionPerm.id perceivingProbeInterface.maxActions.word.toNat).invFun _ = _ from rfl,
      hA4] at hId
    exact hId
  have hTr : TrackBRungStatement perceivingDetSpec
      (perceivingTrackBCandidate (fun _ : Unit => (0 : UInt64))) :=
    { frame2 :=
        { cutoffPos := by decide
          beforeHorizon := by decide
          candidateMeets := hMeets
          candidateWithin := fun _ =>
            ⟨AgentSite,
              exactCodecOfBoundedSite AgentSite.visit (stateFormat_boundedExact probeCfg),
              Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
              Nat.le_max_right _ _, (stateFormat_boundedExact probeCfg).bounds.bytesLeHeap⟩
          beatsExperienceFree := fun rival free =>
            perceivingProbe_freezes12_fails rival
              (free.freezesWithWindowOnClass perceivingProbeClass 1 2)
          beatsReactive := fun rival react =>
            perceivingProbe_freezes12_fails rival
              (react.freezesWithWindowOnClass perceivingProbeClass 1 2)
          beatsRewardOnly := fun _ rival hRO => perceivingProbe_rewardOnly_fails rival hRO
          beatsStopsLearning := fun rival _ t ht w hw post postLegal =>
            perceivingProbe_freezes12_fails _
              (((polyFreezeWindowAt_freezesWithWindowOnClass perceivingProbeClass t w rival
                post postLegal).mono_time ht).mono_window hw)
          beatsPublicSolver := fun stream _ =>
            perceivingProbe_freezes12_fails (perceivingProbeOpenLoopComparator stream)
              ((perceivingProbeOpenLoopComparator_experienceFree stream).freezesWithWindowOnClass
                perceivingProbeClass 1 2)
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          constituentsFail := fun h => Frame2Scope.noConfusion h
          naiveWiringFails := fun h => Frame2Scope.noConfusion h
          beatsUncoupledRouter := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := hJoint
      codecWithin := fun _ =>
        ⟨Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
          (stateFormat_boundedExact probeCfg).bounds.bytesLeHeap⟩
      stepWorkWithin := fun _ => v2WirePerceiving_work_le_env }
  have hBase := AcornVerif.Intent.Frame2.frame2_meets.mp (trackBRung_meets_frame2 hTr)
  refine AcornVerif.Intent.Frame2.frame2_meets.mpr
    ⟨fun _ _ _ _ => rfl, hBase.2.1, hBase.2.2.1, ?_,
    hBase.2.2.2.2.1, hBase.2.2.2.2.2.1, hBase.2.2.2.2.2.2.1,
    hBase.2.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.2.2⟩
  intro s; exact ⟨(hBase.2.2.2.1 s).1, fun _ _ => le_rfl⟩

theorem v2WireFactory_perceiving_meets_frame2_highProb :
    frame2Deliverable.record.Meets
      (perceivingWireFactoryHighProbView WireState v2WirePerceivingEnvelope
        defaultProbeIntentSeedDist (1 / 4) v2WireFactory) := by
  have hJoint : PolyJointRelabelHighProbInvariant perceivingHighProbSpec.spec
      (perceivingTrackBCandidate id).seeded := by
    intro π σ idx
    refine le_trans (defaultProbeSeedDist.failProb_mono fun s _ hNot => ?_)
      defaultProbeSeedDist_v2_failProb24_le
    cases hE : seedExploresAt2Or4 v2SeedToRng s with
    | true => rfl
    | false => exact False.elim (hNot (v2WireFactory_perceiving_joint_solves s hE idx π σ))
  have hMeets : PolyMeetsHighProb perceivingHighProbSpec.spec
      (perceivingTrackBCandidate id).seeded := by
    intro idx
    have hId := hJoint (ActionPerm.id perceivingProbeInterface.maxActions.word.toNat)
      (PolyObsRelabel.id perceivingProbeInterface) idx
    have hEq : (fun s => ¬ perceivingProbeTask.Goal idx
        (polyTraceOf (perceivingProbeWorld idx)
          (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface s)
          perceivingProbeStart)) =
      (fun s => ¬ perceivingProbeTask.Goal idx (fun t =>
        (PolyKernel.stateAt
          (permutePolyWorld (ActionPerm.id perceivingProbeInterface.maxActions.word.toNat)
            (relabelPolyWorld (PolyObsRelabel.id perceivingProbeInterface)
              (perceivingProbeWorld idx)))
          (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface s)
          perceivingProbeStart t,
         (ActionPerm.id perceivingProbeInterface.maxActions.word.toNat).invFun
          (PolyKernel.actionAt
            (permutePolyWorld (ActionPerm.id perceivingProbeInterface.maxActions.word.toNat)
              (relabelPolyWorld (PolyObsRelabel.id perceivingProbeInterface)
                (perceivingProbeWorld idx)))
            (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface s)
            perceivingProbeStart t)))) := by
      funext s; apply propext; apply not_congr
      have hA4 :=
        (actionAt_permutePolyWorld_id
          (relabelPolyWorld (PolyObsRelabel.id perceivingProbeInterface) (perceivingProbeWorld idx))
          (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface s)
          perceivingProbeStart 4).trans
        (actionAt_relabelPolyWorld_id (perceivingProbeWorld idx)
          (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface s)
          perceivingProbeStart 4)
      change (PolyKernel.actionAt (perceivingProbeWorld idx)
          (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface s)
          perceivingProbeStart 4).val = (perceivingGoalAction idx).val ↔
        ((ActionPerm.id perceivingProbeInterface.maxActions.word.toNat).invFun
          (PolyKernel.actionAt
            (permutePolyWorld (ActionPerm.id perceivingProbeInterface.maxActions.word.toNat)
              (relabelPolyWorld (PolyObsRelabel.id perceivingProbeInterface)
                (perceivingProbeWorld idx)))
            (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface s)
            perceivingProbeStart 4)).val = (perceivingGoalAction idx).val
      rw [hA4]; rfl
    change defaultProbeSeedDist.failProb (fun s => ¬ perceivingProbeTask.Goal idx
      (polyTraceOf (perceivingProbeWorld idx)
        (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface s)
        perceivingProbeStart)) ≤ 1 / 4
    rw [hEq]; exact hId
  have hTr : TrackBHighProbStatement perceivingHighProbSpec (perceivingTrackBCandidate id) :=
    { frame2 :=
        { cutoffPos := by decide
          beforeHorizon := by decide
          candidateMeets := hMeets
          candidateWithin := fun _ =>
            ⟨AgentSite,
              exactCodecOfBoundedSite AgentSite.visit (stateFormat_boundedExact probeCfg),
              Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
              Nat.le_max_right _ _, (stateFormat_boundedExact probeCfg).bounds.bytesLeHeap⟩
          beatsUnionRivalMixture := fun RivalSeed rivalDist rival hMix =>
            perceivingProbe_unionRivalMixture_highProb_fails
              (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
              (Nat.le_max_left _ _) (by norm_num) (by norm_num) defaultProbeSeedDist
              RivalSeed rivalDist rival hMix
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := hJoint
      codecWithin := fun _ =>
        ⟨Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
          (stateFormat_boundedExact probeCfg).bounds.bytesLeHeap⟩
      stepWorkWithin := fun _ => v2WirePerceiving_work_le_env }
  have hBase := AcornVerif.Intent.Frame2.frame2_meets.mp (trackBHighProb_meets_frame2 hTr)
  have hDistFp : ∀ Bad : UInt64 → Prop,
      defaultProbeIntentSeedDist.failProb Bad =
        (ofFrame2SeedDist defaultProbeSeedDist).failProb Bad := fun Bad => by
    rw [ofFrame2SeedDist_failProb, ← toFrame2SeedDist_defaultProbeIntentSeedDist,
      toFrame2SeedDist_failProb]
  refine AcornVerif.Intent.Frame2.frame2_meets.mpr
    ⟨fun _ _ _ _ => rfl, hBase.2.1, hBase.2.2.1, ?_,
    ?_, hBase.2.2.2.2.2.1, hBase.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.1,
    hBase.2.2.2.2.2.2.2.2.1, ?_⟩
  · intro s; exact ⟨(hBase.2.2.2.1 s).1, fun _ _ => le_rfl⟩
  · intro i; rw [hDistFp]; exact hBase.2.2.2.2.1 i
  · intro π σ i; rw [hDistFp]; exact hBase.2.2.2.2.2.2.2.2.2 π σ i

theorem v2WireFactory_perceiving_meets_frame2_expectedRegret :
    frame2Deliverable.record.Meets
      (perceivingWireFactoryExpectedRegretView WireState v2WirePerceivingEnvelope
        defaultProbeIntentSeedDist (1 / 4) v2WireFactory) := by
  have hJoint : PolyJointRelabelExpectedRegretInvariant perceivingRegretSpec.spec
      (perceivingTrackBCandidate id).seeded := by
    intro π σ idx _ _
    refine le_trans (defaultProbeSeedDist.expect_mono fun s _ => ?_)
      defaultProbeSeedDist_v2_expect24_le
    unfold perceivingRegretSpec perceivingProbeExpectedRegretSpec perceivingProbeRegret
    dsimp only
    cases hE : seedExploresAt2Or4 v2SeedToRng s with
    | true => split <;> norm_num
    | false =>
      have hSol := v2WireFactory_perceiving_joint_solves s hE idx π σ
      exact le_of_eq (by
        change (if (π.invFun (PolyKernel.actionAt
          (permutePolyWorld π (relabelPolyWorld σ (perceivingProbeWorld idx)))
          (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface s)
          perceivingProbeStart 4)).val = (perceivingGoalAction idx).val
          then (0 : ℚ) else 1) = 0; simp only [hSol, ↓reduceIte])
  have hTr : TrackBExpectedRegretStatement perceivingRegretSpec (perceivingTrackBCandidate id) :=
    { frame2 :=
        { cutoffPos := by decide
          beforeHorizon := by decide
          horizonActive := le_rfl
          candidateMeets := hJoint.toMeets
          candidateWithin := fun _ =>
            ⟨AgentSite,
              exactCodecOfBoundedSite AgentSite.visit (stateFormat_boundedExact probeCfg),
              Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
              Nat.le_max_right _ _, (stateFormat_boundedExact probeCfg).bounds.bytesLeHeap⟩
          beatsUnionRivalMixture := fun RivalSeed rivalDist rival hMix =>
            perceivingProbe_unionRivalMixture_regret_fails
              (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
              (Nat.le_max_left _ _) (by norm_num) defaultProbeSeedDist
              RivalSeed rivalDist rival hMix
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := hJoint
      codecWithin := fun _ =>
        ⟨Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
          (stateFormat_boundedExact probeCfg).bounds.bytesLeHeap⟩
      stepWorkWithin := fun _ => v2WirePerceiving_work_le_env }
  have hBase := AcornVerif.Intent.Frame2.frame2_meets.mp (trackBExpectedRegret_meets_frame2 hTr)
  have hDistExp : ∀ f : UInt64 → Rat,
      defaultProbeIntentSeedDist.expect f =
        (ofFrame2SeedDist defaultProbeSeedDist).expect f := fun f => by
    rw [ofFrame2SeedDist_expect, ← toFrame2SeedDist_defaultProbeIntentSeedDist,
      toFrame2SeedDist_expect]
  refine AcornVerif.Intent.Frame2.frame2_meets.mpr
    ⟨fun _ _ _ _ => rfl, hBase.2.1, hBase.2.2.1, ?_,
    ?_, hBase.2.2.2.2.2.1, hBase.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.1,
    hBase.2.2.2.2.2.2.2.2.1, ?_⟩
  · intro s; exact ⟨(hBase.2.2.2.1 s).1, fun _ _ => le_rfl⟩
  · intro i h hMin; rw [hDistExp]; exact hBase.2.2.2.2.1 i h hMin
  · intro π σ i h hMin; rw [hDistExp]; exact hBase.2.2.2.2.2.2.2.2.2 π σ i h hMin

end AcornVerif.V2.AgentV2PerceivingFrame2
