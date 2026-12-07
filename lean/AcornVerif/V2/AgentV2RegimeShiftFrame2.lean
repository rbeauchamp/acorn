module

public import AcornVerif.V2.AgentV2Frame2Bridge
public import AcornVerif.V2.AgentV2PerceivingFrame2PlanPrefix2
public import AcornVerif.V2.AgentV2PerceivingFrame2Rep
public import AcornVerif.V2.AgentV2PerceivingFrame2Sarsa
public import AcornVerif.V2.AgentV2RegimeShiftFrame2Plan
public import AcornVerif.V2.AgentV2RegimeShiftFrame2Worlds

@[expose] public section

namespace AcornVerif.V2.AgentV2RegimeShiftFrame2

open Acorn Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.RealSwiftTd Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner
open Acorn.V2.SmdpOptionPlanner Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.Targets.TrackBRung
open AcornVerif.V2.RealSwiftTd
open AcornVerif.V2.AgentV2Core AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.AgentV2Frame2Float
open AcornVerif.V2.AgentV2Frame2Bridge
open AcornVerif.V2.AgentV2Sensitivity (encodeAndForward_zeroLatent_of_emptyObs)
open AcornVerif.V2.AgentV2PerceivingFrame2Rep
open AcornVerif.V2.AgentV2PerceivingFrame2SarsaSlots AcornVerif.V2.AgentV2PerceivingFrame2Sarsa
open AcornVerif.V2.AgentV2PerceivingFrame2PlanAux AcornVerif.V2.AgentV2PerceivingFrame2PlanPrefix
open AcornVerif.V2.AgentV2PerceivingFrame2PlanPrefix2 AcornVerif.V2.AgentV2PerceivingFrame2Select
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.AgentV2RegimeShiftFrame2PlanBase AcornVerif.V2.AgentV2RegimeShiftFrame2Plan
open AcornVerif.V2.AgentV2RegimeShiftFrame2Worlds
open AcornVerif.Intent.Decisions AcornVerif.Intent.Frame2.Linkage
open AcornVerif.Intent.Frame2Implementation

private theorem selectMaskedAction_rng_advance_bin
    (values : Vector Binary32 probeCfg.maxActions.word.toNat)
    (mask : ActionMask binaryProbeInterface.maxActions)
    (beh tgt : Bounded32 Acorn.Poly.unitInterval) (rng : Rng.Xoshiro256) :
    (selectMaskedAction values mask beh tgt rng).2 = Rng.advance 3 rng :=
  selectMaskedAction_rng_advance2 values mask beh tgt rng

private theorem permutePolyPercept_regimeShift
    (π : ActionPerm binaryProbeInterface.maxActions.word.toNat)
    (mask : ActionMask binaryProbeInterface.maxActions) (reward : Binary32) :
    permutePolyPercept π (regimeShiftPercept mask reward) =
      regimeShiftPercept (permuteActionMask π mask) reward := rfl

private theorem permute_relabel_rs_all
    (π : ActionPerm binaryProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel binaryProbeInterface) (r : Binary32) :
    permutePolyPercept π (relabelPolyPercept σ
      (regimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions) r)) =
      regimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions) r := by
  rw [relabelPolyPercept_regimeShift, permutePolyPercept_regimeShift, permuteActionMask_all_eq]

private theorem q_zero_le_1 : (0 : ℚ) ≤ 1 := by decide
private theorem q_zero_le_16 : (0 : ℚ) ≤ 16 := by decide
private theorem q_zero_le_64 : (0 : ℚ) ≤ 64 := by decide
private theorem q_one_le_30 : (1 : ℚ) ≤ 30 := by decide
private theorem q_one_le_64 : (1 : ℚ) ≤ 64 := by decide
private theorem q_16_le_64 : (16 : ℚ) ≤ 64 := by decide
private theorem q_one_le_5 : (1 : ℚ) ≤ 5 := by decide
private theorem q_two_le_5 : (2 : ℚ) ≤ 5 := by decide
private theorem q_3e4_le_1 : (3 / 10000 : ℚ) ≤ 1 := by decide +kernel
private theorem q_5e3_le_1 : (5 / 1000 : ℚ) ≤ 1 := by decide +kernel
private theorem q_blend_t2 : 2 * (3 / 10000 : ℚ) + 1 / 20000 ≤ 8 / 1000 := by decide +kernel
private theorem q_blend_t6 : 2 * (5 / 1000 : ℚ) + 1 / 20000 ≤ 24 / 1000 := by decide +kernel
private theorem q_0_lt_quarter : (0 : ℚ) < 1 / 4 := by decide +kernel
private theorem q_quarter_lt_half : (1 / 4 : ℚ) < 1 / 2 := by decide +kernel
private theorem q_quarter_lt_one : (1 / 4 : ℚ) < 1 := by decide +kernel

private theorem ite_zero_one_le_one (P : Prop) [Decidable P] :
    (if P then (0 : ℚ) else 1) ≤ 1 := by
  by_cases h : P
  · rw [ite_eq_left h]; exact q_zero_le_1
  · rw [ite_eq_right h]

private theorem proj_zero_num :
    numerical32 (Bounded32.project rewardRange Binary32.zero).value = 0 := by
  rw [project_rewardRange_num Binary32.zero binary32_zero_finite
    (by rw [binary32_zero_numerical, abs_zero]; exact q_zero_le_64), binary32_zero_numerical]

private theorem signed_rew1_props (p : Prop) [Decidable p] :
    let s : ℚ := if p then 1 else -1
    let r : Binary32 := if p then Binary32.one else Binary32.one.negate
    ((p ∧ s = 1) ∨ (¬ p ∧ s = -1)) ∧ r.Finite ∧ numerical32 r = s * 1 ∧ |numerical32 r| ≤ 1 := by
  by_cases h : p
  · rw [ite_eq_left h, ite_eq_left h]
    exact ⟨Or.inl ⟨h, rfl⟩, binary32_one_finite,
      by rw [binary32_one_numerical, mul_one],
      by rw [binary32_one_numerical, abs_one]⟩
  · rw [ite_eq_right h, ite_eq_right h]
    exact ⟨Or.inr ⟨h, rfl⟩, b32_negOne_finite,
      by rw [b32_negOne_num, mul_one],
      by rw [b32_negOne_num, abs_neg, abs_one]⟩

private theorem signed_rew16_props (p : Prop) [Decidable p] :
    let s : ℚ := if p then 1 else -1
    let r : Binary32 := if p then b32_16 else b32_neg16
    ((p ∧ s = 1) ∨ (¬ p ∧ s = -1)) ∧ r.Finite ∧ numerical32 r = s * 16 ∧ |numerical32 r| ≤ 16 := by
  by_cases h : p
  · rw [ite_eq_left h, ite_eq_left h]
    exact ⟨Or.inl ⟨h, rfl⟩, b32_16_finite,
      by rw [b32_16_num, one_mul],
      by rw [b32_16_num, abs_of_nonneg q_zero_le_16]⟩
  · rw [ite_eq_right h, ite_eq_right h]
    exact ⟨Or.inr ⟨h, rfl⟩, b32_neg16_finite,
      by rw [b32_neg16_num, neg_one_mul],
      by rw [b32_neg16_num, abs_neg, abs_of_nonneg q_zero_le_16]⟩

theorem wireFactoryPolyAgent_regimeShift_act_eq (seed : UInt64)
    (m : WireState binaryProbeWireInterface) (p : PolyPercept binaryProbeInterface) :
    (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface seed).act m p =
      ((step probeCfg m p.obs p.reward p.available p.signals).1,
       (step probeCfg m p.obs p.reward p.available p.signals).2.1) := by
  have h1 := wireFactoryPolyAgent_act_eq v2WireFactory binaryProbeWireInterface seed
    (v2WireFactory_legal binaryProbeWireInterface) m p
  exact h1.trans ((v2WireFactory_step_eq binaryProbeWireInterface m p).trans
    (v2WireStep_eq_step binaryProbeWireInterface m p))

theorem wireFactoryPolyAgent_regimeShift_act_fst (seed : UInt64)
    (m : WireState binaryProbeWireInterface) (p : PolyPercept binaryProbeInterface) :
    ((wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface seed).act m p).1 =
      (step probeCfg m p.obs p.reward p.available p.signals).1 :=
  congrArg Prod.fst (wireFactoryPolyAgent_regimeShift_act_eq seed m p)

theorem wireFactoryPolyAgent_regimeShift_act_snd (seed : UInt64)
    (m : WireState binaryProbeWireInterface) (p : PolyPercept binaryProbeInterface) :
    ((wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface seed).act m p).2 =
      (step probeCfg m p.obs p.reward p.available p.signals).2.1 :=
  congrArg Prod.snd (wireFactoryPolyAgent_regimeShift_act_eq seed m p)

private theorem loop_one_eq_rs {I : PolyInterface}
    (W : PolyWorld I) (A : PolyAgent I) (s0 : W.State) (m0 : A.Memory) (hm0 : A.initial = m0)
    (out : PolyAction I × A.Memory) (hOut : A.act m0 (W.percept s0) = out) :
    PolyKernel.loop W A s0 1 = (W.step s0 out.1, out.2) := by
  change (W.step s0 (A.act A.initial (W.percept s0)).1,
    (A.act A.initial (W.percept s0)).2) = _
  rw [hm0, hOut]

private theorem loop_succ_eq_rs {I : PolyInterface} (W : PolyWorld I) (A : PolyAgent I)
    (s0 : W.State) (t : Nat) (st : W.State) (m : A.Memory)
    (hL : PolyKernel.loop W A s0 t = (st, m)) {st' : W.State}
    (hStep : W.step st (A.act m (W.percept st)).1 = st') :
    PolyKernel.loop W A s0 (t + 1) = (st', (A.act m (W.percept st)).2) := by
  change PolyKernel.interact W A (PolyKernel.loop W A s0 t) = _
  rw [hL]
  exact Prod.ext hStep rfl

private theorem actionAt_of_loop_rs {I : PolyInterface} (W : PolyWorld I) (A : PolyAgent I)
    (s0 : W.State) (t : Nat) (st : W.State) (m : A.Memory)
    (hL : PolyKernel.loop W A s0 t = (st, m)) :
    PolyKernel.actionAt W A s0 t = (A.act m (W.percept st)).1 := by
  unfold PolyKernel.actionAt PolyKernel.memoryAt PolyKernel.perceptAt PolyKernel.stateAt
  rw [hL]

private theorem regimeShift_empty_some_step_of (seed : UInt64) (age rngSteps : Nat)
    (hAge : age ≤ 90) (m : State probeCfg) (prev : PrevStep probeCfg)
    (p : PolyPercept binaryProbeInterface)
    (hPrev : m.prevStep = some prev) (hPrevZ : prev.latent = probeZeroLatent)
    (hObs : p.obs = regimeShiftEmptyObs)
    (hEps : m.control.epsilon = defaultSarsaConfig.initialEpsilon)
    (hRng : m.controlRng.val = Rng.advance rngSteps (v2SeedToRng seed))
    (hRP : m.rtuParams = (State.initial probeCfg seed).rtuParams)
    (hRZ : RtuZeroHidden m.rtuState)
    (hTrunk : TrunkWeightsAndZeroTraces (State.initial probeCfg seed).trunk m.trunk age)
    (hW : ∀ k : Fin 16,
      let w := ((m.control.heads.get prev.action).slots.get
        ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).weight.value
      w.Finite ∧ numerical32 w = 0)
    (aOut : Fin 2) (mOut : State probeCfg)
    (hA1 : aOut = (step probeCfg m p.obs p.reward p.available p.signals).1)
    (hM2 : mOut = (step probeCfg m p.obs p.reward p.available p.signals).2.1) :
    ∃ (inp : ControlStepInput probeCfg.controlDim probeCfg.maxActions)
      (rf : Vector Acorn.DiagonalRtu.Finite32 probeCfg.rtuFeatureDim) (beh tgt : UnitProb)
      (trEv : TrackEvent probeCfg.plannerConfig.model.optionCount),
      FeatsZeroLatent inp.features ∧
      inp.reward = p.reward ∧
      mOut.control = (m.control.step inp).1 ∧
      mOut.control.epsilon = defaultSarsaConfig.initialEpsilon ∧
      mOut.controlRng.val = Rng.advance (rngSteps + 3) (v2SeedToRng seed) ∧
      mOut.rtuParams = (State.initial probeCfg seed).rtuParams ∧
      RtuZeroHidden mOut.rtuState ∧
      TrunkWeightsAndZeroTraces (State.initial probeCfg seed).trunk mOut.trunk (age + 1) ∧
      mOut.prevStep = some ⟨rf, probeZeroLatent, aOut, beh, tgt,
        v2OptionTargetProbs probeCfg p.available aOut⟩ ∧
      mOut.planner = (smdpLearnAndPlan m.planner (v2OptionPolicy probeCfg p.available)
        { prevLatent := probeZeroLatent
          action := prev.action
          reward := Bounded32.project rewardRange p.reward
          nextLatent := probeZeroLatent
          behaviorProb := prev.behaviorProb
          targetProb := prev.targetProb
          optionTargetProbs := prev.optionTargetProbs
          optionTermProbs := v2OptionTermProbs probeCfg
          optionNextPolicies := v2OptionNextPolicies probeCfg p.available probeZeroLatent
          gvfTargetProbs := Vector.replicate 4 prev.targetProb
          externalCumulants := (extractExternalCumulantsCosted probeCfg p.signals).val
          trackEvent := trEv }).1 := by
  have hFwd := encodeAndForward_zeroLatent_of_emptyObs probeCfg rfl m hRZ
    (trunkWeightsAndZeroTraces_zeroBias hTrunk) p.obs (by rw [hObs]; rfl)
  obtain ⟨fwd, _, _, _, _, sel, tgt, inp, hFwdEq, _, _, _, _, hSelEq, _, hInF, hInR,
    hStepA, hStepC, hStepRng, hStepPrev, _⟩ :=
    step_uniform_projection_exists m p.obs p.reward p.available p.signals
  obtain ⟨tdErr, trEv, hRtuP', hTrkUpd, hRtuS', hPlEq⟩ :=
    step_some_transitions_exists m prev hPrev p.obs p.reward p.available p.signals
  have hUpd := updateTrunkAndRtu_preserves_probeCfg seed age hAge m prev tdErr hRP hTrunk hW
  have hZ : fwd.zLatent = probeZeroLatent := by rw [hFwdEq]; exact hFwd.1
  have hActSel : sel.1.action = aOut := hStepA.symm.trans hA1.symm
  refine ⟨inp, fwd.rtuFeatsFinite, sel.1.behaviorProb, tgt, trEv, ?_, hInR, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [hInF, hFwdEq, hFwd.2.1]; exact zeroBiasFeatures_featsZeroLatent
  · rw [hM2, hStepC]
  · rw [hM2, hStepC, sarsa_step_eps_eq, hEps]
  · rw [hM2, hStepRng, hSelEq, selectMaskedAction_rng_advance_bin, hRng, ← Rng.advance_add]
  · rw [hM2, hRtuP']; exact hUpd.1
  · rw [hM2, hRtuS']; exact hFwd.2.2
  · rw [hM2, hTrkUpd]; exact hUpd.2
  · rw [hM2, hStepPrev, hZ, hActSel]
  · rw [hM2, hPlEq, hPrevZ, hFwd.1]

structure RegimeShiftT2Inv (seed : UInt64) (t1' a0 a1 : Fin 2) (s1 : ℚ)
    (inp0 inp1 : ControlStepInput probeCfg.controlDim probeCfg.maxActions)
    (m2 : State probeCfg) : Prop where
  hNe : a1 ≠ a0
  hS : (a0 = t1' ∧ s1 = 1) ∨ (a0 ≠ t1' ∧ s1 = -1)
  hF0 : FeatsZeroLatent inp0.features
  hF1 : FeatsZeroLatent inp1.features
  hR0F : inp0.reward.Finite
  hR0 : |numerical32 inp0.reward| ≤ 0
  hR1F : inp1.reward.Finite
  hR1 : |numerical32 inp1.reward| ≤ 1
  ctrlEq : m2.control = (((RealSwiftSarsaState.initial defaultSarsaConfig 17
    ⟨2, by decide⟩).step inp0).1.step inp1).1
  epsEq : m2.control.epsilon = defaultSarsaConfig.initialEpsilon
  rngEq : m2.controlRng.val = Rng.advance 6 (v2SeedToRng seed)
  rtuPEq : m2.rtuParams = (State.initial probeCfg seed).rtuParams
  rtuZero : RtuZeroHidden m2.rtuState
  trunkInv : TrunkWeightsAndZeroTraces (State.initial probeCfg seed).trunk m2.trunk 1
  planP2 : PrefixP2 a0 a1 probeZeroLatent s1 1 m2.planner
  trackIdle : m2.planner.track = .idle
  prevEq : ∃ rf, m2.prevStep =
    some ⟨rf, probeZeroLatent, a1, oneUnit, oneUnit,
      v2OptionTargetProbs probeCfg (singletonMask2 a1) a1⟩

private structure RegimeShiftT1Inv (seed : UInt64) (a0 : Fin 2)
    (inp0 : ControlStepInput probeCfg.controlDim probeCfg.maxActions)
    (m1 : State probeCfg) : Prop where
  hF0 : FeatsZeroLatent inp0.features
  hR0F : inp0.reward.Finite
  hR0 : |numerical32 inp0.reward| ≤ 0
  ctrlEq : m1.control = ((RealSwiftSarsaState.initial defaultSarsaConfig 17
    ⟨2, by decide⟩).step inp0).1
  epsEq : m1.control.epsilon = defaultSarsaConfig.initialEpsilon
  rngEq : m1.controlRng.val = Rng.advance 3 (v2SeedToRng seed)
  rtuPEq : m1.rtuParams = (State.initial probeCfg seed).rtuParams
  rtuZero : RtuZeroHidden m1.rtuState
  trunkInv : TrunkWeightsAndZeroTraces (State.initial probeCfg seed).trunk m1.trunk 0
  planP1 : PrefixP1 a0 probeZeroLatent m1.planner
  trackExec : ∃ opt0 : Fin probeCfg.optionCount, m1.planner.track = .executing opt0.val
  prevEq : ∃ (rf0 : Vector Acorn.DiagonalRtu.Finite32 probeCfg.rtuFeatureDim)
    (beh0 tgt0 : UnitProb),
    m1.prevStep = some ⟨rf0, probeZeroLatent, a0, beh0, tgt0,
      v2OptionTargetProbs probeCfg (ActionMask.all probeCfg.maxActions) a0⟩

private structure RegimeShiftT3Inv (seed : UInt64) (t1' a0 a1 : Fin 2) (s1 : ℚ)
    (inp0 inp1 inp2 : ControlStepInput probeCfg.controlDim probeCfg.maxActions)
    (m2 m3 : State probeCfg) : Prop where
  inv2 : RegimeShiftT2Inv seed t1' a0 a1 s1 inp0 inp1 m2
  hF2 : FeatsZeroLatent inp2.features
  hR2F : inp2.reward.Finite
  hR2 : |numerical32 inp2.reward| ≤ 0
  ctrlEq : m3.control = (m2.control.step inp2).1
  epsEq : m3.control.epsilon = defaultSarsaConfig.initialEpsilon
  rngEq : m3.controlRng.val = Rng.advance 9 (v2SeedToRng seed)
  rtuPEq : m3.rtuParams = (State.initial probeCfg seed).rtuParams
  rtuZero : RtuZeroHidden m3.rtuState
  trunkInv : TrunkWeightsAndZeroTraces (State.initial probeCfg seed).trunk m3.trunk 2
  planP3 : PrefixP3 a0 a1 probeZeroLatent probeZeroLatent s1 1 m3.planner
  trackExec : ∃ opt2 : Fin probeCfg.optionCount, m3.planner.track = .executing opt2.val
  prevEq : ∃ (rf2 : Vector Acorn.DiagonalRtu.Finite32 probeCfg.rtuFeatureDim)
    (beh2 tgt2 : UnitProb),
    m3.prevStep = some ⟨rf2, probeZeroLatent, t1', beh2, tgt2,
      v2OptionTargetProbs probeCfg (ActionMask.all probeCfg.maxActions) t1'⟩

private theorem regimeShift_v2_t0_step_of (seed : UInt64) (t1 t2 : Fin 2)
    (π : ActionPerm binaryProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel binaryProbeInterface)
    (m0 : State probeCfg) (hm0 : m0 = State.initial probeCfg seed)
    (p0 : PolyPercept binaryProbeInterface)
    (hp0Eq : p0 = (permutePolyWorld π (relabelPolyWorld σ
      (regimeShiftProbeWorld (t1, t2)))).percept regimeShiftStart)
    (a0 : Fin 2) (m1 : State probeCfg)
    (hAct0 : a0 = (step probeCfg m0 p0.obs p0.reward p0.available p0.signals).1)
    (hM1Eq : m1 = (step probeCfg m0 p0.obs p0.reward p0.available p0.signals).2.1) :
    ∃ inp0 : ControlStepInput probeCfg.controlDim probeCfg.maxActions,
      RegimeShiftT1Inv seed a0 inp0 m1 := by
  have hp0 : p0 = regimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions)
      Binary32.zero :=
    hp0Eq.trans (permute_relabel_rs_all π σ Binary32.zero)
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
  refine ⟨inp0, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨opt0, ?_⟩,
    ⟨fwd0.rtuFeatsFinite, sel0.1.behaviorProb, tgt0, ?_⟩⟩⟩
  · rw [hInF0, hFwd0Eq, hFwd0.2.1]; exact zeroBiasFeatures_featsZeroLatent
  · rw [hInR0, hRew0]; exact binary32_zero_finite
  · rw [hInR0, hRew0, binary32_zero_numerical, abs_zero]
  · rw [hM1Eq, hStepC0, hM0Ctrl]; rfl
  · rw [hM1Eq, hStepC0, sarsa_step_eps_eq, hM0Ctrl]; rfl
  · rw [hM1Eq, hStepRng0, hSel0, selectMaskedAction_rng_advance_bin, hM0Rng]
  · rw [hM1Eq, hRtuP0, hm0]
  · rw [hM1Eq, hRtuS0]; exact hFwd0.2.2
  · rw [hM1Eq, hStepTr0 hNone0, hm0]
    exact trunkWeightsAndZeroTraces_initial probeCfg seed
  · rw [hM1Eq, hPl0Eq, hM0Plan, hFwd0.1, ← hAct0]
    exact planner_t0_step a0 probeZeroLatent probeZeroLatent_zero p0.available tr0 hTr0
  · rw [hM1Eq]; exact hOpt0
  · rw [hM1Eq, hStepPrev0, hZ0Eq, hA0Sel, hMask0]

private theorem regimeShift_v2_t0_step_core (seed : UInt64) (t1 t2 : Fin 2)
    (π : ActionPerm binaryProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel binaryProbeInterface)
    (m0 : State probeCfg)
    (hm0Ag : (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface seed).initial = m0)
    (hm0 : m0 = State.initial probeCfg seed) :
    let W' := permutePolyWorld π (relabelPolyWorld σ (regimeShiftProbeWorld (t1, t2)))
    let ag := wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface seed
    let pair1 := PolyKernel.loop W' ag regimeShiftStart 1
    ∃ (a0 : Fin 2) (inp0 : ControlStepInput probeCfg.controlDim probeCfg.maxActions),
      pair1.1 = (1, π.invFun a0, ⟨0, by decide⟩) ∧ RegimeShiftT1Inv seed a0 inp0 pair1.2 := by
  intro W' ag pair1
  let p0 := W'.percept regimeShiftStart
  let out0 := ag.act m0 p0
  have hPair1 : pair1 = (W'.step regimeShiftStart out0.1, out0.2) :=
    loop_one_eq_rs W' ag regimeShiftStart m0 hm0Ag out0 rfl
  obtain ⟨inp0, hInv1⟩ := regimeShift_v2_t0_step_of seed t1 t2 π σ m0 hm0 p0 rfl out0.1 pair1.2
    (wireFactoryPolyAgent_regimeShift_act_fst seed m0 p0)
    ((congrArg Prod.snd hPair1).trans (wireFactoryPolyAgent_regimeShift_act_snd seed m0 p0))
  exact ⟨out0.1, inp0, congrArg Prod.fst hPair1, hInv1⟩

private theorem regimeShift_v2_t0_step (seed : UInt64) (t1 t2 : Fin 2)
    (π : ActionPerm binaryProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel binaryProbeInterface) :
    let W' := permutePolyWorld π (relabelPolyWorld σ (regimeShiftProbeWorld (t1, t2)))
    let ag := wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface seed
    let pair1 := PolyKernel.loop W' ag regimeShiftStart 1
    ∃ (a0 : Fin 2) (inp0 : ControlStepInput probeCfg.controlDim probeCfg.maxActions),
      pair1.1 = (1, π.invFun a0, ⟨0, by decide⟩) ∧ RegimeShiftT1Inv seed a0 inp0 pair1.2 :=
  regimeShift_v2_t0_step_core seed t1 t2 π σ (State.initial probeCfg seed)
    (v2WireFactory_init_eq binaryProbeWireInterface seed) rfl

private theorem regimeShift_v2_t1_step_of (seed : UInt64) (t1 t2 : Fin 2)
    (π : ActionPerm binaryProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel binaryProbeInterface)
    (m1 : State probeCfg) (a0 : Fin 2)
    (inp0 : ControlStepInput probeCfg.controlDim probeCfg.maxActions)
    (hInv1 : RegimeShiftT1Inv seed a0 inp0 m1)
    (p1 : PolyPercept binaryProbeInterface)
    (hp1Eq : p1 = (permutePolyWorld π (relabelPolyWorld σ
      (regimeShiftProbeWorld (t1, t2)))).percept (1, π.invFun a0, ⟨0, by decide⟩))
    (m2 : State probeCfg)
    (hM2Eq : m2 = (step probeCfg m1 p1.obs p1.reward p1.available p1.signals).2.1) :
    ∃ (s1 : ℚ) (inp1 : ControlStepInput probeCfg.controlDim probeCfg.maxActions),
      RegimeShiftT2Inv seed (π.toFun t1) a0 (otherFin2 a0) s1 inp0 inp1 m2 := by
  obtain ⟨opt0, hTrack1⟩ := hInv1.trackExec
  obtain ⟨rf0, beh0, tgt0, hPrev1⟩ := hInv1.prevEq
  let t1' : Fin 2 := π.toFun t1
  let s0 : Fin 2 := π.invFun a0
  have hIff : (s0 = t1) ↔ (a0 = t1') := by
    constructor
    · intro h; dsimp only [t1']; rw [← h]; exact (π.right_inv a0).symm
    · intro h; dsimp only [s0]; rw [h]; exact π.left_inv t1
  have hp1 : p1 = regimeShiftPercept (singletonMask2 (otherFin2 a0))
      (if a0 = t1' then Binary32.one else Binary32.one.negate) := by
    have hR : (if s0 = t1 then Binary32.one else Binary32.one.negate) =
        (if a0 = t1' then Binary32.one else Binary32.one.negate) := by
      by_cases h : a0 = t1'
      · rw [ite_eq_left h, ite_eq_left (hIff.mpr h)]
      · rw [ite_eq_right h, ite_eq_right (fun h1 => h (hIff.mp h1))]
    have h1 : permutePolyPercept π (relabelPolyPercept σ
        (regimeShiftPercept (singletonMask2 (otherFin2 s0))
          (if s0 = t1 then Binary32.one else Binary32.one.negate))) =
        regimeShiftPercept (singletonMask2 (otherFin2 a0))
          (if a0 = t1' then Binary32.one else Binary32.one.negate) :=
      (congrArg (permutePolyPercept π) (relabelPolyPercept_regimeShift σ _ _)).trans
        (congrArg₂ regimeShiftPercept (permuteActionMask_singleton2_other π a0) hR)
    exact hp1Eq.trans h1
  have hMask1 : p1.available = singletonMask2 (otherFin2 a0) := congrArg PolyPercept.available hp1
  have hRew1 : p1.reward = if a0 = t1' then Binary32.one else Binary32.one.negate :=
    congrArg PolyPercept.reward hp1
  have hObs1 : p1.obs = AgentV2SensitivityFloat.emptyObs 0 0 := by rw [hp1]; rfl
  have hFwd1 := encodeAndForward_zeroLatent_of_emptyObs probeCfg rfl m1 hInv1.rtuZero
    (trunkWeightsAndZeroTraces_zeroBias hInv1.trunkInv) p1.obs hObs1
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
  have hSarsaZero := (regimeShift_sarsa_t0_to_t6 inp0 inp0 inp0 inp0 inp0 inp0
    hInv1.hF0 hInv1.hF0 hInv1.hF0 hInv1.hF0 hInv1.hF0 hInv1.hF0
    hInv1.hR0F hInv1.hR0 hInv1.hR0F (hInv1.hR0.trans q_zero_le_1) hInv1.hR0F hInv1.hR0
    hInv1.hR0F (hInv1.hR0.trans q_zero_le_16) hInv1.hR0F hInv1.hR0 hInv1.hR0F hInv1.hR0).1
  have hM1W : ∀ k : Fin 16,
      let w := ((m1.control.heads.get prev1.action).slots.get
        ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).weight.value
      w.Finite ∧ numerical32 w = 0 := by
    have hRaw := hSarsaZero _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) a0
    rw [← hInv1.ctrlEq] at hRaw
    exact hRaw
  have hUpd1 := updateTrunkAndRtu_preserves_probeCfg seed 0 (by decide) m1 prev1 tdErr1
    hInv1.rtuPEq hInv1.trunkInv hM1W
  let s1 : ℚ := if a0 = t1' then 1 else -1
  obtain ⟨hS, hR1FinRaw, hR1NumRaw, hR1AbsRaw⟩ := signed_rew1_props (a0 = t1')
  have hSOr : s1 = 1 ∨ s1 = -1 := by
    rcases hS with ⟨_, h⟩ | ⟨_, h⟩ <;> [left; right] <;> exact h
  have hR1Fin : p1.reward.Finite := hRew1.symm ▸ hR1FinRaw
  have hR1Num : numerical32 p1.reward = s1 * 1 := hRew1.symm ▸ hR1NumRaw
  have hR1Abs : |numerical32 p1.reward| ≤ 1 := hRew1.symm ▸ hR1AbsRaw
  have hProjR1 : numerical32 (Bounded32.project rewardRange p1.reward).value = s1 * 1 :=
    (project_rewardRange_num p1.reward hR1Fin (hR1Abs.trans q_one_le_64)).trans hR1Num
  have hZ1Eq : fwd1.zLatent = probeZeroLatent := by rw [hFwd1Eq]; exact hFwd1.1
  have hA1Sel : sel1.1.action = otherFin2 a0 := by
    rw [hSel1Eq, hInv1.epsEq, hMask1]; exact hSel1.1
  have hB1Sel : sel1.1.behaviorProb = oneUnit := by
    rw [hSel1Eq, hInv1.epsEq, hMask1]; exact hSel1.2.1
  have hT1Sel : tgt1 = oneUnit := by
    rw [hTgt1Eq, hA1Sel, hMask1]; exact hSel1.2.2.2.2
  refine ⟨s1, inp1, ⟨otherFin2_ne a0, hS, hInv1.hF0, ?_, hInv1.hR0F, hInv1.hR0,
    hInR1.symm ▸ hR1Fin, hInR1.symm ▸ hR1Abs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hInF1, hFwd1Eq, hFwd1.2.1]; exact zeroBiasFeatures_featsZeroLatent
  · rw [hM2Eq, hStepC1, hInv1.ctrlEq]; rfl
  · rw [hM2Eq, hStepC1, sarsa_step_eps_eq, hInv1.epsEq]
  · rw [hM2Eq, hStepRng1, hSel1Eq, selectMaskedAction_rng_advance_bin, hInv1.rngEq,
      ← Rng.advance_add]
  · rw [hM2Eq, hRtuP1']; exact hUpd1.1
  · rw [hM2Eq, hRtuS1']; exact hFwd1.2.2
  · rw [hM2Eq, hTrkUpd1]; exact hUpd1.2
  · rw [hM2Eq, hPl1Eq, hFwd1.1]
    exact planner_t1_step m1.planner a0 (otherFin2 a0) (otherFin2_ne a0) probeZeroLatent
      probeZeroLatent probeZeroLatent_zero hInv1.planP1 p1.available
      (Bounded32.project rewardRange p1.reward) s1 1 hSOr q_zero_le_1 q_one_le_30 hProjR1
      beh0 tgt0 _ _ trEv1
  · rw [hM2Eq]; exact hTrk1'
  · refine ⟨fwd1.rtuFeatsFinite, ?_⟩
    rw [hM2Eq, hStepPrev1, hZ1Eq, hA1Sel, hB1Sel, hT1Sel, hMask1]

private theorem regimeShift_v2_t1_step (seed : UInt64) (t1 t2 : Fin 2)
    (π : ActionPerm binaryProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel binaryProbeInterface)
    (m1 : State probeCfg) (a0 : Fin 2)
    (inp0 : ControlStepInput probeCfg.controlDim probeCfg.maxActions)
    (hInv1 : RegimeShiftT1Inv seed a0 inp0 m1) :
    let W' := permutePolyWorld π (relabelPolyWorld σ (regimeShiftProbeWorld (t1, t2)))
    let ag := wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface seed
    let p1 := W'.percept (1, π.invFun a0, ⟨0, by decide⟩)
    let out1 := ag.act m1 p1
    ∃ (s1 : ℚ) (inp1 : ControlStepInput probeCfg.controlDim probeCfg.maxActions),
      W'.step (1, π.invFun a0, ⟨0, by decide⟩) out1.1 =
        (2, π.invFun a0, ⟨0, by decide⟩) ∧
        RegimeShiftT2Inv seed (π.toFun t1) a0 (otherFin2 a0) s1 inp0 inp1 out1.2 := by
  intro W' ag p1 out1
  obtain ⟨s1, inp1, hInv⟩ := regimeShift_v2_t1_step_of seed t1 t2 π σ m1 a0 inp0 hInv1 p1 rfl
    out1.2 (wireFactoryPolyAgent_regimeShift_act_snd seed m1 p1)
  exact ⟨s1, inp1, rfl, hInv⟩

private theorem regimeShift_v2_t2_step_of (seed : UInt64) (t1 t2 : Fin 2)
    (π : ActionPerm binaryProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel binaryProbeInterface)
    (hNoExp2 : seedExploresAt 2 v2SeedToRng seed = false)
    (a0 a1 : Fin 2) (s1 : ℚ)
    (inp0 inp1 : ControlStepInput probeCfg.controlDim probeCfg.maxActions)
    (m2 : State probeCfg) (hInv : RegimeShiftT2Inv seed (π.toFun t1) a0 a1 s1 inp0 inp1 m2)
    (p2 : PolyPercept binaryProbeInterface)
    (hp2Eq : p2 = (permutePolyWorld π (relabelPolyWorld σ
      (regimeShiftProbeWorld (t1, t2)))).percept (2, π.invFun a0, ⟨0, by decide⟩))
    (a2 : Fin 2) (m3 : State probeCfg)
    (hA2Eq : a2 = (step probeCfg m2 p2.obs p2.reward p2.available p2.signals).1)
    (hM3Eq : m3 = (step probeCfg m2 p2.obs p2.reward p2.available p2.signals).2.1) :
    ∃ inp2 : ControlStepInput probeCfg.controlDim probeCfg.maxActions,
      a2 = π.toFun t1 ∧ RegimeShiftT3Inv seed (π.toFun t1) a0 a1 s1 inp0 inp1 inp2 m2 m3 := by
  let t1' : Fin 2 := π.toFun t1
  have hp2 : p2 = regimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions)
      Binary32.zero :=
    hp2Eq.trans (permute_relabel_rs_all π σ Binary32.zero)
  have hMask2 : p2.available = ActionMask.all probeCfg.maxActions :=
    congrArg PolyPercept.available hp2
  have hRew2 : p2.reward = Binary32.zero := congrArg PolyPercept.reward hp2
  have hObs2 : p2.obs = AgentV2SensitivityFloat.emptyObs 0 0 := by rw [hp2]; rfl
  have hFwd2 := encodeAndForward_zeroLatent_of_emptyObs probeCfg rfl m2 hInv.rtuZero
    (trunkWeightsAndZeroTraces_zeroBias hInv.trunkInv) p2.obs hObs2
  obtain ⟨fwd2, hook2, sarsa2, plan2, blend2, sel2, tgt2, inp2, hFwd2Eq, hHook2Eq, hSarsa2Eq,
    hPlan2Eq, hBlend2Eq, hSel2Eq, _, hInF2, hInR2, hStepA2, hStepC2, hStepRng2, hStepPrev2, _⟩ :=
    step_uniform_projection_exists m2 p2.obs p2.reward p2.available p2.signals
  have hSarsa01 := regimeShift_sarsa_t0_to_t6 inp0 inp1 inp0 inp0 inp0 inp0
    hInv.hF0 hInv.hF1 hInv.hF0 hInv.hF0 hInv.hF0 hInv.hF0
    hInv.hR0F hInv.hR0 hInv.hR1F hInv.hR1 hInv.hR0F hInv.hR0
    hInv.hR0F (hInv.hR0.trans q_zero_le_16) hInv.hR0F hInv.hR0 hInv.hR0F hInv.hR0
  have hFZ2 : FeatsZeroLatent fwd2.controlFeats := by
    rw [hFwd2Eq, hFwd2.2.1]; exact zeroBiasFeatures_featsZeroLatent
  have hSV2 : ∀ a : Fin 2, (sarsa2.get a).Finite ∧ |numerical32 (sarsa2.get a)| ≤ 3 / 10000 :=
    fun a => by
      rw [hSarsa2Eq, hInv.ctrlEq]
      exact hSarsa01.2.1 fwd2.controlFeats (featsZeroLatent_bounded hFZ2) a
  have hPG2 := planner_t2_regimeShift_gap m2.planner a0 a1 t1' hInv.hNe
    probeZeroLatent fwd2.zLatent s1 hInv.hS hInv.planP2
  have hPVF2 : ∀ a : Fin 2, (plan2.get a).Finite := fun a => by
    rw [hPlan2Eq, plannerActionValues_get probeCfg m2.planner fwd2.zLatent a]
    exact ((m2.planner.actionValues.get a).eval fwd2.zLatent).legal.1
  have hPVB2 : ∀ a : Fin 2, |numerical32 (plan2.get a)| ≤ 1 := fun a => by
    rw [hPlan2Eq, plannerActionValues_get probeCfg m2.planner fwd2.zLatent a]; exact hPG2.2 a
  have hPGap2 : (8 / 1000 : ℚ) ≤
      numerical32 (plan2.get t1') - numerical32 (plan2.get (otherFin2 t1')) := by
    rw [hPlan2Eq, plannerActionValues_get probeCfg m2.planner fwd2.zLatent t1',
      plannerActionValues_get probeCfg m2.planner fwd2.zLatent (otherFin2 t1')]
    exact hPG2.1
  have hHook2 : hook2 = none :=
    hHook2Eq.trans (defaultActionBonus_idle probeCfg m2.planner fwd2.zLatent p2.available
      hInv.trackIdle)
  have hBlend2 := blended64_halfSum_gap sarsa2 plan2 t1' (3 / 10000) 1 (8 / 1000)
    q_3e4_le_1 q_one_le_5 q_blend_t2
    (fun a => (hSV2 a).1) (fun a => (hSV2 a).2) hPVF2 hPVB2 hPGap2
  have hPick2 : sel2.1.action = t1' := by
    rw [hSel2Eq, hBlend2Eq, hHook2, hMask2, hInv.epsEq, hInv.rngEq]
    exact selectMaskedAction_twoArm_gap_picks _ t1' (hBlend2.1 t1').1 (hBlend2.1 (otherFin2 t1')).1
      (hBlend2.1 t1').2 hBlend2.2 defaultSarsaConfig.initialEpsilon defaultSarsaConfig.targetEpsilon
      (Rng.advance 6 (v2SeedToRng seed))
      (by rw [defaultSarsaConfig_initialEpsilon_eq]; exact hNoExp2)
  have hOut2A : a2 = t1' := by rw [hA2Eq, hStepA2, hPick2]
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
        ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).weight.value
      w.Finite ∧ numerical32 w = 0 := by
    have hRaw := hSarsa01.1 _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) a1
    rw [← hInv.ctrlEq] at hRaw
    exact hRaw
  have hUpd2 := updateTrunkAndRtu_preserves_probeCfg seed 1 (by decide) m2 prev2 tdErr2 hInv.rtuPEq
    hInv.trunkInv hM2W
  have hSOr : s1 = 1 ∨ s1 = -1 := by
    rcases hInv.hS with ⟨_, h⟩ | ⟨_, h⟩ <;> [left; right] <;> exact h
  have hProjR2 : numerical32 (Bounded32.project rewardRange p2.reward).value = 0 := by
    rw [hRew2]; exact proj_zero_num
  have hZ2Eq : fwd2.zLatent = probeZeroLatent := by rw [hFwd2Eq]; exact hFwd2.1
  refine ⟨inp2, hOut2A, ⟨hInv, hInF2.symm ▸ hFZ2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨opt2, ?_⟩, ⟨fwd2.rtuFeatsFinite, sel2.1.behaviorProb, tgt2, ?_⟩⟩⟩
  · rw [hInR2, hRew2]; exact binary32_zero_finite
  · rw [hInR2, hRew2, binary32_zero_numerical, abs_zero]
  · rw [hM3Eq, hStepC2]
  · rw [hM3Eq, hStepC2, sarsa_step_eps_eq, hInv.epsEq]
  · rw [hM3Eq, hStepRng2, hSel2Eq, selectMaskedAction_rng_advance_bin, hInv.rngEq,
      ← Rng.advance_add]
  · rw [hM3Eq, hRtuP2]; exact hUpd2.1
  · rw [hM3Eq, hRtuS2]; exact hFwd2.2.2
  · rw [hM3Eq, hTrkUpd2]; exact hUpd2.2
  · rw [hM3Eq, hPl2Eq]
    exact planner_t2_step m2.planner a0 a1 hInv.hNe probeZeroLatent probeZeroLatent
      (encodeAndForwardCosted probeCfg m2 p2.obs).val.zLatent probeZeroLatent_zero
      probeZeroLatent_zero s1 1 hSOr q_zero_le_1 q_one_le_30 hInv.planP2 p2.available
      (Bounded32.project rewardRange p2.reward) hProjR2 _ _ trEv2
  · rw [hM3Eq]; exact hTrk2
  · rw [hM3Eq, hStepPrev2, hZ2Eq, hPick2, hMask2]

private theorem regimeShift_v2_t2_step (seed : UInt64) (t1 t2 : Fin 2)
    (π : ActionPerm binaryProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel binaryProbeInterface)
    (hNoExp2 : seedExploresAt 2 v2SeedToRng seed = false)
    (a0 a1 : Fin 2) (s1 : ℚ)
    (inp0 inp1 : ControlStepInput probeCfg.controlDim probeCfg.maxActions)
    (m2 : State probeCfg) (hInv : RegimeShiftT2Inv seed (π.toFun t1) a0 a1 s1 inp0 inp1 m2) :
    let W' := permutePolyWorld π (relabelPolyWorld σ (regimeShiftProbeWorld (t1, t2)))
    let ag := wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface seed
    let p2 := W'.percept (2, π.invFun a0, ⟨0, by decide⟩)
    let out2 := ag.act m2 p2
    ∃ inp2 : ControlStepInput probeCfg.controlDim probeCfg.maxActions,
      out2.1 = π.toFun t1 ∧
      W'.step (2, π.invFun a0, ⟨0, by decide⟩) out2.1 = (3, π.invFun a0, t1) ∧
      RegimeShiftT3Inv seed (π.toFun t1) a0 a1 s1 inp0 inp1 inp2 m2 out2.2 := by
  intro W' ag p2 out2
  obtain ⟨inp2, hOut2A, hInv3⟩ := regimeShift_v2_t2_step_of seed t1 t2 π σ hNoExp2 a0 a1 s1
    inp0 inp1 m2 hInv p2 rfl out2.1 out2.2
    (wireFactoryPolyAgent_regimeShift_act_fst seed m2 p2)
    (wireFactoryPolyAgent_regimeShift_act_snd seed m2 p2)
  have hStep3 : W'.step (2, π.invFun a0, ⟨0, by decide⟩) out2.1 = (3, π.invFun a0, t1) := by
    change (3, π.invFun a0, π.invFun out2.1) = (3, π.invFun a0, t1)
    rw [hOut2A]; exact congrArg (fun x => (3, π.invFun a0, x)) (π.left_inv t1)
  exact ⟨inp2, hOut2A, hStep3, hInv3⟩

private theorem planner_gap_eq {pl₁ pl₂ : SmdpPlannerState probeCfg.plannerConfig}
    (z : LatentVec probeCfg.plannerConfig.model.latentDim) (t2' : Fin 2)
    (h : (24 / 1000 : ℚ) ≤
      numerical32 ((pl₂.actionValues.get t2').eval z).value -
        numerical32 ((pl₂.actionValues.get (otherFin2 t2')).eval z).value ∧
      ∀ a : Fin 2, |numerical32 ((pl₂.actionValues.get a).eval z).value| ≤ 2)
    (hEq : pl₁ = pl₂) :
    (24 / 1000 : ℚ) ≤
      numerical32 ((pl₁.actionValues.get t2').eval z).value -
        numerical32 ((pl₁.actionValues.get (otherFin2 t2')).eval z).value ∧
      ∀ a : Fin 2, |numerical32 ((pl₁.actionValues.get a).eval z).value| ≤ 2 :=
  hEq.symm ▸ h

private theorem regimeShift_v2_t3_to_t6_of (seed : UInt64) (t1 t2 : Fin 2)
    (π : ActionPerm binaryProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel binaryProbeInterface)
    (hNoExp6 : seedExploresAt 6 v2SeedToRng seed = false)
    (a0 a1 : Fin 2) (s1 : ℚ)
    (inp0 inp1 inp2 : ControlStepInput probeCfg.controlDim probeCfg.maxActions)
    (m2 m3 : State probeCfg)
    (hInv3 : RegimeShiftT3Inv seed (π.toFun t1) a0 a1 s1 inp0 inp1 inp2 m2 m3)
    (p3 p4 p5 p6 : PolyPercept binaryProbeInterface)
    (hp3Eq : p3 = (permutePolyWorld π (relabelPolyWorld σ
      (regimeShiftProbeWorld (t1, t2)))).percept (3, π.invFun a0, t1))
    (hp4Eq : p4 = (permutePolyWorld π (relabelPolyWorld σ
      (regimeShiftProbeWorld (t1, t2)))).percept (4, π.invFun a0, t1))
    (hp5Eq : p5 = (permutePolyWorld π (relabelPolyWorld σ
      (regimeShiftProbeWorld (t1, t2)))).percept (5, π.invFun a0, t1))
    (hp6Eq : p6 = (permutePolyWorld π (relabelPolyWorld σ
      (regimeShiftProbeWorld (t1, t2)))).percept (6, π.invFun a0, t1))
    (a3 a4 a5 a6 : Fin 2) (m4 m5 m6 : State probeCfg)
    (hA3 : a3 = (step probeCfg m3 p3.obs p3.reward p3.available p3.signals).1)
    (hM4 : m4 = (step probeCfg m3 p3.obs p3.reward p3.available p3.signals).2.1)
    (hA4 : a4 = (step probeCfg m4 p4.obs p4.reward p4.available p4.signals).1)
    (hM5 : m5 = (step probeCfg m4 p4.obs p4.reward p4.available p4.signals).2.1)
    (hA5 : a5 = (step probeCfg m5 p5.obs p5.reward p5.available p5.signals).1)
    (hM6 : m6 = (step probeCfg m5 p5.obs p5.reward p5.available p5.signals).2.1)
    (hA6 : a6 = (step probeCfg m6 p6.obs p6.reward p6.available p6.signals).1) :
    a6 = π.toFun t2 := by
  have hInv := hInv3.inv2
  obtain ⟨opt2, hTrack3⟩ := hInv3.trackExec
  obtain ⟨rf2, beh2, tgt2, hPrev3⟩ := hInv3.prevEq
  let t1' : Fin 2 := π.toFun t1
  let t2' : Fin 2 := π.toFun t2
  have hIff2 : (t1 = t2) ↔ (t1' = t2') := by
    constructor
    · intro h; dsimp only [t1', t2']; rw [h]
    · intro h; rw [← π.left_inv t1, ← π.left_inv t2]; exact congrArg π.invFun h
  have hp3 : p3 = regimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions)
      (if t1 = t2 then b32_16 else b32_neg16) :=
    hp3Eq.trans (permute_relabel_rs_all π σ _)
  have hp4 : p4 = regimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions)
      Binary32.zero :=
    hp4Eq.trans (permute_relabel_rs_all π σ Binary32.zero)
  have hp5 : p5 = regimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions)
      Binary32.zero :=
    hp5Eq.trans (permute_relabel_rs_all π σ Binary32.zero)
  have hp6 : p6 = regimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions)
      Binary32.zero :=
    hp6Eq.trans (permute_relabel_rs_all π σ Binary32.zero)
  have hRew3 : p3.reward = if t1' = t2' then b32_16 else b32_neg16 := by
    rw [congrArg PolyPercept.reward hp3]
    by_cases h : t1' = t2'
    · rw [ite_eq_left h, ite_eq_left (hIff2.mpr h)]; rfl
    · rw [ite_eq_right h, ite_eq_right (fun h1 => h (hIff2.mp h1))]; rfl
  have hRew4 : p4.reward = Binary32.zero := congrArg PolyPercept.reward hp4
  have hRew5 : p5.reward = Binary32.zero := congrArg PolyPercept.reward hp5
  have hMask6 : p6.available = ActionMask.all probeCfg.maxActions :=
    congrArg PolyPercept.available hp6
  have hObs3 : p3.obs = regimeShiftEmptyObs := congrArg PolyPercept.obs hp3
  have hObs4 : p4.obs = regimeShiftEmptyObs := congrArg PolyPercept.obs hp4
  have hObs5 : p5.obs = regimeShiftEmptyObs := congrArg PolyPercept.obs hp5
  let prev3 : PrevStep probeCfg :=
    ⟨rf2, probeZeroLatent, t1', beh2, tgt2,
      v2OptionTargetProbs probeCfg (ActionMask.all probeCfg.maxActions) t1'⟩
  have hCtrl3' : m3.control = ((((RealSwiftSarsaState.initial defaultSarsaConfig 17
      ⟨2, by decide⟩).step inp0).1.step inp1).1.step inp2).1 := by
    rw [hInv3.ctrlEq, hInv.ctrlEq]; rfl
  have hSarsa3 := (regimeShift_sarsa_t0_to_t6 inp0 inp1 inp2 inp0 inp0 inp0
    hInv.hF0 hInv.hF1 hInv3.hF2 hInv.hF0 hInv.hF0 hInv.hF0
    hInv.hR0F hInv.hR0 hInv.hR1F hInv.hR1 hInv3.hR2F hInv3.hR2
    hInv.hR0F (hInv.hR0.trans q_zero_le_16) hInv.hR0F hInv.hR0 hInv.hR0F hInv.hR0).1
  have hM3W : ∀ k : Fin 16,
      let w := ((m3.control.heads.get prev3.action).slots.get
        ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).weight.value
      w.Finite ∧ numerical32 w = 0 := by
    have hRaw := hSarsa3 _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_self ..)))) t1'
    rw [← hCtrl3'] at hRaw
    exact hRaw
  obtain ⟨inp3, rf3, beh3, tgt3, trEv3, hF3, hR3Eq, hC4, hE4, hRng4, hRP4, hRZ4, hT4, hPrev4,
    hPl4⟩ := regimeShift_empty_some_step_of seed 2 9 (by decide) m3 prev3 p3 hPrev3 rfl hObs3
      hInv3.epsEq hInv3.rngEq hInv3.rtuPEq hInv3.rtuZero hInv3.trunkInv hM3W a3 m4 hA3 hM4
  have hTrk4 : m4.planner.track = .idle := by
    rw [hM4]
    exact step_track_exec_to_idle m3 opt2 hTrack3 p3.obs p3.reward p3.available p3.signals
  let s3 : ℚ := if t1' = t2' then 1 else -1
  obtain ⟨hS3, hR3FinRaw, hR3NumRaw, hR3AbsRaw⟩ := signed_rew16_props (t1' = t2')
  have hR3Fin : inp3.reward.Finite := (hR3Eq.trans hRew3).symm ▸ hR3FinRaw
  have hR3Num : numerical32 p3.reward = s3 * 16 := hRew3.symm ▸ hR3NumRaw
  have hR3Abs : |numerical32 inp3.reward| ≤ 16 := (hR3Eq.trans hRew3).symm ▸ hR3AbsRaw
  let prev4 : PrevStep probeCfg :=
    ⟨rf3, probeZeroLatent, a3, beh3, tgt3, v2OptionTargetProbs probeCfg p3.available a3⟩
  have hCtrl4' : m4.control = (((((RealSwiftSarsaState.initial defaultSarsaConfig 17
      ⟨2, by decide⟩).step inp0).1.step inp1).1.step inp2).1.step inp3).1 := by
    rw [hC4, hCtrl3']; rfl
  have hSarsa4 := (regimeShift_sarsa_t0_to_t6 inp0 inp1 inp2 inp3 inp0 inp0
    hInv.hF0 hInv.hF1 hInv3.hF2 hF3 hInv.hF0 hInv.hF0
    hInv.hR0F hInv.hR0 hInv.hR1F hInv.hR1 hInv3.hR2F hInv3.hR2 hR3Fin hR3Abs
    hInv.hR0F hInv.hR0 hInv.hR0F hInv.hR0).1
  have hM4W : ∀ k : Fin 16,
      let w := ((m4.control.heads.get prev4.action).slots.get
        ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).weight.value
      w.Finite ∧ numerical32 w = 0 := by
    have hRaw := hSarsa4 _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))))) a3
    rw [← hCtrl4'] at hRaw
    exact hRaw
  obtain ⟨inp4, rf4, beh4, tgt4, trEv4, hF4, hR4Eq, hC5, hE5, hRng5, hRP5, hRZ5, hT5, hPrev5,
    hPl5⟩ := regimeShift_empty_some_step_of seed 3 12 (by decide) m4 prev4 p4 hPrev4 rfl hObs4
      hE4 hRng4 hRP4 hRZ4 hT4 hM4W a4 m5 hA4 hM5
  obtain ⟨opt4, hTrk5Raw⟩ :=
    step_track_idle_to_exec m4 hTrk4 p4.obs p4.reward p4.available p4.signals
  have hTrk5 : m5.planner.track = .executing opt4.val := by rw [hM5]; exact hTrk5Raw
  have hR4Fin : inp4.reward.Finite := by rw [hR4Eq, hRew4]; exact binary32_zero_finite
  have hR4Abs : |numerical32 inp4.reward| ≤ 0 := by
    rw [hR4Eq, hRew4, binary32_zero_numerical, abs_zero]
  let prev5 : PrevStep probeCfg :=
    ⟨rf4, probeZeroLatent, a4, beh4, tgt4, v2OptionTargetProbs probeCfg p4.available a4⟩
  have hCtrl5' : m5.control = ((((((RealSwiftSarsaState.initial defaultSarsaConfig 17
      ⟨2, by decide⟩).step inp0).1.step inp1).1.step inp2).1.step inp3).1.step inp4).1 := by
    rw [hC5, hCtrl4']; rfl
  have hSarsa5 := (regimeShift_sarsa_t0_to_t6 inp0 inp1 inp2 inp3 inp4 inp0
    hInv.hF0 hInv.hF1 hInv3.hF2 hF3 hF4 hInv.hF0
    hInv.hR0F hInv.hR0 hInv.hR1F hInv.hR1 hInv3.hR2F hInv3.hR2 hR3Fin hR3Abs hR4Fin hR4Abs
    hInv.hR0F hInv.hR0).1
  have hM5W : ∀ k : Fin 16,
      let w := ((m5.control.heads.get prev5.action).slots.get
        ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).weight.value
      w.Finite ∧ numerical32 w = 0 := by
    have hRaw := hSarsa5 _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))) a4
    rw [← hCtrl5'] at hRaw
    exact hRaw
  obtain ⟨inp5, _, _, _, trEv5, hF5, hR5Eq, hC6, hE6, hRng6, _, _, _, _, hPl6⟩ :=
    regimeShift_empty_some_step_of seed 4 15 (by decide) m5 prev5 p5 hPrev5 rfl hObs5
      hE5 hRng5 hRP5 hRZ5 hT5 hM5W a5 m6 hA5 hM6
  have hTrk6 : m6.planner.track = .idle := by
    rw [hM6]
    exact step_track_exec_to_idle m5 opt4 hTrk5 p5.obs p5.reward p5.available p5.signals
  have hR5Fin : inp5.reward.Finite := by rw [hR5Eq, hRew5]; exact binary32_zero_finite
  have hR5Abs : |numerical32 inp5.reward| ≤ 0 := by
    rw [hR5Eq, hRew5, binary32_zero_numerical, abs_zero]
  have hSarsaAll := regimeShift_sarsa_t0_to_t6 inp0 inp1 inp2 inp3 inp4 inp5
    hInv.hF0 hInv.hF1 hInv3.hF2 hF3 hF4 hF5
    hInv.hR0F hInv.hR0 hInv.hR1F hInv.hR1 hInv3.hR2F hInv3.hR2 hR3Fin hR3Abs hR4Fin hR4Abs
    hR5Fin hR5Abs
  obtain ⟨fwd6, hook6, sarsa6, plan6, blend6, sel6, _, _, hFwd6Eq, hHook6Eq, hSarsa6Eq, hPlan6Eq,
    hBlend6Eq, hSel6Eq, _, _, _, hStepA6, _, _, _, _⟩ :=
    step_uniform_projection_exists m6 p6.obs p6.reward p6.available p6.signals
  have hFB6 : FeatsBounded fwd6.controlFeats := by
    rw [hFwd6Eq]; exact encodeAndForward_controlFeats_bounded m6 p6.obs
  have hCtrl6 : m6.control = (((((((RealSwiftSarsaState.initial defaultSarsaConfig 17
      ⟨2, by decide⟩).step inp0).1.step inp1).1.step inp2).1.step inp3).1.step
      inp4).1.step inp5).1 := by
    rw [hC6, hCtrl5']; rfl
  have hSV6 : ∀ a : Fin 2, (sarsa6.get a).Finite ∧ |numerical32 (sarsa6.get a)| ≤ 5 / 1000 :=
    fun a => by rw [hSarsa6Eq, hCtrl6]; exact hSarsaAll.2.2 fwd6.controlFeats hFB6 a
  have hS1Or : s1 = 1 ∨ s1 = -1 := by
    rcases hInv.hS with ⟨_, h⟩ | ⟨_, h⟩ <;> [left; right] <;> exact h
  have hProjR3 : numerical32 (Bounded32.project rewardRange p3.reward).value = s3 * 16 :=
    (project_rewardRange_num p3.reward (hR3Eq ▸ hR3Fin)
      ((hR3Eq ▸ hR3Abs).trans q_16_le_64)).trans hR3Num
  have hProjR4 : numerical32 (Bounded32.project rewardRange p4.reward).value = 0 := by
    rw [hRew4]; exact proj_zero_num
  have hProjR5 : numerical32 (Bounded32.project rewardRange p5.reward).value = 0 := by
    rw [hRew5]; exact proj_zero_num
  have hPG6 := planner_t3_to_t6_regimeShift m3.planner a0 a1 t1' a3 a4 t2' hInv.hNe
    probeZeroLatent probeZeroLatent probeZeroLatent probeZeroLatent probeZeroLatent
    probeZeroLatent fwd6.zLatent
    probeZeroLatent_zero probeZeroLatent_zero probeZeroLatent_zero probeZeroLatent_zero
    probeZeroLatent_zero s1 s3 hS1Or hS3 hInv3.planP3
    p3.available p4.available p5.available
    (Bounded32.project rewardRange p3.reward) (Bounded32.project rewardRange p4.reward)
    (Bounded32.project rewardRange p5.reward) hProjR3 hProjR4 hProjR5
    beh2 tgt2 beh3 tgt3 beh4 tgt4
    prev3.optionTargetProbs prev4.optionTargetProbs prev5.optionTargetProbs
    (extractExternalCumulantsCosted probeCfg p3.signals).val
    (extractExternalCumulantsCosted probeCfg p4.signals).val
    (extractExternalCumulantsCosted probeCfg p5.signals).val
    trEv3 trEv4 trEv5
  have hPG6' := planner_gap_eq (pl₁ := m6.planner) fwd6.zLatent t2' hPG6
    (by rw [hPl6, hPl5, hPl4]; rfl)
  have hPVF6 : ∀ a : Fin 2, (plan6.get a).Finite := fun a => by
    rw [hPlan6Eq, plannerActionValues_get probeCfg m6.planner fwd6.zLatent a]
    exact ((m6.planner.actionValues.get a).eval fwd6.zLatent).legal.1
  have hPVB6 : ∀ a : Fin 2, |numerical32 (plan6.get a)| ≤ 2 := fun a => by
    rw [hPlan6Eq, plannerActionValues_get probeCfg m6.planner fwd6.zLatent a]
    exact hPG6'.2 a
  have hPGap6 : (24 / 1000 : ℚ) ≤
      numerical32 (plan6.get t2') - numerical32 (plan6.get (otherFin2 t2')) := by
    rw [hPlan6Eq, plannerActionValues_get probeCfg m6.planner fwd6.zLatent t2',
      plannerActionValues_get probeCfg m6.planner fwd6.zLatent (otherFin2 t2')]
    exact hPG6'.1
  have hHook6 : hook6 = none :=
    hHook6Eq.trans (defaultActionBonus_idle probeCfg m6.planner fwd6.zLatent p6.available hTrk6)
  have hBlend6 := blended64_halfSum_gap sarsa6 plan6 t2' (5 / 1000) 2 (24 / 1000)
    q_5e3_le_1 q_two_le_5 q_blend_t6
    (fun a => (hSV6 a).1) (fun a => (hSV6 a).2) hPVF6 hPVB6 hPGap6
  rw [hA6, hStepA6, hSel6Eq, hBlend6Eq, hHook6, hMask6, hE6, hRng6]
  exact selectMaskedAction_twoArm_gap_picks _ t2' (hBlend6.1 t2').1 (hBlend6.1 (otherFin2 t2')).1
    (hBlend6.1 t2').2 hBlend6.2 defaultSarsaConfig.initialEpsilon defaultSarsaConfig.targetEpsilon
    (Rng.advance 18 (v2SeedToRng seed))
    (by rw [defaultSarsaConfig_initialEpsilon_eq]; exact hNoExp6)

private theorem regimeShift_v2_t3_to_t6 (seed : UInt64) (t1 t2 : Fin 2)
    (π : ActionPerm binaryProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel binaryProbeInterface)
    (hNoExp6 : seedExploresAt 6 v2SeedToRng seed = false)
    (a0 a1 : Fin 2) (s1 : ℚ)
    (inp0 inp1 inp2 : ControlStepInput probeCfg.controlDim probeCfg.maxActions)
    (m2 m3 : State probeCfg)
    (hInv3 : RegimeShiftT3Inv seed (π.toFun t1) a0 a1 s1 inp0 inp1 inp2 m2 m3) :
    let W' := permutePolyWorld π (relabelPolyWorld σ (regimeShiftProbeWorld (t1, t2)))
    let ag := wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface seed
    let out3 := ag.act m3 (W'.percept (3, π.invFun a0, t1))
    let out4 := ag.act out3.2 (W'.percept (4, π.invFun a0, t1))
    let out5 := ag.act out4.2 (W'.percept (5, π.invFun a0, t1))
    let a6 := (ag.act out5.2 (W'.percept (6, π.invFun a0, t1))).1
    W'.step (3, π.invFun a0, t1) out3.1 = (4, π.invFun a0, t1) ∧
      W'.step (4, π.invFun a0, t1) out4.1 = (5, π.invFun a0, t1) ∧
      W'.step (5, π.invFun a0, t1) out5.1 = (6, π.invFun a0, t1) ∧
      a6 = π.toFun t2 := by
  intro W' ag out3 out4 out5 a6
  let p3 := W'.percept (3, π.invFun a0, t1)
  let p4 := W'.percept (4, π.invFun a0, t1)
  let p5 := W'.percept (5, π.invFun a0, t1)
  let p6 := W'.percept (6, π.invFun a0, t1)
  exact ⟨rfl, rfl, rfl, regimeShift_v2_t3_to_t6_of seed t1 t2 π σ hNoExp6 a0 a1 s1 inp0 inp1
    inp2 m2 m3 hInv3 p3 p4 p5 p6 rfl rfl rfl rfl out3.1 out4.1 out5.1 a6
    out3.2 out4.2 out5.2
    (wireFactoryPolyAgent_regimeShift_act_fst seed m3 p3)
    (wireFactoryPolyAgent_regimeShift_act_snd seed m3 p3)
    (wireFactoryPolyAgent_regimeShift_act_fst seed out3.2 p4)
    (wireFactoryPolyAgent_regimeShift_act_snd seed out3.2 p4)
    (wireFactoryPolyAgent_regimeShift_act_fst seed out4.2 p5)
    (wireFactoryPolyAgent_regimeShift_act_snd seed out4.2 p5)
    (wireFactoryPolyAgent_regimeShift_act_fst seed out5.2 p6)⟩

theorem v2WireFactory_regimeShift_joint_solves (seed : UInt64)
    (hNoExp : seedExploresAt2Or6 v2SeedToRng seed = false)
    (idx : Fin 2 × Fin 2)
    (π : ActionPerm binaryProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel binaryProbeInterface) :
    (π.invFun (PolyKernel.actionAt
      (permutePolyWorld π (relabelPolyWorld σ (regimeShiftProbeWorld idx)))
      (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface seed)
      regimeShiftStart 2)).val = idx.1.val ∧
    (π.invFun (PolyKernel.actionAt
      (permutePolyWorld π (relabelPolyWorld σ (regimeShiftProbeWorld idx)))
      (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface seed)
      regimeShiftStart 6)).val = idx.2.val := by
  rcases idx with ⟨t1, t2⟩
  have hNo2 : seedExploresAt 2 v2SeedToRng seed = false := by
    unfold seedExploresAt2Or6 at hNoExp; cases h : seedExploresAt 2 v2SeedToRng seed
    · rfl
    · rw [h, Bool.true_or] at hNoExp; cases hNoExp
  have hNo6 : seedExploresAt 6 v2SeedToRng seed = false := by
    unfold seedExploresAt2Or6 at hNoExp; cases h : seedExploresAt 6 v2SeedToRng seed
    · rfl
    · rw [h, Bool.or_true] at hNoExp; cases hNoExp
  let W' := permutePolyWorld π (relabelPolyWorld σ (regimeShiftProbeWorld (t1, t2)))
  let ag := wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface seed
  obtain ⟨a0, inp0, hS1, hInv1⟩ := regimeShift_v2_t0_step seed t1 t2 π σ
  let m1 := (PolyKernel.loop W' ag regimeShiftStart 1).2
  have hL1 : PolyKernel.loop W' ag regimeShiftStart 1 =
      ((1, π.invFun a0, ⟨0, by decide⟩), m1) := Prod.ext hS1 rfl
  obtain ⟨s1, inp1, hS2, hInv2⟩ := regimeShift_v2_t1_step seed t1 t2 π σ m1 a0 inp0 hInv1
  let m2 := (ag.act m1 (W'.percept (1, π.invFun a0, ⟨0, by decide⟩))).2
  have hL2 := loop_succ_eq_rs W' ag regimeShiftStart 1 _ m1 hL1 hS2
  obtain ⟨inp2, hOut2A, hS3, hInv3⟩ :=
    regimeShift_v2_t2_step seed t1 t2 π σ hNo2 a0 (otherFin2 a0) s1 inp0 inp1 m2 hInv2
  let m3 := (ag.act m2 (W'.percept (2, π.invFun a0, ⟨0, by decide⟩))).2
  have hL3 := loop_succ_eq_rs W' ag regimeShiftStart 2 _ m2 hL2 hS3
  have hT36 := regimeShift_v2_t3_to_t6 seed t1 t2 π σ hNo6 a0 (otherFin2 a0) s1 inp0 inp1 inp2
    m2 m3 hInv3
  have hL4 := loop_succ_eq_rs W' ag regimeShiftStart 3 _ m3 hL3 hT36.1
  have hL5 := loop_succ_eq_rs W' ag regimeShiftStart 4 _ _ hL4 hT36.2.1
  have hL6 := loop_succ_eq_rs W' ag regimeShiftStart 5 _ _ hL5 hT36.2.2.1
  refine ⟨?_, ?_⟩
  · rw [actionAt_of_loop_rs W' ag regimeShiftStart 2 _ m2 hL2]
    exact (congrArg (fun x => (π.invFun x).val) hOut2A).trans (congrArg Fin.val (π.left_inv t1))
  · rw [actionAt_of_loop_rs W' ag regimeShiftStart 6 _ _ hL6]
    exact (congrArg (fun x => (π.invFun x).val) hT36.2.2.2).trans
      (congrArg Fin.val (π.left_inv t2))

private theorem v2WireRegimeShift_work_le_env :
    v2StepWork probeCfg 0 0 (fun _ => 1) ≤
      (v2WireFactory.envelope binaryProbeWireInterface).maxStepWorkUnits.toNat := by
  rw [v2Envelope_maxStepWorkUnits_eq]
  exact v2StepWork_unit_linear probeCfg 0 0

private def regimeShiftTrackBCandidate {Seed : Type} (toSeed : Seed → UInt64) :
    TrackBCandidate Seed binaryProbeInterface where
  seeded := ⟨fun s => wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface (toSeed s)⟩
  costSite := AgentSite
  codec _ := exactCodecOfBoundedSite AgentSite.visit (stateFormat_boundedExact probeCfg)
  actCosted _ m p := v2ProbeStepCosted m p
  actMatches s m p := (v2ProbeStepCosted_matches m p).trans
    (wireFactoryPolyAgent_act_eq v2WireFactory binaryProbeWireInterface (toSeed s)
      (v2WireFactory_legal binaryProbeWireInterface) m p).symm
  stepWork _ κ := v2StepWork probeCfg 0 0 κ
  stepWithin _ κ m p := v2ProbeStepCosted_within κ m p

private def regimeShiftDetSpec : TrackBRungSpec Unit binaryProbeInterface where
  scope := .monolithicTrackB
  task := regimeShiftProbeTask
  maxBytes := v2WireProbeEnvelope.maxBytes
  maxEncodeWork := v2WireProbeEnvelope.maxEncodeWork
  maxDecodeWork := v2WireProbeEnvelope.maxDecodeWork
  maxMemoryBytes := v2WireProbeEnvelope.maxMemoryBytes
  maxWorkPerStep := v2WireProbeEnvelope.maxWorkPerStep
  cutoff := 3
  freezeWindow := 2
  cutoffPos := by decide
  beforeHorizon := by decide
  requirePerceiving := false
  publicSolvers := binaryProbePublicSolvers _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  constituents := binaryProbeEmptyConstituents
  naiveWiring := binaryProbeTrivialWiring _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)

private def regimeShiftHighProbSpec : TrackBHighProbSpec UInt64 binaryProbeInterface where
  scope := .monolithicTrackB
  family := regimeShiftProbeClass
  spec := PolyHighProbSpec.ofPolyTask regimeShiftProbeTask defaultProbeSeedDist (1 / 4)
    q_0_lt_quarter q_quarter_lt_one
  maxBytes := v2WireProbeEnvelope.maxBytes
  maxEncodeWork := v2WireProbeEnvelope.maxEncodeWork
  maxDecodeWork := v2WireProbeEnvelope.maxDecodeWork
  maxMemoryBytes := v2WireProbeEnvelope.maxMemoryBytes
  maxWorkPerStep := v2WireProbeEnvelope.maxWorkPerStep
  cutoff := 3
  freezeWindow := 2
  cutoffPos := by decide
  beforeHorizon := by decide
  requirePerceiving := false
  publicSolvers := binaryProbePublicSolvers _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  constituents := binaryProbeEmptyConstituents
  naiveWiring := binaryProbeTrivialWiring _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)

private def regimeShiftRegretSpec : TrackBExpectedRegretSpec UInt64 binaryProbeInterface where
  scope := .monolithicTrackB
  family := regimeShiftProbeClass
  spec := regimeShiftProbeExpectedRegretSpec defaultProbeSeedDist (1 / 4)
  maxHorizon := 6
  maxBytes := v2WireProbeEnvelope.maxBytes
  maxEncodeWork := v2WireProbeEnvelope.maxEncodeWork
  maxDecodeWork := v2WireProbeEnvelope.maxDecodeWork
  maxMemoryBytes := v2WireProbeEnvelope.maxMemoryBytes
  maxWorkPerStep := v2WireProbeEnvelope.maxWorkPerStep
  cutoff := 3
  freezeWindow := 2
  cutoffPos := by decide
  beforeHorizon := by decide
  horizonActive := le_rfl
  requirePerceiving := false
  publicSolvers := binaryProbePublicSolvers _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  constituents := binaryProbeEmptyConstituents
  naiveWiring := binaryProbeTrivialWiring _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)

private theorem rs_actionAt_id (idx : Fin 2 × Fin 2) (s : UInt64) (t : Nat) :
    PolyKernel.actionAt
      (permutePolyWorld (ActionPerm.id binaryProbeInterface.maxActions.word.toNat)
        (relabelPolyWorld (PolyObsRelabel.id binaryProbeInterface) (regimeShiftProbeWorld idx)))
      (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface s) regimeShiftStart t =
    PolyKernel.actionAt (regimeShiftProbeWorld idx)
      (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface s) regimeShiftStart t :=
  (actionAt_permutePolyWorld_id _ _ _ _).trans (actionAt_relabelPolyWorld_id _ _ _ _)

private theorem frame2_det_transfer
    {I : AcornVerif.Intent.Frame2.Interface} {F : AcornVerif.Intent.Frame2.WorldClass I}
    {C : AcornVerif.Intent.Frame2.Constituents I}
    {Seed : Type} {hor cut fw : Nat}
    {goal : (i : F.Index) → (Nat → (F.world i).State × I.Act) → Prop}
    {env : AcornVerif.Intent.Frame2.ResourceEnvelope}
    {ps : AcornVerif.Intent.Frame2.PublicSolvers I}
    {nw : AcornVerif.Intent.Frame2.NaiveWiring I C}
    {ag : Seed → AcornVerif.Intent.Frame2.Agent I}
    {sw₁ sw₂ : (s : Seed) → (ag s).Memory → AcornVerif.Intent.Frame2.Percept I → Nat}
    (hSW : ∀ s m p, sw₂ s m p ≤ env.maxWorkPerStep)
    (hM : frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := false,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .deterministic
          { Seed := Seed, horizon := hor, cutoff := cut, freezeWindow := fw,
            Goal := goal, envelope := env, publicSolvers := ps, naiveWiring := nw,
            candidate := ⟨ag, sw₁⟩ } }) :
    frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := false,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .deterministic
          { Seed := Seed, horizon := hor, cutoff := cut, freezeWindow := fw,
            Goal := goal, envelope := env, publicSolvers := ps, naiveWiring := nw,
            candidate := ⟨ag, sw₂⟩ } } := by
  have hBase := AcornVerif.Intent.Frame2.frame2_meets.mp hM
  refine AcornVerif.Intent.Frame2.frame2_meets.mpr
    ⟨fun _ _ _ _ => rfl, hBase.2.1, hBase.2.2.1, ?_,
    hBase.2.2.2.2.1, hBase.2.2.2.2.2.1, hBase.2.2.2.2.2.2.1,
    hBase.2.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.2.2⟩
  intro s; exact ⟨(hBase.2.2.2.1 s).1, fun m p => hSW s m p⟩

private theorem frame2_highProb_transfer
    {I : AcornVerif.Intent.Frame2.Interface} {F : AcornVerif.Intent.Frame2.WorldClass I}
    {C : AcornVerif.Intent.Frame2.Constituents I}
    {Seed : Type} {d₁ d₂ : AcornVerif.Intent.Frame2.SeedDist Seed}
    (hFp : ∀ Bad, d₂.failProb Bad = d₁.failProb Bad)
    {hor cut fw : Nat} {del : Rat}
    {goal : (i : F.Index) → (Nat → (F.world i).State × I.Act) → Prop}
    {env : AcornVerif.Intent.Frame2.ResourceEnvelope}
    {ps : AcornVerif.Intent.Frame2.PublicSolvers I}
    {nw : AcornVerif.Intent.Frame2.NaiveWiring I C}
    {ag : Seed → AcornVerif.Intent.Frame2.Agent I}
    {sw₁ sw₂ : (s : Seed) → (ag s).Memory → AcornVerif.Intent.Frame2.Percept I → Nat}
    (hSW : ∀ s m p, sw₂ s m p ≤ env.maxWorkPerStep)
    (hM : frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := false,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .highProb
          { Seed := Seed, dist := d₁, horizon := hor, cutoff := cut, freezeWindow := fw,
            failBound := del, Goal := goal, envelope := env, publicSolvers := ps,
            naiveWiring := nw, candidate := ⟨ag, sw₁⟩ } }) :
    frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := false,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .highProb
          { Seed := Seed, dist := d₂, horizon := hor, cutoff := cut, freezeWindow := fw,
            failBound := del, Goal := goal, envelope := env, publicSolvers := ps,
            naiveWiring := nw, candidate := ⟨ag, sw₂⟩ } } := by
  have hBase := AcornVerif.Intent.Frame2.frame2_meets.mp hM
  refine AcornVerif.Intent.Frame2.frame2_meets.mpr
    ⟨fun _ _ _ _ => rfl, hBase.2.1, hBase.2.2.1, ?_, ?_, hBase.2.2.2.2.2.1,
    hBase.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.2.1, ?_⟩
  · intro s; exact ⟨(hBase.2.2.2.1 s).1, fun m p => hSW s m p⟩
  · intro i; rw [hFp]; exact hBase.2.2.2.2.1 i
  · intro π σ i; rw [hFp]; exact hBase.2.2.2.2.2.2.2.2.2 π σ i

theorem v2WireFactory_regimeShift_meets_frame2_det :
    frame2Deliverable.record.Meets
      (regimeShiftWireFactoryDetView WireState v2WireProbeEnvelope 0 v2WireFactory) := by
  have hJoint : ∀ idx : Fin 2 × Fin 2,
      PolyJointRelabelTraceInvariant (regimeShiftProbeWorld idx) regimeShiftStart
        (regimeShiftProbeTask.Goal idx)
        (regimeShiftTrackBCandidate (fun _ : Unit => (0 : UInt64))).seeded.agent :=
    fun idx π σ _ => v2WireFactory_regimeShift_joint_solves 0 v2Seed0_noExplore26 idx π σ
  have hMeets : PolyDeterministicMeets regimeShiftProbeTask
      (regimeShiftTrackBCandidate (fun _ : Unit => (0 : UInt64))).seeded := fun _ idx => by
    have hId := hJoint idx (ActionPerm.id binaryProbeInterface.maxActions.word.toNat)
      (PolyObsRelabel.id binaryProbeInterface) ()
    exact ⟨(congrArg Fin.val (rs_actionAt_id idx 0 2)).symm.trans hId.1,
      (congrArg Fin.val (rs_actionAt_id idx 0 6)).symm.trans hId.2⟩
  have hTr : TrackBRungStatement regimeShiftDetSpec
      (regimeShiftTrackBCandidate (fun _ : Unit => (0 : UInt64))) :=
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
            regimeShiftProbe_freezes32_fails rival
              (free.freezesWithWindowOnClass regimeShiftProbeClass 3 2)
          beatsReactive := fun rival react =>
            regimeShiftProbe_freezes32_fails rival
              (react.freezesWithWindowOnClass regimeShiftProbeClass 3 2)
          beatsRewardOnly := fun h => Bool.noConfusion h
          beatsStopsLearning := fun rival _ t ht w hw post postLegal =>
            regimeShiftProbe_freezes32_fails _
              (((polyFreezeWindowAt_freezesWithWindowOnClass regimeShiftProbeClass t w rival
                post postLegal).mono_time ht).mono_window hw)
          beatsPublicSolver := fun stream _ =>
            regimeShiftProbe_freezes32_fails (binaryProbeOpenLoopComparator stream)
              ((binaryProbeOpenLoopComparator_experienceFree stream).freezesWithWindowOnClass
                regimeShiftProbeClass 3 2)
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
      stepWorkWithin := fun _ => v2WireRegimeShift_work_le_env }
  exact frame2_det_transfer (fun _ _ _ => le_rfl) (trackBRung_meets_frame2 hTr)

theorem v2WireFactory_regimeShift_meets_frame2_highProb :
    frame2Deliverable.record.Meets
      (regimeShiftWireFactoryHighProbView WireState v2WireProbeEnvelope
        defaultProbeIntentSeedDist (1 / 4) v2WireFactory) := by
  have hJoint : PolyJointRelabelHighProbInvariant regimeShiftHighProbSpec.spec
      (regimeShiftTrackBCandidate id).seeded := by
    intro π σ idx
    refine le_trans (defaultProbeSeedDist.failProb_mono fun s _ hNot => ?_)
      defaultProbeSeedDist_v2_failProb26_le
    cases hE : seedExploresAt2Or6 v2SeedToRng s with
    | true => rfl
    | false => exact False.elim (hNot (v2WireFactory_regimeShift_joint_solves s hE idx π σ))
  have hMeets : PolyMeetsHighProb regimeShiftHighProbSpec.spec
      (regimeShiftTrackBCandidate id).seeded := fun idx => by
    have hId := hJoint (ActionPerm.id binaryProbeInterface.maxActions.word.toNat)
      (PolyObsRelabel.id binaryProbeInterface) idx
    refine le_trans (defaultProbeSeedDist.failProb_mono fun s _ hNot hIdSol => ?_) hId
    exact hNot ⟨(congrArg Fin.val (rs_actionAt_id idx s 2)).symm.trans hIdSol.1,
      (congrArg Fin.val (rs_actionAt_id idx s 6)).symm.trans hIdSol.2⟩
  have hTr : TrackBHighProbStatement regimeShiftHighProbSpec (regimeShiftTrackBCandidate id) :=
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
            regimeShiftProbe_unionRivalMixture_highProb_fails
              (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
              (Nat.le_max_left _ _) q_0_lt_quarter q_quarter_lt_half defaultProbeSeedDist
              RivalSeed rivalDist rival hMix
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := hJoint
      codecWithin := fun _ =>
        ⟨Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
          (stateFormat_boundedExact probeCfg).bounds.bytesLeHeap⟩
      stepWorkWithin := fun _ => v2WireRegimeShift_work_le_env }
  have hDistFp : ∀ Bad : UInt64 → Prop,
      defaultProbeIntentSeedDist.failProb Bad =
        (ofFrame2SeedDist defaultProbeSeedDist).failProb Bad := fun Bad => by
    rw [ofFrame2SeedDist_failProb, ← toFrame2SeedDist_defaultProbeIntentSeedDist,
      toFrame2SeedDist_failProb]
  exact frame2_highProb_transfer hDistFp (fun _ _ _ => le_rfl) (trackBHighProb_meets_frame2 hTr)

private theorem frame2_expectedRegret_transfer
    {I : AcornVerif.Intent.Frame2.Interface} {F : AcornVerif.Intent.Frame2.WorldClass I}
    {C : AcornVerif.Intent.Frame2.Constituents I}
    {Seed : Type} {d₁ d₂ : AcornVerif.Intent.Frame2.SeedDist Seed}
    (hExp : ∀ f, d₂.expect f = d₁.expect f)
    {minH maxH cut fw : Nat}
    {reg : (i : F.Index) → Nat → (Nat → (F.world i).State × I.Act) → Rat}
    {bnd : Nat → Rat} {env : AcornVerif.Intent.Frame2.ResourceEnvelope}
    {ps : AcornVerif.Intent.Frame2.PublicSolvers I}
    {nw : AcornVerif.Intent.Frame2.NaiveWiring I C}
    {ag : Seed → AcornVerif.Intent.Frame2.Agent I}
    {sw₁ sw₂ : (s : Seed) → (ag s).Memory → AcornVerif.Intent.Frame2.Percept I → Nat}
    (hSW : ∀ s m p, sw₂ s m p ≤ env.maxWorkPerStep)
    (hM : frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := false,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .expectedRegret
          { Seed := Seed, dist := d₁, minHorizon := minH, maxHorizon := maxH,
            cutoff := cut, freezeWindow := fw, regret := reg, bound := bnd,
            envelope := env, publicSolvers := ps, naiveWiring := nw,
            candidate := ⟨ag, sw₁⟩ } }) :
    frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := false,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .expectedRegret
          { Seed := Seed, dist := d₂, minHorizon := minH, maxHorizon := maxH,
            cutoff := cut, freezeWindow := fw, regret := reg, bound := bnd,
            envelope := env, publicSolvers := ps, naiveWiring := nw,
            candidate := ⟨ag, sw₂⟩ } } := by
  have hBase := AcornVerif.Intent.Frame2.frame2_meets.mp hM
  refine AcornVerif.Intent.Frame2.frame2_meets.mpr
    ⟨fun _ _ _ _ => rfl, hBase.2.1, hBase.2.2.1, ?_, ?_, hBase.2.2.2.2.2.1,
     hBase.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.2.1, ?_⟩
  · intro s; exact ⟨(hBase.2.2.2.1 s).1, fun m p => hSW s m p⟩
  · intro i h hMin; rw [hExp]; exact hBase.2.2.2.2.1 i h hMin
  · intro π σ i h hMin; rw [hExp]; exact hBase.2.2.2.2.2.2.2.2.2 π σ i h hMin

theorem v2WireFactory_regimeShift_meets_frame2_expectedRegret :
    frame2Deliverable.record.Meets
      (regimeShiftWireFactoryExpectedRegretView WireState v2WireProbeEnvelope
        defaultProbeIntentSeedDist (1 / 4) v2WireFactory) := by
  have hJoint : PolyJointRelabelExpectedRegretInvariant regimeShiftRegretSpec.spec
      (regimeShiftTrackBCandidate id).seeded := by
    intro π σ idx _ _
    refine le_trans (defaultProbeSeedDist.expect_mono fun s _ => ?_)
      defaultProbeSeedDist_v2_expect26_le
    unfold regimeShiftRegretSpec regimeShiftProbeExpectedRegretSpec regimeShiftProbeRegret
    dsimp only
    cases hE : seedExploresAt2Or6 v2SeedToRng s with
    | true => exact ite_zero_one_le_one _
    | false =>
      have hSol := v2WireFactory_regimeShift_joint_solves s hE idx π σ
      exact le_of_eq (by
        change (if (π.invFun (PolyKernel.actionAt
            (permutePolyWorld π (relabelPolyWorld σ (regimeShiftProbeWorld idx)))
            (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface s)
            regimeShiftStart 2)).val = idx.1.val ∧
          (π.invFun (PolyKernel.actionAt
            (permutePolyWorld π (relabelPolyWorld σ (regimeShiftProbeWorld idx)))
            (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface s)
            regimeShiftStart 6)).val = idx.2.val
          then (0 : ℚ) else 1) = 0
        rw [ite_eq_left hSol])
  have hTr : TrackBExpectedRegretStatement regimeShiftRegretSpec
      (regimeShiftTrackBCandidate id) :=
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
            regimeShiftProbe_unionRivalMixture_regret_fails
              (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
              (Nat.le_max_left _ _) q_quarter_lt_half defaultProbeSeedDist
              RivalSeed rivalDist rival hMix
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := hJoint
      codecWithin := fun _ =>
        ⟨Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
          (stateFormat_boundedExact probeCfg).bounds.bytesLeHeap⟩
      stepWorkWithin := fun _ => v2WireRegimeShift_work_le_env }
  have hDistExp : ∀ f : UInt64 → Rat,
      defaultProbeIntentSeedDist.expect f =
        (ofFrame2SeedDist defaultProbeSeedDist).expect f := fun f => by
    rw [ofFrame2SeedDist_expect, ← toFrame2SeedDist_defaultProbeIntentSeedDist,
      toFrame2SeedDist_expect]
  exact frame2_expectedRegret_transfer hDistExp (fun _ _ _ => le_rfl)
    (trackBExpectedRegret_meets_frame2 hTr)

end AcornVerif.V2.AgentV2RegimeShiftFrame2
