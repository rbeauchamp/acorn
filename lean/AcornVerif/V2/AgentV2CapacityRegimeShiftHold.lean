module

public import AcornVerif.V2.AgentV2CapacityRegimeShiftPlan
public import AcornVerif.V2.AgentV2Frame2Bridge
public import AcornVerif.V2.AgentV2PerceivingFrame2PlanPrefix2
public import AcornVerif.V2.AgentV2PerceivingFrame2Rep
public import AcornVerif.V2.AgentV2PerceivingFrame2Select

@[expose] public section

namespace AcornVerif.V2.AgentV2CapacityRegimeShiftHold

open Acorn Acorn.Poly Acorn.Wire
open Acorn.RealSwiftTd Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner
open Acorn.V2.SmdpOptionPlanner Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic
open AcornVerif.Intent.Frame2Implementation
open AcornVerif.V2.RealSwiftTd
open AcornVerif.V2.AgentV2Core AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.AgentV2Frame2Float
open AcornVerif.V2.AgentV2Frame2Bridge
open AcornVerif.V2.AgentV2Sensitivity (encodeAndForward_zeroLatent_of_emptyObs)
open AcornVerif.V2.AgentV2PerceivingFrame2Rep
open AcornVerif.V2.AgentV2PerceivingFrame2SarsaSlots AcornVerif.V2.AgentV2PerceivingFrame2Sarsa
open AcornVerif.V2.AgentV2PerceivingFrame2PlanAux AcornVerif.V2.AgentV2PerceivingFrame2PlanPrefix
open AcornVerif.V2.AgentV2PerceivingFrame2PlanPrefix2 AcornVerif.V2.AgentV2PerceivingFrame2Select
open AcornVerif.V2.AgentV2RegimeShiftFrame2PlanBase
open AcornVerif.V2.AgentV2CapacityRegimeShiftPlan

private theorem selectMaskedAction_rng_advance_probe
    (values : Vector Binary32 probeCfg.maxActions.word.toNat)
    (mask : ActionMask probeCfg.maxActions)
    (beh tgt : Bounded32 Acorn.Poly.unitInterval) (rng : Rng.Xoshiro256) :
    (selectMaskedAction values mask beh tgt rng).2 = Rng.advance 3 rng :=
  selectMaskedAction_rng_advance2 values mask beh tgt rng

private theorem emptyObs_eq_sens {maxTokens : Nat}
    (emptyObs : StructuredObs maxTokens 0) (hEmpty : emptyObs.tokens = []) :
    emptyObs = AgentV2SensitivityFloat.emptyObs maxTokens 0 := by
  cases emptyObs with
  | mk toks _ sc sm =>
    dsimp only at hEmpty
    subst hEmpty
    have hSc : sc = Vector.replicate 0 ⟨Binary32.zero, by decide⟩ :=
      Vector.ext fun i hi => absurd hi (Nat.not_lt_zero i)
    have hSm : sm = Vector.replicate 0 false :=
      Vector.ext fun i hi => absurd hi (Nat.not_lt_zero i)
    subst hSc; subst hSm; rfl

private theorem hold_empty_some_step {maxTokens : Nat}
    (emptyObs : StructuredObs maxTokens 0) (hEmpty : emptyObs.tokens = [])
    (seed : UInt64) (age rngSteps : Nat) (hAge : age ≤ 90)
    (m : State probeCfg) (prev : PrevStep probeCfg)
    (rew : Binary32) (mask : ActionMask probeCfg.maxActions)
    (sigs : Vector Binary32 0)
    (hPrev : m.prevStep = some prev) (hPrevZ : prev.latent = probeZeroLatent)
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
    (hA1 : aOut = (step probeCfg m emptyObs rew mask sigs).1)
    (hM2 : mOut = (step probeCfg m emptyObs rew mask sigs).2.1) :
    ∃ (inp : ControlStepInput probeCfg.controlDim probeCfg.maxActions)
      (rf : Vector Acorn.DiagonalRtu.Finite32 probeCfg.rtuFeatureDim) (beh tgt : UnitProb)
      (trEv : TrackEvent probeCfg.plannerConfig.model.optionCount),
      FeatsZeroLatent inp.features ∧
      inp.reward = rew ∧
      mOut.control = (m.control.step inp).1 ∧
      mOut.control.epsilon = defaultSarsaConfig.initialEpsilon ∧
      mOut.controlRng.val = Rng.advance (rngSteps + 3) (v2SeedToRng seed) ∧
      mOut.rtuParams = (State.initial probeCfg seed).rtuParams ∧
      RtuZeroHidden mOut.rtuState ∧
      TrunkWeightsAndZeroTraces (State.initial probeCfg seed).trunk mOut.trunk (age + 1) ∧
      mOut.prevStep = some ⟨rf, probeZeroLatent, aOut, beh, tgt,
        v2OptionTargetProbs probeCfg mask aOut⟩ ∧
      mOut.planner = (smdpLearnAndPlan m.planner (v2OptionPolicy probeCfg mask)
        { prevLatent := probeZeroLatent
          action := prev.action
          reward := Bounded32.project rewardRange rew
          nextLatent := probeZeroLatent
          behaviorProb := prev.behaviorProb
          targetProb := prev.targetProb
          optionTargetProbs := prev.optionTargetProbs
          optionTermProbs := v2OptionTermProbs probeCfg
          optionNextPolicies := v2OptionNextPolicies probeCfg mask probeZeroLatent
          gvfTargetProbs := Vector.replicate 4 prev.targetProb
          externalCumulants := (extractExternalCumulantsCosted probeCfg sigs).val
          trackEvent := trEv }).1 := by
  have hFwd := encodeAndForward_zeroLatent_of_emptyObs probeCfg rfl m hRZ
    (trunkWeightsAndZeroTraces_zeroBias hTrunk) emptyObs (emptyObs_eq_sens emptyObs hEmpty)
  obtain ⟨fwd, _, _, _, _, sel, tgt, inp, hFwdEq, _, _, _, _, hSelEq, _, hInF, hInR,
    hStepA, hStepC, hStepRng, hStepPrev, _⟩ :=
    step_uniform_projection_exists m emptyObs rew mask sigs
  obtain ⟨tdErr, trEv, hRtuP', hTrkUpd, hRtuS', hPlEq⟩ :=
    step_some_transitions_exists m prev hPrev emptyObs rew mask sigs
  have hUpd := updateTrunkAndRtu_preserves_probeCfg seed age hAge m prev tdErr hRP hTrunk hW
  have hZ : fwd.zLatent = probeZeroLatent := by rw [hFwdEq]; exact hFwd.1
  have hActSel : sel.1.action = aOut := hStepA.symm.trans hA1.symm
  refine ⟨inp, fwd.rtuFeatsFinite, sel.1.behaviorProb, tgt, trEv, ?_, hInR, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [hInF, hFwdEq, hFwd.2.1]; exact zeroBiasFeatures_featsZeroLatent
  · rw [hM2, hStepC]
  · rw [hM2, hStepC, sarsa_step_eps_eq, hEps]
  · rw [hM2, hStepRng, hSelEq, selectMaskedAction_rng_advance_probe, hRng, ← Rng.advance_add]
  · rw [hM2, hRtuP']; exact hUpd.1
  · rw [hM2, hRtuS']; exact hFwd.2.2
  · rw [hM2, hTrkUpd]; exact hUpd.2
  · rw [hM2, hStepPrev, hZ, hActSel]
  · rw [hM2, hPlEq, hPrevZ, hFwd.1]

theorem v2Seed0_noExplore2 : seedExploresAt 2 v2SeedToRng 0 = false := by
  have h := v2Seed0_noExplore24
  unfold seedExploresAt2Or4 at h
  cases h2 : seedExploresAt 2 v2SeedToRng 0
  · rfl
  · rw [h2, Bool.true_or] at h; cases h

theorem v2Seed0_noExplore4 : seedExploresAt 4 v2SeedToRng 0 = false := by
  have h := v2Seed0_noExplore24
  unfold seedExploresAt2Or4 at h
  cases h4 : seedExploresAt 4 v2SeedToRng 0
  · rfl
  · rw [h4, Bool.or_true] at h; cases h

theorem v2Seed0_noExplore6 : seedExploresAt 6 v2SeedToRng 0 = false := by
  have h := v2Seed0_noExplore26
  unfold seedExploresAt2Or6 at h
  cases h6 : seedExploresAt 6 v2SeedToRng 0
  · rfl
  · rw [h6, Bool.or_true] at h; cases h

private theorem q_zero_le_1 : (0 : ℚ) ≤ 1 := zero_le_one
private theorem q_zero_le_16 : (0 : ℚ) ≤ 16 := by decide
private theorem q_zero_le_inv128 : (0 : ℚ) ≤ 1 / 128 := by decide +kernel
private theorem q_one_le_64 : (1 : ℚ) ≤ 64 := by decide
private theorem q_16_le_64 : (16 : ℚ) ≤ 64 := by decide
private theorem q_inv128_le_64 : (1 / 128 : ℚ) ≤ 64 := by decide +kernel
private theorem q_zero_le_64 : (0 : ℚ) ≤ 64 := by decide
private theorem q_one_le_32 : (1 : ℚ) ≤ 32 := by decide
private theorem q_blend_2_1 : (3 / 10000 : ℚ) ≤ 1 := by decide +kernel
private theorem q_blend_2_2 : (1 : ℚ) ≤ 5 := by decide
private theorem q_blend_2_3 : 2 * (3 / 10000 : ℚ) + 1 / 20000 ≤ 8 / 1000 := by decide +kernel
private theorem q_blend_4_1 : (5 / 1000 : ℚ) ≤ 1 := by decide +kernel
private theorem q_blend_4_2 : (2 : ℚ) ≤ 5 := by decide
private theorem q_blend_4_3 : 2 * (5 / 1000 : ℚ) + 1 / 20000 ≤ 88 / 1000 := by decide +kernel
private theorem q_blend_6_3 : 2 * (5 / 1000 : ℚ) + 1 / 20000 ≤ 23 / 1000 := by decide +kernel

private theorem proj_zero_num :
    numerical32 (Bounded32.project rewardRange Binary32.zero).value = 0 := by
  rw [project_rewardRange_num Binary32.zero binary32_zero_finite
    (by rw [binary32_zero_numerical, abs_zero]; exact q_zero_le_64), binary32_zero_numerical]

private theorem signed_rew_props {a t : Fin 2} {p n : Binary32} {v : ℚ}
    (hpF : p.Finite) (hnF : n.Finite) (hpN : numerical32 p = v) (hnN : numerical32 n = -v)
    (hvNN : 0 ≤ v) (hv64 : v ≤ 64) :
    let r := if a = t then p else n
    let s : ℚ := if a = t then 1 else -1
    ((a = t ∧ s = 1) ∨ (a ≠ t ∧ s = -1)) ∧
    r.Finite ∧
    numerical32 r = s * v ∧
    |numerical32 r| ≤ v ∧
    numerical32 (Bounded32.project rewardRange r).value = s * v := by
  intro r s
  have hS : (a = t ∧ s = 1) ∨ (a ≠ t ∧ s = -1) := by
    by_cases h : a = t
    · exact Or.inl ⟨h, ite_eq_left h⟩
    · exact Or.inr ⟨h, ite_eq_right h⟩
  have hF : r.Finite := by
    by_cases h : a = t
    · rw [show r = p from ite_eq_left h]; exact hpF
    · rw [show r = n from ite_eq_right h]; exact hnF
  have hNum : numerical32 r = s * v := by
    by_cases h : a = t
    · rw [show r = p from ite_eq_left h, show s = 1 from ite_eq_left h, one_mul, hpN]
    · rw [show r = n from ite_eq_right h, show s = -1 from ite_eq_right h, neg_one_mul, hnN]
  have hAbs : |numerical32 r| ≤ v := by
    rw [hNum]
    rcases hS with ⟨_, hs⟩ | ⟨_, hs⟩
    · rw [hs, one_mul, abs_of_nonneg hvNN]
    · rw [hs, neg_one_mul, abs_neg, abs_of_nonneg hvNN]
  have hProj : numerical32 (Bounded32.project rewardRange r).value = s * v :=
    (project_rewardRange_num r hF (hAbs.trans hv64)).trans hNum
  exact ⟨hS, hF, hNum, hAbs, hProj⟩

private theorem hold_select_gap_picks {maxTokens : Nat}
    (m : State probeCfg) (emptyObs : StructuredObs maxTokens 0)
    (seed : UInt64) (stepN : Nat) (target : Fin 2)
    (bS bP gP : ℚ) (hbS : bS ≤ 1) (hbP : bP ≤ 5) (hgP : 2 * bS + 1 / 20000 ≤ gP)
    (hEps : m.control.epsilon = defaultSarsaConfig.initialEpsilon)
    (hRng : m.controlRng.val = Rng.advance (3 * stepN) (v2SeedToRng seed))
    (hTrk : m.planner.track = .idle)
    (hNo : seedExploresAt stepN v2SeedToRng seed = false)
    (hSarsa : ∀ a : Fin 2,
      ((m.control.predictAllCosted
          (encodeAndForwardCosted probeCfg m emptyObs).val.controlFeats).val.get a).Finite ∧
      |numerical32 ((m.control.predictAllCosted
          (encodeAndForwardCosted probeCfg m emptyObs).val.controlFeats).val.get a)| ≤ bS)
    (hPGap : gP ≤ numerical32 ((m.planner.actionValues.get target).eval
        (encodeAndForwardCosted probeCfg m emptyObs).val.zLatent).value -
      numerical32 ((m.planner.actionValues.get (otherFin2 target)).eval
        (encodeAndForwardCosted probeCfg m emptyObs).val.zLatent).value)
    (hPB : ∀ a : Fin 2,
      |numerical32 ((m.planner.actionValues.get a).eval
        (encodeAndForwardCosted probeCfg m emptyObs).val.zLatent).value| ≤ bP) :
    (step probeCfg m emptyObs Binary32.zero (ActionMask.all probeCfg.maxActions)
      (Vector.replicate 0 Binary32.zero)).1 = target := by
  let allM : ActionMask probeCfg.maxActions := ActionMask.all probeCfg.maxActions
  let sigs : Vector Binary32 0 := Vector.replicate 0 Binary32.zero
  obtain ⟨fwd, hook, sarsa, plan, blend, sel, _, _, hFwdEq, hHookEq, hSarsaEq, hPlanEq,
    hBlendEq, hSelEq, _, _, _, hStepA, _, _, _, _⟩ :=
    step_uniform_projection_exists m emptyObs Binary32.zero allM sigs
  have hSV : ∀ a : Fin 2, (sarsa.get a).Finite ∧ |numerical32 (sarsa.get a)| ≤ bS := fun a => by
    rw [hSarsaEq, hFwdEq]; exact hSarsa a
  have hPVF : ∀ a : Fin 2, (plan.get a).Finite := fun a => by
    rw [hPlanEq, plannerActionValues_get probeCfg m.planner fwd.zLatent a]
    exact ((m.planner.actionValues.get a).eval fwd.zLatent).legal.1
  have hPVB : ∀ a : Fin 2, |numerical32 (plan.get a)| ≤ bP := fun a => by
    rw [hPlanEq, plannerActionValues_get probeCfg m.planner fwd.zLatent a, hFwdEq]; exact hPB a
  have hPG : gP ≤ numerical32 (plan.get target) - numerical32 (plan.get (otherFin2 target)) := by
    rw [hPlanEq, plannerActionValues_get probeCfg m.planner fwd.zLatent target,
      plannerActionValues_get probeCfg m.planner fwd.zLatent (otherFin2 target), hFwdEq]
    exact hPGap
  have hHook : hook = none :=
    hHookEq.trans (defaultActionBonus_idle probeCfg m.planner fwd.zLatent allM hTrk)
  have hBlend := blended64_halfSum_gap sarsa plan target bS bP gP hbS hbP hgP
    (fun a => (hSV a).1) (fun a => (hSV a).2) hPVF hPVB hPG
  have hNo' : ((Rng.advance (3 * stepN) (v2SeedToRng seed)).nextF64.1.less
      (Conversion.widen defaultSarsaConfig.initialEpsilon.value)) = false := by
    rw [defaultSarsaConfig_initialEpsilon_eq]; exact hNo
  rw [hStepA, hSelEq, hBlendEq, hHook, hEps, hRng]
  exact selectMaskedAction_twoArm_gap_picks _ target (hBlend.1 target).1
    (hBlend.1 (otherFin2 target)).1 (hBlend.1 target).2 hBlend.2
    defaultSarsaConfig.initialEpsilon defaultSarsaConfig.targetEpsilon
    (Rng.advance (3 * stepN) (v2SeedToRng seed)) hNo'

private structure HoldT3State (seed : UInt64) (a0 a2 t1 : Fin 2) (s1 : ℚ)
    (inp0 inp1 inp2 : ControlStepInput probeCfg.controlDim probeCfg.maxActions)
    (m3 : State probeCfg) : Prop where
  hS1Or : s1 = 1 ∨ s1 = -1
  hA2 : a2 = t1
  hF0 : FeatsZeroLatent inp0.features
  hF1 : FeatsZeroLatent inp1.features
  hF2 : FeatsZeroLatent inp2.features
  hR0F : inp0.reward.Finite
  hR0 : |numerical32 inp0.reward| ≤ 0
  hR1F : inp1.reward.Finite
  hR1 : |numerical32 inp1.reward| ≤ 1
  hR2F : inp2.reward.Finite
  hR2 : |numerical32 inp2.reward| ≤ 0
  hC3 : m3.control = ((((RealSwiftSarsaState.initial defaultSarsaConfig 17
    ⟨2, by decide⟩).step inp0).1.step inp1).1.step inp2).1
  hE3 : m3.control.epsilon = defaultSarsaConfig.initialEpsilon
  hRng3 : m3.controlRng.val = Rng.advance 9 (v2SeedToRng seed)
  hRP3 : m3.rtuParams = (State.initial probeCfg seed).rtuParams
  hRZ3 : RtuZeroHidden m3.rtuState
  hT3 : TrunkWeightsAndZeroTraces (State.initial probeCfg seed).trunk m3.trunk 2
  hP3 : PrefixP3 a0 (otherFin2 a0) probeZeroLatent probeZeroLatent s1 1 m3.planner
  hTrk3 : ∃ opt2 : Fin probeCfg.optionCount, m3.planner.track = .executing opt2.val
  hPrev3 : ∃ (rf : Vector Acorn.DiagonalRtu.Finite32 probeCfg.rtuFeatureDim)
    (beh tgt : UnitProb),
    m3.prevStep = some ⟨rf, probeZeroLatent, a2, beh, tgt,
      v2OptionTargetProbs probeCfg (ActionMask.all probeCfg.maxActions) a2⟩

private theorem hold_t0_to_t3 {maxTokens : Nat}
    (emptyObs : StructuredObs maxTokens 0) (hEmpty : emptyObs.tokens = [])
    (seed : UInt64) (hNo2 : seedExploresAt 2 v2SeedToRng seed = false) (t1 : Fin 2)
    (m0 : State probeCfg) (hm0 : m0 = State.initial probeCfg seed)
    (a0 : Fin 2) (m1 : State probeCfg)
    (hA0 : a0 = (step probeCfg m0 emptyObs Binary32.zero
      (ActionMask.all probeCfg.maxActions) (Vector.replicate 0 Binary32.zero)).1)
    (hM1 : m1 = (step probeCfg m0 emptyObs Binary32.zero
      (ActionMask.all probeCfg.maxActions) (Vector.replicate 0 Binary32.zero)).2.1)
    (m2 : State probeCfg)
    (hM2 : m2 = (step probeCfg m1 emptyObs
      (if a0 = t1 then Binary32.one else Binary32.one.negate)
      (singletonMask2 (otherFin2 a0)) (Vector.replicate 0 Binary32.zero)).2.1)
    (a2 : Fin 2) (m3 : State probeCfg)
    (hA2 : a2 = (step probeCfg m2 emptyObs Binary32.zero
      (ActionMask.all probeCfg.maxActions) (Vector.replicate 0 Binary32.zero)).1)
    (hM3 : m3 = (step probeCfg m2 emptyObs Binary32.zero
      (ActionMask.all probeCfg.maxActions) (Vector.replicate 0 Binary32.zero)).2.1) :
    ∃ (s1 : ℚ) (inp0 inp1 inp2 : ControlStepInput probeCfg.controlDim probeCfg.maxActions),
      HoldT3State seed a0 a2 t1 s1 inp0 inp1 inp2 m3 := by
  let sigs : Vector Binary32 0 := Vector.replicate 0 Binary32.zero
  let allM : ActionMask probeCfg.maxActions := ActionMask.all probeCfg.maxActions
  let r1 := if a0 = t1 then Binary32.one else Binary32.one.negate
  have hObsEq := emptyObs_eq_sens emptyObs hEmpty
  have hRtuZ0 : RtuZeroHidden m0.rtuState := hm0 ▸ State.initial_rtuZeroHidden probeCfg seed
  have hTrZ0 : TrunkZeroBias m0.trunk := hm0 ▸ State.initial_trunkZeroBias probeCfg seed
  have hNone0 : m0.prevStep = none := hm0 ▸ State.initial_prevStep probeCfg seed
  have hM0Ctrl : m0.control =
      RealSwiftSarsaState.initial defaultSarsaConfig 17 ⟨2, by decide⟩ :=
    hm0 ▸ State.initial_control probeCfg seed
  have hM0Plan : m0.planner = SmdpPlannerState.initial probeCfg.plannerConfig :=
    hm0 ▸ State.initial_planner probeCfg seed
  have hM0Rng : m0.controlRng.val = v2SeedToRng seed := hm0 ▸ State.initial_controlRng probeCfg seed
  have hFwd0 := encodeAndForward_zeroLatent_of_emptyObs probeCfg rfl m0 hRtuZ0 hTrZ0
    emptyObs hObsEq
  obtain ⟨fwd0, _, _, _, _, sel0, tgt0, inp0, hFwd0Eq, _, _, _, _, hSel0, _, hInF0, hInR0,
    hStepA0, hStepC0, hStepRng0, hStepPrev0, hStepTr0⟩ :=
    step_uniform_projection_exists m0 emptyObs Binary32.zero allM sigs
  obtain ⟨tr0, hTr0, hPl0Eq⟩ :=
    step_planner_none probeCfg m0 hNone0 emptyObs Binary32.zero allM sigs
  obtain ⟨opt0, hOpt0⟩ := step_track_idle_to_exec m0 (by rw [hM0Plan]; rfl)
    emptyObs Binary32.zero allM sigs
  have hRtuP0 := step_rtuParams_none probeCfg m0 hNone0 emptyObs Binary32.zero allM sigs
  have hRtuS0 := step_rtuState_eq probeCfg m0 emptyObs Binary32.zero allM sigs
  have hF0 : FeatsZeroLatent inp0.features := by
    rw [hInF0, hFwd0Eq, hFwd0.2.1]; exact zeroBiasFeatures_featsZeroLatent
  have hR0F : inp0.reward.Finite := by rw [hInR0]; exact binary32_zero_finite
  have hR0 : |numerical32 inp0.reward| ≤ 0 := by
    rw [hInR0, binary32_zero_numerical, abs_zero]
  have hC1 : m1.control = ((RealSwiftSarsaState.initial defaultSarsaConfig 17
      ⟨2, by decide⟩).step inp0).1 := by rw [hM1, hStepC0, hM0Ctrl]; rfl
  have hE1 : m1.control.epsilon = defaultSarsaConfig.initialEpsilon := by
    rw [hM1, hStepC0, sarsa_step_eps_eq, hM0Ctrl]; rfl
  have hRng1 : m1.controlRng.val = Rng.advance 3 (v2SeedToRng seed) := by
    rw [hM1, hStepRng0, hSel0, selectMaskedAction_rng_advance_probe, hM0Rng]
  have hRP1 : m1.rtuParams = (State.initial probeCfg seed).rtuParams := by rw [hM1, hRtuP0, hm0]
  have hRZ1 : RtuZeroHidden m1.rtuState := by rw [hM1, hRtuS0]; exact hFwd0.2.2
  have hT1 : TrunkWeightsAndZeroTraces (State.initial probeCfg seed).trunk m1.trunk 0 := by
    rw [hM1, hStepTr0 hNone0, hm0]; exact trunkWeightsAndZeroTraces_initial probeCfg seed
  have hP1 : PrefixP1 a0 probeZeroLatent m1.planner := by
    rw [hM1, hPl0Eq, hM0Plan, hFwd0.1, ← hA0]
    exact planner_t0_step a0 probeZeroLatent probeZeroLatent_zero allM tr0 hTr0
  have hTrk1 : m1.planner.track = .executing opt0.val := by rw [hM1]; exact hOpt0
  let prev1 : PrevStep probeCfg :=
    ⟨fwd0.rtuFeatsFinite, probeZeroLatent, a0, sel0.1.behaviorProb, tgt0,
      v2OptionTargetProbs probeCfg allM a0⟩
  have hZ0Eq : fwd0.zLatent = probeZeroLatent := by rw [hFwd0Eq]; exact hFwd0.1
  have hPrev1 : m1.prevStep = some prev1 := by
    dsimp only [prev1]
    rw [hM1, hStepPrev0, hZ0Eq]
    exact congrArg (fun a => some (PrevStep.mk fwd0.rtuFeatsFinite probeZeroLatent a
      sel0.1.behaviorProb tgt0 (v2OptionTargetProbs probeCfg allM a)))
      (hStepA0.symm.trans hA0.symm)
  have hFwd1 := encodeAndForward_zeroLatent_of_emptyObs probeCfg rfl m1 hRZ1
    (trunkWeightsAndZeroTraces_zeroBias hT1) emptyObs hObsEq
  obtain ⟨fwd1, _, sarsa1, _, blend1, sel1, tgt1, inp1, hFwd1Eq, _, _, _, _, hSel1Eq, hTgt1Eq,
    hInF1, hInR1, _, hStepC1, hStepRng1, hStepPrev1, _⟩ :=
    step_uniform_projection_exists m1 emptyObs r1 (singletonMask2 (otherFin2 a0)) sigs
  have hSel1 := selectMaskedAction_singleton2_exact blend1 sarsa1 (otherFin2 a0) m1.controlRng.val
  obtain ⟨tdErr1, trEv1, hRtuP1', hTrkUpd1, hRtuS1', hPl1Eq⟩ :=
    step_some_transitions_exists m1 prev1 hPrev1 emptyObs r1 (singletonMask2 (otherFin2 a0)) sigs
  have hTrk2 : m2.planner.track = .idle := by
    rw [hM2]; exact step_track_exec_to_idle m1 opt0 hTrk1 emptyObs r1
      (singletonMask2 (otherFin2 a0)) sigs
  obtain ⟨hS1, hR1F', _, hR1Abs', hProjR1⟩ := signed_rew_props (a := a0) (t := t1)
    binary32_one_finite b32_negOne_finite binary32_one_numerical b32_negOne_num
    q_zero_le_1 q_one_le_64
  set s1 : ℚ := if a0 = t1 then 1 else -1
  have hS1Or : s1 = 1 ∨ s1 = -1 := by
    rcases hS1 with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
  have hF1 : FeatsZeroLatent inp1.features := by
    rw [hInF1, hFwd1Eq, hFwd1.2.1]; exact zeroBiasFeatures_featsZeroLatent
  have hR1F : inp1.reward.Finite := hInR1.symm ▸ hR1F'
  have hR1Abs : |numerical32 inp1.reward| ≤ 1 := hInR1.symm ▸ hR1Abs'
  have hSarsa2 := regimeShiftHold_sarsa_t0_to_t6 inp0 inp1 inp0 inp0 inp0 inp0
    hF0 hF1 hF0 hF0 hF0 hF0
    hR0F hR0 hR1F hR1Abs hR0F hR0 hR0F (hR0.trans q_zero_le_16)
    hR0F hR0 hR0F (hR0.trans q_zero_le_inv128)
  have hM1W : ∀ k : Fin 16,
      let w := ((m1.control.heads.get prev1.action).slots.get
        ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).weight.value
      w.Finite ∧ numerical32 w = 0 := by
    have hRaw := hSarsa2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) a0
    rw [← hC1] at hRaw
    exact hRaw
  have hUpd1 := updateTrunkAndRtu_preserves_probeCfg seed 0 (by decide) m1 prev1 tdErr1
    hRP1 hT1 hM1W
  have hC2 : m2.control = (m1.control.step inp1).1 := by rw [hM2, hStepC1]
  have hE2 : m2.control.epsilon = defaultSarsaConfig.initialEpsilon := by
    rw [hM2, hStepC1, sarsa_step_eps_eq, hE1]
  have hRng2 : m2.controlRng.val = Rng.advance 6 (v2SeedToRng seed) := by
    rw [hM2, hStepRng1, hSel1Eq, selectMaskedAction_rng_advance_probe, hRng1, ← Rng.advance_add]
  have hRP2 : m2.rtuParams = (State.initial probeCfg seed).rtuParams := by
    rw [hM2, hRtuP1']; exact hUpd1.1
  have hRZ2 : RtuZeroHidden m2.rtuState := by rw [hM2, hRtuS1']; exact hFwd1.2.2
  have hT2 : TrunkWeightsAndZeroTraces (State.initial probeCfg seed).trunk m2.trunk 1 := by
    rw [hM2, hTrkUpd1]; exact hUpd1.2
  have hP2 : PrefixP2 a0 (otherFin2 a0) probeZeroLatent s1 1 m2.planner := by
    rw [hM2, hPl1Eq, hFwd1.1]
    exact planner_t1_step m1.planner a0 (otherFin2 a0) (otherFin2_ne a0) probeZeroLatent
      probeZeroLatent probeZeroLatent_zero hP1 (singletonMask2 (otherFin2 a0))
      (Bounded32.project rewardRange r1) s1 1 hS1Or le_rfl q_one_le_32 hProjR1
      sel0.1.behaviorProb tgt0 _ _ trEv1
  have hA1Sel : sel1.1.action = otherFin2 a0 := by rw [hSel1Eq, hE1]; exact hSel1.1
  have hB1Sel : sel1.1.behaviorProb = oneUnit := by rw [hSel1Eq, hE1]; exact hSel1.2.1
  have hT1Sel : tgt1 = oneUnit := by rw [hTgt1Eq, hA1Sel]; exact hSel1.2.2.2.2
  let prev2 : PrevStep probeCfg :=
    ⟨fwd1.rtuFeatsFinite, probeZeroLatent, otherFin2 a0, oneUnit, oneUnit,
      v2OptionTargetProbs probeCfg (singletonMask2 (otherFin2 a0)) (otherFin2 a0)⟩
  have hZ1Eq : fwd1.zLatent = probeZeroLatent := by rw [hFwd1Eq]; exact hFwd1.1
  have hPrev2 : m2.prevStep = some prev2 := by
    dsimp only [prev2]
    rw [hM2, hStepPrev1, hZ1Eq, hA1Sel, hB1Sel, hT1Sel]
  have hFwd2 := encodeAndForward_zeroLatent_of_emptyObs probeCfg rfl m2 hRZ2
    (trunkWeightsAndZeroTraces_zeroBias hT2) emptyObs hObsEq
  have hFZ2 : FeatsZeroLatent (encodeAndForwardCosted probeCfg m2 emptyObs).val.controlFeats := by
    rw [hFwd2.2.1]; exact zeroBiasFeatures_featsZeroLatent
  have hPG2 := planner_t2_regimeShift_gap m2.planner a0 (otherFin2 a0) t1 (otherFin2_ne a0)
    probeZeroLatent (encodeAndForwardCosted probeCfg m2 emptyObs).val.zLatent s1 hS1 hP2
  have hA2Eq : a2 = t1 := hA2.trans (hold_select_gap_picks m2 emptyObs seed 2 t1
    (3 / 10000) 1 (8 / 1000) q_blend_2_1 q_blend_2_2 q_blend_2_3 hE2 hRng2 hTrk2 hNo2
    (fun a => by
      rw [hC2, hC1]
      exact hSarsa2.2.1 _ (featsZeroLatent_bounded hFZ2) a)
    hPG2.1 hPG2.2)
  have hM2W : ∀ k : Fin 16,
      let w := ((m2.control.heads.get prev2.action).slots.get
        ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).weight.value
      w.Finite ∧ numerical32 w = 0 := by
    have hC2' : m2.control = (((RealSwiftSarsaState.initial defaultSarsaConfig 17
        ⟨2, by decide⟩).step inp0).1.step inp1).1 := by rw [hC2, hC1]; rfl
    have hRaw := hSarsa2.1 _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (otherFin2 a0)
    rw [← hC2'] at hRaw
    exact hRaw
  obtain ⟨inp2, rf2, beh2, tgt2, trEv2, hF2, hR2Eq, hC3, hE3, hRng3, hRP3, hRZ3, hT3, hPrev3,
    hPl3⟩ := hold_empty_some_step emptyObs hEmpty seed 1 6 (by decide) m2 prev2 Binary32.zero
      allM sigs hPrev2 rfl hE2 hRng2 hRP2 hRZ2 hT2 hM2W a2 m3 hA2 hM3
  obtain ⟨opt2, hTrk3'⟩ := step_track_idle_to_exec m2 hTrk2 emptyObs Binary32.zero allM sigs
  have hP3 : PrefixP3 a0 (otherFin2 a0) probeZeroLatent probeZeroLatent s1 1 m3.planner := by
    rw [hPl3]
    exact planner_t2_step m2.planner a0 (otherFin2 a0) (otherFin2_ne a0) probeZeroLatent
      probeZeroLatent probeZeroLatent probeZeroLatent_zero probeZeroLatent_zero s1 1 hS1Or
      le_rfl q_one_le_32 hP2 allM (Bounded32.project rewardRange Binary32.zero)
      proj_zero_num _ _ trEv2
  exact ⟨s1, inp0, inp1, inp2,
    { hS1Or := hS1Or, hA2 := hA2Eq, hF0 := hF0, hF1 := hF1, hF2 := hF2,
      hR0F := hR0F, hR0 := hR0, hR1F := hR1F, hR1 := hR1Abs,
      hR2F := hR2Eq.symm ▸ binary32_zero_finite,
      hR2 := by rw [hR2Eq, binary32_zero_numerical, abs_zero],
      hC3 := by rw [hC3, hC2, hC1]; rfl, hE3 := hE3, hRng3 := hRng3, hRP3 := hRP3,
      hRZ3 := hRZ3, hT3 := hT3, hP3 := hP3, hTrk3 := ⟨opt2, hM3 ▸ hTrk3'⟩,
      hPrev3 := ⟨rf2, beh2, tgt2, hPrev3⟩ }⟩

private theorem hold_planner_gap_eq {pl₁ pl₂ : SmdpPlannerState probeCfg.plannerConfig}
    (z : LatentVec probeCfg.plannerConfig.model.latentDim) (t2 : Fin 2) (g : ℚ)
    (h : g ≤ numerical32 ((pl₂.actionValues.get t2).eval z).value -
        numerical32 ((pl₂.actionValues.get (otherFin2 t2)).eval z).value ∧
      ∀ a : Fin 2, |numerical32 ((pl₂.actionValues.get a).eval z).value| ≤ 2)
    (hEq : pl₁ = pl₂) :
    g ≤ numerical32 ((pl₁.actionValues.get t2).eval z).value -
        numerical32 ((pl₁.actionValues.get (otherFin2 t2)).eval z).value ∧
      ∀ a : Fin 2, |numerical32 ((pl₁.actionValues.get a).eval z).value| ≤ 2 :=
  hEq.symm ▸ h

theorem v2_step_regimeShiftHold_a2_a4_a6_of {maxTokens : Nat}
    (emptyObs : StructuredObs maxTokens 0) (hEmpty : emptyObs.tokens = [])
    (seed : UInt64)
    (hNo2 : seedExploresAt 2 v2SeedToRng seed = false)
    (hNo4 : seedExploresAt 4 v2SeedToRng seed = false)
    (hNo6 : seedExploresAt 6 v2SeedToRng seed = false)
    (t1 t2 : Fin 2)
    (m0 : State probeCfg) (hm0 : m0 = State.initial probeCfg seed)
    (a0 : Fin 2) (m1 : State probeCfg)
    (hA0 : a0 = (step probeCfg m0 emptyObs Binary32.zero
      (ActionMask.all probeCfg.maxActions) (Vector.replicate 0 Binary32.zero)).1)
    (hM1 : m1 = (step probeCfg m0 emptyObs Binary32.zero
      (ActionMask.all probeCfg.maxActions) (Vector.replicate 0 Binary32.zero)).2.1)
    (m2 : State probeCfg)
    (hM2 : m2 = (step probeCfg m1 emptyObs
      (if a0 = t1 then Binary32.one else Binary32.one.negate)
      (singletonMask2 (otherFin2 a0)) (Vector.replicate 0 Binary32.zero)).2.1)
    (a2 : Fin 2) (m3 : State probeCfg)
    (hA2 : a2 = (step probeCfg m2 emptyObs Binary32.zero
      (ActionMask.all probeCfg.maxActions) (Vector.replicate 0 Binary32.zero)).1)
    (hM3 : m3 = (step probeCfg m2 emptyObs Binary32.zero
      (ActionMask.all probeCfg.maxActions) (Vector.replicate 0 Binary32.zero)).2.1)
    (a3 : Fin 2) (m4 : State probeCfg)
    (hA3 : a3 = (step probeCfg m3 emptyObs (if a2 = t2 then b32_16 else b32_neg16)
      (ActionMask.all probeCfg.maxActions) (Vector.replicate 0 Binary32.zero)).1)
    (hM4 : m4 = (step probeCfg m3 emptyObs (if a2 = t2 then b32_16 else b32_neg16)
      (ActionMask.all probeCfg.maxActions) (Vector.replicate 0 Binary32.zero)).2.1)
    (a4 : Fin 2) (m5 : State probeCfg)
    (hA4 : a4 = (step probeCfg m4 emptyObs Binary32.zero
      (ActionMask.all probeCfg.maxActions) (Vector.replicate 0 Binary32.zero)).1)
    (hM5 : m5 = (step probeCfg m4 emptyObs Binary32.zero
      (ActionMask.all probeCfg.maxActions) (Vector.replicate 0 Binary32.zero)).2.1)
    (a5 : Fin 2) (m6 : State probeCfg)
    (hA5 : a5 = (step probeCfg m5 emptyObs (if a4 = t2 then b32_inv128 else b32_negInv128)
      (ActionMask.all probeCfg.maxActions) (Vector.replicate 0 Binary32.zero)).1)
    (hM6 : m6 = (step probeCfg m5 emptyObs (if a4 = t2 then b32_inv128 else b32_negInv128)
      (ActionMask.all probeCfg.maxActions) (Vector.replicate 0 Binary32.zero)).2.1)
    (a6 : Fin 2)
    (hA6 : a6 = (step probeCfg m6 emptyObs Binary32.zero
      (ActionMask.all probeCfg.maxActions) (Vector.replicate 0 Binary32.zero)).1) :
    a2 = t1 ∧ a4 = t2 ∧ a6 = t2 := by
  let sigs : Vector Binary32 0 := Vector.replicate 0 Binary32.zero
  let allM : ActionMask probeCfg.maxActions := ActionMask.all probeCfg.maxActions
  let r3 := if a2 = t2 then b32_16 else b32_neg16
  let r5 := if a4 = t2 then b32_inv128 else b32_negInv128
  obtain ⟨s1, inp0, inp1, inp2, st3⟩ :=
    hold_t0_to_t3 emptyObs hEmpty seed hNo2 t1 m0 hm0 a0 m1 hA0 hM1 m2 hM2 a2 m3 hA2 hM3
  obtain ⟨opt2, hTrk3⟩ := st3.hTrk3
  obtain ⟨rf2, beh2, tgt2, hPrev3⟩ := st3.hPrev3
  let prev3 : PrevStep probeCfg :=
    ⟨rf2, probeZeroLatent, a2, beh2, tgt2, v2OptionTargetProbs probeCfg allM a2⟩
  have hSarsa3 := (regimeShiftHold_sarsa_t0_to_t6 inp0 inp1 inp2 inp0 inp0 inp0
    st3.hF0 st3.hF1 st3.hF2 st3.hF0 st3.hF0 st3.hF0
    st3.hR0F st3.hR0 st3.hR1F st3.hR1 st3.hR2F st3.hR2
    st3.hR0F (st3.hR0.trans q_zero_le_16) st3.hR0F st3.hR0
    st3.hR0F (st3.hR0.trans q_zero_le_inv128)).1
  have hM3W : ∀ k : Fin 16,
      let w := ((m3.control.heads.get prev3.action).slots.get
        ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).weight.value
      w.Finite ∧ numerical32 w = 0 := by
    have hRaw := hSarsa3 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..)))) a2
    rw [← st3.hC3] at hRaw
    exact hRaw
  obtain ⟨inp3, rf3, beh3, tgt3, trEv3, hF3, hR3Eq, hC4, hE4, hRng4, hRP4, hRZ4, hT4, hPrev4,
    hPl4⟩ := hold_empty_some_step emptyObs hEmpty seed 2 9 (by decide) m3 prev3 r3 allM sigs
      hPrev3 rfl st3.hE3 st3.hRng3 st3.hRP3 st3.hRZ3 st3.hT3 hM3W a3 m4 hA3 hM4
  have hTrk4 : m4.planner.track = .idle := by
    rw [hM4]; exact step_track_exec_to_idle m3 opt2 hTrk3 emptyObs r3 allM sigs
  obtain ⟨hS3, hR3Fin', _, hR3Abs', hProjR3⟩ := signed_rew_props (a := a2) (t := t2)
    b32_16_finite b32_neg16_finite b32_16_num b32_neg16_num q_zero_le_16 q_16_le_64
  have hR3Fin : inp3.reward.Finite := hR3Eq.symm ▸ hR3Fin'
  have hR3Abs : |numerical32 inp3.reward| ≤ 16 := hR3Eq.symm ▸ hR3Abs'
  let prev4 : PrevStep probeCfg :=
    ⟨rf3, probeZeroLatent, a3, beh3, tgt3, v2OptionTargetProbs probeCfg allM a3⟩
  have hC4' : m4.control = (((((RealSwiftSarsaState.initial defaultSarsaConfig 17
      ⟨2, by decide⟩).step inp0).1.step inp1).1.step inp2).1.step inp3).1 := by
    rw [hC4, st3.hC3]; rfl
  have hSarsa4 := (regimeShiftHold_sarsa_t0_to_t6 inp0 inp1 inp2 inp3 inp0 inp0
    st3.hF0 st3.hF1 st3.hF2 hF3 st3.hF0 st3.hF0
    st3.hR0F st3.hR0 st3.hR1F st3.hR1 st3.hR2F st3.hR2 hR3Fin hR3Abs
    st3.hR0F st3.hR0 st3.hR0F (st3.hR0.trans q_zero_le_inv128)).1
  have hM4W : ∀ k : Fin 16,
      let w := ((m4.control.heads.get prev4.action).slots.get
        ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).weight.value
      w.Finite ∧ numerical32 w = 0 := by
    have hRaw := hSarsa4 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))))) a3
    rw [← hC4'] at hRaw
    exact hRaw
  obtain ⟨inp4, rf4, beh4, tgt4, trEv4, hF4, hR4Eq, hC5, hE5, hRng5, hRP5, hRZ5, hT5, hPrev5,
    hPl5⟩ := hold_empty_some_step emptyObs hEmpty seed 3 12 (by decide) m4 prev4 Binary32.zero
      allM sigs hPrev4 rfl hE4 hRng4 hRP4 hRZ4 hT4 hM4W a4 m5 hA4 hM5
  obtain ⟨opt4, hTrk5'⟩ := step_track_idle_to_exec m4 hTrk4 emptyObs Binary32.zero allM sigs
  have hTrk5 : m5.planner.track = .executing opt4.val := by rw [hM5]; exact hTrk5'
  have hR4Fin : inp4.reward.Finite := hR4Eq.symm ▸ binary32_zero_finite
  have hR4Abs : |numerical32 inp4.reward| ≤ 0 := by
    rw [hR4Eq, binary32_zero_numerical, abs_zero]
  let prev5 : PrevStep probeCfg :=
    ⟨rf4, probeZeroLatent, a4, beh4, tgt4, v2OptionTargetProbs probeCfg allM a4⟩
  have hC5' : m5.control = ((((((RealSwiftSarsaState.initial defaultSarsaConfig 17
      ⟨2, by decide⟩).step inp0).1.step inp1).1.step inp2).1.step inp3).1.step inp4).1 := by
    rw [hC5, hC4']; rfl
  have hSarsa5 := (regimeShiftHold_sarsa_t0_to_t6 inp0 inp1 inp2 inp3 inp4 inp0
    st3.hF0 st3.hF1 st3.hF2 hF3 hF4 st3.hF0
    st3.hR0F st3.hR0 st3.hR1F st3.hR1 st3.hR2F st3.hR2 hR3Fin hR3Abs hR4Fin hR4Abs
    st3.hR0F (st3.hR0.trans q_zero_le_inv128)).1
  have hM5W : ∀ k : Fin 16,
      let w := ((m5.control.heads.get prev5.action).slots.get
        ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).weight.value
      w.Finite ∧ numerical32 w = 0 := by
    have hRaw := hSarsa5 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))) a4
    rw [← hC5'] at hRaw
    exact hRaw
  obtain ⟨inp5, _, _, _, trEv5, hF5, hR5Eq, hC6, hE6, hRng6, _, _, _, _, hPl6⟩ :=
    hold_empty_some_step emptyObs hEmpty seed 4 15 (by decide) m5 prev5 r5 allM sigs
      hPrev5 rfl hE5 hRng5 hRP5 hRZ5 hT5 hM5W a5 m6 hA5 hM6
  have hTrk6 : m6.planner.track = .idle := by
    rw [hM6]; exact step_track_exec_to_idle m5 opt4 hTrk5 emptyObs r5 allM sigs
  obtain ⟨_, hR5Fin', _, hR5Abs', _⟩ := signed_rew_props (a := a4) (t := t2)
    b32_inv128_finite b32_negInv128_finite b32_inv128_num b32_negInv128_num
    q_zero_le_inv128 q_inv128_le_64
  have hR5Fin : inp5.reward.Finite := hR5Eq.symm ▸ hR5Fin'
  have hR5Abs : |numerical32 inp5.reward| ≤ 1 / 128 := hR5Eq.symm ▸ hR5Abs'
  have hProjR5 : |numerical32 (Bounded32.project rewardRange r5).value| ≤ 1 / 128 := by
    rw [project_rewardRange_num r5 hR5Fin' (hR5Abs'.trans q_inv128_le_64)]
    exact hR5Abs'
  have hC6' : m6.control = (((((((RealSwiftSarsaState.initial defaultSarsaConfig 17
      ⟨2, by decide⟩).step inp0).1.step inp1).1.step inp2).1.step inp3).1.step inp4).1.step
      inp5).1 := by
    rw [hC6, hC5']; rfl
  have hSarsaAll := regimeShiftHold_sarsa_t0_to_t6 inp0 inp1 inp2 inp3 inp4 inp5
    st3.hF0 st3.hF1 st3.hF2 hF3 hF4 hF5
    st3.hR0F st3.hR0 st3.hR1F st3.hR1 st3.hR2F st3.hR2 hR3Fin hR3Abs hR4Fin hR4Abs hR5Fin hR5Abs
  have hFwd4 := encodeAndForward_zeroLatent_of_emptyObs probeCfg rfl m4 hRZ4
    (trunkWeightsAndZeroTraces_zeroBias hT4) emptyObs (emptyObs_eq_sens emptyObs hEmpty)
  have hPlan46 := planner_t3_to_t6_regimeShiftHold m3.planner a0 (otherFin2 a0) a2 a3 a4 t2
    (otherFin2_ne a0) probeZeroLatent probeZeroLatent probeZeroLatent probeZeroLatent
    probeZeroLatent probeZeroLatent (encodeAndForwardCosted probeCfg m6 emptyObs).val.zLatent
    probeZeroLatent_zero probeZeroLatent_zero probeZeroLatent_zero probeZeroLatent_zero
    probeZeroLatent_zero s1 (if a2 = t2 then 1 else -1) st3.hS1Or hS3 st3.hP3 allM allM allM
    (Bounded32.project rewardRange r3) (Bounded32.project rewardRange Binary32.zero)
    (Bounded32.project rewardRange r5) hProjR3 proj_zero_num hProjR5
    beh2 tgt2 beh3 tgt3 beh4 tgt4
    prev3.optionTargetProbs prev4.optionTargetProbs prev5.optionTargetProbs
    (extractExternalCumulantsCosted probeCfg sigs).val
    (extractExternalCumulantsCosted probeCfg sigs).val
    (extractExternalCumulantsCosted probeCfg sigs).val
    trEv3 trEv4 trEv5
  have hP4 := hold_planner_gap_eq (pl₁ := m4.planner) probeZeroLatent t2 (88 / 1000)
    hPlan46.1 (by rw [hPl4]; rfl)
  have hP6 := hold_planner_gap_eq (pl₁ := m6.planner)
    (encodeAndForwardCosted probeCfg m6 emptyObs).val.zLatent t2 (23 / 1000)
    hPlan46.2 (by rw [hPl6, hPl5, hPl4]; rfl)
  have hA4Eq : a4 = t2 := hA4.trans (hold_select_gap_picks m4 emptyObs seed 4 t2
    (5 / 1000) 2 (88 / 1000) q_blend_4_1 q_blend_4_2 q_blend_4_3 hE4 hRng4 hTrk4 hNo4
    (fun a => by
      rw [hC4']
      exact hSarsaAll.2.2.1 _ (encodeAndForward_controlFeats_bounded m4 emptyObs) a)
    (by rw [hFwd4.1]; exact hP4.1)
    (fun a => by rw [hFwd4.1]; exact hP4.2 a))
  have hA6Eq : a6 = t2 := hA6.trans (hold_select_gap_picks m6 emptyObs seed 6 t2
    (5 / 1000) 2 (23 / 1000) q_blend_4_1 q_blend_4_2 q_blend_6_3 hE6 hRng6 hTrk6 hNo6
    (fun a => by
      rw [hC6']
      exact hSarsaAll.2.2.2 _ (encodeAndForward_controlFeats_bounded m6 emptyObs) a)
    hP6.1 hP6.2)
  exact ⟨st3.hA2, hA4Eq, hA6Eq⟩

theorem v2_step_regimeShiftHold_a2_a4_a6 {maxTokens : Nat}
    (emptyObs : StructuredObs maxTokens 0) (hEmpty : emptyObs.tokens = [])
    (seed : UInt64)
    (hNo2 : seedExploresAt 2 v2SeedToRng seed = false)
    (hNo4 : seedExploresAt 4 v2SeedToRng seed = false)
    (hNo6 : seedExploresAt 6 v2SeedToRng seed = false)
    (t1 t2 : Fin 2) :
    let sigs : Vector Binary32 0 := Vector.replicate 0 Binary32.zero
    let allM : ActionMask probeCfg.maxActions := ActionMask.all probeCfg.maxActions
    let m0 := State.initial probeCfg seed
    let res0 := step probeCfg m0 emptyObs Binary32.zero allM sigs
    let a0 : Fin 2 := res0.1
    let m1 := res0.2.1
    let r1 := if a0 = t1 then Binary32.one else Binary32.one.negate
    let res1 := step probeCfg m1 emptyObs r1 (singletonMask2 (otherFin2 a0)) sigs
    let m2 := res1.2.1
    let res2 := step probeCfg m2 emptyObs Binary32.zero allM sigs
    let a2 : Fin 2 := res2.1
    let m3 := res2.2.1
    let r3 := if a2 = t2 then b32_16 else b32_neg16
    let res3 := step probeCfg m3 emptyObs r3 allM sigs
    let m4 := res3.2.1
    let res4 := step probeCfg m4 emptyObs Binary32.zero allM sigs
    let a4 : Fin 2 := res4.1
    let m5 := res4.2.1
    let r5 := if a4 = t2 then b32_inv128 else b32_negInv128
    let res5 := step probeCfg m5 emptyObs r5 allM sigs
    let m6 := res5.2.1
    let res6 := step probeCfg m6 emptyObs Binary32.zero allM sigs
    let a6 : Fin 2 := res6.1
    a2 = t1 ∧ a4 = t2 ∧ a6 = t2 := by
  intro sigs allM m0 res0 a0 m1 r1 res1 m2 res2 a2 m3 r3 res3 m4 res4 a4 m5 r5 res5 m6 res6 a6
  exact v2_step_regimeShiftHold_a2_a4_a6_of emptyObs hEmpty seed hNo2 hNo4 hNo6 t1 t2
    m0 rfl a0 m1 rfl rfl m2 rfl a2 m3 rfl rfl res3.1 m4 rfl rfl a4 m5 rfl rfl
    res5.1 m6 rfl rfl a6 rfl

end AcornVerif.V2.AgentV2CapacityRegimeShiftHold
