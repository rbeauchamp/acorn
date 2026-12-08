module

public import AcornVerif.V2.AgentV2SensitivityColdSteps

@[expose] public section

namespace AcornVerif.V2.AgentV2SensitivityColdStart

open Acorn Acorn.Poly Acorn.Wire
open Acorn.V2.Agent Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.V2.RealSwiftTd AcornVerif.V2.AgentV2Sensitivity
open AcornVerif.V2.AgentV2SensitivityColdFloat AcornVerif.V2.AgentV2SensitivityColdCtrl
open AcornVerif.V2.AgentV2SensitivityColdPlan AcornVerif.V2.AgentV2SensitivityColdAfterLearn
open AcornVerif.V2.AgentV2SensitivityColdSteps

private theorem lt4_of_le6 {n : Nat} (h6 : 6 ≤ n) : 4 < n :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 4)) h6

private theorem lt5_of_le6 {n : Nat} (h6 : 6 ≤ n) : 5 < n :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self 5) h6

private theorem maskPair45_mem {maxActions : Word.Count} (h6 : 6 ≤ maxActions.word.toNat)
    (a : Fin maxActions.word.toNat) :
    (maskPair45 h6).allowed[a] = true ↔ a.val = 4 ∨ a.val = 5 := by
  change (Vector.ofFn (fun x : Fin maxActions.word.toNat =>
    x.val == 4 || x.val == 5))[a.val]'a.isLt = true ↔ _
  rw [Vector.getElem_ofFn, Bool.or_eq_true, beq_iff_eq, beq_iff_eq]

private theorem predictAll_get_eq {sarsaCfg : Acorn.RealSwiftTd.RealSwiftSarsaConfig}
    {n : Nat} {m : Word.Count} (ctrl : Acorn.RealSwiftTd.RealSwiftSarsaState sarsaCfg n m)
    (feats : Vector Binary32 n) (a : Fin m.word.toNat) :
    (ctrl.predictAllCosted feats).val.get a =
      ((ctrl.heads.get a).predictCosted feats).val := by
  unfold Acorn.RealSwiftTd.RealSwiftSarsaState.predictAllCosted
  rw [CostedWith.mapVector_val]
  exact Vector.getElem_map _ a.isLt

private theorem half_add_zero_of_zero {x : Binary32} (hF : x.Finite) (hN : numerical32 x = 0) :
    Conversion.narrow (half64.mul ((Conversion.widen x).add (Conversion.widen Binary32.zero))) =
      Binary32.zero := by
  rcases b32_zero_or_negZero x hF hN with rfl | rfl <;> rfl

private theorem blend_zero_of_zero {x : Binary32} (hF : x.Finite) (hN : numerical32 x = 0) :
    Conversion.narrow ((half64.mul ((Conversion.widen x).add (Conversion.widen Binary32.zero))).add
      (Conversion.widen Binary32.zero)) = Binary32.zero := by
  rcases b32_zero_or_negZero x hF hN with rfl | rfl <;> rfl

private theorem q_neg_one_ne_one : (-1 : ℚ) ≠ 1 := by decide +kernel

private theorem neg_mul_ge_to_le {a x : ℚ} (h : a ≤ -1 * x) : x ≤ -a := by
  rw [neg_one_mul] at h
  exact le_neg.mp h

private theorem coldStart_query_blend_setup (w : WireInterface)
    (hAct6 : 6 ≤ w.iface.maxActions.word.toNat) (seed : UInt64)
    (hNoExplore : (coldStartStep3Rng w.iface.maxActions seed).nextF64.1.less
      (Conversion.widen Acorn.RealSwiftTd.defaultSarsaConfig.initialEpsilon.value) = false)
    (reward : Binary32) (signals : Vector Binary32 w.iface.signalCount)
    (st : WireState w) (opt : Fin 4)
    (hRtu : RtuZeroHidden st.rtuState)
    (hTrk : TrunkZeroBias st.trunk)
    (hCtrl : ColdStartCtrlInv w st.control)
    (hAV : ∀ a : Fin w.iface.maxActions.word.toNat, a.val ≠ 0 →
      st.planner.actionValues.get a = LinearHead.initial 16)
    (hExec : st.planner.track = .executing opt.val)
    (hRng : st.controlRng.val = coldStartStep3Rng w.iface.maxActions seed) :
    let cfg := AgentConfig.forWire w
    let obs := emptyObs w.iface.maxTokens w.iface.maxScalars
    let mask := maskPair45 hAct6
    let fwd := (encodeAndForwardCosted cfg st obs).val
    let blend := (blendActionValuesCosted
      (st.control.predictAllCosted fwd.controlFeats).val
      (plannerActionValuesCosted cfg st.planner fwd.zLatent).val
      (defaultActionBonusCosted cfg st.planner fwd.zLatent mask).val).val
    let h4C : 4 < cfg.maxActions.word.toNat := lt4_of_le6 hAct6
    let h5C : 5 < cfg.maxActions.word.toNat := lt5_of_le6 hAct6
    st.controlRng.val.nextF64.1.less (Conversion.widen st.control.epsilon.value) = false ∧
    v2OptionTargetAction cfg mask opt = ⟨4, h4C⟩ ∧
    blend.get ⟨4, h4C⟩ =
      Conversion.narrow ((half64.mul ((Conversion.widen
        ((st.control.heads.get ⟨4, h4C⟩).predictCosted (zeroBiasFeatures cfg)).val).add
        (Conversion.widen Binary32.zero))).add (Conversion.widen (Conversion.narrow
          (execOptionBonusWeight64.mul (Conversion.widen
            ((st.planner.optionValues.get opt).eval
              (Vector.replicate 16 zeroLatent)).value))))) ∧
    blend.get ⟨5, h5C⟩ = Binary32.zero := by
  intro cfg obs mask fwd blend h4C h5C
  have h4P : 4 < cfg.plannerConfig.model.actionCount := h4C
  have h5P : 5 < cfg.plannerConfig.model.actionCount := h5C
  have h4Ne0 : (4 : Nat) ≠ 0 := Nat.succ_ne_zero 3
  have h5Ne0 : (5 : Nat) ≠ 0 := Nat.succ_ne_zero 4
  have hR := choose_optionValue_readout_causal cfg st obs reward mask signals opt (Or.inl hExec)
  dsimp only at hR
  have hFwd := AcornVerif.V2.AgentV2Sensitivity.encodeAndForward_zeroLatent_of_emptyObs
    cfg rfl st hRtu hTrk obs rfl
  dsimp only at hFwd
  have hTgt : v2OptionTargetAction cfg mask opt = ⟨4, h4C⟩ :=
    v2OptionTargetAction_maskPair45 w hAct6 opt
  have hNoExpS : st.controlRng.val.nextF64.1.less
      (Conversion.widen st.control.epsilon.value) = false := by
    rw [hRng, hCtrl.1]; exact hNoExplore
  have hS5 := sarsa_predict_of_zeroSlots cfg (st.control.heads.get ⟨5, h5C⟩)
    (hCtrl.2.1 ⟨5, h5C⟩ h5Ne0)
  have hPl4 : (plannerActionValuesCosted cfg st.planner
      (Vector.replicate cfg.latentDim zeroLatent)).val.get ⟨4, h4C⟩ = Binary32.zero :=
    (plannerActionValues_get cfg st.planner
      (Vector.replicate cfg.latentDim zeroLatent) ⟨4, h4C⟩).trans
      ((congrArg (fun h : LinearHead 16 => (h.eval (Vector.replicate 16 zeroLatent)).value)
        (hAV ⟨4, h4P⟩ h4Ne0)).trans initialLinearHead16_eval_zero)
  have hPl5 : (plannerActionValuesCosted cfg st.planner
      (Vector.replicate cfg.latentDim zeroLatent)).val.get ⟨5, h5C⟩ = Binary32.zero :=
    (plannerActionValues_get cfg st.planner
      (Vector.replicate cfg.latentDim zeroLatent) ⟨5, h5C⟩).trans
      ((congrArg (fun h : LinearHead 16 => (h.eval (Vector.replicate 16 zeroLatent)).value)
        (hAV ⟨5, h5P⟩ h5Ne0)).trans initialLinearHead16_eval_zero)
  have hB4 : blend.get ⟨4, h4C⟩ =
      Conversion.narrow ((half64.mul ((Conversion.widen
        ((st.control.heads.get ⟨4, h4C⟩).predictCosted (zeroBiasFeatures cfg)).val).add
        (Conversion.widen Binary32.zero))).add (Conversion.widen (Conversion.narrow
          (execOptionBonusWeight64.mul (Conversion.widen
            ((st.planner.optionValues.get opt).eval
              (Vector.replicate 16 zeroLatent)).value))))) := by
    have h1 := hR.2.1
    rw [hTgt] at h1
    refine h1.trans ?_
    rw [ite_eq_left hExec, hFwd.1, hFwd.2.1, hPl4,
      predictAll_get_eq st.control (zeroBiasFeatures cfg) ⟨4, h4C⟩]
    rfl
  have hB5 : blend.get ⟨5, h5C⟩ = Binary32.zero := by
    have hNe54 :
        (⟨5, h5C⟩ : Fin cfg.maxActions.word.toNat) ≠ v2OptionTargetAction cfg mask opt := by
      rw [hTgt]; intro h; exact (by decide : (5 : Nat) ≠ 4) (congrArg Fin.val h)
    refine (hR.2.2.1 ⟨5, h5C⟩ hNe54).trans ?_
    rw [hFwd.1, hFwd.2.1, hPl5,
      predictAll_get_eq st.control (zeroBiasFeatures cfg) ⟨5, h5C⟩]
    exact blend_zero_of_zero hS5.1 hS5.2
  exact ⟨hNoExpS, hTgt, hB4, hB5⟩

private theorem coldStart_query_pos_action_eq_4 (w : WireInterface)
    (hAct6 : 6 ≤ w.iface.maxActions.word.toNat) (seed : UInt64)
    (hNoExplore : (coldStartStep3Rng w.iface.maxActions seed).nextF64.1.less
      (Conversion.widen Acorn.RealSwiftTd.defaultSarsaConfig.initialEpsilon.value) = false)
    (reward : Binary32) (signals : Vector Binary32 w.iface.signalCount)
    (st : WireState w) (optPos : Fin 4)
    (hRtu : RtuZeroHidden st.rtuState)
    (hTrk : TrunkZeroBias st.trunk)
    (hCtrl : ColdStartCtrlInv w st.control)
    (hOpt : (1 / 65536 : ℚ) ≤ 1 * numerical32 (st.planner.optionValues.get optPos).bias.value ∧
      1 * numerical32 (st.planner.optionValues.get optPos).bias.value ≤ 1)
    (hAV : ∀ a : Fin w.iface.maxActions.word.toNat, a.val ≠ 0 →
      st.planner.actionValues.get a = LinearHead.initial 16)
    (hExec : st.planner.track = .executing optPos.val)
    (hRng : st.controlRng.val = coldStartStep3Rng w.iface.maxActions seed) :
    let pQuery : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, maskPair45 hAct6, reward, signals⟩
    (v2WireFactory.step w st pQuery).1.val = 4 := by
  intro pQuery
  let cfg := AgentConfig.forWire w
  let obs := emptyObs w.iface.maxTokens w.iface.maxScalars
  let mask := maskPair45 hAct6
  have h4C : 4 < cfg.maxActions.word.toNat := lt4_of_le6 hAct6
  have h5C : 5 < cfg.maxActions.word.toNat := lt5_of_le6 hAct6
  have hStepEqP : (v2WireFactory.step w st pQuery).1 = (step cfg st obs reward mask signals).1 := by
    rw [v2WireFactory_step_eq, v2WireStep_eq_step]
  have hR := choose_optionValue_readout_causal cfg st obs reward mask signals optPos (Or.inl hExec)
  dsimp only at hR
  have hSet := coldStart_query_blend_setup w hAct6 seed hNoExplore reward signals st optPos
    hRtu hTrk hCtrl hAV hExec hRng
  dsimp only at hSet
  rcases hSet with ⟨hNoExpS, hTgt, hB4Eq, hB5Eq⟩
  have hS4 := sarsa_predict_of_zeroSlots cfg (st.control.heads.get ⟨4, h4C⟩)
    (hCtrl.2.1 ⟨4, h4C⟩ (Nat.succ_ne_zero 3))
  have hEvPos := linearHead_eval_zero_num (st.planner.optionValues.get optPos)
  have hB4B := step3_bonus_blend_bounds
    ((st.planner.optionValues.get optPos).eval (Vector.replicate 16 zeroLatent)) 1 (Or.inl rfl)
    (hEvPos.symm ▸ hOpt.1) (hEvPos.symm ▸ hOpt.2) _ hS4.1 hS4.2
  dsimp only at hB4B
  rw [← hB4Eq, one_mul] at hB4B
  have hSep := b32_sub_tieWindow_sep _ hB4B.1 hB4B.2.1 (hB4B.2.2.trans (by decide +kernel))
  have hEq4 : (step cfg st obs reward mask signals).1 = ⟨4, h4C⟩ := by
    rw [← hTgt]
    apply hR.2.2.2.1 hNoExpS (by rw [hTgt]; exact hB4B.1) (by rw [hTgt]; exact hSep.2.1)
    intro a ha hNe
    have hA5 : a = ⟨5, h5C⟩ := by
      rcases (maskPair45_mem hAct6 a).mp ha with h4 | h5
      · exact absurd (Fin.ext (h4.trans (congrArg Fin.val hTgt).symm)) hNe
      · exact Fin.ext h5
    rw [hA5, hTgt, hB5Eq]
    exact ⟨binary32_zero_finite, hSep.1, hSep.2.2⟩
  exact (congrArg Fin.val hStepEqP).trans (congrArg Fin.val hEq4)

private theorem coldStart_query_neg_action_eq_5 (w : WireInterface)
    (hAct6 : 6 ≤ w.iface.maxActions.word.toNat) (seed : UInt64)
    (hNoExplore : (coldStartStep3Rng w.iface.maxActions seed).nextF64.1.less
      (Conversion.widen Acorn.RealSwiftTd.defaultSarsaConfig.initialEpsilon.value) = false)
    (reward : Binary32) (signals : Vector Binary32 w.iface.signalCount)
    (st : WireState w) (optNeg : Fin 4)
    (hRtu : RtuZeroHidden st.rtuState)
    (hTrk : TrunkZeroBias st.trunk)
    (hCtrl : ColdStartCtrlInv w st.control)
    (hOpt : (1 / 65536 : ℚ) ≤ -1 * numerical32 (st.planner.optionValues.get optNeg).bias.value ∧
      -1 * numerical32 (st.planner.optionValues.get optNeg).bias.value ≤ 1)
    (hAV : ∀ a : Fin w.iface.maxActions.word.toNat, a.val ≠ 0 →
      st.planner.actionValues.get a = LinearHead.initial 16)
    (hExec : st.planner.track = .executing optNeg.val)
    (hRng : st.controlRng.val = coldStartStep3Rng w.iface.maxActions seed) :
    let pQuery : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, maskPair45 hAct6, reward, signals⟩
    (v2WireFactory.step w st pQuery).1.val = 5 := by
  intro pQuery
  let cfg := AgentConfig.forWire w
  let obs := emptyObs w.iface.maxTokens w.iface.maxScalars
  let mask := maskPair45 hAct6
  have h4C : 4 < cfg.maxActions.word.toNat := lt4_of_le6 hAct6
  have h5C : 5 < cfg.maxActions.word.toNat := lt5_of_le6 hAct6
  have hStepEqN : (v2WireFactory.step w st pQuery).1 = (step cfg st obs reward mask signals).1 := by
    rw [v2WireFactory_step_eq, v2WireStep_eq_step]
  have hLeg : mask.allowed[(v2WireFactory.step w st pQuery).1] = true := by
    obtain ⟨bv, hEq⟩ := step_action_exists_select cfg st obs reward mask signals
    have hEq' : (v2WireFactory.step w st pQuery).1 =
        (Acorn.RealSwiftTd.selectMaskedAction bv mask st.control.epsilon
          cfg.sarsaCfg.targetEpsilon st.controlRng.val).1.action := hStepEqN.trans hEq
    exact (congrArg (fun x : Fin cfg.maxActions.word.toNat => mask.allowed[x]) hEq').trans
      (AcornVerif.V2.RealSwiftTd.selectMaskedAction_legal bv mask
        st.control.epsilon cfg.sarsaCfg.targetEpsilon st.controlRng.val)
  rcases (maskPair45_mem hAct6 _).mp hLeg with h4 | h5
  · exfalso
    have hStep4 : (step cfg st obs reward mask signals).1 = ⟨4, h4C⟩ :=
      Fin.ext ((congrArg Fin.val hStepEqN.symm).trans h4)
    have hR := choose_optionValue_readout_causal cfg st obs reward mask signals optNeg
      (Or.inl hExec)
    dsimp only at hR
    have hSet := coldStart_query_blend_setup w hAct6 seed hNoExplore reward signals st optNeg
      hRtu hTrk hCtrl hAV hExec hRng
    dsimp only at hSet
    rcases hSet with ⟨hNoExpS, hTgt, hB4Eq, hB5Eq⟩
    have hS4 := sarsa_predict_of_zeroSlots cfg (st.control.heads.get ⟨4, h4C⟩)
      (hCtrl.2.1 ⟨4, h4C⟩ (Nat.succ_ne_zero 3))
    have hEvNeg := linearHead_eval_zero_num (st.planner.optionValues.get optNeg)
    have hB4B := step3_bonus_blend_bounds
      ((st.planner.optionValues.get optNeg).eval (Vector.replicate 16 zeroLatent)) (-1)
      (Or.inr rfl) (hEvNeg.symm ▸ hOpt.1) (hEvNeg.symm ▸ hOpt.2) _ hS4.1 hS4.2
    dsimp only at hB4B
    rw [← hB4Eq] at hB4B
    have hSep := b32_zero_sub_tieWindow_sep _ hB4B.1 (neg_mul_ge_to_le hB4B.2.1)
    have hNeTgt := hR.2.2.2.2 Binary32.zero hNoExpS binary32_zero_finite hSep.2.1
      (fun a ha => by
        rcases (maskPair45_mem hAct6 a).mp ha with hEq4 | hEq5
        · have hFin : a = ⟨4, h4C⟩ := Fin.ext hEq4
          rw [hFin]; exact Or.inr ⟨hB4B.1, hSep.1⟩
        · have hFin : a = ⟨5, h5C⟩ := Fin.ext hEq5
          rw [hFin]; exact Or.inl hB5Eq)
      ⟨⟨5, h5C⟩, (maskPair45_mem hAct6 ⟨5, h5C⟩).mpr (Or.inr rfl), hB5Eq⟩
      (by rw [hTgt]; exact hSep.2.2)
    rw [hTgt] at hNeTgt
    exact hNeTgt hStep4
  · exact h5

theorem coldStart_optionValues_causal_action_change (w : WireInterface)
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
    (v2WireFactory.step w s2Pos pQuery).1 ≠ (v2WireFactory.step w s2Neg pQuery).1 := by
  intro p0 pPos pNeg pQuery s0 s2Pos s2Neg
  have hPos := coldStart_step2_inv w seed 1 (Or.inl rfl) signals
  have hNeg := coldStart_step2_inv w seed (-1) (Or.inr rfl) signals
  rw [ite_eq_left rfl] at hPos
  rw [ite_eq_right q_neg_one_ne_one] at hNeg
  rcases hPos with ⟨hPosRtu, hPosTrk, hPosCtrl, hPosOpt, hPosAV, ⟨optPos, hPosExec⟩, hPosRng⟩
  rcases hNeg with ⟨hNegRtu, hNegTrk, hNegCtrl, hNegOpt, hNegAV, ⟨optNeg, hNegExec⟩, hNegRng⟩
  have hActPos := coldStart_query_pos_action_eq_4 w hAct6 seed hNoExplore reward signals
    s2Pos optPos hPosRtu hPosTrk hPosCtrl (hPosOpt optPos) hPosAV hPosExec hPosRng
  have hActNeg := coldStart_query_neg_action_eq_5 w hAct6 seed hNoExplore reward signals
    s2Neg optNeg hNegRtu hNegTrk hNegCtrl (hNegOpt optNeg) hNegAV hNegExec hNegRng
  have hPosEv : (1 / 65536 : ℚ) ≤ numerical32 ((s2Pos.planner.optionValues.get optPos).eval
      (Vector.replicate 16 zeroLatent)).value := by
    have hEv := linearHead_eval_zero_num (s2Pos.planner.optionValues.get optPos)
    have h1 := (hPosOpt optPos).1
    rw [one_mul] at h1
    exact hEv.symm ▸ h1
  have hNegEv : numerical32 ((s2Neg.planner.optionValues.get optNeg).eval
      (Vector.replicate 16 zeroLatent)).value ≤ -(1 / 65536 : ℚ) := by
    have hEv := linearHead_eval_zero_num (s2Neg.planner.optionValues.get optNeg)
    exact hEv.symm ▸ neg_mul_ge_to_le (hNegOpt optNeg).1
  refine ⟨⟨optPos, hPosExec, hPosEv⟩, ⟨optNeg, hNegExec, hNegEv⟩,
    Subtype.ext (hPosRng.trans hNegRng.symm), fun a ha => ?_, hActPos, hActNeg,
    fun hEq => (by decide : (4 : Nat) ≠ 5)
      (hActPos.symm.trans ((congrArg Fin.val hEq).trans hActNeg))⟩
  have hNe0 : a.val ≠ 0 := by
    rcases ha with h4 | h5
    · rw [h4]; exact Nat.succ_ne_zero 3
    · rw [h5]; exact Nat.succ_ne_zero 4
  exact ⟨(sarsa_predict_of_zeroSlots (AgentConfig.forWire w) _ (hPosCtrl.2.1 a hNe0)).2,
    (sarsa_predict_of_zeroSlots (AgentConfig.forWire w) _ (hNegCtrl.2.1 a hNe0)).2,
    hPosAV a hNe0, hNegAV a hNe0⟩

private theorem bool_eq_false_of_not_eq_true {b : Bool} (h : b ≠ true) : b = false := by
  cases b with
  | false => rfl
  | true => exact absurd rfl h

private theorem filter_finRange_eq_pair45 : ∀ (d : Nat) (p : Fin (6 + d) → Bool),
    (∀ a, p a = true ↔ a.val = 4 ∨ a.val = 5) →
    (List.finRange (6 + d)).filter p =
      [⟨4, Nat.lt_add_right d (Nat.lt_succ_of_lt (Nat.lt_succ_self 4))⟩,
       ⟨5, Nat.lt_add_right d (Nat.lt_succ_self 5)⟩]
  | 0, p, hp => by
    have hF : ∀ (a : Fin 6), a.val ≠ 4 → a.val ≠ 5 → p a = false := fun a h4 h5 =>
      bool_eq_false_of_not_eq_true fun ht => ((hp a).mp ht).elim h4 h5
    have h0 : p ⟨0, Nat.zero_lt_succ 5⟩ = false := hF _ (by decide) (by decide)
    have h1 : p ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 4)⟩ = false := hF _ (by decide) (by decide)
    have h2 : p ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 3))⟩ = false :=
      hF _ (by decide) (by decide)
    have h3 : p ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2)))⟩ =
      false := hF _ (by decide) (by decide)
    have h4 : p ⟨4, Nat.lt_succ_of_lt (Nat.lt_succ_self 4)⟩ = true := (hp _).mpr (Or.inl rfl)
    have h5 : p ⟨5, Nat.lt_succ_self 5⟩ = true := (hp _).mpr (Or.inr rfl)
    change ([⟨0, Nat.zero_lt_succ 5⟩, ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 4)⟩,
      ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 3))⟩,
      ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2)))⟩,
      ⟨4, Nat.lt_succ_of_lt (Nat.lt_succ_self 4)⟩, ⟨5, Nat.lt_succ_self 5⟩] : List (Fin 6)).filter p
      = [⟨4, Nat.lt_succ_of_lt (Nat.lt_succ_self 4)⟩, ⟨5, Nat.lt_succ_self 5⟩]
    rw [List.filter_cons, h0, List.filter_cons, h1, List.filter_cons, h2, List.filter_cons, h3,
      List.filter_cons, h4, List.filter_cons, h5, List.filter_nil]
    rfl
  | d + 1, p, hp => by
    change (List.finRange ((6 + d) + 1)).filter p = _
    rw [List.finRange_succ_last, List.filter_append, List.filter_map]
    have hIH := filter_finRange_eq_pair45 d (p ∘ Fin.castSucc) (fun a => hp a.castSucc)
    have hLast : p (Fin.last (6 + d)) = false := by
      apply bool_eq_false_of_not_eq_true
      intro ht
      rcases (hp (Fin.last (6 + d))).mp ht with h4 | h5
      · change 6 + d = 4 at h4
        have hLe : 6 ≤ 4 := h4 ▸ Nat.le_add_right 6 d
        exact (by decide : ¬ (6 ≤ 4)) hLe
      · change 6 + d = 5 at h5
        have hLe : 6 ≤ 5 := h5 ▸ Nat.le_add_right 6 d
        exact (by decide : ¬ (6 ≤ 5)) hLe
    rw [hIH, List.filter_cons, hLast, List.filter_nil]
    rfl

private theorem legalActions_maskPair45 {maxActions : Word.Count} (h6 : 6 ≤ maxActions.word.toNat) :
    Acorn.RealSwiftTd.legalActions (maskPair45 h6) = [⟨4, lt4_of_le6 h6⟩, ⟨5, lt5_of_le6 h6⟩] := by
  rw [Acorn.RealSwiftTd.legalActions_def]
  have hAux : ∀ (n : Nat) (h6' : 6 ≤ n) (p : Fin n → Bool),
      (∀ a, p a = true ↔ a.val = 4 ∨ a.val = 5) →
      (List.finRange n).filter p = [⟨4, lt4_of_le6 h6'⟩, ⟨5, lt5_of_le6 h6'⟩] := by
    intro n h6' p hp
    rcases Nat.exists_eq_add_of_le h6' with ⟨d, rfl⟩
    exact filter_finRange_eq_pair45 d p hp
  exact hAux maxActions.word.toNat h6 (fun a => (maskPair45 h6).allowed[a]) (maskPair45_mem h6)

private theorem maskedCandidates_zero_pair45 {maxActions : Word.Count}
    (h6 : 6 ≤ maxActions.word.toNat)
    (vals : Vector Binary32 maxActions.word.toNat)
    (h4 : vals.get ⟨4, lt4_of_le6 h6⟩ = Binary32.zero)
    (h5 : vals.get ⟨5, lt5_of_le6 h6⟩ = Binary32.zero) :
    (Acorn.RealSwiftTd.maskedCandidatesCosted vals
      [⟨4, lt4_of_le6 h6⟩, ⟨5, lt5_of_le6 h6⟩]).val =
      [⟨4, lt4_of_le6 h6⟩, ⟨5, lt5_of_le6 h6⟩] := by
  unfold Acorn.RealSwiftTd.maskedCandidatesCosted Acorn.RealSwiftTd.maskedBestCosted
  simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.foldl_val,
    CostedWith.filter_val, Acorn.RealSwiftTd.firstOfLegal, List.foldl_cons, List.foldl_nil,
    List.filter_cons, List.filter_nil, h4, h5]
  rfl

private theorem foldl_rng_pad_fst {n : Nat} (maxActions : Word.Count) :
    ∀ (xs : List Nat) (p : Fin n × Rng.Xoshiro256),
      (xs.foldl (fun acc _ => (acc.1, (acc.2.nextBelow maxActions).2)) p).1 = p.1
  | [], _ => rfl
  | _ :: rest, _ => foldl_rng_pad_fst maxActions rest _

private theorem coldStart_query_idle_same (w : WireInterface)
    (hAct6 : 6 ≤ w.iface.maxActions.word.toNat) (reward : Binary32)
    (signals : Vector Binary32 w.iface.signalCount)
    (sPos sNeg : WireState w)
    (hPosRtu : RtuZeroHidden sPos.rtuState) (hPosTrk : TrunkZeroBias sPos.trunk)
    (hPosCtrl : ColdStartCtrlInv w sPos.control)
    (hPosAV : ∀ a : Fin w.iface.maxActions.word.toNat, a.val ≠ 0 →
      sPos.planner.actionValues.get a = LinearHead.initial 16)
    (hNegRtu : RtuZeroHidden sNeg.rtuState) (hNegTrk : TrunkZeroBias sNeg.trunk)
    (hNegCtrl : ColdStartCtrlInv w sNeg.control)
    (hNegAV : ∀ a : Fin w.iface.maxActions.word.toNat, a.val ≠ 0 →
      sNeg.planner.actionValues.get a = LinearHead.initial 16)
    (hRngEq : sPos.controlRng = sNeg.controlRng) :
    let pQuery : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, maskPair45 hAct6, reward, signals⟩
    let sIdlePos : WireState w :=
      { sPos with planner := { sPos.planner with track := .idle, trackValid := trivial } }
    let sIdleNeg : WireState w :=
      { sNeg with planner := { sNeg.planner with track := .idle, trackValid := trivial } }
    (v2WireFactory.step w sIdlePos pQuery).1 = (v2WireFactory.step w sIdleNeg pQuery).1 := by
  intro pQuery sIdlePos sIdleNeg
  let cfg := AgentConfig.forWire w
  let obs := emptyObs w.iface.maxTokens w.iface.maxScalars
  let mask := maskPair45 hAct6
  have hP := choose_actionBonus_and_blend_eq cfg sIdlePos obs reward mask signals
  have hN := choose_actionBonus_and_blend_eq cfg sIdleNeg obs reward mask signals
  have hFwdP := AcornVerif.V2.AgentV2Sensitivity.encodeAndForward_zeroLatent_of_emptyObs
    cfg rfl sIdlePos hPosRtu hPosTrk obs rfl
  have hFwdN := AcornVerif.V2.AgentV2Sensitivity.encodeAndForward_zeroLatent_of_emptyObs
    cfg rfl sIdleNeg hNegRtu hNegTrk obs rfl
  have hPAct : (v2WireFactory.step w sIdlePos pQuery).1 =
      (step cfg sIdlePos obs reward mask signals).1 := by
    rw [v2WireFactory_step_eq, v2WireStep_eq_step]
  have hNAct : (v2WireFactory.step w sIdleNeg pQuery).1 =
      (step cfg sIdleNeg obs reward mask signals).1 := by
    rw [v2WireFactory_step_eq, v2WireStep_eq_step]
  rw [hPAct, hNAct, hP.2.2.2.2, hN.2.2.2.2]
  have hZeroOn45 : ∀ (st : WireState w) (_ : st.planner.track = .idle),
      (encodeAndForwardCosted cfg st obs).val.zLatent = Vector.replicate 16 zeroLatent →
      (encodeAndForwardCosted cfg st obs).val.controlFeats = zeroBiasFeatures cfg →
      (∀ a : Fin cfg.maxActions.word.toNat, a.val = 4 ∨ a.val = 5 →
        ((st.control.heads.get a).predictCosted (zeroBiasFeatures cfg)).val.Finite ∧
        numerical32 ((st.control.heads.get a).predictCosted (zeroBiasFeatures cfg)).val = 0 ∧
        st.planner.actionValues.get a = LinearHead.initial 16) →
      ∀ a : Fin cfg.maxActions.word.toNat, a.val = 4 ∨ a.val = 5 →
        (blendActionValuesCosted
          (st.control.predictAllCosted (encodeAndForwardCosted cfg st obs).val.controlFeats).val
          (plannerActionValuesCosted cfg st.planner
            (encodeAndForwardCosted cfg st obs).val.zLatent).val
          (defaultActionBonusCosted cfg st.planner
            (encodeAndForwardCosted cfg st obs).val.zLatent mask).val).val.get a =
          Binary32.zero := by
    intro st hId hZ hCF hU a ha
    have hGa := ((choose_actionBonus_and_blend_eq cfg st obs reward mask signals).1 hId).2 a
    have hPl0 : (plannerActionValuesCosted cfg st.planner
        (encodeAndForwardCosted cfg st obs).val.zLatent).val.get a = Binary32.zero := by
      rw [hZ]
      exact (plannerActionValues_get cfg st.planner (Vector.replicate 16 zeroLatent) a).trans
        ((congrArg (fun h : LinearHead 16 => (h.eval (Vector.replicate 16 zeroLatent)).value)
          (hU a ha).2.2).trans initialLinearHead16_eval_zero)
    have hSG : (st.control.predictAllCosted
        (encodeAndForwardCosted cfg st obs).val.controlFeats).val.get a =
        ((st.control.heads.get a).predictCosted (zeroBiasFeatures cfg)).val := by
      rw [hCF]; exact predictAll_get_eq st.control (zeroBiasFeatures cfg) a
    have hRhs : Conversion.narrow (half64.mul
        ((Conversion.widen ((st.control.predictAllCosted
          (encodeAndForwardCosted cfg st obs).val.controlFeats).val.get a)).add
        (Conversion.widen ((plannerActionValuesCosted cfg st.planner
          (encodeAndForwardCosted cfg st obs).val.zLatent).val.get a)))) =
        Binary32.zero := by
      rw [hSG, hPl0]
      exact half_add_zero_of_zero (hU a ha).1 (hU a ha).2.1
    exact hGa.trans hRhs
  have hNe0Of45 : ∀ {a : Fin cfg.maxActions.word.toNat}, a.val = 4 ∨ a.val = 5 → a.val ≠ 0 := by
    intro a ha
    rcases ha with h4 | h5
    · rw [h4]; exact Nat.succ_ne_zero 3
    · rw [h5]; exact Nat.succ_ne_zero 4
  have hP0 := hZeroOn45 sIdlePos rfl hFwdP.1 hFwdP.2.1 (fun a ha =>
    let hS := sarsa_predict_of_zeroSlots cfg _ (hPosCtrl.2.1 a (hNe0Of45 ha))
    ⟨hS.1, hS.2, hPosAV a (hNe0Of45 ha)⟩)
  have hN0 := hZeroOn45 sIdleNeg rfl hFwdN.1 hFwdN.2.1 (fun a ha =>
    let hS := sarsa_predict_of_zeroSlots cfg _ (hNegCtrl.2.1 a (hNe0Of45 ha))
    ⟨hS.1, hS.2, hNegAV a (hNe0Of45 ha)⟩)
  have hSelEq : ∀ (v1 v2 : Vector Binary32 w.iface.maxActions.word.toNat),
      v1.get ⟨4, lt4_of_le6 hAct6⟩ = Binary32.zero →
      v1.get ⟨5, lt5_of_le6 hAct6⟩ = Binary32.zero →
      v2.get ⟨4, lt4_of_le6 hAct6⟩ = Binary32.zero →
      v2.get ⟨5, lt5_of_le6 hAct6⟩ = Binary32.zero →
      (Acorn.RealSwiftTd.selectMaskedAction v1 mask sIdlePos.control.epsilon
        cfg.sarsaCfg.targetEpsilon sIdlePos.controlRng.val).1.action =
      (Acorn.RealSwiftTd.selectMaskedAction v2 mask sIdleNeg.control.epsilon
        cfg.sarsaCfg.targetEpsilon sIdleNeg.controlRng.val).1.action := by
    intro v1 v2 h14 h15 h24 h25
    have hEpsE : sIdlePos.control.epsilon = sIdleNeg.control.epsilon :=
      hPosCtrl.1.trans hNegCtrl.1.symm
    have hRngV : sIdlePos.controlRng.val = sIdleNeg.controlRng.val := congrArg Subtype.val hRngEq
    rw [hEpsE, hRngV]
    unfold Acorn.RealSwiftTd.selectMaskedAction Acorn.RealSwiftTd.selectMaskedActionCosted
    simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.length_val,
      CostedWith.range_val, CostedWith.foldl_val]
    change ((List.range _).foldl _ (Acorn.RealSwiftTd.reservoir
      (if _ then Acorn.RealSwiftTd.legalActions mask
        else (Acorn.RealSwiftTd.maskedCandidatesCosted v1
          (Acorn.RealSwiftTd.legalActions mask)).val) _ _ _)).1 =
      ((List.range _).foldl _ (Acorn.RealSwiftTd.reservoir
        (if _ then Acorn.RealSwiftTd.legalActions mask
          else (Acorn.RealSwiftTd.maskedCandidatesCosted v2
            (Acorn.RealSwiftTd.legalActions mask)).val) _ _ _)).1
    rw [legalActions_maskPair45 hAct6, maskedCandidates_zero_pair45 hAct6 v1 h14 h15,
      maskedCandidates_zero_pair45 hAct6 v2 h24 h25,
      foldl_rng_pad_fst w.iface.maxActions, foldl_rng_pad_fst w.iface.maxActions]
  exact hSelEq _ _
    (hP0 ⟨4, lt4_of_le6 hAct6⟩ (Or.inl rfl)) (hP0 ⟨5, lt5_of_le6 hAct6⟩ (Or.inr rfl))
    (hN0 ⟨4, lt4_of_le6 hAct6⟩ (Or.inl rfl)) (hN0 ⟨5, lt5_of_le6 hAct6⟩ (Or.inr rfl))

theorem coldStart_track_causal_action_change (w : WireInterface)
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
      (v2WireFactory.step w sExec pQuery).1 ≠ (v2WireFactory.step w sIdle pQuery).1 := by
  intro p0 pRew pQuery
  have hMain := coldStart_optionValues_causal_action_change w hAct6 seed hNoExplore reward signals
  rcases hMain with ⟨⟨optPos, hPosTr, _⟩, ⟨optNeg, hNegTr, _⟩, hRngEq, _, hPos4, hNeg5, _⟩
  let s0 := (v2WireFactory.step w (v2WireFactory.init w seed) p0).2
  let sPos := (v2WireFactory.step w (v2WireFactory.step w s0 (pRew Binary32.one)).2
    (pRew Binary32.one)).2
  let sNeg := (v2WireFactory.step w (v2WireFactory.step w s0 (pRew Binary32.one.negate)).2
    (pRew Binary32.one.negate)).2
  let sIdlePos : WireState w :=
    { sPos with planner := { sPos.planner with track := .idle, trackValid := trivial } }
  have hPos2 := coldStart_step2_inv w seed 1 (Or.inl rfl) signals
  have hNeg2 := coldStart_step2_inv w seed (-1) (Or.inr rfl) signals
  rw [ite_eq_left rfl] at hPos2
  rw [ite_eq_right q_neg_one_ne_one] at hNeg2
  have hIdleSame := coldStart_query_idle_same w hAct6 reward signals sPos sNeg
    hPos2.1 hPos2.2.1 hPos2.2.2.1 hPos2.2.2.2.2.1
    hNeg2.1 hNeg2.2.1 hNeg2.2.2.1 hNeg2.2.2.2.2.1 hRngEq
  by_cases h4 : (v2WireFactory.step w sIdlePos pQuery).1.val = 4
  · refine ⟨Binary32.one.negate, optNeg, Or.inr rfl, hNegTr, fun hEq => ?_⟩
    have hV := congrArg Fin.val hEq
    rw [hNeg5, ← hIdleSame, h4] at hV
    exact (by decide : (5 : Nat) ≠ 4) hV
  · refine ⟨Binary32.one, optPos, Or.inl rfl, hPosTr, fun hEq => ?_⟩
    have hV := congrArg Fin.val hEq
    rw [hPos4] at hV
    exact h4 hV.symm

def sixActionInterface : PolyInterface := ⟨⟨6, by decide⟩, 0, 0, 0⟩

def sixActionWireInterface : WireInterface :=
  ⟨sixActionInterface, by decide, by decide, by decide, by decide⟩

theorem coldStart_sixAction_causal_witness (reward : Binary32) :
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
        (v2WireFactory.step sixActionWireInterface sIdle pQuery).1) := by
  have hNoExp : (coldStartStep3Rng sixActionWireInterface.iface.maxActions 0).nextF64.1.less
      (Conversion.widen Acorn.RealSwiftTd.defaultSarsaConfig.initialEpsilon.value) = false := rfl
  have hOpt := coldStart_optionValues_causal_action_change sixActionWireInterface (by decide) 0
    hNoExp reward #v[]
  have hTrk := coldStart_track_causal_action_change sixActionWireInterface (by decide) 0
    hNoExp reward #v[]
  exact ⟨hOpt.2.2.2.2.1, hOpt.2.2.2.2.2.1, hTrk⟩

end AcornVerif.V2.AgentV2SensitivityColdStart
