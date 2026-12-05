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

private theorem maskPair45_mem {maxActions : Word.Count} (h6 : 6 ≤ maxActions.word.toNat)
    (a : Fin maxActions.word.toNat) :
    (maskPair45 h6).allowed[a] = true ↔ a.val = 4 ∨ a.val = 5 := by
  change (Vector.ofFn (fun x : Fin maxActions.word.toNat =>
    x.val == 4 || x.val == 5))[a.val]'a.isLt = true ↔ _
  rw [Vector.getElem_ofFn, Bool.or_eq_true, beq_iff_eq, beq_iff_eq]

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
  have h4W : 4 < w.iface.maxActions.word.toNat := by omega
  have h5W : 5 < w.iface.maxActions.word.toNat := by omega
  have h4C : 4 < (AgentConfig.forWire w).maxActions.word.toNat := h4W
  have h5C : 5 < (AgentConfig.forWire w).maxActions.word.toNat := h5W
  have h4P : 4 < (AgentConfig.forWire w).plannerConfig.model.actionCount := h4W
  have h5P : 5 < (AgentConfig.forWire w).plannerConfig.model.actionCount := h5W
  have h4Ne0 : (4 : Nat) ≠ 0 := Nat.succ_ne_zero 3
  have h5Ne0 : (5 : Nat) ≠ 0 := Nat.succ_ne_zero 4
  have hStepEqP : (v2WireFactory.step w st pQuery).1 =
      (step (AgentConfig.forWire w) st (emptyObs w.iface.maxTokens w.iface.maxScalars) reward
        (maskPair45 hAct6) signals).1 := by
    rw [v2WireFactory_step_eq, v2WireStep_eq_step]; rfl
  have hR := choose_optionValue_readout_causal (AgentConfig.forWire w) st
    (emptyObs w.iface.maxTokens w.iface.maxScalars) reward (maskPair45 hAct6) signals optPos
    (Or.inl hExec)
  dsimp only at hR
  have hFwd := AcornVerif.V2.AgentV2Sensitivity.encodeAndForward_zeroLatent_of_emptyObs
    (AgentConfig.forWire w) rfl st hRtu hTrk (emptyObs w.iface.maxTokens w.iface.maxScalars) rfl
  dsimp only at hFwd
  have hTgt : v2OptionTargetAction (AgentConfig.forWire w) (maskPair45 hAct6) optPos = ⟨4, h4C⟩ :=
    v2OptionTargetAction_maskPair45 w hAct6 optPos
  have hNoExpS : st.controlRng.val.nextF64.1.less
      (Conversion.widen st.control.epsilon.value) = false := by
    rw [hRng, hCtrl.1]; exact hNoExplore
  have hS4 := sarsa_predict_of_zeroSlots (AgentConfig.forWire w) (st.control.heads.get ⟨4, h4C⟩)
    (hCtrl.2.1 ⟨4, h4C⟩ h4Ne0)
  have hS5 := sarsa_predict_of_zeroSlots (AgentConfig.forWire w) (st.control.heads.get ⟨5, h5C⟩)
    (hCtrl.2.1 ⟨5, h5C⟩ h5Ne0)
  have hPl4 : (plannerActionValuesCosted (AgentConfig.forWire w) st.planner
      (Vector.replicate (AgentConfig.forWire w).latentDim zeroLatent)).val.get ⟨4, h4C⟩ =
      Binary32.zero :=
    (plannerActionValues_get (AgentConfig.forWire w) st.planner
      (Vector.replicate (AgentConfig.forWire w).latentDim zeroLatent) ⟨4, h4C⟩).trans
      ((congrArg (fun h : LinearHead 16 => (h.eval (Vector.replicate 16 zeroLatent)).value)
        (hAV ⟨4, h4P⟩ h4Ne0)).trans initialLinearHead16_eval_zero)
  have hPl5 : (plannerActionValuesCosted (AgentConfig.forWire w) st.planner
      (Vector.replicate (AgentConfig.forWire w).latentDim zeroLatent)).val.get ⟨5, h5C⟩ =
      Binary32.zero :=
    (plannerActionValues_get (AgentConfig.forWire w) st.planner
      (Vector.replicate (AgentConfig.forWire w).latentDim zeroLatent) ⟨5, h5C⟩).trans
      ((congrArg (fun h : LinearHead 16 => (h.eval (Vector.replicate 16 zeroLatent)).value)
        (hAV ⟨5, h5P⟩ h5Ne0)).trans initialLinearHead16_eval_zero)
  set blend := (blendActionValuesCosted
    (st.control.predictAllCosted (encodeAndForwardCosted (AgentConfig.forWire w) st
      (emptyObs w.iface.maxTokens w.iface.maxScalars)).val.controlFeats).val
    (plannerActionValuesCosted (AgentConfig.forWire w) st.planner
      (encodeAndForwardCosted (AgentConfig.forWire w) st
        (emptyObs w.iface.maxTokens w.iface.maxScalars)).val.zLatent).val
    (defaultActionBonusCosted (AgentConfig.forWire w) st.planner
      (encodeAndForwardCosted (AgentConfig.forWire w) st
        (emptyObs w.iface.maxTokens w.iface.maxScalars)).val.zLatent (maskPair45 hAct6)).val).val
  have hB4Eq : blend.get ⟨4, h4C⟩ =
      Conversion.narrow ((half64.mul ((Conversion.widen
        ((st.control.heads.get ⟨4, h4C⟩).predictCosted
          (zeroBiasFeatures (AgentConfig.forWire w))).val).add
        (Conversion.widen Binary32.zero))).add (Conversion.widen (Conversion.narrow
          (execOptionBonusWeight64.mul (Conversion.widen
            ((st.planner.optionValues.get optPos).eval
              (Vector.replicate 16 zeroLatent)).value))))) := by
    have h1 := hR.2.1; rw [hTgt, ite_eq_left hExec, hFwd.1, hFwd.2.1, hPl4] at h1
    have hSG : (st.control.predictAllCosted
        (zeroBiasFeatures (AgentConfig.forWire w))).val.get ⟨4, h4C⟩ =
        ((st.control.heads.get ⟨4, h4C⟩).predictCosted
          (zeroBiasFeatures (AgentConfig.forWire w))).val := by
      unfold Acorn.RealSwiftTd.RealSwiftSarsaState.predictAllCosted
      simp only [CostedWith.mapVector_val]; exact Vector.getElem_map _ h4C
    rw [hSG] at h1; exact h1
  have hEvPos := linearHead_eval_zero_num (st.planner.optionValues.get optPos)
  have hB4B := step3_bonus_blend_bounds
    ((st.planner.optionValues.get optPos).eval (Vector.replicate 16 zeroLatent)) 1 (Or.inl rfl)
    (hEvPos.symm ▸ hOpt.1) (hEvPos.symm ▸ hOpt.2) _ hS4.1 hS4.2
  dsimp only at hB4B; rw [← hB4Eq] at hB4B
  have hSep := b32_sub_tieWindow_sep _ hB4B.1 (by linarith only [hB4B.2.1])
    (by linarith only [hB4B.2.2])
  have hB5Eq : blend.get ⟨5, h5C⟩ = Binary32.zero := by
    have hNe54 : (⟨5, h5C⟩ : Fin (AgentConfig.forWire w).maxActions.word.toNat) ≠
        v2OptionTargetAction (AgentConfig.forWire w) (maskPair45 hAct6) optPos := by
      rw [hTgt]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have h2 := hR.2.2.1 ⟨5, h5C⟩ hNe54
    rw [hFwd.1, hFwd.2.1, hPl5] at h2
    have hSG : (st.control.predictAllCosted
        (zeroBiasFeatures (AgentConfig.forWire w))).val.get ⟨5, h5C⟩ =
        ((st.control.heads.get ⟨5, h5C⟩).predictCosted
          (zeroBiasFeatures (AgentConfig.forWire w))).val := by
      unfold Acorn.RealSwiftTd.RealSwiftSarsaState.predictAllCosted
      simp only [CostedWith.mapVector_val]; exact Vector.getElem_map _ h5C
    rw [hSG] at h2
    rcases b32_zero_or_negZero _ hS5.1 hS5.2 with hZ | hZ <;> rw [hZ] at h2 <;>
      exact h2.trans (by decide)
  have hEq4 : (step (AgentConfig.forWire w) st (emptyObs w.iface.maxTokens w.iface.maxScalars)
      reward (maskPair45 hAct6) signals).1 = ⟨4, h4C⟩ := by
    rw [← hTgt]
    apply hR.2.2.2.1 hNoExpS (by rw [hTgt]; exact hB4B.1) (by rw [hTgt]; exact hSep.2.1)
    intro a ha hNe
    have hA5 : a = ⟨5, h5C⟩ := by
      rcases (maskPair45_mem hAct6 a).mp ha with h4 | h5
      · exact absurd (Fin.ext (by rw [h4, hTgt])) hNe
      · exact Fin.ext h5
    rw [hA5, hTgt, hB5Eq]; exact ⟨by decide, hSep.1, hSep.2.2⟩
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
  have h4W : 4 < w.iface.maxActions.word.toNat := by omega
  have h5W : 5 < w.iface.maxActions.word.toNat := by omega
  have h4C : 4 < (AgentConfig.forWire w).maxActions.word.toNat := h4W
  have h5C : 5 < (AgentConfig.forWire w).maxActions.word.toNat := h5W
  have h4P : 4 < (AgentConfig.forWire w).plannerConfig.model.actionCount := h4W
  have h5P : 5 < (AgentConfig.forWire w).plannerConfig.model.actionCount := h5W
  have h4Ne0 : (4 : Nat) ≠ 0 := Nat.succ_ne_zero 3
  have h5Ne0 : (5 : Nat) ≠ 0 := Nat.succ_ne_zero 4
  have hStepEqN : (v2WireFactory.step w st pQuery).1 =
      (step (AgentConfig.forWire w) st (emptyObs w.iface.maxTokens w.iface.maxScalars) reward
        (maskPair45 hAct6) signals).1 := by
    rw [v2WireFactory_step_eq, v2WireStep_eq_step]; rfl
  have hLeg : (maskPair45 hAct6).allowed[(v2WireFactory.step w st pQuery).1] = true := by
    obtain ⟨bv, hEq⟩ := step_action_exists_select (AgentConfig.forWire w) st
      (emptyObs w.iface.maxTokens w.iface.maxScalars) reward (maskPair45 hAct6) signals
    have hCongr : ∀ x y : Fin (AgentConfig.forWire w).maxActions.word.toNat, x = y →
        (maskPair45 hAct6).allowed[x] = (maskPair45 hAct6).allowed[y] := by
      rintro x _ rfl; rfl
    exact (hCongr _ _ (hStepEqN.trans hEq)).trans
      (AcornVerif.V2.RealSwiftTd.selectMaskedAction_legal bv (maskPair45 hAct6)
        st.control.epsilon (AgentConfig.forWire w).sarsaCfg.targetEpsilon st.controlRng.val)
  rcases (maskPair45_mem hAct6 _).mp hLeg with h4 | h5
  · exfalso
    have hStep4 : (step (AgentConfig.forWire w) st (emptyObs w.iface.maxTokens w.iface.maxScalars)
        reward (maskPair45 hAct6) signals).1 = ⟨4, h4C⟩ :=
      Fin.ext ((congrArg Fin.val hStepEqN.symm).trans h4)
    have hR := choose_optionValue_readout_causal (AgentConfig.forWire w) st
      (emptyObs w.iface.maxTokens w.iface.maxScalars) reward (maskPair45 hAct6) signals optNeg
      (Or.inl hExec)
    dsimp only at hR
    have hFwd := AcornVerif.V2.AgentV2Sensitivity.encodeAndForward_zeroLatent_of_emptyObs
      (AgentConfig.forWire w) rfl st hRtu hTrk (emptyObs w.iface.maxTokens w.iface.maxScalars) rfl
    dsimp only at hFwd
    have hTgt : v2OptionTargetAction (AgentConfig.forWire w) (maskPair45 hAct6) optNeg =
        ⟨4, h4C⟩ :=
      v2OptionTargetAction_maskPair45 w hAct6 optNeg
    have hNoExpS : st.controlRng.val.nextF64.1.less
        (Conversion.widen st.control.epsilon.value) = false := by
      rw [hRng, hCtrl.1]; exact hNoExplore
    have hS4 := sarsa_predict_of_zeroSlots (AgentConfig.forWire w) (st.control.heads.get ⟨4, h4C⟩)
      (hCtrl.2.1 ⟨4, h4C⟩ h4Ne0)
    have hS5 := sarsa_predict_of_zeroSlots (AgentConfig.forWire w) (st.control.heads.get ⟨5, h5C⟩)
      (hCtrl.2.1 ⟨5, h5C⟩ h5Ne0)
    have hPl4 : (plannerActionValuesCosted (AgentConfig.forWire w) st.planner
        (Vector.replicate (AgentConfig.forWire w).latentDim zeroLatent)).val.get ⟨4, h4C⟩ =
        Binary32.zero :=
      (plannerActionValues_get (AgentConfig.forWire w) st.planner
        (Vector.replicate (AgentConfig.forWire w).latentDim zeroLatent) ⟨4, h4C⟩).trans
        ((congrArg (fun h : LinearHead 16 => (h.eval (Vector.replicate 16 zeroLatent)).value)
          (hAV ⟨4, h4P⟩ h4Ne0)).trans initialLinearHead16_eval_zero)
    have hPl5 : (plannerActionValuesCosted (AgentConfig.forWire w) st.planner
        (Vector.replicate (AgentConfig.forWire w).latentDim zeroLatent)).val.get ⟨5, h5C⟩ =
        Binary32.zero :=
      (plannerActionValues_get (AgentConfig.forWire w) st.planner
        (Vector.replicate (AgentConfig.forWire w).latentDim zeroLatent) ⟨5, h5C⟩).trans
        ((congrArg (fun h : LinearHead 16 => (h.eval (Vector.replicate 16 zeroLatent)).value)
          (hAV ⟨5, h5P⟩ h5Ne0)).trans initialLinearHead16_eval_zero)
    set blend := (blendActionValuesCosted
      (st.control.predictAllCosted (encodeAndForwardCosted (AgentConfig.forWire w) st
        (emptyObs w.iface.maxTokens w.iface.maxScalars)).val.controlFeats).val
      (plannerActionValuesCosted (AgentConfig.forWire w) st.planner
        (encodeAndForwardCosted (AgentConfig.forWire w) st
          (emptyObs w.iface.maxTokens w.iface.maxScalars)).val.zLatent).val
      (defaultActionBonusCosted (AgentConfig.forWire w) st.planner
        (encodeAndForwardCosted (AgentConfig.forWire w) st
          (emptyObs w.iface.maxTokens w.iface.maxScalars)).val.zLatent (maskPair45 hAct6)).val).val
    have hB4Eq : blend.get ⟨4, h4C⟩ =
        Conversion.narrow ((half64.mul ((Conversion.widen
          ((st.control.heads.get ⟨4, h4C⟩).predictCosted
            (zeroBiasFeatures (AgentConfig.forWire w))).val).add
          (Conversion.widen Binary32.zero))).add (Conversion.widen (Conversion.narrow
            (execOptionBonusWeight64.mul (Conversion.widen
              ((st.planner.optionValues.get optNeg).eval
                (Vector.replicate 16 zeroLatent)).value))))) := by
      have h1 := hR.2.1; rw [hTgt, ite_eq_left hExec, hFwd.1, hFwd.2.1, hPl4] at h1
      have hSG : (st.control.predictAllCosted
          (zeroBiasFeatures (AgentConfig.forWire w))).val.get ⟨4, h4C⟩ =
          ((st.control.heads.get ⟨4, h4C⟩).predictCosted
            (zeroBiasFeatures (AgentConfig.forWire w))).val := by
        unfold Acorn.RealSwiftTd.RealSwiftSarsaState.predictAllCosted
        simp only [CostedWith.mapVector_val]; exact Vector.getElem_map _ h4C
      rw [hSG] at h1; exact h1
    have hEvNeg := linearHead_eval_zero_num (st.planner.optionValues.get optNeg)
    have hB4B := step3_bonus_blend_bounds
      ((st.planner.optionValues.get optNeg).eval (Vector.replicate 16 zeroLatent)) (-1)
      (Or.inr rfl) (hEvNeg.symm ▸ hOpt.1) (hEvNeg.symm ▸ hOpt.2) _ hS4.1 hS4.2
    dsimp only at hB4B; rw [← hB4Eq] at hB4B
    have hSep := b32_zero_sub_tieWindow_sep _ hB4B.1 (by linarith only [hB4B.2.1])
    have hB5Eq : blend.get ⟨5, h5C⟩ = Binary32.zero := by
      have hNe54 : (⟨5, h5C⟩ : Fin (AgentConfig.forWire w).maxActions.word.toNat) ≠
          v2OptionTargetAction (AgentConfig.forWire w) (maskPair45 hAct6) optNeg := by
        rw [hTgt]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
      have h2 := hR.2.2.1 ⟨5, h5C⟩ hNe54
      rw [hFwd.1, hFwd.2.1, hPl5] at h2
      have hSG : (st.control.predictAllCosted
          (zeroBiasFeatures (AgentConfig.forWire w))).val.get ⟨5, h5C⟩ =
          ((st.control.heads.get ⟨5, h5C⟩).predictCosted
            (zeroBiasFeatures (AgentConfig.forWire w))).val := by
        unfold Acorn.RealSwiftTd.RealSwiftSarsaState.predictAllCosted
        simp only [CostedWith.mapVector_val]; exact Vector.getElem_map _ h5C
      rw [hSG] at h2
      rcases b32_zero_or_negZero _ hS5.1 hS5.2 with hZ | hZ <;> rw [hZ] at h2 <;>
        exact h2.trans (by decide)
    have hNeTgt := hR.2.2.2.2 Binary32.zero hNoExpS (by decide) hSep.2.1
      (fun a ha => by
        rcases (maskPair45_mem hAct6 a).mp ha with hEq4 | hEq5
        · have hFin : a = ⟨4, h4C⟩ := Fin.ext hEq4
          rw [hFin]; exact Or.inr ⟨hB4B.1, hSep.1⟩
        · have hFin : a = ⟨5, h5C⟩ := Fin.ext hEq5
          rw [hFin]; exact Or.inl hB5Eq)
      ⟨⟨5, h5C⟩, (maskPair45_mem hAct6 ⟨5, h5C⟩).mpr (Or.inr rfl), hB5Eq⟩
      (by rw [hTgt]; exact hSep.2.2)
    rw [hTgt] at hNeTgt; exact hNeTgt hStep4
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
  have hNegRew : (if (-1 : ℚ) = 1 then Binary32.one else Binary32.one.negate) =
      Binary32.one.negate := by simp only [show (-1 : ℚ) ≠ 1 by norm_num, ↓reduceIte]
  simp only [↓reduceIte] at hPos
  simp only [hNegRew] at hNeg
  rcases hPos with ⟨hPosRtu, hPosTrk, hPosCtrl, hPosOpt, hPosAV, ⟨optPos, hPosExec⟩, hPosRng⟩
  rcases hNeg with ⟨hNegRtu, hNegTrk, hNegCtrl, hNegOpt, hNegAV, ⟨optNeg, hNegExec⟩, hNegRng⟩
  have hActPos := coldStart_query_pos_action_eq_4 w hAct6 seed hNoExplore reward signals
    s2Pos optPos hPosRtu hPosTrk hPosCtrl (hPosOpt optPos) hPosAV hPosExec hPosRng
  have hActNeg := coldStart_query_neg_action_eq_5 w hAct6 seed hNoExplore reward signals
    s2Neg optNeg hNegRtu hNegTrk hNegCtrl (hNegOpt optNeg) hNegAV hNegExec hNegRng
  dsimp only at hActPos hActNeg
  have hPosEv : (1 / 65536 : ℚ) ≤ numerical32 ((s2Pos.planner.optionValues.get optPos).eval
      (Vector.replicate 16 zeroLatent)).value := by
    have hEv := linearHead_eval_zero_num (s2Pos.planner.optionValues.get optPos)
    exact hEv.symm ▸ (by linarith only [(hPosOpt optPos).1])
  have hNegEv : numerical32 ((s2Neg.planner.optionValues.get optNeg).eval
      (Vector.replicate 16 zeroLatent)).value ≤ -(1 / 65536 : ℚ) := by
    have hEv := linearHead_eval_zero_num (s2Neg.planner.optionValues.get optNeg)
    exact hEv.symm ▸ (by linarith only [(hNegOpt optNeg).1])
  refine ⟨⟨optPos, hPosExec, hPosEv⟩, ⟨optNeg, hNegExec, hNegEv⟩,
    Subtype.ext (hPosRng.trans hNegRng.symm), fun a ha => ?_, hActPos, hActNeg,
    fun hEq => by
      have hV : (4 : Nat) = 5 := hActPos.symm.trans ((congrArg Fin.val hEq).trans hActNeg)
      omega⟩
  have hNe0 : a.val ≠ 0 := by omega
  exact ⟨(sarsa_predict_of_zeroSlots (AgentConfig.forWire w) _ (hPosCtrl.2.1 a hNe0)).2,
    (sarsa_predict_of_zeroSlots (AgentConfig.forWire w) _ (hNegCtrl.2.1 a hNe0)).2,
    hPosAV a hNe0, hNegAV a hNe0⟩

private theorem legalActions_maskPair45 {maxActions : Word.Count} (h6 : 6 ≤ maxActions.word.toNat) :
    Acorn.RealSwiftTd.legalActions (maskPair45 h6) = [⟨4, by omega⟩, ⟨5, by omega⟩] := by
  rw [Acorn.RealSwiftTd.legalActions_def]
  have hMem : ∀ a : Fin maxActions.word.toNat,
      (maskPair45 h6).allowed[a] = true ↔ a = ⟨4, by omega⟩ ∨ a = ⟨5, by omega⟩ := fun a =>
    (maskPair45_mem h6 a).trans
      ⟨fun h => h.imp Fin.ext Fin.ext, fun h => h.imp (congrArg Fin.val) (congrArg Fin.val)⟩
  have hNe45 : (⟨4, by omega⟩ : Fin maxActions.word.toNat) ≠ ⟨5, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  have hSub : ∀ (l : List (Fin maxActions.word.toNat)),
      l.Nodup →
      (∀ i j (hi : i < l.length) (hj : j < l.length),
        i < j → (l[i]'hi).val < (l[j]'hj).val) →
      ⟨4, by omega⟩ ∈ l → ⟨5, by omega⟩ ∈ l →
      l.filter (fun a => (maskPair45 h6).allowed[a]) = [⟨4, by omega⟩, ⟨5, by omega⟩] := by
    intro l; induction l with
    | nil => intro _ _ hm; exact nomatch hm
    | cons hd tl ih =>
      intro hND hSort h4 h5; rw [List.filter_cons]
      have hNDTl := (List.nodup_cons.mp hND).2
      by_cases hHd : (maskPair45 h6).allowed[hd] = true
      · rw [hHd]; rcases (hMem hd).mp hHd with rfl | rfl
        · have h5Tl : ⟨5, by omega⟩ ∈ tl := (List.mem_cons.mp h5).resolve_left hNe45.symm
          have hFilt : tl.filter (fun a => (maskPair45 h6).allowed[a]) = [⟨5, by omega⟩] := by
            have hAux : ∀ (xs : List (Fin maxActions.word.toNat)),
                (∀ x ∈ xs, 4 < x.val) → xs.Nodup → ⟨5, by omega⟩ ∈ xs →
                xs.filter (fun a => (maskPair45 h6).allowed[a]) = [⟨5, by omega⟩] := by
              intro xs; induction xs with
              | nil => intro _ _ hm; exact nomatch hm
              | cons y ys ihy =>
                intro hGt hNDy hm; rw [List.filter_cons]
                have hN := List.nodup_cons.mp hNDy
                by_cases hy : (maskPair45 h6).allowed[y] = true
                · rw [hy]; rcases (hMem y).mp hy with rfl | rfl
                  · exact absurd (hGt _ List.mem_cons_self) (by dsimp only; omega)
                  · have hRest : ∀ z ∈ ys, (maskPair45 h6).allowed[z] = false := fun z hz => by
                      by_contra hT
                      have hTrue : (maskPair45 h6).allowed[z] = true := by
                        cases h : (maskPair45 h6).allowed[z]
                        · exact absurd h hT
                        · rfl
                      rcases (hMem z).mp hTrue with rfl | rfl
                      · exact absurd (hGt _ (List.mem_cons_of_mem _ hz)) (by dsimp only; omega)
                      · exact hN.1 hz
                    clear ihy hGt hNDy hm hy hN
                    induction ys with
                    | nil => rfl
                    | cons z zs ihz =>
                      rw [List.filter_cons, hRest z List.mem_cons_self]
                      exact ihz (fun u hu => hRest u (List.mem_cons_of_mem _ hu))
                · have hF : (maskPair45 h6).allowed[y] = false := by
                    cases h : (maskPair45 h6).allowed[y]
                    · rfl
                    · exact absurd h hy
                  rw [hF]
                  have hInYs : ⟨5, by omega⟩ ∈ ys := by
                    rcases List.mem_cons.mp hm with rfl | hIn
                    · exfalso; exact hy ((hMem _).mpr (Or.inr rfl))
                    · exact hIn
                  exact ihy (fun z hz => hGt z (List.mem_cons_of_mem _ hz)) hN.2 hInYs
            exact hAux tl (fun z hz => by
              obtain ⟨j, hj, hGet⟩ := List.getElem_of_mem hz
              have hS := hSort 0 (j + 1) (by simp) (by simp; omega) (by omega)
              simpa [hGet] using hS) hNDTl h5Tl
          rw [hFilt]; simp only [↓reduceIte]
        · exfalso
          have h4Tl : ⟨4, by omega⟩ ∈ tl := (List.mem_cons.mp h4).resolve_left hNe45
          obtain ⟨j, hj, hGet⟩ := List.getElem_of_mem h4Tl
          have hS := hSort 0 (j + 1) (by simp) (by simp; omega) (by omega)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, hGet] at hS; omega
      · have hF : (maskPair45 h6).allowed[hd] = false := by
          cases h : (maskPair45 h6).allowed[hd]
          · rfl
          · exact absurd h hHd
        rw [hF]
        have h4Tl : ⟨4, by omega⟩ ∈ tl := (List.mem_cons.mp h4).resolve_left fun h =>
          hHd ((hMem _).mpr (Or.inl h.symm))
        have h5Tl : ⟨5, by omega⟩ ∈ tl := (List.mem_cons.mp h5).resolve_left fun h =>
          hHd ((hMem _).mpr (Or.inr h.symm))
        exact ih hNDTl (fun i j hi hj hij => by
          have hS := hSort (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)
          simpa using hS) h4Tl h5Tl
  exact hSub (List.finRange _) (List.nodup_finRange _)
    (fun i j hi hj hij => by simp only [List.getElem_finRange, Fin.cast_mk]; exact hij)
    (List.mem_finRange _) (List.mem_finRange _)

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
  have hP := choose_actionBonus_and_blend_eq (AgentConfig.forWire w) sIdlePos
    (emptyObs w.iface.maxTokens w.iface.maxScalars) reward (maskPair45 hAct6) signals
  have hN := choose_actionBonus_and_blend_eq (AgentConfig.forWire w) sIdleNeg
    (emptyObs w.iface.maxTokens w.iface.maxScalars) reward (maskPair45 hAct6) signals
  dsimp only at hP hN
  have hFwdP := AcornVerif.V2.AgentV2Sensitivity.encodeAndForward_zeroLatent_of_emptyObs
    (AgentConfig.forWire w) rfl sIdlePos hPosRtu hPosTrk
    (emptyObs w.iface.maxTokens w.iface.maxScalars) rfl
  have hFwdN := AcornVerif.V2.AgentV2Sensitivity.encodeAndForward_zeroLatent_of_emptyObs
    (AgentConfig.forWire w) rfl sIdleNeg hNegRtu hNegTrk
    (emptyObs w.iface.maxTokens w.iface.maxScalars) rfl
  dsimp only at hFwdP hFwdN
  have hPAct : (v2WireFactory.step w sIdlePos pQuery).1 =
      (step (AgentConfig.forWire w) sIdlePos (emptyObs w.iface.maxTokens w.iface.maxScalars) reward
        (maskPair45 hAct6) signals).1 := by
    rw [v2WireFactory_step_eq, v2WireStep_eq_step]; rfl
  have hNAct : (v2WireFactory.step w sIdleNeg pQuery).1 =
      (step (AgentConfig.forWire w) sIdleNeg (emptyObs w.iface.maxTokens w.iface.maxScalars) reward
        (maskPair45 hAct6) signals).1 := by
    rw [v2WireFactory_step_eq, v2WireStep_eq_step]; rfl
  rw [hPAct, hNAct, hP.2.2.2.2, hN.2.2.2.2]
  have hZeroOn45 : ∀ (st : WireState w) (hIdle : st.planner.track = .idle),
      (encodeAndForwardCosted (AgentConfig.forWire w) st
        (emptyObs w.iface.maxTokens w.iface.maxScalars)).val.zLatent =
        Vector.replicate 16 zeroLatent →
      (encodeAndForwardCosted (AgentConfig.forWire w) st
        (emptyObs w.iface.maxTokens w.iface.maxScalars)).val.controlFeats =
        zeroBiasFeatures (AgentConfig.forWire w) →
      (∀ a : Fin (AgentConfig.forWire w).maxActions.word.toNat, a.val = 4 ∨ a.val = 5 →
        ((st.control.heads.get a).predictCosted
          (zeroBiasFeatures (AgentConfig.forWire w))).val.Finite ∧
        numerical32 ((st.control.heads.get a).predictCosted
          (zeroBiasFeatures (AgentConfig.forWire w))).val = 0 ∧
        st.planner.actionValues.get a = LinearHead.initial 16) →
      ∀ a : Fin (AgentConfig.forWire w).maxActions.word.toNat, a.val = 4 ∨ a.val = 5 →
        (blendActionValuesCosted
          (st.control.predictAllCosted (encodeAndForwardCosted (AgentConfig.forWire w) st
            (emptyObs w.iface.maxTokens w.iface.maxScalars)).val.controlFeats).val
          (plannerActionValuesCosted (AgentConfig.forWire w) st.planner
            (encodeAndForwardCosted (AgentConfig.forWire w) st
              (emptyObs w.iface.maxTokens w.iface.maxScalars)).val.zLatent).val
          (defaultActionBonusCosted (AgentConfig.forWire w) st.planner
            (encodeAndForwardCosted (AgentConfig.forWire w) st
              (emptyObs w.iface.maxTokens w.iface.maxScalars)).val.zLatent
            (maskPair45 hAct6)).val).val.get a = Binary32.zero := by
    intro st hId hZ hCF hU a ha
    have hB := (choose_actionBonus_and_blend_eq (AgentConfig.forWire w) st
      (emptyObs w.iface.maxTokens w.iface.maxScalars) reward (maskPair45 hAct6) signals).1 hId
    have hGa := hB.2 a
    have hPl0 : (plannerActionValuesCosted (AgentConfig.forWire w) st.planner
        (encodeAndForwardCosted (AgentConfig.forWire w) st
          (emptyObs w.iface.maxTokens w.iface.maxScalars)).val.zLatent).val.get a =
        Binary32.zero := by
      rw [hZ]
      exact (plannerActionValues_get (AgentConfig.forWire w) st.planner
        (Vector.replicate 16 zeroLatent) a).trans
        ((congrArg (fun h : LinearHead 16 => (h.eval (Vector.replicate 16 zeroLatent)).value)
          (hU a ha).2.2).trans initialLinearHead16_eval_zero)
    have hSG : (st.control.predictAllCosted
        (encodeAndForwardCosted (AgentConfig.forWire w) st
          (emptyObs w.iface.maxTokens w.iface.maxScalars)).val.controlFeats).val.get a =
        ((st.control.heads.get a).predictCosted
          (zeroBiasFeatures (AgentConfig.forWire w))).val := by
      rw [hCF]; unfold Acorn.RealSwiftTd.RealSwiftSarsaState.predictAllCosted
      simp only [CostedWith.mapVector_val]; exact Vector.getElem_map _ a.isLt
    have hRhs : Conversion.narrow (half64.mul
        ((Conversion.widen ((st.control.predictAllCosted
          (encodeAndForwardCosted (AgentConfig.forWire w) st
            (emptyObs w.iface.maxTokens w.iface.maxScalars)).val.controlFeats).val.get a)).add
        (Conversion.widen ((plannerActionValuesCosted (AgentConfig.forWire w) st.planner
          (encodeAndForwardCosted (AgentConfig.forWire w) st
            (emptyObs w.iface.maxTokens w.iface.maxScalars)).val.zLatent).val.get a)))) =
        Binary32.zero := by
      rw [hSG, hPl0]
      rcases b32_zero_or_negZero _ (hU a ha).1 (hU a ha).2.1 with h0 | h0 <;> rw [h0] <;> decide
    exact hGa.trans hRhs
  have hCandsEq : ∀ (vals : Vector Binary32 w.iface.maxActions.word.toNat),
      vals.get ⟨4, by omega⟩ = Binary32.zero → vals.get ⟨5, by omega⟩ = Binary32.zero →
      (Acorn.RealSwiftTd.maskedCandidatesCosted vals [⟨4, by omega⟩, ⟨5, by omega⟩]).val =
        [⟨4, by omega⟩, ⟨5, by omega⟩] := by
    intro vals h4 h5
    unfold Acorn.RealSwiftTd.maskedCandidatesCosted Acorn.RealSwiftTd.maskedBestCosted
    simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.foldl_val,
      CostedWith.filter_val, Acorn.RealSwiftTd.firstOfLegal, List.foldl_cons, List.foldl_nil,
      List.filter_cons, List.filter_nil, h4, h5]
    have hSelf : Acorn.RealSwiftTd.b32LessOrEqual
        (Binary32.zero.sub Acorn.RealSwiftTd.tieWindow) Binary32.zero = true := by decide
    have hBest0 : (if (if Binary32.zero.isNaN || Binary32.zero.less Binary32.zero
        then Binary32.zero else Binary32.zero).isNaN ||
        (if Binary32.zero.isNaN || Binary32.zero.less Binary32.zero
          then Binary32.zero else Binary32.zero).less Binary32.zero then Binary32.zero
        else if Binary32.zero.isNaN || Binary32.zero.less Binary32.zero then Binary32.zero
          else Binary32.zero) = Binary32.zero := by decide
    rw [hBest0, hSelf]; rfl
  have hP0 := hZeroOn45 sIdlePos rfl hFwdP.1 hFwdP.2.1 (fun a ha =>
    let hS := sarsa_predict_of_zeroSlots (AgentConfig.forWire w) _ (hPosCtrl.2.1 a (by omega))
    ⟨hS.1, hS.2, hPosAV a (by omega)⟩)
  have hN0 := hZeroOn45 sIdleNeg rfl hFwdN.1 hFwdN.2.1 (fun a ha =>
    let hS := sarsa_predict_of_zeroSlots (AgentConfig.forWire w) _ (hNegCtrl.2.1 a (by omega))
    ⟨hS.1, hS.2, hNegAV a (by omega)⟩)
  have hSelEq : ∀ (v1 v2 : Vector Binary32 w.iface.maxActions.word.toNat),
      v1.get ⟨4, by omega⟩ = Binary32.zero → v1.get ⟨5, by omega⟩ = Binary32.zero →
      v2.get ⟨4, by omega⟩ = Binary32.zero → v2.get ⟨5, by omega⟩ = Binary32.zero →
      (Acorn.RealSwiftTd.selectMaskedAction v1 (maskPair45 hAct6) sIdlePos.control.epsilon
        (AgentConfig.forWire w).sarsaCfg.targetEpsilon sIdlePos.controlRng.val).1.action =
      (Acorn.RealSwiftTd.selectMaskedAction v2 (maskPair45 hAct6) sIdleNeg.control.epsilon
        (AgentConfig.forWire w).sarsaCfg.targetEpsilon sIdleNeg.controlRng.val).1.action := by
    intro v1 v2 h14 h15 h24 h25
    have hEpsE : sIdlePos.control.epsilon = sIdleNeg.control.epsilon :=
      hPosCtrl.1.trans hNegCtrl.1.symm
    have hRngV : sIdlePos.controlRng.val = sIdleNeg.controlRng.val := congrArg Subtype.val hRngEq
    rw [hEpsE, hRngV]
    unfold Acorn.RealSwiftTd.selectMaskedAction Acorn.RealSwiftTd.selectMaskedActionCosted
    simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.length_val,
      CostedWith.range_val, CostedWith.foldl_val]
    change ((List.range _).foldl _ (Acorn.RealSwiftTd.reservoir
      (if _ then Acorn.RealSwiftTd.legalActions (maskPair45 hAct6)
        else (Acorn.RealSwiftTd.maskedCandidatesCosted v1
          (Acorn.RealSwiftTd.legalActions (maskPair45 hAct6))).val) _ _ _)).1 =
      ((List.range _).foldl _ (Acorn.RealSwiftTd.reservoir
        (if _ then Acorn.RealSwiftTd.legalActions (maskPair45 hAct6)
          else (Acorn.RealSwiftTd.maskedCandidatesCosted v2
            (Acorn.RealSwiftTd.legalActions (maskPair45 hAct6))).val) _ _ _)).1
    rw [legalActions_maskPair45 hAct6, hCandsEq v1 h14 h15, hCandsEq v2 h24 h25]
    have hPad : ∀ (xs : List Nat) (p : Fin w.iface.maxActions.word.toNat × Rng.Xoshiro256),
        (xs.foldl (fun acc _ => (acc.1, (acc.2.nextBelow w.iface.maxActions).2)) p).1 = p.1 := by
      intro xs; induction xs with
      | nil => intro p; rfl
      | cons _ rest ih => intro p; exact ih _
    rw [hPad, hPad]
  have h4C : 4 < (AgentConfig.forWire w).maxActions.word.toNat := by
    change 4 < w.iface.maxActions.word.toNat; omega
  have h5C : 5 < (AgentConfig.forWire w).maxActions.word.toNat := by
    change 5 < w.iface.maxActions.word.toNat; omega
  exact hSelEq _ _ (hP0 ⟨4, h4C⟩ (Or.inl rfl)) (hP0 ⟨5, h5C⟩ (Or.inr rfl))
    (hN0 ⟨4, h4C⟩ (Or.inl rfl)) (hN0 ⟨5, h5C⟩ (Or.inr rfl))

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
  dsimp only at hMain
  rcases hMain with ⟨⟨optPos, hPosTr, _⟩, ⟨optNeg, hNegTr, _⟩, hRngEq, _, hPos4, hNeg5, _⟩
  set s0 := (v2WireFactory.step w (v2WireFactory.init w seed) p0).2
  set sPos := (v2WireFactory.step w (v2WireFactory.step w s0 (pRew Binary32.one)).2
    (pRew Binary32.one)).2
  set sNeg := (v2WireFactory.step w (v2WireFactory.step w s0 (pRew Binary32.one.negate)).2
    (pRew Binary32.one.negate)).2
  set sIdlePos : WireState w :=
    { sPos with planner := { sPos.planner with track := .idle, trackValid := trivial } }
  have hPos2 := coldStart_step2_inv w seed 1 (Or.inl rfl) signals
  have hNeg2 := coldStart_step2_inv w seed (-1) (Or.inr rfl) signals
  have hNegRew : (if (-1 : ℚ) = 1 then Binary32.one else Binary32.one.negate) =
      Binary32.one.negate := by simp only [show (-1 : ℚ) ≠ 1 by norm_num, ↓reduceIte]
  simp only [↓reduceIte] at hPos2; simp only [hNegRew] at hNeg2
  have hIdleSame := coldStart_query_idle_same w hAct6 reward signals sPos sNeg
    hPos2.1 hPos2.2.1 hPos2.2.2.1 hPos2.2.2.2.2.1
    hNeg2.1 hNeg2.2.1 hNeg2.2.2.1 hNeg2.2.2.2.2.1 hRngEq
  dsimp only at hIdleSame
  by_cases h4 : (v2WireFactory.step w sIdlePos pQuery).1.val = 4
  · refine ⟨Binary32.one.negate, optNeg, Or.inr rfl, hNegTr, fun hEq => ?_⟩
    have hV := congrArg Fin.val hEq
    rw [hNeg5, ← hIdleSame, h4] at hV; omega
  · refine ⟨Binary32.one, optPos, Or.inl rfl, hPosTr, fun hEq => ?_⟩
    have hV := congrArg Fin.val hEq
    rw [hPos4] at hV; exact h4 hV.symm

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
      (Conversion.widen Acorn.RealSwiftTd.defaultSarsaConfig.initialEpsilon.value) = false := by
    decide
  have hOpt := coldStart_optionValues_causal_action_change sixActionWireInterface (by decide) 0
    hNoExp reward #v[]
  have hTrk := coldStart_track_causal_action_change sixActionWireInterface (by decide) 0
    hNoExp reward #v[]
  exact ⟨hOpt.2.2.2.2.1, hOpt.2.2.2.2.2.1, hTrk⟩

end AcornVerif.V2.AgentV2SensitivityColdStart
