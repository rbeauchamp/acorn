module

public import AcornVerif.V2.AgentV2SensitivityColdCtrl

@[expose] public section

namespace AcornVerif.V2.AgentV2SensitivityColdPlan

open Acorn Acorn.Poly Acorn.Wire
open Acorn.V2.Agent Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.V2.RealSwiftTd AcornVerif.V2.AgentV2SensitivityColdFloat
open AcornVerif.V2.AgentV2SensitivityColdCtrl

def ColdStartPlanInv (w : WireInterface) (sgn : ℚ) (rLo rHi vLo vHi oLo oHi tHi : ℚ)
    (p : SmdpPlannerState (AgentConfig.forWire w).plannerConfig) : Prop :=
  let a0 : Fin w.iface.maxActions.word.toNat := ⟨0, w.iface.maxActions.positive⟩
  (rLo ≤ sgn * numerical32 (p.transitions.get a0).rewardBias.value ∧
    sgn * numerical32 (p.transitions.get a0).rewardBias.value ≤ rHi) ∧
  (∀ opt : Fin 4,
    rLo ≤ sgn * numerical32 ((p.smdpOptions.get opt).slices.get a0).rewardBias.value ∧
    sgn * numerical32 ((p.smdpOptions.get opt).slices.get a0).rewardBias.value ≤ rHi ∧
    0 ≤ numerical32 ((p.smdpOptions.get opt).slices.get a0).biasTrace.value ∧
    numerical32 ((p.smdpOptions.get opt).slices.get a0).biasTrace.value ≤ tHi) ∧
  (∀ j : Fin 16, numerical32 ((p.transitions.get a0).bias.get j).value = 0) ∧
  (∀ opt : Fin 4, ∀ j : Fin 16,
    numerical32 (((p.smdpOptions.get opt).slices.get a0).outcomeBias.get j).value = 0) ∧
  (0 ≤ numerical32 p.stateValueTrace.bias.value ∧
    numerical32 p.stateValueTrace.bias.value ≤ tHi) ∧
  (vLo ≤ sgn * numerical32 p.stateValue.bias.value ∧
    sgn * numerical32 p.stateValue.bias.value ≤ vHi) ∧
  (∀ opt : Fin 4,
    oLo ≤ sgn * numerical32 (p.optionValues.get opt).bias.value ∧
    sgn * numerical32 (p.optionValues.get opt).bias.value ≤ oHi) ∧
  (∀ a : Fin w.iface.maxActions.word.toNat, a.val ≠ 0 →
    p.actionValues.get a = LinearHead.initial 16 ∧
    p.actionValueTraces.get a = LinearTrace.zero 16) ∧
  p.queries.PopulatedSatisfies
    (fun q => q.latent = Vector.replicate 16 zeroLatent ∧ q.action = a0)
theorem v2OptionPolicy_maskOnly0_support (w : WireInterface)
    (opt : Fin (AgentConfig.forWire w).optionCount) (z : LatentVec 16) :
    (v2OptionPolicy (AgentConfig.forWire w) maskOnly0 opt z).get ⟨0, w.iface.maxActions.positive⟩ =
      oneUnit ∧
    ∀ a : Fin w.iface.maxActions.word.toNat, a.val ≠ 0 →
      (v2OptionPolicy (AgentConfig.forWire w) maskOnly0 opt z).get a = zeroUnit := by
  have hTgt := v2OptionTargetAction_maskOnly0 (AgentConfig.forWire w) opt
  refine ⟨?_, fun a ha => ?_⟩
  · unfold v2OptionPolicy v2OptionPolicyWithFallback
    change (Vector.ofFn (fun x : Fin w.iface.maxActions.word.toNat =>
      if x.val = (v2OptionTargetAction (AgentConfig.forWire w) maskOnly0 opt).val then oneUnit
      else zeroUnit))[0]'w.iface.maxActions.positive = oneUnit
    rw [Vector.getElem_ofFn, hTgt]; rfl
  · unfold v2OptionPolicy v2OptionPolicyWithFallback
    change (Vector.ofFn (fun x : Fin w.iface.maxActions.word.toNat =>
      if x.val = (v2OptionTargetAction (AgentConfig.forWire w) maskOnly0 opt).val then oneUnit
      else zeroUnit))[a.val]'a.isLt = zeroUnit
    rw [Vector.getElem_ofFn, hTgt, ite_eq_right ha]
private theorem q_div_nonneg {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := div_nonneg ha hb
private theorem q_ofNat_nonneg (n : Nat) [Nat.AtLeastTwo n] : (0 : ℚ) ≤ OfNat.ofNat n := by
  rw [← Nat.cast_ofNat (R := ℚ) (n := n)]; exact Nat.cast_nonneg n
private theorem q_ofNat_pos (n : Nat) [Nat.AtLeastTwo n] : (0 : ℚ) < OfNat.ofNat n := by
  rw [← Nat.cast_ofNat (R := ℚ) (n := n)]
  exact Nat.cast_pos.mpr (Nat.lt_trans Nat.zero_lt_one (Nat.AtLeastTwo.prop (n := n)))
private theorem q_ofNat_le (a b : Nat) [Nat.AtLeastTwo a] [Nat.AtLeastTwo b]
    (h : decide (a ≤ b) = true := by rfl) : (OfNat.ofNat a : ℚ) ≤ OfNat.ofNat b := by
  rw [← Nat.cast_ofNat (R := ℚ) (n := a), ← Nat.cast_ofNat (R := ℚ) (n := b)]
  exact Nat.cast_le.mpr (of_decide_eq_true h)
private theorem q_one_le_ofNat (b : Nat) [Nat.AtLeastTwo b] : (1 : ℚ) ≤ OfNat.ofNat b := by
  rw [← Nat.cast_one (R := ℚ), ← Nat.cast_ofNat (R := ℚ) (n := b)]
  exact Nat.cast_le.mpr (Nat.le_of_lt (Nat.AtLeastTwo.prop (n := b)))
private theorem q_div_le_one (a b : Nat) [Nat.AtLeastTwo b]
    (h : decide (a ≤ b) = true := by rfl) : (a : ℚ) / (OfNat.ofNat b : ℚ) ≤ 1 := by
  rw [← Nat.cast_ofNat (R := ℚ) (n := b)]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (of_decide_eq_true h)) (Nat.cast_nonneg b)
private theorem q_one_div_le_one_div (a b : Nat) [Nat.AtLeastTwo a] [Nat.AtLeastTwo b]
    (h : decide (b ≤ a) = true := by rfl) :
    (1 : ℚ) / (OfNat.ofNat a : ℚ) ≤ 1 / (OfNat.ofNat b : ℚ) :=
  one_div_le_one_div_of_le (q_ofNat_pos b) (q_ofNat_le b a h)
private theorem q_num_consts :
    (3 / 512 : ℚ) ≤ 1 / 128 + 0 - 1 / 2097152 ∧
    (1 / 2097152 : ℚ) + (11 / 1024) * (1 / 68719476736) ≤ 1 / 1048576 ∧
    (1 / 68719476736 : ℚ) + (1 + 1) ≤ 4 ∧
    (1 / 4 : ℚ) + 1 / 2 + 1 / 1024 ≤ 1 ∧
    (0 : ℚ) ≤ 1 - (1 / 4 + 1 / 2 + 1 / 1024) ∧
    (1 / 65536 : ℚ) ≤ (9 / 1024) * (3 / 512) - 1 / 1048576 ∧
    (1 : ℚ) - (9 / 1024) * (1 - (1 / 4 + 1 / 2 + 1 / 1024)) + 1 / 1048576 ≤ 1 ∧
    (3 / 512 : ℚ) - 1 / 256 = 1 / 512 ∧
    (1 / 256 : ℚ) ≤ 1 / 256 + (9 / 1024) * (1 / 512) - 1 / 1048576 ∧
    (11 / 1024 : ℚ) * (1 / 4 + 1 / 1024) + 1 / 1048576 ≤ 1 / 128 := by
  norm_num
private theorem q_abs_sgn {sgn : ℚ} (hSgn : sgn = 1 ∨ sgn = -1) : |sgn| = 1 := by
  rcases hSgn with rfl | rfl
  · exact abs_one
  · rw [abs_neg, abs_one]
private theorem q_num_zero_of_signed {sgn x : ℚ} (hSgn : sgn = 1 ∨ sgn = -1)
    (h1 : 0 ≤ sgn * x) (h2 : sgn * x ≤ 0) : x = 0 := by
  have h0 : sgn * x = 0 := le_antisymm h2 h1
  rcases hSgn with rfl | rfl
  · rwa [one_mul] at h0
  · rw [neg_one_mul] at h0; exact neg_eq_zero.mp h0
private theorem q_abs_of_signed {sgn x lo hi : ℚ} (hSgn : sgn = 1 ∨ sgn = -1)
    (h0 : 0 ≤ lo) (h1 : lo ≤ sgn * x) (h2 : sgn * x ≤ hi) : |x| ≤ hi := by
  have hnn : 0 ≤ sgn * x := le_trans h0 h1
  have habs : |sgn * x| = |x| := by rw [abs_mul, q_abs_sgn hSgn, one_mul]
  rw [← habs, abs_of_nonneg hnn]
  exact h2
private theorem q_signed_abs_err {sgn a b e : ℚ} (hSgn : sgn = 1 ∨ sgn = -1)
    (h : |a - b| ≤ e) : |sgn * a - sgn * b| ≤ e := by
  rw [← mul_sub, abs_mul, q_abs_sgn hSgn, one_mul]
  exact h
private theorem q_err_bounds {x m e : ℚ} (h : |x - m| ≤ e) : m - e ≤ x ∧ x ≤ m + e := by
  have h1 := abs_le.mp h
  exact ⟨sub_le_comm.mp (neg_sub x m ▸ neg_le.mp h1.1), sub_le_iff_le_add'.mp h1.2⟩
private theorem q_lin_err_split (n b α e t : ℚ) :
    n - ((1 - α) * b + α * t) = (n - (b + α * e)) + α * (e - (t - b)) := by ring
private theorem q_signed_bellman_bounds {sgn r v g tgt rHi vHi : ℚ}
    (hSgn : sgn = 1 ∨ sgn = -1)
    (hR : (1 / 128 : ℚ) ≤ sgn * r ∧ sgn * r ≤ rHi)
    (hV : (1 / 256 : ℚ) ≤ sgn * v ∧ sgn * v ≤ vHi)
    (hG : 0 ≤ g ∧ g ≤ 1)
    (hApp : |tgt - (r + g * v)| ≤ 1 / 2097152) :
    (3 / 512 : ℚ) ≤ sgn * tgt ∧ sgn * tgt ≤ rHi + vHi + 1 / 1024 := by
  have hSVnn : 0 ≤ sgn * v := le_trans (q_div_nonneg zero_le_one (q_ofNat_nonneg 256)) hV.1
  have hGV0 : 0 ≤ g * (sgn * v) := mul_nonneg hG.1 hSVnn
  have hGVHi : g * (sgn * v) ≤ vHi := le_trans (mul_le_of_le_one_left hSVnn hG.2) hV.2
  have hMul : sgn * (r + g * v) = sgn * r + g * (sgn * v) := by
    rw [mul_add, mul_left_comm]
  have hEB := q_err_bounds (hMul ▸ q_signed_abs_err hSgn hApp)
  refine ⟨?_, ?_⟩
  · have hLo : (1 / 128 : ℚ) + 0 - 1 / 2097152 ≤ sgn * tgt :=
      le_trans (sub_le_sub_right (add_le_add hR.1 hGV0) _) hEB.1
    exact le_trans q_num_consts.1 hLo
  · have hHi : sgn * tgt ≤ rHi + vHi + 1 / 2097152 :=
      le_trans hEB.2 (add_le_add (add_le_add hR.2 hGVHi) le_rfl)
    exact le_trans hHi (add_le_add le_rfl (q_one_div_le_one_div 2097152 1024))
private theorem linearHead_update_signed_bounds (sgn : ℚ) (hSgn : sgn = 1 ∨ sgn = -1)
    (head : LinearHead 16) (tgt : ValueScalar) (hLo hHi tLo tHi : ℚ)
    (hh0 : 0 ≤ hLo) (hh1 : hLo ≤ sgn * numerical32 head.bias.value)
    (hh2 : sgn * numerical32 head.bias.value ≤ hHi) (hhU : hHi ≤ 1)
    (ht0 : (3 / 512 : ℚ) ≤ tLo) (ht1 : tLo ≤ sgn * numerical32 tgt.value)
    (ht2 : sgn * numerical32 tgt.value ≤ tHi) (htU : tHi ≤ 1) :
    let newB := (head.updateCosted defaultPlannerStepSize
      (Vector.replicate 16 zeroLatent) tgt).val.bias
    (1 - numerical32 defaultPlannerStepSize.value) * hLo +
      numerical32 defaultPlannerStepSize.value * tLo - 1 / 1048576 ≤
        sgn * numerical32 newB.value ∧
    sgn * numerical32 newB.value ≤
      (1 - numerical32 defaultPlannerStepSize.value) * hHi +
      numerical32 defaultPlannerStepSize.value * tHi + 1 / 1048576 := by
  dsimp only
  have hAB := defaultPlannerStepSize_bounds
  have hBiEq : (head.updateCosted defaultPlannerStepSize
      (Vector.replicate 16 zeroLatent) tgt).val.bias =
      updateBias64 defaultPlannerStepSize
        ((Conversion.widen tgt.value).sub
          (Conversion.widen (head.eval (Vector.replicate 16 zeroLatent)).value)) head.bias :=
    LinearHead.update_bias_eq head defaultPlannerStepSize (Vector.replicate 16 zeroLatent) tgt
  rw [hBiEq]
  have hHB1 : |numerical32 head.bias.value| ≤ 1 := le_trans (q_abs_of_signed hSgn hh0 hh1 hh2) hhU
  have hTB1 : |numerical32 tgt.value| ≤ 1 :=
    le_trans (q_abs_of_signed hSgn
      (le_trans (q_div_nonneg (q_ofNat_nonneg 3) (q_ofNat_nonneg 512)) ht0) ht1 ht2) htU
  have hEvN : numerical32 (head.eval (Vector.replicate 16 zeroLatent)).value =
      numerical32 head.bias.value := linearHead_eval_zero_num head
  set err64 := (Conversion.widen tgt.value).sub
    (Conversion.widen (head.eval (Vector.replicate 16 zeroLatent)).value)
  have hSub := b64_sub_err_8 (Conversion.widen tgt.value)
    (Conversion.widen (head.eval (Vector.replicate 16 zeroLatent)).value)
    (Conversion.widen_finite _ tgt.legal.1)
    (Conversion.widen_finite _ (head.eval (Vector.replicate 16 zeroLatent)).legal.1)
    (by rw [numerical_widen_exact _ tgt.legal.1]; exact le_trans hTB1 (q_one_le_ofNat 8))
    (by rw [numerical_widen_exact _ (head.eval (Vector.replicate 16 zeroLatent)).legal.1, hEvN]
        exact le_trans hHB1 (q_one_le_ofNat 8))
  have hSE : |numerical64 err64 - (numerical32 tgt.value - numerical32 head.bias.value)| ≤
      1 / 68719476736 := by
    have h := hSub.2
    rwa [numerical_widen_exact _ tgt.legal.1,
      numerical_widen_exact _ (head.eval (Vector.replicate 16 zeroLatent)).legal.1, hEvN] at h
  have hSubAbs : |numerical64 err64| ≤ 4 := by
    have hD : |numerical32 tgt.value - numerical32 head.bias.value| ≤ 1 + 1 :=
      le_trans (abs_sub _ _) (add_le_add hTB1 hHB1)
    have hT := abs_add_le
      (numerical64 err64 - (numerical32 tgt.value - numerical32 head.bias.value))
      (numerical32 tgt.value - numerical32 head.bias.value)
    rw [sub_add_cancel] at hT
    exact le_trans hT (le_trans (add_le_add hSE hD) q_num_consts.2.2.1)
  have hUpd := updateBias64_approx err64 head.bias hSub.1 hSubAbs (le_trans hHB1 (q_one_le_ofNat 2))
  set α : ℚ := numerical32 defaultPlannerStepSize.value
  have hA0 : 0 ≤ α := le_trans (q_div_nonneg (q_ofNat_nonneg 9) (q_ofNat_nonneg 1024)) hAB.1
  have hA1 : 0 ≤ 1 - α := sub_nonneg.mpr
    (le_trans hAB.2 (by simpa only [Nat.cast_ofNat] using q_div_le_one 11 1024))
  have hComb : |numerical32 (updateBias64 defaultPlannerStepSize err64 head.bias).value -
      ((1 - α) * numerical32 head.bias.value + α * numerical32 tgt.value)| ≤ 1 / 1048576 := by
    rw [q_lin_err_split _ _ α (numerical64 err64)]
    have hMulE : |α * (numerical64 err64 - (numerical32 tgt.value - numerical32 head.bias.value))| ≤
        (11 / 1024) * (1 / 68719476736) := by
      rw [abs_mul, abs_of_nonneg hA0]
      exact mul_le_mul hAB.2 hSE (abs_nonneg _)
        (q_div_nonneg (q_ofNat_nonneg 11) (q_ofNat_nonneg 1024))
    exact le_trans (abs_add_le _ _) (le_trans (add_le_add hUpd hMulE) q_num_consts.2.1)
  have hSgnMul : sgn * ((1 - α) * numerical32 head.bias.value + α * numerical32 tgt.value) =
      (1 - α) * (sgn * numerical32 head.bias.value) + α * (sgn * numerical32 tgt.value) := by
    rw [mul_add, mul_left_comm sgn (1 - α), mul_left_comm sgn α]
  have hEB := q_err_bounds (hSgnMul ▸ q_signed_abs_err hSgn hComb)
  have hC1 := mul_le_mul_of_nonneg_left hh1 hA1
  have hC2 := mul_le_mul_of_nonneg_left hh2 hA1
  have hD1 := mul_le_mul_of_nonneg_left ht1 hA0
  have hD2 := mul_le_mul_of_nonneg_left ht2 hA0
  exact ⟨le_trans (sub_le_sub_right (add_le_add hC1 hD1) _) hEB.1,
    le_trans hEB.2 (add_le_add (add_le_add hC2 hD2) le_rfl)⟩
private theorem smdpOptionBackupCosted_val_eq {cfg : PlannerConfig}
    (p : SmdpPlannerState cfg) (optPol : OptionPolicyFn cfg.model)
    (z : LatentVec cfg.model.latentDim) (hOpt : 0 < cfg.model.optionCount) :
    (smdpOptionBackupCosted p optPol z).val =
      let opt : Fin cfg.model.optionCount :=
        ⟨p.totalBackups.toNat % cfg.model.optionCount, Nat.mod_lt _ hOpt⟩
      let pred := ((p.smdpOptions.get opt).expectedPredictCosted z (optPol opt z)).val
      let optTarget := (smdpBellmanTargetCosted p.stateValue pred).val
      let updated := ((p.optionValues.get opt).updateCosted cfg.planStepSize z optTarget).val
      (optTarget, p.optionValues.set opt.val updated opt.isLt, true) := by
  unfold smdpOptionBackupCosted
  rw [CostedWith.dite_val, dite_eq_left hOpt]
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
theorem smdpDynaBackupStep_coldStart_zero (w : WireInterface) (sgn : ℚ)
    (p : SmdpPlannerState (AgentConfig.forWire w).plannerConfig)
    (hInv : ColdStartPlanInv w sgn 0 0 0 0 0 0 0 p) (hPop : 0 < p.queries.populatedCount)
    (hSgn : sgn = 1 ∨ sgn = -1) :
    let next := smdpDynaBackupStep p (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)
    ColdStartPlanInv w sgn 0 0 0 0 0 0 0 next ∧
      next.queries.populatedCount = p.queries.populatedCount ∧
      next.track = p.track ∧
      next.totalBackups = p.totalBackups + 1 := by
  intro next
  rcases hInv with ⟨hTrR, hOptR, hTrBias0, hOptOutBias0, hSVTB, hSVB, hOptV, hAV, hQSat⟩
  have hNum0 : ∀ x : ℚ, 0 ≤ sgn * x → sgn * x ≤ 0 → x = 0 := fun _ h1 h2 =>
    q_num_zero_of_signed hSgn h1 h2
  have hPull := QuerySet.nextPopulatedQuery_satisfies p.queries hPop _ hQSat
  set pulled := p.queries.nextPopulatedQuery hPop
  have hQLat : pulled.2.1.latent = Vector.replicate 16 zeroLatent := hPull.1.1
  have hQAct : pulled.2.1.action = ⟨0, w.iface.maxActions.positive⟩ := hPull.1.2
  have hNextDef : next =
      let primPred := ((p.transitions.get pulled.2.1.action).predictCosted pulled.2.1.latent).val
      let vNextPrim := (p.stateValue.evalCosted primPred.nextLatent).val
      let primTarget := bellmanTarget (AgentConfig.forWire w).plannerConfig.gamma
        primPred.reward vNextPrim
      let updatedQ := ((p.actionValues.get pulled.2.1.action).updateCosted
        (AgentConfig.forWire w).plannerConfig.planStepSize pulled.2.1.latent primTarget).val
      let optRes := (smdpOptionBackupCosted p (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)
        pulled.2.1.latent).val
      let jointTarget := if optRes.2.2 then maxValueScalar primTarget optRes.1 else primTarget
      let updatedV := (p.stateValue.updateCosted (AgentConfig.forWire w).plannerConfig.planStepSize
        pulled.2.1.latent jointTarget).val
      { p with
        queries := pulled.2.2
        stateValue := updatedV
        actionValues := p.actionValues.set pulled.2.1.action.val updatedQ pulled.2.1.action.isLt
        optionValues := optRes.2.1
        totalBackups := p.totalBackups + 1 } := by
    dsimp only [next]; unfold smdpDynaBackupStep smdpDynaBackupStepCosted
    rw [CostedWith.dite_val, dite_eq_left hPop]
    simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]; rfl
  have hSVB0 : numerical32 p.stateValue.bias.value = 0 := hNum0 _ hSVB.1 hSVB.2
  have hTr0 : numerical32 (p.transitions.get ⟨0, w.iface.maxActions.positive⟩).rewardBias.value =
      0 := hNum0 _ hTrR.1 hTrR.2
  have hPrimRew0 : numerical32 ((p.transitions.get pulled.2.1.action).predictCosted
      pulled.2.1.latent).val.reward.value = 0 := by
    rw [hQAct, hQLat]; exact (transitionSlice_predict_zero_reward_num _).trans hTr0
  have hPrimLat0 : ∀ j : Fin 16, numerical32 (((p.transitions.get pulled.2.1.action).predictCosted
      pulled.2.1.latent).val.nextLatent.get j).value = 0 := fun j => by
    rw [hQAct, hQLat]; exact transitionSlice_predict_zero_nextLatent_num _ hTrBias0 j
  have hVNext0 : numerical32 (p.stateValue.evalCosted
      ((p.transitions.get pulled.2.1.action).predictCosted
        pulled.2.1.latent).val.nextLatent).val.value = 0 := by
    change numerical32 (p.stateValue.eval _).value = 0
    exact (linearHead_eval_zeroCoords_num p.stateValue _ hPrimLat0).trans hSVB0
  set primTarget0 := bellmanTarget (AgentConfig.forWire w).plannerConfig.gamma
    ((p.transitions.get pulled.2.1.action).predictCosted pulled.2.1.latent).val.reward
    (p.stateValue.evalCosted ((p.transitions.get pulled.2.1.action).predictCosted
      pulled.2.1.latent).val.nextLatent).val
  have hPrimTgt0 : numerical32 primTarget0.value = 0 := by
    have hGam : (AgentConfig.forWire w).plannerConfig.gamma = defaultPlannerGamma := rfl
    dsimp only [primTarget0]; rw [hGam]; unfold bellmanTarget
    rcases b32_zero_or_negZero _ ((p.transitions.get pulled.2.1.action).predictCosted
        pulled.2.1.latent).val.reward.legal.1 hPrimRew0 with hR | hR <;>
    rcases b32_zero_or_negZero _ (p.stateValue.evalCosted _).val.legal.1 hVNext0 with hV | hV <;>
    · rw [hR, hV]; decide
  have hOptIdx : 0 < (AgentConfig.forWire w).plannerConfig.model.optionCount := by
    change 0 < 4; omega
  let opt : Fin 4 := ⟨p.totalBackups.toNat % 4, Nat.mod_lt _ (by omega)⟩
  have hOptResEq : (smdpOptionBackupCosted p (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)
      pulled.2.1.latent).val =
      let policyProbs := v2OptionPolicy (AgentConfig.forWire w) maskOnly0 opt pulled.2.1.latent
      let pred := ((p.smdpOptions.get opt).expectedPredictCosted pulled.2.1.latent policyProbs).val
      let optTarget := (smdpBellmanTargetCosted p.stateValue pred).val
      let updatedOptHead := ((p.optionValues.get opt).updateCosted defaultPlannerStepSize
        pulled.2.1.latent optTarget).val
      (optTarget, p.optionValues.set opt.val updatedOptHead opt.isLt, true) :=
    smdpOptionBackupCosted_val_eq p (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)
      pulled.2.1.latent hOptIdx
  have hOptPredRew0 : numerical32 (((p.smdpOptions.get opt).expectedPredictCosted pulled.2.1.latent
      (v2OptionPolicy (AgentConfig.forWire w) maskOnly0 opt
        pulled.2.1.latent)).val.reward.value) = 0 := by
    rw [hQLat]
    have hSup := v2OptionPolicy_maskOnly0_support w opt (Vector.replicate 16 zeroLatent)
    exact (expectedPredict_maskOnly0_reward w.iface.maxActions.positive _ _ hSup.1 hSup.2).trans
      (hNum0 _ (hOptR opt).1 (hOptR opt).2.1)
  have hOptPredLat0 : ∀ j : Fin 16, numerical32 (((p.smdpOptions.get opt).expectedPredictCosted
      pulled.2.1.latent (v2OptionPolicy (AgentConfig.forWire w) maskOnly0 opt
        pulled.2.1.latent)).val.discountedLatent.get j).value = 0 := fun j => by
    rw [hQLat]
    have hSup := v2OptionPolicy_maskOnly0_support w opt (Vector.replicate 16 zeroLatent)
    exact expectedPredict_maskOnly0_zero_outcome_num w.iface.maxActions.positive _ _
      hSup.1 hSup.2 (hOptOutBias0 opt) j
  set optPred0 := ((p.smdpOptions.get opt).expectedPredictCosted pulled.2.1.latent
    (v2OptionPolicy (AgentConfig.forWire w) maskOnly0 opt pulled.2.1.latent)).val
  have hOptTgt0 : numerical32 (smdpBellmanTargetCosted p.stateValue optPred0).val.value = 0 := by
    unfold smdpBellmanTargetCosted
    simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
    have hDot0 : (dotProductWideCosted p.stateValue.weights optPred0.discountedLatent).val =
        binary64Zero :=
      dotProductWide_anyWeights_zeroCoords p.stateValue.weights _ hOptPredLat0
    rw [hDot0]
    have hR0 : (Conversion.widen optPred0.reward.value).add binary64Zero = binary64Zero := by
      rcases b32_zero_or_negZero _ optPred0.reward.legal.1 hOptPredRew0 with hE | hE <;>
        rw [hE] <;> decide
    have hMul0 := b64_mul_zero_l (Conversion.widen p.stateValue.bias.value)
      (Conversion.widen optPred0.gammaTau.value)
      (Conversion.widen_finite _ p.stateValue.bias.legal.1)
      (Conversion.widen_finite _ optPred0.gammaTau.legal.1)
      (by rw [numerical_widen_exact _ p.stateValue.bias.legal.1, hSVB0])
    have hB0 := b64_zero_or_negZero _ hMul0.1 hMul0.2
    rw [hR0]; rcases hB0 with hE | hE <;> rw [hE] <;> decide
  have hUpdate0 : ∀ (head : LinearHead 16) (tgt : ValueScalar),
      numerical32 head.bias.value = 0 → numerical32 tgt.value = 0 →
      numerical32 ((head.updateCosted defaultPlannerStepSize
        (Vector.replicate 16 zeroLatent) tgt).val.bias.value) = 0 := by
    intro head tgt hH0 hT0
    change numerical32 (head.update defaultPlannerStepSize
      (Vector.replicate 16 zeroLatent) tgt).bias.value = 0
    rw [LinearHead.update_bias_eq, updateBias64_eq]
    have hEv0 : numerical32 (head.eval (Vector.replicate 16 zeroLatent)).value = 0 := by
      rw [linearHead_eval_zero_num, hH0]
    rcases b32_zero_or_negZero _ head.bias.legal.1 hH0 with hHB | hHB <;>
    rcases b32_zero_or_negZero _ tgt.legal.1 hT0 with hTB | hTB <;>
    rcases b32_zero_or_negZero _ (head.eval (Vector.replicate 16 zeroLatent)).legal.1 hEv0 with
      hEB | hEB <;>
    · rw [hHB, hTB, hEB]; decide
  rw [hNextDef]
  refine ⟨⟨hTrR, hOptR, hTrBias0, hOptOutBias0, hSVTB, ?_, ?_, ?_, hPull.2⟩,
    QuerySet.nextPopulatedQuery_populatedCount p.queries hPop, rfl, rfl⟩
  · set joint0 := if (smdpOptionBackupCosted p
        (v2OptionPolicy (AgentConfig.forWire w) maskOnly0) pulled.2.1.latent).val.2.2 then
        maxValueScalar primTarget0 (smdpOptionBackupCosted p
          (v2OptionPolicy (AgentConfig.forWire w) maskOnly0) pulled.2.1.latent).val.1
        else primTarget0
    have hJT0 : numerical32 joint0.value = 0 := by
      dsimp only [joint0]; rw [hOptResEq]; simp only [↓reduceIte]; unfold maxValueScalar
      split
      · exact hOptTgt0
      · exact hPrimTgt0
    change 0 ≤ sgn * numerical32 (p.stateValue.updateCosted defaultPlannerStepSize
        pulled.2.1.latent joint0).val.bias.value ∧
      sgn * numerical32 (p.stateValue.updateCosted defaultPlannerStepSize
        pulled.2.1.latent joint0).val.bias.value ≤ 0
    rw [hQLat]
    have hZ : numerical32 (p.stateValue.updateCosted defaultPlannerStepSize
        (Vector.replicate 16 zeroLatent) joint0).val.bias.value = 0 :=
      hUpdate0 p.stateValue joint0 hSVB0 hJT0
    rw [hZ, mul_zero]; exact ⟨le_refl 0, le_refl 0⟩
  · intro o
    rw [hOptResEq]; dsimp only
    set updOpt0 := ((p.optionValues.get opt).updateCosted defaultPlannerStepSize
      pulled.2.1.latent (smdpBellmanTargetCosted p.stateValue optPred0).val).val
    by_cases hEq : o.val = opt.val
    · have hGet : (p.optionValues.set opt.val updOpt0 opt.isLt).get o = updOpt0 := by
        have hFin : o = opt := Fin.ext hEq
        rw [hFin]; exact Vector.getElem_set_self opt.isLt
      rw [hGet]; dsimp only [updOpt0]; rw [hQLat]
      have hZ : numerical32 ((p.optionValues.get opt).updateCosted defaultPlannerStepSize
          (Vector.replicate 16 zeroLatent)
          (smdpBellmanTargetCosted p.stateValue optPred0).val).val.bias.value = 0 :=
        hUpdate0 (p.optionValues.get opt) _ (hNum0 _ (hOptV opt).1 (hOptV opt).2) hOptTgt0
      rw [hZ, mul_zero]; exact ⟨le_refl 0, le_refl 0⟩
    · have hGet : (p.optionValues.set opt.val updOpt0 opt.isLt).get o = p.optionValues.get o :=
        Vector.getElem_set_ne opt.isLt o.isLt (Ne.symm hEq)
      rw [hGet]; exact hOptV o
  · intro a ha
    have hNe : pulled.2.1.action.val ≠ a.val := by rw [hQAct]; exact Ne.symm ha
    set updQ0 := ((p.actionValues.get pulled.2.1.action).updateCosted
      (AgentConfig.forWire w).plannerConfig.planStepSize pulled.2.1.latent primTarget0).val
    have hGet : (p.actionValues.set pulled.2.1.action.val updQ0 pulled.2.1.action.isLt).get a =
        p.actionValues.get a := Vector.getElem_set_ne pulled.2.1.action.isLt a.isLt hNe
    rw [hGet]; exact hAV a ha
theorem smdpDynaBackupStep_coldStart_signed (w : WireInterface) (sgn : ℚ)
    (hSgn : sgn = 1 ∨ sgn = -1) (rHi vHi tHi : ℚ)
    (hrHi : rHi ≤ 1 / 4) (hvLo : 1 / 256 ≤ vHi) (hvHi : vHi ≤ 1 / 2)
    (p : SmdpPlannerState (AgentConfig.forWire w).plannerConfig)
    (hInv : ColdStartPlanInv w sgn (1 / 128) rHi (1 / 256) vHi 0 1 tHi p)
    (hPop : 0 < p.queries.populatedCount) :
    let next := smdpDynaBackupStep p (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)
    let hitOpt : Fin 4 := ⟨p.totalBackups.toNat % 4, Nat.mod_lt _ (by omega)⟩
    ColdStartPlanInv w sgn (1 / 128) rHi (1 / 256) (vHi + 1 / 128) 0 1 tHi next ∧
      (1 / 65536 : ℚ) ≤ sgn * numerical32 (next.optionValues.get hitOpt).bias.value ∧
      (∀ o : Fin 4, o ≠ hitOpt → next.optionValues.get o = p.optionValues.get o) ∧
      next.queries.populatedCount = p.queries.populatedCount ∧
      next.track = p.track ∧
      next.totalBackups = p.totalBackups + 1 := by
  intro next hitOpt
  have _ := hvLo
  rcases hInv with ⟨hTrR, hOptR, hTrBias0, hOptOutBias0, hSVTB, hSVB, hOptV, hAV, hQSat⟩
  have hPull := QuerySet.nextPopulatedQuery_satisfies p.queries hPop _ hQSat
  set pulled := p.queries.nextPopulatedQuery hPop
  have hQLat : pulled.2.1.latent = Vector.replicate 16 zeroLatent := hPull.1.1
  have hQAct : pulled.2.1.action = ⟨0, w.iface.maxActions.positive⟩ := hPull.1.2
  have hNextDef : next =
      let primPred := ((p.transitions.get pulled.2.1.action).predictCosted pulled.2.1.latent).val
      let vNextPrim := (p.stateValue.evalCosted primPred.nextLatent).val
      let primTarget := bellmanTarget (AgentConfig.forWire w).plannerConfig.gamma
        primPred.reward vNextPrim
      let updatedQ := ((p.actionValues.get pulled.2.1.action).updateCosted
        (AgentConfig.forWire w).plannerConfig.planStepSize pulled.2.1.latent primTarget).val
      let optRes := (smdpOptionBackupCosted p (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)
        pulled.2.1.latent).val
      let jointTarget := if optRes.2.2 then maxValueScalar primTarget optRes.1 else primTarget
      let updatedV := (p.stateValue.updateCosted (AgentConfig.forWire w).plannerConfig.planStepSize
        pulled.2.1.latent jointTarget).val
      { p with
        queries := pulled.2.2
        stateValue := updatedV
        actionValues := p.actionValues.set pulled.2.1.action.val updatedQ pulled.2.1.action.isLt
        optionValues := optRes.2.1
        totalBackups := p.totalBackups + 1 } := by
    dsimp only [next]; unfold smdpDynaBackupStep smdpDynaBackupStepCosted
    rw [CostedWith.dite_val, dite_eq_left hPop]
    simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]; rfl
  have hGB := defaultPlannerGamma_bounds
  have hAB := defaultPlannerStepSize_bounds
  have hPrimRewEq : numerical32 ((p.transitions.get pulled.2.1.action).predictCosted
      pulled.2.1.latent).val.reward.value =
      numerical32 (p.transitions.get ⟨0, w.iface.maxActions.positive⟩).rewardBias.value := by
    rw [hQAct, hQLat]; exact transitionSlice_predict_zero_reward_num _
  have hPrimLat0 : ∀ j : Fin 16, numerical32 (((p.transitions.get pulled.2.1.action).predictCosted
      pulled.2.1.latent).val.nextLatent.get j).value = 0 := fun j => by
    rw [hQAct, hQLat]; exact transitionSlice_predict_zero_nextLatent_num _ hTrBias0 j
  have hVNextEq : numerical32 (p.stateValue.evalCosted
      ((p.transitions.get pulled.2.1.action).predictCosted
        pulled.2.1.latent).val.nextLatent).val.value =
      numerical32 p.stateValue.bias.value := by
    change numerical32 (p.stateValue.eval _).value = _
    exact linearHead_eval_zeroCoords_num p.stateValue _ hPrimLat0
  set primTarget := bellmanTarget (AgentConfig.forWire w).plannerConfig.gamma
    ((p.transitions.get pulled.2.1.action).predictCosted pulled.2.1.latent).val.reward
    (p.stateValue.evalCosted ((p.transitions.get pulled.2.1.action).predictCosted
      pulled.2.1.latent).val.nextLatent).val
  have hSVBAbs : |numerical32 p.stateValue.bias.value| ≤ 1 :=
    le_trans (q_abs_of_signed hSgn (q_div_nonneg zero_le_one (q_ofNat_nonneg 256)) hSVB.1 hSVB.2)
      (le_trans hvHi (by simpa only [Nat.cast_one] using q_div_le_one 1 2))
  have hPrimTgtB : (3 / 512 : ℚ) ≤ sgn * numerical32 primTarget.value ∧
      sgn * numerical32 primTarget.value ≤ rHi + vHi + 1 / 1024 := by
    have hApp := bellmanTarget_approx defaultPlannerGamma _ _
      (by
        rw [hPrimRewEq]
        exact le_trans (q_abs_of_signed hSgn (q_div_nonneg zero_le_one (q_ofNat_nonneg 128))
            hTrR.1 hTrR.2)
          (le_trans hrHi (by simpa only [Nat.cast_one] using q_div_le_one 1 4)))
      (by rw [hVNextEq]; exact hSVBAbs)
    rw [hPrimRewEq, hVNextEq] at hApp
    exact q_signed_bellman_bounds hSgn hTrR hSVB
      ⟨le_trans (q_div_nonneg (q_ofNat_nonneg 62) (q_ofNat_nonneg 64)) hGB.1,
        le_trans hGB.2 (by simpa only [Nat.cast_ofNat] using q_div_le_one 127 128)⟩ hApp
  have hOptIdx : 0 < (AgentConfig.forWire w).plannerConfig.model.optionCount := by
    change 0 < 4; decide
  set optPred := ((p.smdpOptions.get hitOpt).expectedPredictCosted pulled.2.1.latent
    (v2OptionPolicy (AgentConfig.forWire w) maskOnly0 hitOpt pulled.2.1.latent)).val
  set optTarget := (smdpBellmanTargetCosted p.stateValue optPred).val
  have hOptResEq : (smdpOptionBackupCosted p (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)
      pulled.2.1.latent).val =
      (optTarget, p.optionValues.set hitOpt.val
        ((p.optionValues.get hitOpt).updateCosted defaultPlannerStepSize pulled.2.1.latent
          optTarget).val hitOpt.isLt, true) :=
    smdpOptionBackupCosted_val_eq p (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)
      pulled.2.1.latent hOptIdx
  have hOptRewEq : numerical32 optPred.reward.value =
      numerical32 ((p.smdpOptions.get hitOpt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).rewardBias.value := by
    dsimp only [optPred]; rw [hQLat]
    have hSup := v2OptionPolicy_maskOnly0_support w hitOpt (Vector.replicate 16 zeroLatent)
    exact expectedPredict_maskOnly0_reward w.iface.maxActions.positive _ _ hSup.1 hSup.2
  have hOptLat0 : ∀ j : Fin 16, numerical32 (optPred.discountedLatent.get j).value = 0 := by
    intro j; dsimp only [optPred]; rw [hQLat]
    have hSup := v2OptionPolicy_maskOnly0_support w hitOpt (Vector.replicate 16 zeroLatent)
    exact expectedPredict_maskOnly0_zero_outcome_num w.iface.maxActions.positive _ _
      hSup.1 hSup.2 (hOptOutBias0 hitOpt) j
  have hOptTgtB : (3 / 512 : ℚ) ≤ sgn * numerical32 optTarget.value ∧
      sgn * numerical32 optTarget.value ≤ rHi + vHi + 1 / 1024 := by
    have hApp := smdpBellmanTarget_zeroCoords_approx p.stateValue optPred hOptLat0
      (by
        rw [hOptRewEq]
        exact le_trans (q_abs_of_signed hSgn (q_div_nonneg zero_le_one (q_ofNat_nonneg 128))
            (hOptR hitOpt).1 (hOptR hitOpt).2.1)
          (le_trans hrHi (by simpa only [Nat.cast_one] using q_div_le_one 1 4)))
      hSVBAbs
    rw [hOptRewEq, mul_comm (numerical32 p.stateValue.bias.value)] at hApp
    have hGtC := (unitInterval_contains_iff optPred.gammaTau.value).mp
      optPred.gammaTau.toUnitProb.legal
    exact q_signed_bellman_bounds hSgn ⟨(hOptR hitOpt).1, (hOptR hitOpt).2.1⟩ hSVB
      ⟨hGtC.2.1, hGtC.2.2⟩ hApp
  have hSumHiLe : rHi + vHi + 1 / 1024 ≤ 1 / 4 + 1 / 2 + 1 / 1024 :=
    add_le_add (add_le_add hrHi hvHi) le_rfl
  have hSumHi1 : rHi + vHi + 1 / 1024 ≤ 1 := le_trans hSumHiLe q_num_consts.2.2.2.1
  have hOptNew := linearHead_update_signed_bounds sgn hSgn (p.optionValues.get hitOpt) optTarget
    0 1 (3 / 512) (rHi + vHi + 1 / 1024) (le_refl 0) (hOptV hitOpt).1 (hOptV hitOpt).2 (le_refl 1)
    (le_refl _) hOptTgtB.1 hOptTgtB.2 hSumHi1
  dsimp only at hOptNew
  set optB : ℚ := sgn * numerical32 ((p.optionValues.get hitOpt).updateCosted
    defaultPlannerStepSize (Vector.replicate 16 zeroLatent) optTarget).val.bias.value
  have hOptNewLo : (1 / 65536 : ℚ) ≤ optB := by
    have h1 : (9 / 1024 : ℚ) * (3 / 512) - 1 / 1048576 ≤ optB := by
      have hL := hOptNew.1
      rw [mul_zero, zero_add] at hL
      exact le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_right hAB.1
        (q_div_nonneg (q_ofNat_nonneg 3) (q_ofNat_nonneg 512))) _) hL
    exact le_trans q_num_consts.2.2.2.2.2.1 h1
  have hOptNewHi : optB ≤ 1 := by
    have hSub : 1 - (1 / 4 + 1 / 2 + 1 / 1024 : ℚ) ≤ 1 - (rHi + vHi + 1 / 1024) :=
      sub_le_sub_left hSumHiLe 1
    have hMul : (9 / 1024 : ℚ) * (1 - (1 / 4 + 1 / 2 + 1 / 1024)) ≤
        numerical32 defaultPlannerStepSize.value * (1 - (rHi + vHi + 1 / 1024)) :=
      mul_le_mul hAB.1 hSub q_num_consts.2.2.2.2.1
        (le_trans (q_div_nonneg (q_ofNat_nonneg 9) (q_ofNat_nonneg 1024)) hAB.1)
    have hR : (1 - numerical32 defaultPlannerStepSize.value) * 1 +
        numerical32 defaultPlannerStepSize.value * (rHi + vHi + 1 / 1024) =
        1 - numerical32 defaultPlannerStepSize.value * (1 - (rHi + vHi + 1 / 1024)) := by
      rw [mul_one, mul_sub, mul_one, sub_sub_eq_add_sub, add_sub_right_comm]
    have h2 : optB ≤ 1 - (9 / 1024 : ℚ) * (1 - (1 / 4 + 1 / 2 + 1 / 1024)) + 1 / 1048576 := by
      have hH := hOptNew.2; rw [hR] at hH
      exact le_trans hH (add_le_add (sub_le_sub_left hMul 1) le_rfl)
    exact le_trans h2 q_num_consts.2.2.2.2.2.2.1
  have hJointB : (3 / 512 : ℚ) ≤ sgn * numerical32 (maxValueScalar primTarget optTarget).value ∧
      sgn * numerical32 (maxValueScalar primTarget optTarget).value ≤ rHi + vHi + 1 / 1024 := by
    unfold maxValueScalar
    split
    · exact hOptTgtB
    · exact hPrimTgtB
  have hVNew := linearHead_update_signed_bounds sgn hSgn p.stateValue
    (maxValueScalar primTarget optTarget) (1 / 256) vHi (3 / 512) (rHi + vHi + 1 / 1024)
    (q_div_nonneg zero_le_one (q_ofNat_nonneg 256)) hSVB.1 hSVB.2
    (le_trans hvHi (by simpa only [Nat.cast_one] using q_div_le_one 1 2))
    (le_refl _) hJointB.1 hJointB.2 hSumHi1
  dsimp only at hVNew
  set vB : ℚ := sgn * numerical32 (p.stateValue.updateCosted defaultPlannerStepSize
    (Vector.replicate 16 zeroLatent) (maxValueScalar primTarget optTarget)).val.bias.value
  have hVNewLo : (1 / 256 : ℚ) ≤ vB := by
    have hR : (1 - numerical32 defaultPlannerStepSize.value) * (1 / 256) +
        numerical32 defaultPlannerStepSize.value * (3 / 512) =
        1 / 256 + numerical32 defaultPlannerStepSize.value * (1 / 512) := by
      rw [sub_mul, one_mul, sub_add_eq_add_sub, add_sub_assoc,
        mul_comm (numerical32 defaultPlannerStepSize.value) (1 / 256 : ℚ),
        mul_comm (1 / 256 : ℚ), ← mul_sub, q_num_consts.2.2.2.2.2.2.2.1]
    have hL := hVNew.1; rw [hR] at hL
    have h1 : (1 / 256 : ℚ) + (9 / 1024) * (1 / 512) - 1 / 1048576 ≤ vB :=
      le_trans (sub_le_sub_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right hAB.1
        (q_div_nonneg zero_le_one (q_ofNat_nonneg 512)))) _) hL
    exact le_trans q_num_consts.2.2.2.2.2.2.2.2.1 h1
  have hVNewHi : vB ≤ vHi + 1 / 128 := by
    have hR0 : 0 ≤ rHi := le_trans (q_div_nonneg zero_le_one (q_ofNat_nonneg 128))
      (le_trans hTrR.1 hTrR.2)
    have hMul : numerical32 defaultPlannerStepSize.value * (rHi + 1 / 1024) ≤
        (11 / 1024) * (1 / 4 + 1 / 1024) :=
      mul_le_mul hAB.2 (add_le_add hrHi le_rfl)
        (add_nonneg hR0 (q_div_nonneg zero_le_one (q_ofNat_nonneg 1024)))
        (q_div_nonneg (q_ofNat_nonneg 11) (q_ofNat_nonneg 1024))
    have hR : (1 - numerical32 defaultPlannerStepSize.value) * vHi +
        numerical32 defaultPlannerStepSize.value * (rHi + vHi + 1 / 1024) =
        vHi + numerical32 defaultPlannerStepSize.value * (rHi + 1 / 1024) := by
      rw [sub_mul, one_mul, add_right_comm rHi vHi, mul_add, sub_add_eq_add_sub,
        ← add_assoc, add_sub_cancel_right]
    have hH := hVNew.2; rw [hR] at hH
    have h1 : vB ≤ vHi + ((11 / 1024 : ℚ) * (1 / 4 + 1 / 1024) + 1 / 1048576) := by
      rw [← add_assoc]
      exact le_trans hH (add_le_add (add_le_add le_rfl hMul) le_rfl)
    exact le_trans h1 (add_le_add le_rfl q_num_consts.2.2.2.2.2.2.2.2.2)
  rw [hNextDef]
  refine ⟨⟨hTrR, hOptR, hTrBias0, hOptOutBias0, hSVTB, ?_, ?_, ?_, hPull.2⟩, ?_, ?_,
    QuerySet.nextPopulatedQuery_populatedCount p.queries hPop, rfl, rfl⟩
  · dsimp only
    rw [hOptResEq]; dsimp only
    change (1 / 256 : ℚ) ≤ sgn * numerical32 (p.stateValue.updateCosted defaultPlannerStepSize
        pulled.2.1.latent (maxValueScalar primTarget optTarget)).val.bias.value ∧
      sgn * numerical32 (p.stateValue.updateCosted defaultPlannerStepSize
        pulled.2.1.latent (maxValueScalar primTarget optTarget)).val.bias.value ≤ vHi + 1 / 128
    rw [hQLat]; exact ⟨hVNewLo, hVNewHi⟩
  · intro o
    rw [hOptResEq]; dsimp only
    set updOpt := ((p.optionValues.get hitOpt).updateCosted defaultPlannerStepSize
      pulled.2.1.latent optTarget).val
    by_cases hEq : o.val = hitOpt.val
    · have hGet : (p.optionValues.set hitOpt.val updOpt hitOpt.isLt).get o = updOpt := by
        have hFin : o = hitOpt := Fin.ext hEq
        rw [hFin]; exact Vector.getElem_set_self hitOpt.isLt
      rw [hGet]; dsimp only [updOpt]; change 0 ≤ _ ∧ _ ≤ 1; rw [hQLat]
      exact ⟨le_trans (q_div_nonneg zero_le_one (q_ofNat_nonneg 65536)) hOptNewLo, hOptNewHi⟩
    · have hGet : (p.optionValues.set hitOpt.val updOpt hitOpt.isLt).get o =
          p.optionValues.get o := Vector.getElem_set_ne hitOpt.isLt o.isLt (Ne.symm hEq)
      rw [hGet]; exact hOptV o
  · intro a ha
    have hNe : pulled.2.1.action.val ≠ a.val := by rw [hQAct]; exact Ne.symm ha
    set updQ := ((p.actionValues.get pulled.2.1.action).updateCosted
      (AgentConfig.forWire w).plannerConfig.planStepSize pulled.2.1.latent primTarget).val
    have hGet : (p.actionValues.set pulled.2.1.action.val updQ pulled.2.1.action.isLt).get a =
        p.actionValues.get a := Vector.getElem_set_ne pulled.2.1.action.isLt a.isLt hNe
    rw [hGet]; exact hAV a ha
  · rw [hOptResEq]; dsimp only
    set updOpt := ((p.optionValues.get hitOpt).updateCosted defaultPlannerStepSize
      pulled.2.1.latent optTarget).val
    have hGet : (p.optionValues.set hitOpt.val updOpt hitOpt.isLt).get hitOpt = updOpt :=
      Vector.getElem_set_self hitOpt.isLt
    rw [hGet]; dsimp only [updOpt]; change (1 / 65536 : ℚ) ≤ _; rw [hQLat]; exact hOptNewLo
  · intro o hNe
    rw [hOptResEq]; dsimp only
    exact Vector.getElem_set_ne hitOpt.isLt o.isLt (fun h => hNe (Fin.ext h.symm))
end AcornVerif.V2.AgentV2SensitivityColdPlan
