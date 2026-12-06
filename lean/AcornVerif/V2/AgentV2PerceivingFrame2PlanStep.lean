module

public import AcornVerif.V2.AgentV2PerceivingFrame2PlanOps

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2PlanStep

open Acorn Acorn.Poly Acorn.Wire
open Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.V2.RealSwiftTd AcornVerif.V2.AgentV2Frame2
open AcornVerif.V2.AgentV2Frame2Float AcornVerif.V2.AgentV2PerceivingFrame2PlanAux
open AcornVerif.V2.AgentV2PerceivingFrame2PlanOps
open Float.Model (Format)

private theorem list_sum16_abs_le (f : Fin 16 → ℚ) (M : ℚ) (h : ∀ i : Fin 16, |f i| ≤ M) :
    |((List.finRange 16).map f).sum| ≤ 16 * M := by
  have hL : ∀ xs : List (Fin 16), |(xs.map f).sum| ≤ (xs.length : ℚ) * M := by
    intro xs; induction xs with
    | nil => simp
    | cons i rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hTri := abs_add_le (f i) (rest.map f).sum
      linarith only [hTri, h i, ih]
  have h16 := hL (List.finRange 16); rw [List.length_finRange] at h16; exact_mod_cast h16

theorem affineWide16_reward_approx (w : Vector ModelWeight 16) (b : ModelWeight)
    (z : LatentVec 16) (W B : ℚ) (hWNN : 0 ≤ W) (hWLe : W ≤ 3) (hBLe : B ≤ 15)
    (hW : ∀ i : Fin 16, |numerical32 (w.get i).value| ≤ W)
    (hB : |numerical32 b.value| ≤ B) :
    let rew := Bounded32.project rewardRange (Conversion.narrow (affineWideCosted w b z).val)
    |numerical32 rew.value -
      (((List.finRange 16).map fun i =>
        numerical32 (w.get i).value * numerical32 (z.get i).value).sum +
        numerical32 b.value)| ≤ 1 / 50000 := by
  have hHead := linearHead_eval16_approx ⟨w, b⟩ z W B hWNN hWLe hBLe hW hB
  rw [LinearHead.eval_eq] at hHead
  exact hHead

theorem affineWide16_reward_abs_le (w : Vector ModelWeight 16) (b : ModelWeight)
    (z : LatentVec 16) (W B : ℚ) (hWNN : 0 ≤ W) (hWLe : W ≤ 3) (hBLe : B ≤ 15)
    (hW : ∀ i : Fin 16, |numerical32 (w.get i).value| ≤ W)
    (hB : |numerical32 b.value| ≤ B) :
    let rew := Bounded32.project rewardRange (Conversion.narrow (affineWideCosted w b z).val)
    |numerical32 rew.value| ≤ 16 * W + B + 1 / 50000 := by
  have hA := affineWide16_reward_approx w b z W B hWNN hWLe hBLe hW hB
  have hS := list_sum16_abs_le
    (fun i : Fin 16 => numerical32 (w.get i).value * numerical32 (z.get i).value) W
    (fun i => by
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul (hW i) (latentScalar_abs_le (z.get i))
        (abs_nonneg _) hWNN)
  have hEx : |((List.finRange 16).map fun i =>
      numerical32 (w.get i).value * numerical32 (z.get i).value).sum +
      numerical32 b.value| ≤ 16 * W + B :=
    le_trans (abs_add_le _ _) (by linarith only [hS, hB])
  exact plan_q_abs_le_of_sub hA hEx

structure OptRewardInv (OW OB OTrW OTrB : ℚ) (m : SmdpOptionModel 16 2) : Prop where
  rewW : ∀ (a : Fin 2) (i : Fin 16),
    |numerical32 ((m.slices.get a).rewardWeights.get i).value| ≤ OW
  rewB : ∀ a : Fin 2, |numerical32 (m.slices.get a).rewardBias.value| ≤ OB
  trW : ∀ (a : Fin 2) (i : Fin 16), |numerical32 ((m.slices.get a).trace.get i).value| ≤ OTrW
  trB : ∀ a : Fin 2, |numerical32 (m.slices.get a).biasTrace.value| ≤ OTrB

theorem optRewardInv_initial :
    OptRewardInv 0 0 0 0 (SmdpOptionModel.initial 16 2 defaultPlannerGamma) := by
  refine ⟨fun a i => ?_, fun a => ?_, fun a i => ?_, fun a => ?_⟩
  · change |numerical32
      (((Vector.replicate 2 (SmdpOptionSlice.initial 16)).get a).rewardWeights.get i).value| ≤ 0
    rw [plan_vec_get_replicate]
    change |numerical32 ((Vector.replicate 16 zeroWeight).get i).value| ≤ 0
    rw [plan_vec_get_replicate, show zeroWeight.value = Binary32.zero from rfl,
      binary32_zero_numerical, abs_zero]
  · change |numerical32
      ((Vector.replicate 2 (SmdpOptionSlice.initial 16)).get a).rewardBias.value| ≤ 0
    rw [plan_vec_get_replicate, show (SmdpOptionSlice.initial 16).rewardBias.value = Binary32.zero
      from rfl, binary32_zero_numerical, abs_zero]
  · change |numerical32 (((Vector.replicate 2 (SmdpOptionSlice.initial 16)).get a).trace.get
      i).value| ≤ 0
    rw [plan_vec_get_replicate]
    change |numerical32 ((Vector.replicate 16 zeroTrace).get i).value| ≤ 0
    rw [plan_vec_get_replicate, show zeroTrace.value = Binary32.zero from rfl,
      binary32_zero_numerical, abs_zero]
  · change |numerical32
      ((Vector.replicate 2 (SmdpOptionSlice.initial 16)).get a).biasTrace.value| ≤ 0
    rw [plan_vec_get_replicate, show (SmdpOptionSlice.initial 16).biasTrace.value = Binary32.zero
      from rfl, binary32_zero_numerical, abs_zero]

theorem optRewardInv_mono {OW OB OTrW OTrB OW' OB' OTrW' OTrB' : ℚ}
    {m : SmdpOptionModel 16 2} (h : OptRewardInv OW OB OTrW OTrB m)
    (hW : OW ≤ OW') (hB : OB ≤ OB') (hTW : OTrW ≤ OTrW') (hTB : OTrB ≤ OTrB') :
    OptRewardInv OW' OB' OTrW' OTrB' m :=
  ⟨fun a i => le_trans (h.rewW a i) hW, fun a => le_trans (h.rewB a) hB,
    fun a i => le_trans (h.trW a i) hTW, fun a => le_trans (h.trB a) hTB⟩

theorem smdpOptionModel_expectedPredict_reward_abs_le
    (m : SmdpOptionModel 16 2) (mask : ActionMask probeCfg.maxActions)
    (opt : Fin probeCfg.optionCount) (z : LatentVec 16)
    (OW OB OTrW OTrB : ℚ) (hInv : OptRewardInv OW OB OTrW OTrB m)
    (hWNN : 0 ≤ OW) (hWLe : OW ≤ 3) (hBLe : OB ≤ 15) :
    let pred := (m.expectedPredictCosted z (v2OptionPolicy probeCfg mask opt z)).val
    |numerical32 pred.reward.value| ≤ 16 * OW + OB + 1 / 50000 := by
  let preds := (CostedWith.mapVector (fun sl => sl.predictCosted m.gamma z) m.slices).val
  have hGet : ∀ a : Fin 2,
      preds.get a = ((m.slices.get a).predictCosted m.gamma z).val := fun a => by
    dsimp only [preds]; rw [CostedWith.mapVector_val, plan_vec_get_map]
  have hRewA : ∀ a : Fin 2,
      |numerical32 (preds.get a).reward.value| ≤ 16 * OW + OB + 1 / 50000 := by
    intro a; rw [hGet a]
    simp only [SmdpOptionSlice.predictCosted, CostedWith.bind_val,
      CostedWith.mapSite_val, CostedWith.op_val, CostedWith.attach_val]
    exact affineWide16_reward_abs_le (m.slices.get a).rewardWeights (m.slices.get a).rewardBias z
      OW OB hWNN hWLe hBLe (hInv.rewW a) (hInv.rewB a)
  have hWs := weightedScalar_oneHot mask opt z (fun a => (preds.get a).reward.value)
    (fun a => (preds.get a).reward.legal.1)
    (fun a => le_trans (valueScalar_abs_le (preds.get a).reward) (by norm_num))
  set idx := v2OptionTargetAction probeCfg mask opt
  have hIdxB := valueScalar_abs_le (preds.get idx).reward
  have hNarF := narrow_finite_of_abs_le _ hWs.1 (by rw [hWs.2]; exact le_trans hIdxB (by norm_num))
  have hNarR := narrow_roundNearestEven _ hWs.1 hNarF
  rw [hWs.2, roundNearestEven_exact32 _ (preds.get idx).reward.legal.1] at hNarR
  have hNarN : numerical32 (Conversion.narrow _) = numerical32 (preds.get idx).reward.value :=
    Rat.cast_inj.mp hNarR
  simp only [SmdpOptionModel.expectedPredictCosted, CostedWith.bind_val, CostedWith.op_val]
  exact project_abs_le_of_zero_in rewardRange (by rw [rewardRange_bounds.1]; norm_num)
    (by rw [rewardRange_bounds.2]; norm_num) _ hNarF _ (by rw [hNarN]; exact hRewA idx)

private theorem activateTraceEntry_abs_le (tc : UnitProb) (stored : ModelTrace)
    (feat : LatentScalar) (isTaken : Bool) (S F : ℚ)
    (hSB : |numerical32 stored.value| ≤ S) (hSLe : S ≤ 10)
    (hFB : |numerical32 feat.value| ≤ F) (hFLe : F ≤ 1) :
    |numerical32 (activateTraceEntry tc stored feat isTaken).value| ≤ S + F + 1 / 50000 := by
  have hSNN : 0 ≤ S := le_trans (abs_nonneg _) hSB
  have hFNN : 0 ≤ F := le_trans (abs_nonneg _) hFB
  unfold activateTraceEntry
  have hTC := AcornVerif.V2.AgentV2Frame2Float.unitProb_bounds tc
  split
  · have hWTC := Conversion.widen_finite _ tc.legal.1
    have hWTCN := numerical_widen_exact _ tc.legal.1
    have hWS := Conversion.widen_finite _ stored.legal.1
    have hWSN := numerical_widen_exact _ stored.legal.1
    have hDecB : |numerical64 (Conversion.widen tc.value) *
        numerical64 (Conversion.widen stored.value)| ≤ S := by
      rw [hWTCN, hWSN, abs_mul, abs_of_nonneg hTC.1]
      simpa only [one_mul] using mul_le_mul hTC.2 hSB (abs_nonneg _) zero_le_one
    have hDec := binary64_mul_finite_error _ _ hWTC hWS (by linarith only [hDecB, hSLe])
    set dec := (Conversion.widen tc.value).mul (Conversion.widen stored.value)
    have hDecAbs : |numerical64 dec| ≤ S + 1 / 10000000 := by
      have h1 := plan_q_abs_le_of_sub hDec.2 hDecB; linarith only [h1]
    cases isTaken
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hNar := b64_narrow_err_64 dec hDec.1 (by linarith only [hDecAbs, hSLe])
      have hNarAbs : |numerical32 (Conversion.narrow dec)| ≤ S + F + 1 / 50000 := by
        have h1 := plan_q_abs_le_of_sub hNar.2 hDecAbs; linarith only [h1, hFNN]
      exact project_abs_le_of_zero_in traceRange (by rw [traceRange_bounds.1]; norm_num)
        (by rw [traceRange_bounds.2]; norm_num) _ hNar.1 _ hNarAbs
    · simp only [↓reduceIte]
      have hWF := Conversion.widen_finite _ feat.legal.1
      have hWFN := numerical_widen_exact _ feat.legal.1
      have hSumB : |numerical64 dec + numerical64 (Conversion.widen feat.value)| ≤
          S + F + 1 / 10000000 := by
        rw [hWFN]; exact le_trans (abs_add_le _ _) (by linarith only [hDecAbs, hFB])
      have hAdd := binary64_add_finite_error dec _ hDec.1 hWF (by linarith only [hSumB, hSLe, hFLe])
      set tot := dec.add (Conversion.widen feat.value)
      have hTotAbs : |numerical64 tot| ≤ S + F + 2 / 10000000 := by
        have h1 := plan_q_abs_le_of_sub hAdd.2 hSumB; linarith only [h1]
      have hNar := b64_narrow_err_64 tot hAdd.1 (by linarith only [hTotAbs, hSLe, hFLe])
      have hNarAbs : |numerical32 (Conversion.narrow tot)| ≤ S + F + 1 / 50000 := by
        have h1 := plan_q_abs_le_of_sub hNar.2 hTotAbs; linarith only [h1]
      exact project_abs_le_of_zero_in traceRange (by rw [traceRange_bounds.1]; norm_num)
        (by rw [traceRange_bounds.2]; norm_num) _ hNar.1 _ hNarAbs
  · cases isTaken
    · simp only [Bool.false_eq_true, ↓reduceIte]
      change |numerical32 Binary32.zero| ≤ _; rw [binary32_zero_numerical, abs_zero]
      linarith only [hSNN, hFNN]
    · simp only [↓reduceIte]
      exact project_abs_le_of_zero_in traceRange (by rw [traceRange_bounds.1]; norm_num)
        (by rw [traceRange_bounds.2]; norm_num) _ feat.legal.1 _ (by linarith only [hFB, hSNN])

private theorem storeTraceAfterTermination_abs_le (active : ModelTrace) (A : ℚ)
    (hAB : |numerical32 active.value| ≤ A) (hALe : A ≤ 10) :
    |numerical32 (storeTraceAfterTermination defaultPlannerGamma defaultOptionTermProb
      active).value| ≤ (3 / 4) * A + 1 / 50000 := by
  have hANN : 0 ≤ A := le_trans (abs_nonneg _) hAB
  unfold storeTraceAfterTermination
  have hCond : (Binary32.zero.less defaultPlannerGamma.value &&
      defaultOptionTermProb.value.less .one) = true := by decide
  simp only [hCond, ↓reduceIte]
  have hContE : binary64One.sub (Conversion.widen defaultOptionTermProb.value) =
      ⟨0x3fe8000000000000⟩ := by decide
  have hContF : (⟨0x3fe8000000000000⟩ : Binary64).Finite := by decide
  have hContN : numerical64 ⟨0x3fe8000000000000⟩ = 3 / 4 := by
    change (1 : ℚ) * 6755399441055744 * (2 : ℚ) ^ (-53 : Int) = 3 / 4; norm_num
  rw [hContE]
  have hWG := Conversion.widen_finite _ defaultPlannerGamma.legal.1
  have hWGN := (numerical_widen_exact _ defaultPlannerGamma.legal.1).trans defaultPlannerGamma_num
  have hEffB : |numerical64 (Conversion.widen defaultPlannerGamma.value) *
      numerical64 ⟨0x3fe8000000000000⟩| ≤ 3 / 4 := by
    rw [hWGN, hContN]; norm_num
  have hEff := binary64_mul_finite_error _ _ hWG hContF (le_trans hEffB (by norm_num))
  set eff := (Conversion.widen defaultPlannerGamma.value).mul ⟨0x3fe8000000000000⟩
  have hEffAbs : |numerical64 eff| ≤ 3 / 4 + 1 / 100000000 :=
    le_trans (plan_q_abs_le_of_sub hEff.2 hEffB) (by norm_num)
  have hWA := Conversion.widen_finite _ active.legal.1
  have hWAN := numerical_widen_exact _ active.legal.1
  have hMulB : |numerical64 eff * numerical64 (Conversion.widen active.value)| ≤
      (3 / 4) * A + 1 / 10000000 := by
    rw [hWAN, abs_mul]
    have h1 := mul_le_mul hEffAbs hAB (abs_nonneg _) (by norm_num)
    linarith only [h1, hALe]
  have hMul := binary64_mul_finite_error eff _ hEff.1 hWA (by linarith only [hMulB, hALe])
  set prod := eff.mul (Conversion.widen active.value)
  have hProdAbs : |numerical64 prod| ≤ (3 / 4) * A + 2 / 10000000 := by
    have h1 := plan_q_abs_le_of_sub hMul.2 hMulB; linarith only [h1]
  have hNar := b64_narrow_err_64 prod hMul.1 (by linarith only [hProdAbs, hALe])
  have hNarAbs : |numerical32 (Conversion.narrow prod)| ≤ (3 / 4) * A + 1 / 50000 := by
    have h1 := plan_q_abs_le_of_sub hNar.2 hProdAbs; linarith only [h1]
  exact project_abs_le_of_zero_in traceRange (by rw [traceRange_bounds.1]; norm_num)
    (by rw [traceRange_bounds.2]; norm_num) _ hNar.1 _ hNarAbs

theorem smdpOptionModel_update_reward_inv
    (m : SmdpOptionModel 16 2) (hGamma : m.gamma = defaultPlannerGamma)
    (mask : ActionMask probeCfg.maxActions) (opt : Fin probeCfg.optionCount)
    (piProb muProb : UnitProb) (prevLat nextLat : LatentVec 16) (act : Fin 2)
    (rew : ModelReward) (R OW OB OTrW OTrB FPrev DRew : ℚ)
    (hInv : OptRewardInv OW OB OTrW OTrB m)
    (hR : |numerical32 rew.value| ≤ R)
    (hFPrev : ∀ i : Fin 16, |numerical32 (prevLat.get i).value| ≤ FPrev)
    (hFPrevLe : FPrev ≤ 1) (hWNN : 0 ≤ OW) (hWLe : OW ≤ 2) (hBLe : OB ≤ 5)
    (hTWLe : OTrW ≤ 3) (hTBLe : OTrB ≤ 3)
    (hDGe : R + 2 * (16 * OW + OB) + 1 / 1000 ≤ DRew) (hDLe : DRew ≤ 40) :
    let m' := (m.updateCosted .retrace defaultPlannerLambda defaultPlannerStepSize
      piProb muProb defaultOptionTermProb (v2OptionPolicy probeCfg mask opt nextLat)
      prevLat nextLat act rew).val
    OptRewardInv
      (OW + (1 / 100) * DRew * (OTrW + FPrev + 1 / 50000) + 1 / 35000)
      (OB + (1 / 100) * DRew * (OTrB + 1 + 1 / 50000) + 1 / 35000)
      ((3 / 4) * (OTrW + FPrev + 1 / 50000) + 1 / 50000)
      ((3 / 4) * (OTrB + 1 + 1 / 50000) + 1 / 50000) m' := by
  intro m'
  have hFNN : 0 ≤ FPrev := le_trans (abs_nonneg _) (hFPrev ⟨0, by decide⟩)
  have hTWNN : 0 ≤ OTrW :=
    le_trans (abs_nonneg _) (hInv.trW ⟨0, by decide⟩ ⟨0, by decide⟩)
  have hTBNN : 0 ≤ OTrB := le_trans (abs_nonneg _) (hInv.trB ⟨0, by decide⟩)
  have hBNN : 0 ≤ OB := le_trans (abs_nonneg _) (hInv.rewB ⟨0, by decide⟩)
  have hRNN : 0 ≤ R := le_trans (abs_nonneg _) hR
  have hDNN : 0 ≤ DRew := by linarith only [hDGe, hRNN, hWNN, hBNN]
  let predPrev := ((m.slices.get act).predictWithJacCosted m.gamma prevLat).val.pred
  have hPrevEq : predPrev = ((m.slices.get act).predictCosted m.gamma prevLat).val :=
    (m.slices.get act).predictWithJacCosted_pred_eq m.gamma prevLat
  have hPrevR : |numerical32 predPrev.reward.value| ≤ 16 * OW + OB + 1 / 50000 := by
    rw [hPrevEq]
    simp only [SmdpOptionSlice.predictCosted, CostedWith.bind_val,
      CostedWith.mapSite_val, CostedWith.op_val, CostedWith.attach_val]
    exact affineWide16_reward_abs_le (m.slices.get act).rewardWeights
      (m.slices.get act).rewardBias prevLat OW OB hWNN (by linarith only [hWLe])
      (by linarith only [hBLe]) (hInv.rewW act) (hInv.rewB act)
  let predNext := (m.expectedPredictCosted nextLat (v2OptionPolicy probeCfg mask opt nextLat)).val
  have hNextR : |numerical32 predNext.reward.value| ≤ 16 * OW + OB + 1 / 50000 :=
    smdpOptionModel_expectedPredict_reward_abs_le m mask opt nextLat OW OB OTrW OTrB hInv hWNN
      (by linarith only [hWLe]) (by linarith only [hBLe])
  let tgtRew64 := smdpRewardTarget64 m.gamma defaultOptionTermProb rew predNext.reward
  let deltaRew64 := tgtRew64.sub (Conversion.widen predPrev.reward.value)
  have hContE : binary64One.sub (Conversion.widen defaultOptionTermProb.value) =
      ⟨0x3fe8000000000000⟩ := by decide
  have hContF : (⟨0x3fe8000000000000⟩ : Binary64).Finite := by decide
  have hContN : numerical64 ⟨0x3fe8000000000000⟩ = 3 / 4 := by
    change (1 : ℚ) * 6755399441055744 * (2 : ℚ) ^ (-53 : Int) = 3 / 4; norm_num
  have hEffF : ((Conversion.widen m.gamma.value).mul ⟨0x3fe8000000000000⟩).Finite ∧
      |numerical64 ((Conversion.widen m.gamma.value).mul ⟨0x3fe8000000000000⟩)| ≤ 1 := by
    rw [hGamma]
    have hWG := Conversion.widen_finite _ defaultPlannerGamma.legal.1
    have hWGN := (numerical_widen_exact _ defaultPlannerGamma.legal.1).trans defaultPlannerGamma_num
    have hEB : |numerical64 (Conversion.widen defaultPlannerGamma.value) *
        numerical64 ⟨0x3fe8000000000000⟩| ≤ 3 / 4 := by rw [hWGN, hContN]; norm_num
    have hM := binary64_mul_finite_error _ _ hWG hContF (le_trans hEB (by norm_num))
    exact ⟨hM.1, le_trans (plan_q_abs_le_of_sub hM.2 hEB) (by norm_num)⟩
  have hTgt : tgtRew64.Finite ∧ |numerical64 tgtRew64| ≤ R + (16 * OW + OB) + 1 / 10000 := by
    dsimp only [tgtRew64]; unfold smdpRewardTarget64; rw [hContE]
    have hWN := Conversion.widen_finite _ predNext.reward.legal.1
    have hWNN' := numerical_widen_exact _ predNext.reward.legal.1
    have hMB : |numerical64 ((Conversion.widen m.gamma.value).mul ⟨0x3fe8000000000000⟩) *
        numerical64 (Conversion.widen predNext.reward.value)| ≤ 16 * OW + OB + 1 / 50000 := by
      rw [hWNN', abs_mul]
      simpa only [one_mul] using mul_le_mul hEffF.2 hNextR (abs_nonneg _) zero_le_one
    have hM := binary64_mul_finite_error _ _ hEffF.1 hWN (by linarith only [hMB, hWLe, hBLe])
    have hMAbs : |numerical64 (((Conversion.widen m.gamma.value).mul ⟨0x3fe8000000000000⟩).mul
        (Conversion.widen predNext.reward.value))| ≤ 16 * OW + OB + 2 / 50000 := by
      have h1 := plan_q_abs_le_of_sub hM.2 hMB; linarith only [h1]
    have hWR := Conversion.widen_finite _ rew.legal.1
    have hWRN := numerical_widen_exact _ rew.legal.1
    have hAB : |numerical64 (Conversion.widen rew.value) +
        numerical64 (((Conversion.widen m.gamma.value).mul ⟨0x3fe8000000000000⟩).mul
          (Conversion.widen predNext.reward.value))| ≤ R + 16 * OW + OB + 2 / 50000 := by
      rw [hWRN]; exact le_trans (abs_add_le _ _) (by linarith only [hR, hMAbs])
    have hA := binary64_add_finite_error _ _ hWR hM.1
      (by linarith only [hAB, hDGe, hDLe, hWNN, hBNN])
    exact ⟨hA.1, by have h1 := plan_q_abs_le_of_sub hA.2 hAB; linarith only [h1]⟩
  have hDelta : deltaRew64.Finite ∧ |numerical64 deltaRew64| ≤ DRew := by
    dsimp only [deltaRew64]
    have hWP := Conversion.widen_finite _ predPrev.reward.legal.1
    have hWPN := numerical_widen_exact _ predPrev.reward.legal.1
    have hSB : |numerical64 tgtRew64 - numerical64 (Conversion.widen predPrev.reward.value)| ≤
        R + 2 * (16 * OW + OB) + 2 / 10000 := by
      rw [hWPN]; exact le_trans (abs_sub _ _) (by linarith only [hTgt.2, hPrevR])
    have hS := binary64_sub_finite_error tgtRew64 _ hTgt.1 hWP (by linarith only [hSB, hDGe, hDLe])
    exact ⟨hS.1, by have h1 := plan_q_abs_le_of_sub hS.2 hSB; linarith only [h1, hDGe]⟩
  let tc := offPolicyTraceWeight .retrace defaultPlannerLambda piProb muProb
  have hSlice : ∀ a : Fin 2, m'.slices.get a =
      ((m.slices.get a).applyTdCosted m.gamma defaultPlannerStepSize tc defaultOptionTermProb
        prevLat (a.val == act.val) _ _ deltaRew64 _ _).val := fun a => by
    dsimp only [m']; unfold SmdpOptionModel.updateCosted
    simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.mapFinIdx_val]
    rw [plan_vec_get_mapFinIdx]
  refine ⟨fun a i => ?_, fun a => ?_, fun a i => ?_, fun a => ?_⟩
  · rw [hSlice a]
    simp only [SmdpOptionSlice.applyTdCosted, activateSliceTracesCosted,
      updateSliceScalarHeadCosted, storeSliceTracesCosted, CostedWith.bind_val,
      CostedWith.ofFn_val, CostedWith.op_val, CostedWith.pure_val]
    rw [plan_vec_get_ofFn, plan_vec_get_ofFn]
    have hActT := activateTraceEntry_abs_le tc ((m.slices.get a).trace.get i) (prevLat.get i)
      (a.val == act.val) OTrW FPrev (hInv.trW a i) (by linarith only [hTWLe]) (hFPrev i) hFPrevLe
    have hUpd := safeUpdateWeight64_approx deltaRew64 ((m.slices.get a).rewardWeights.get i)
      (activateTraceEntry tc ((m.slices.get a).trace.get i) (prevLat.get i) (a.val == act.val))
      hDelta.1 (le_trans hDelta.2 hDLe) (le_trans (hInv.rewW a i) (by linarith only [hWLe]))
      (by linarith only [hActT, hTWLe, hFPrevLe])
    have hEx : |numerical32 ((m.slices.get a).rewardWeights.get i).value +
        (1 / 100) * numerical64 deltaRew64 *
          numerical32 (activateTraceEntry tc ((m.slices.get a).trace.get i)
            (prevLat.get i) (a.val == act.val)).value| ≤
        OW + (1 / 100) * DRew * (OTrW + FPrev + 1 / 50000) := by
      have hP : |(1 / 100) * numerical64 deltaRew64 *
          numerical32 (activateTraceEntry tc ((m.slices.get a).trace.get i)
            (prevLat.get i) (a.val == act.val)).value| ≤
          (1 / 100) * DRew * (OTrW + FPrev + 1 / 50000) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100), mul_assoc]
        have h1 := mul_le_mul hDelta.2 hActT (abs_nonneg _) hDNN
        nlinarith only [h1]
      exact le_trans (abs_add_le _ _) (by linarith only [hInv.rewW a i, hP])
    exact plan_q_abs_le_of_sub hUpd hEx
  · rw [hSlice a]
    simp only [SmdpOptionSlice.applyTdCosted, activateSliceTracesCosted,
      updateSliceScalarHeadCosted, storeSliceTracesCosted, CostedWith.bind_val,
      CostedWith.ofFn_val, CostedWith.op_val, CostedWith.pure_val]
    have hActT : |numerical32 (activateBiasTrace tc (m.slices.get a).biasTrace
        (a.val == act.val)).value| ≤ OTrB + 1 + 1 / 50000 :=
      activateTraceEntry_abs_le tc (m.slices.get a).biasTrace oneLatent
        (a.val == act.val) OTrB 1 (hInv.trB a) (by linarith only [hTBLe])
        (by change |numerical32 Binary32.one| ≤ 1; rw [binary32_one_numerical]; norm_num) le_rfl
    have hUpd := safeUpdateWeight64_approx deltaRew64 (m.slices.get a).rewardBias
      (activateBiasTrace tc (m.slices.get a).biasTrace (a.val == act.val))
      hDelta.1 (le_trans hDelta.2 hDLe) (le_trans (hInv.rewB a) (by linarith only [hBLe]))
      (by linarith only [hActT, hTBLe])
    have hEx : |numerical32 (m.slices.get a).rewardBias.value +
        (1 / 100) * numerical64 deltaRew64 *
          numerical32 (activateBiasTrace tc (m.slices.get a).biasTrace
            (a.val == act.val)).value| ≤
        OB + (1 / 100) * DRew * (OTrB + 1 + 1 / 50000) := by
      have hP : |(1 / 100) * numerical64 deltaRew64 *
          numerical32 (activateBiasTrace tc (m.slices.get a).biasTrace
            (a.val == act.val)).value| ≤
          (1 / 100) * DRew * (OTrB + 1 + 1 / 50000) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100), mul_assoc]
        have h1 := mul_le_mul hDelta.2 hActT (abs_nonneg _) hDNN
        nlinarith only [h1]
      exact le_trans (abs_add_le _ _) (by linarith only [hInv.rewB a, hP])
    exact plan_q_abs_le_of_sub hUpd hEx
  · rw [hSlice a]
    simp only [SmdpOptionSlice.applyTdCosted, activateSliceTracesCosted,
      updateSliceScalarHeadCosted, storeSliceTracesCosted, CostedWith.bind_val,
      CostedWith.ofFn_val, CostedWith.op_val, CostedWith.pure_val]
    rw [plan_vec_get_ofFn, plan_vec_get_ofFn, hGamma]
    have hActT := activateTraceEntry_abs_le tc ((m.slices.get a).trace.get i) (prevLat.get i)
      (a.val == act.val) OTrW FPrev (hInv.trW a i) (by linarith only [hTWLe]) (hFPrev i) hFPrevLe
    exact storeTraceAfterTermination_abs_le _ _ hActT (by linarith only [hTWLe, hFPrevLe])
  · rw [hSlice a]
    simp only [SmdpOptionSlice.applyTdCosted, activateSliceTracesCosted,
      updateSliceScalarHeadCosted, storeSliceTracesCosted, CostedWith.bind_val,
      CostedWith.ofFn_val, CostedWith.op_val, CostedWith.pure_val, hGamma]
    have hActT := activateTraceEntry_abs_le tc (m.slices.get a).biasTrace oneLatent
      (a.val == act.val) OTrB 1 (hInv.trB a) (by linarith only [hTBLe])
      (by change |numerical32 Binary32.one| ≤ 1; rw [binary32_one_numerical]; norm_num) le_rfl
    exact storeTraceAfterTermination_abs_le _ _ hActT (by linarith only [hTBLe])

structure TransInv (DW RIn ROut B RW RB : ℚ) (sl : TransitionSlice 16) : Prop where
  diagW : ∀ i : Fin 16, |numerical32 (sl.diagWeights.get i).value| ≤ DW
  rankIn : ∀ i : Fin 16, |numerical32 (sl.rankIn.get i).value| ≤ RIn
  rankOut : ∀ i : Fin 16, |numerical32 (sl.rankOut.get i).value| ≤ ROut
  bias : ∀ i : Fin 16, |numerical32 (sl.bias.get i).value| ≤ B
  rewW : ∀ i : Fin 16, |numerical32 (sl.rewardWeights.get i).value| ≤ RW
  rewB : |numerical32 sl.rewardBias.value| ≤ RB

theorem transInv_initial : TransInv 0 (1 / 16) 0 0 0 0 (TransitionSlice.initial 16) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, ?_⟩
  · rw [(TransitionSlice.initial_weights_eq 16).1, plan_vec_get_replicate,
      show zeroWeight.value = Binary32.zero from rfl, binary32_zero_numerical, abs_zero]
  · rw [TransitionSlice.initial_rankIn_get 16 i]; unfold initRankInWeight
    split
    · change |numerical32 ⟨0x3d800000⟩| ≤ 1 / 16
      have hN : numerical32 ⟨0x3d800000⟩ = 1 / 16 := by
        change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = 1 / 16; norm_num
      rw [hN]; norm_num
    · change |numerical32 ⟨0xbd800000⟩| ≤ 1 / 16
      have hN : numerical32 ⟨0xbd800000⟩ = -(1 / 16) := by
        change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = -(1 / 16); norm_num
      rw [hN]; norm_num
  · rw [TransitionSlice.initial_rankOut_get 16 i, show zeroWeight.value = Binary32.zero from rfl,
      binary32_zero_numerical, abs_zero]
  · rw [(TransitionSlice.initial_bias_eq 16).1, plan_vec_get_replicate,
      show zeroWeight.value = Binary32.zero from rfl, binary32_zero_numerical, abs_zero]
  · rw [(TransitionSlice.initial_weights_eq 16).2, plan_vec_get_replicate,
      show zeroWeight.value = Binary32.zero from rfl, binary32_zero_numerical, abs_zero]
  · rw [(TransitionSlice.initial_bias_eq 16).2, show zeroWeight.value = Binary32.zero from rfl,
      binary32_zero_numerical, abs_zero]

theorem transInv_mono {DW RIn ROut B RW RB DW' RIn' ROut' B' RW' RB' : ℚ}
    {sl : TransitionSlice 16} (h : TransInv DW RIn ROut B RW RB sl)
    (h1 : DW ≤ DW') (h2 : RIn ≤ RIn') (h3 : ROut ≤ ROut')
    (h4 : B ≤ B') (h5 : RW ≤ RW') (h6 : RB ≤ RB') :
    TransInv DW' RIn' ROut' B' RW' RB' sl :=
  ⟨fun i => le_trans (h.diagW i) h1, fun i => le_trans (h.rankIn i) h2,
    fun i => le_trans (h.rankOut i) h3, fun i => le_trans (h.bias i) h4,
    fun i => le_trans (h.rewW i) h5, le_trans h.rewB h6⟩

theorem transitionSlice_predict_bounds (sl : TransitionSlice 16) (z : LatentVec 16)
    (DW RIn ROut B RW RB : ℚ) (hInv : TransInv DW RIn ROut B RW RB sl)
    (hSmall : DW + (16 * RIn + 1 / 1000000) * ROut + B ≤ 3 / 50)
    (hRInLe : RIn ≤ 1) (hRWLe : RW ≤ 3) (hRBLe : RB ≤ 15) :
    let pred := (sl.predictCosted z).val
    (∀ i : Fin 16, |numerical32 (pred.nextLatent.get i).value| ≤ 1 / 14) ∧
    |numerical32 pred.reward.value -
      (((List.finRange 16).map fun i =>
        numerical32 (sl.rewardWeights.get i).value * numerical32 (z.get i).value).sum +
        numerical32 sl.rewardBias.value)| ≤ 1 / 50000 := by
  have hP := sl.predictCosted_val_eq z; dsimp only at hP
  have hDWNN : 0 ≤ DW := le_trans (abs_nonneg _) (hInv.diagW ⟨0, by decide⟩)
  have hRInNN : 0 ≤ RIn := le_trans (abs_nonneg _) (hInv.rankIn ⟨0, by decide⟩)
  have hROutNN : 0 ≤ ROut := le_trans (abs_nonneg _) (hInv.rankOut ⟨0, by decide⟩)
  have hBNN : 0 ≤ B := le_trans (abs_nonneg _) (hInv.bias ⟨0, by decide⟩)
  have hRWNN : 0 ≤ RW := le_trans (abs_nonneg _) (hInv.rewW ⟨0, by decide⟩)
  refine ⟨fun i => ?_, ?_⟩
  · rw [hP.1, plan_vec_get_ofFn]
    have hC := dotProductWide16_approx sl.rankIn z RIn hRInNN
      (by linarith only [hRInLe]) hInv.rankIn
    have hCSum := list_sum16_abs_le
      (fun j : Fin 16 => numerical32 (sl.rankIn.get j).value * numerical32 (z.get j).value) RIn
      (fun j => by
        rw [abs_mul]
        simpa only [mul_one] using mul_le_mul (hInv.rankIn j) (latentScalar_abs_le (z.get j))
          (abs_nonneg _) hRInNN)
    have hCAbs : |numerical64 (dotProductWideCosted sl.rankIn z).val| ≤ 16 * RIn + 1 / 1000000 :=
      plan_q_abs_le_of_sub hC.2 hCSum
    have hWD := Conversion.widen_finite _ (sl.diagWeights.get i).legal.1
    have hWDN := numerical_widen_exact _ (sl.diagWeights.get i).legal.1
    have hWZ := Conversion.widen_finite _ (z.get i).legal.1
    have hWZN := numerical_widen_exact _ (z.get i).legal.1
    have hDB : |numerical64 (Conversion.widen (sl.diagWeights.get i).value) *
        numerical64 (Conversion.widen (z.get i).value)| ≤ DW := by
      rw [hWDN, hWZN, abs_mul]
      simpa only [mul_one] using mul_le_mul (hInv.diagW i) (latentScalar_abs_le (z.get i))
        (abs_nonneg _) hDWNN
    have hDM := binary64_mul_finite_error _ _ hWD hWZ (by
      have h0 : 0 ≤ (16 * RIn + 1 / 1000000) * ROut :=
        mul_nonneg (by linarith only [hRInNN]) hROutNN
      linarith only [hDB, hSmall, h0, hBNN])
    have hDAbs : |numerical64 ((Conversion.widen (sl.diagWeights.get i).value).mul
        (Conversion.widen (z.get i).value))| ≤ DW + 1 / 10000000 := by
      have h1 := plan_q_abs_le_of_sub hDM.2 hDB; linarith only [h1]
    have hWRO := Conversion.widen_finite _ (sl.rankOut.get i).legal.1
    have hWRON := numerical_widen_exact _ (sl.rankOut.get i).legal.1
    have hRB2 : |numerical64 (dotProductWideCosted sl.rankIn z).val *
        numerical64 (Conversion.widen (sl.rankOut.get i).value)| ≤
        (16 * RIn + 1 / 1000000) * ROut := by
      rw [hWRON, abs_mul]
      exact mul_le_mul hCAbs (hInv.rankOut i) (abs_nonneg _) (by linarith only [hRInNN])
    have hRM := binary64_mul_finite_error _ _ hC.1 hWRO
      (by linarith only [hRB2, hSmall, hDWNN, hBNN])
    have hRAbs : |numerical64 ((dotProductWideCosted sl.rankIn z).val.mul
        (Conversion.widen (sl.rankOut.get i).value))| ≤
        (16 * RIn + 1 / 1000000) * ROut + 1 / 10000000 := by
      have h1 := plan_q_abs_le_of_sub hRM.2 hRB2; linarith only [h1]
    have hDRB : |numerical64 ((Conversion.widen (sl.diagWeights.get i).value).mul
          (Conversion.widen (z.get i).value)) +
        numerical64 ((dotProductWideCosted sl.rankIn z).val.mul
          (Conversion.widen (sl.rankOut.get i).value))| ≤
        DW + (16 * RIn + 1 / 1000000) * ROut + 2 / 10000000 :=
      le_trans (abs_add_le _ _) (by linarith only [hDAbs, hRAbs])
    have hDR := binary64_add_finite_error _ _ hDM.1 hRM.1 (by linarith only [hDRB, hSmall, hBNN])
    have hDRAbs : |numerical64 (((Conversion.widen (sl.diagWeights.get i).value).mul
          (Conversion.widen (z.get i).value)).add
        ((dotProductWideCosted sl.rankIn z).val.mul
          (Conversion.widen (sl.rankOut.get i).value)))| ≤
        DW + (16 * RIn + 1 / 1000000) * ROut + 3 / 10000000 := by
      have h1 := plan_q_abs_le_of_sub hDR.2 hDRB; linarith only [h1]
    have hWB := Conversion.widen_finite _ (sl.bias.get i).legal.1
    have hWBN := numerical_widen_exact _ (sl.bias.get i).legal.1
    have hAllB : |numerical64 (((Conversion.widen (sl.diagWeights.get i).value).mul
          (Conversion.widen (z.get i).value)).add
        ((dotProductWideCosted sl.rankIn z).val.mul
          (Conversion.widen (sl.rankOut.get i).value))) +
        numerical64 (Conversion.widen (sl.bias.get i).value)| ≤ 3 / 50 + 3 / 10000000 := by
      rw [hWBN]; exact le_trans (abs_add_le _ _) (by linarith only [hDRAbs, hInv.bias i, hSmall])
    set all64 := (((Conversion.widen (sl.diagWeights.get i).value).mul
          (Conversion.widen (z.get i).value)).add
        ((dotProductWideCosted sl.rankIn z).val.mul
          (Conversion.widen (sl.rankOut.get i).value))).add
        (Conversion.widen (sl.bias.get i).value)
    have hAll := binary64_add_finite_error _ _ hDR.1 hWB (le_trans hAllB (by norm_num))
    have hAllAbs : |numerical64 all64| ≤ 3 / 50 + 4 / 10000000 := by
      have h1 := plan_q_abs_le_of_sub hAll.2 hAllB; linarith only [h1]
    have hNar := b64_narrow_err_64 all64 hAll.1 (le_trans hAllAbs (by norm_num))
    have hNarAbs : |numerical32 (Conversion.narrow all64)| ≤ 1 / 16 := by
      have h1 := plan_q_abs_le_of_sub hNar.2 hAllAbs; linarith only [h1]
    have hT := portableTanh_small_abs_le hNar.1 hNarAbs
    exact project_abs_le_of_zero_in unitSigned (by rw [unitSigned_bounds.1]; norm_num)
      (by rw [unitSigned_bounds.2]; norm_num) _ hT.1 _ hT.2
  · rw [hP.2]
    exact affineWide16_reward_approx sl.rewardWeights sl.rewardBias z RW RB hRWNN hRWLe hRBLe
      hInv.rewW hInv.rewB

theorem transitionSlice_update_bounds (sl : TransitionSlice 16)
    (prevLat nextLat : LatentVec 16) (rew : ModelReward)
    (DW RIn ROut B RW RB : ℚ) (hInv : TransInv DW RIn ROut B RW RB sl)
    (hSmall : DW + (16 * RIn + 1 / 1000000) * ROut + B ≤ 3 / 50)
    (hDWLe : DW ≤ 1) (hRInLe : RIn ≤ 1 / 16) (hROutLe : ROut ≤ 1 / 20) (hBLe : B ≤ 1)
    (hRWLe : RW ≤ 2) (hRBLe : RB ≤ 10)
    (hTot : |numerical32 rew.value| + 16 * RW + RB ≤ 38)
    (hZero : Bool) (hZPrev : hZero = true → ZeroLatentVec prevLat) :
    let pred := (sl.predictCosted prevLat).val
    let upd := (sl.updateCosted defaultPlannerStepSize prevLat nextLat rew).val
    TransInv
      (if hZero then DW else DW + 1 / 80)
      (if hZero then RIn else RIn + 1 / 40)
      (if hZero then ROut else ROut + 1 / 80)
      (B + 1 / 80)
      (if hZero then RW else RW +
        (1 / 100) * (|numerical32 rew.value| + 16 * RW + RB + 1 / 10000) + 1 / 30000)
      (RB + (1 / 100) * (|numerical32 rew.value| + 16 * RW + RB + 1 / 10000) + 1 / 30000) upd ∧
    (hZero = true → ∀ i : Fin 16, numerical32 (upd.rewardWeights.get i).value =
      numerical32 (sl.rewardWeights.get i).value) ∧
    |numerical32 upd.rewardBias.value -
      (numerical32 sl.rewardBias.value +
        (1 / 100) * (numerical32 rew.value - numerical32 pred.reward.value))| ≤ 1 / 30000 ∧
    (∀ i : Fin 16,
      |numerical32 (upd.rewardWeights.get i).value -
        (numerical32 (sl.rewardWeights.get i).value +
          (1 / 100) * (numerical32 rew.value - numerical32 pred.reward.value) *
            numerical32 (prevLat.get i).value)| ≤ 1 / 30000) := by
  intro pred upd
  have hP := sl.predictCosted_val_eq prevLat; dsimp only at hP
  have hPredB := transitionSlice_predict_bounds sl prevLat DW RIn ROut B RW RB hInv hSmall
    (by linarith only [hRInLe]) (by linarith only [hRWLe]) (by linarith only [hRBLe])
  have hUB := sl.updateCosted_bias_eq defaultPlannerStepSize prevLat nextLat rew
  have hUW := sl.updateCosted_weights_eq defaultPlannerStepSize prevLat nextLat rew
  dsimp only at hUB hUW
  have hRInNN : 0 ≤ RIn := le_trans (abs_nonneg _) (hInv.rankIn ⟨0, by decide⟩)
  have hROutNN : 0 ≤ ROut := le_trans (abs_nonneg _) (hInv.rankOut ⟨0, by decide⟩)
  have hRWNN : 0 ≤ RW := le_trans (abs_nonneg _) (hInv.rewW ⟨0, by decide⟩)
  have hRBNN : 0 ≤ RB := le_trans (abs_nonneg _) hInv.rewB
  have hPredRB : |numerical32 pred.reward.value| ≤ 16 * RW + RB + 1 / 50000 := by
    change |numerical32 (sl.predictCosted prevLat).val.reward.value| ≤ _
    rw [hP.2]
    exact affineWide16_reward_abs_le sl.rewardWeights sl.rewardBias prevLat RW RB hRWNN
      (by linarith only [hRWLe]) (by linarith only [hRBLe]) hInv.rewW hInv.rewB
  have hRErr := b64_sub32_approx rew.value pred.reward.value rew.legal.1 pred.reward.legal.1
    (le_trans (abs_sub _ _) (by linarith only [hTot, hPredRB, hRWNN, hRBNN]))
  set rErr := (Conversion.widen rew.value).sub (Conversion.widen pred.reward.value)
  have hRErrAbs : |numerical64 rErr| ≤ |numerical32 rew.value| + 16 * RW + RB + 1 / 10000 := by
    have hEx : |numerical32 rew.value - numerical32 pred.reward.value| ≤
        |numerical32 rew.value| + 16 * RW + RB + 1 / 50000 :=
      le_trans (abs_sub _ _) (by linarith only [hPredRB])
    have h1 := plan_q_abs_le_of_sub hRErr.2 hEx; linarith only [h1]
  have hRErr40 : |numerical64 rErr| ≤ 40 := by linarith only [hRErrAbs, hTot]
  have hLatErr : ∀ i : Fin 16,
      let e := (Conversion.widen (nextLat.get i).value).sub
        (Conversion.widen (pred.nextLatent.get i).value)
      e.Finite ∧ |numerical64 e| ≤ 11 / 10 := fun i => by
    have h1 := latentScalar_abs_le (nextLat.get i)
    have h2 := hPredB.1 i
    have hD : |numerical32 (nextLat.get i).value - numerical32 (pred.nextLatent.get i).value| ≤
        15 / 14 := le_trans (abs_sub _ _) (by linarith only [h1, h2])
    have hS := b64_sub32_approx (nextLat.get i).value (pred.nextLatent.get i).value
      (nextLat.get i).legal.1 (pred.nextLatent.get i).legal.1 (le_trans hD (by norm_num))
    exact ⟨hS.1, le_trans (plan_q_abs_le_of_sub hS.2 hD) (by norm_num)⟩
  have hCoup := dotProductWide16_approx sl.rankIn prevLat RIn hRInNN
    (by linarith only [hRInLe]) hInv.rankIn
  have hCoupSum := list_sum16_abs_le
    (fun j : Fin 16 => numerical32 (sl.rankIn.get j).value * numerical32 (prevLat.get j).value)
    RIn (fun j => by
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul (hInv.rankIn j) (latentScalar_abs_le (prevLat.get j))
        (abs_nonneg _) hRInNN)
  have hCoupAbs : |numerical64 (dotProductWideCosted sl.rankIn prevLat).val| ≤
      16 * RIn + 1 / 1000000 := plan_q_abs_le_of_sub hCoup.2 hCoupSum
  have hCoupNar := b64_narrow_err_64 _ hCoup.1 (by linarith only [hCoupAbs, hRInLe])
  have hCoup32Abs :
      |numerical32 (Conversion.narrow (dotProductWideCosted sl.rankIn prevLat).val)| ≤
      101 / 100 := by
    have h1 := plan_q_abs_le_of_sub hCoupNar.2 hCoupAbs; linarith only [h1, hRInLe]
  set cGrad := (List.finRange 16).foldl (fun acc idx =>
    let err64 := (Conversion.widen (nextLat.get idx).value).sub
      (Conversion.widen (pred.nextLatent.get idx).value)
    acc.add (err64.mul (Conversion.widen (sl.rankOut.get idx).value))) binary64Zero
  have hCGrad : cGrad.Finite ∧ |numerical64 cGrad| ≤ 2 := by
    have hFold : ∀ (xs : List (Fin 16)) (acc : Binary64), acc.Finite →
        |numerical64 acc| + (xs.length : ℚ) * (1 / 10) ≤ 2 →
        let r := xs.foldl (fun a idx =>
          let e := (Conversion.widen (nextLat.get idx).value).sub
            (Conversion.widen (pred.nextLatent.get idx).value)
          a.add (e.mul (Conversion.widen (sl.rankOut.get idx).value))) acc
        r.Finite ∧ |numerical64 r| ≤ |numerical64 acc| + (xs.length : ℚ) * (1 / 10) := by
      intro xs; induction xs with
      | nil => intro acc hF _; simp [hF]
      | cons i rest ih =>
        intro acc hF hRoom
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hRoom ⊢
        have hE := hLatErr i
        have hWR := Conversion.widen_finite _ (sl.rankOut.get i).legal.1
        have hWRN := numerical_widen_exact _ (sl.rankOut.get i).legal.1
        have hPB : |numerical64 ((Conversion.widen (nextLat.get i).value).sub
            (Conversion.widen (pred.nextLatent.get i).value)) *
            numerical64 (Conversion.widen (sl.rankOut.get i).value)| ≤ 11 / 200 := by
          rw [hWRN, abs_mul]
          have h1 := mul_le_mul hE.2 (le_trans (hInv.rankOut i) hROutLe)
            (abs_nonneg _) (by norm_num)
          linarith only [h1]
        set prod64 := ((Conversion.widen (nextLat.get i).value).sub
            (Conversion.widen (pred.nextLatent.get i).value)).mul
            (Conversion.widen (sl.rankOut.get i).value)
        have hM := binary64_mul_finite_error _ _ hE.1 hWR (le_trans hPB (by norm_num))
        have hMAbs : |numerical64 prod64| ≤ 6 / 100 :=
          le_trans (plan_q_abs_le_of_sub hM.2 hPB) (by norm_num)
        have hRestNN : (0 : ℚ) ≤ (rest.length : ℚ) * (1 / 10) :=
          mul_nonneg (Nat.cast_nonneg _) (by norm_num)
        have hAB : |numerical64 acc + numerical64 prod64| ≤ |numerical64 acc| + 6 / 100 :=
          le_trans (abs_add_le _ _) (by linarith only [hMAbs])
        have hA := binary64_add_finite_error acc prod64 hF hM.1
          (by linarith only [hAB, hRoom, hRestNN])
        have hAAbs : |numerical64 (acc.add prod64)| ≤ |numerical64 acc| + 1 / 10 := by
          have h1 := plan_q_abs_le_of_sub hA.2 hAB; linarith only [h1]
        have hRec := ih (acc.add prod64) hA.1 (by linarith only [hRoom, hAAbs])
        rw [List.foldl_cons]
        exact ⟨hRec.1, by linarith only [hRec.2, hAAbs]⟩
    have hF := hFold (List.finRange 16) binary64Zero b64_zero_fin
      (by rw [b64_zero_num, abs_zero, zero_add, List.length_finRange]; norm_num)
    rw [b64_zero_num, abs_zero, zero_add, List.length_finRange] at hF
    exact ⟨hF.1, le_trans hF.2 (by norm_num)⟩
  have hRBApprox : |numerical32 upd.rewardBias.value -
      (numerical32 sl.rewardBias.value +
        (1 / 100) * (numerical32 rew.value - numerical32 pred.reward.value))| ≤ 1 / 30000 := by
    change |numerical32
      (sl.updateCosted defaultPlannerStepSize prevLat nextLat rew).val.rewardBias.value - _| ≤ _
    rw [hUB.2]
    have hUpd := updateBias64_approx rErr sl.rewardBias hRErr.1 hRErr40
      (le_trans hInv.rewB hRBLe)
    have hId : numerical32 (updateBias64 defaultPlannerStepSize rErr sl.rewardBias).value -
        (numerical32 sl.rewardBias.value +
          (1 / 100) * (numerical32 rew.value - numerical32 pred.reward.value)) =
        (numerical32 (updateBias64 defaultPlannerStepSize rErr sl.rewardBias).value -
          (numerical32 sl.rewardBias.value + (1 / 100) * numerical64 rErr)) +
        (1 / 100) * (numerical64 rErr -
          (numerical32 rew.value - numerical32 pred.reward.value)) := by
      ring
    rw [hId]
    have hTri := abs_add_le
      (numerical32 (updateBias64 defaultPlannerStepSize rErr sl.rewardBias).value -
        (numerical32 sl.rewardBias.value + (1 / 100) * numerical64 rErr))
      ((1 / 100) * (numerical64 rErr - (numerical32 rew.value - numerical32 pred.reward.value)))
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)] at hTri
    linarith only [hTri, hUpd, hRErr.2]
  have hRWApprox : ∀ i : Fin 16,
      |numerical32 (upd.rewardWeights.get i).value -
        (numerical32 (sl.rewardWeights.get i).value +
          (1 / 100) * (numerical32 rew.value - numerical32 pred.reward.value) *
            numerical32 (prevLat.get i).value)| ≤ 1 / 30000 := fun i => by
    change |numerical32 ((sl.updateCosted defaultPlannerStepSize prevLat nextLat
      rew).val.rewardWeights.get i).value - _| ≤ _
    rw [hUW.2.2.2, plan_vec_get_ofFn]
    have hUpd := updateWeight64_approx rErr (sl.rewardWeights.get i) (prevLat.get i).value
      hRErr.1 hRErr40 (le_trans (hInv.rewW i) (by linarith only [hRWLe]))
      (prevLat.get i).legal.1 (le_trans (latentScalar_abs_le (prevLat.get i)) (by norm_num))
    have hId : numerical32 (updateWeight64 defaultPlannerStepSize rErr
          (sl.rewardWeights.get i) (prevLat.get i).value).value -
        (numerical32 (sl.rewardWeights.get i).value +
          (1 / 100) * (numerical32 rew.value - numerical32 pred.reward.value) *
            numerical32 (prevLat.get i).value) =
        (numerical32 (updateWeight64 defaultPlannerStepSize rErr
          (sl.rewardWeights.get i) (prevLat.get i).value).value -
          (numerical32 (sl.rewardWeights.get i).value +
            (1 / 100) * numerical64 rErr * numerical32 (prevLat.get i).value)) +
        (1 / 100) * (numerical64 rErr - (numerical32 rew.value - numerical32 pred.reward.value)) *
          numerical32 (prevLat.get i).value := by ring
    rw [hId]
    have hTri := abs_add_le
      (numerical32 (updateWeight64 defaultPlannerStepSize rErr
        (sl.rewardWeights.get i) (prevLat.get i).value).value -
        (numerical32 (sl.rewardWeights.get i).value +
          (1 / 100) * numerical64 rErr * numerical32 (prevLat.get i).value))
      ((1 / 100) * (numerical64 rErr - (numerical32 rew.value - numerical32 pred.reward.value)) *
        numerical32 (prevLat.get i).value)
    have hP : |(1 / 100) * (numerical64 rErr -
        (numerical32 rew.value - numerical32 pred.reward.value)) *
        numerical32 (prevLat.get i).value| ≤ 1 / 10000000 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)]
      have h1 := mul_le_mul hRErr.2 (latentScalar_abs_le (prevLat.get i))
        (abs_nonneg _) (by norm_num)
      linarith only [h1]
    linarith only [hTri, hUpd, hP]
  have hRWZero : hZero = true → ∀ i : Fin 16, numerical32 (upd.rewardWeights.get i).value =
      numerical32 (sl.rewardWeights.get i).value := fun hZt i => by
    change numerical32 ((sl.updateCosted defaultPlannerStepSize prevLat nextLat
      rew).val.rewardWeights.get i).value = _
    rw [hUW.2.2.2, plan_vec_get_ofFn]
    exact updateWeight64_zero_dir rErr (sl.rewardWeights.get i) (prevLat.get i).value
      hRErr.1 (by linarith only [hRErr40]) (prevLat.get i).legal.1 (hZPrev hZt i)
  refine ⟨⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, ?_⟩,
    hRWZero, hRBApprox, hRWApprox⟩
  · change |numerical32 ((sl.updateCosted defaultPlannerStepSize prevLat nextLat
      rew).val.diagWeights.get i).value| ≤ _
    rw [hUW.1, plan_vec_get_ofFn]
    cases hZero
    · simp only [Bool.false_eq_true, ↓reduceIte]
      set e := (Conversion.widen (nextLat.get i).value).sub
        (Conversion.widen (pred.nextLatent.get i).value)
      have hE := hLatErr i
      have hUpd := updateWeight64_approx e (sl.diagWeights.get i) (prevLat.get i).value
        hE.1 (by linarith only [hE.2]) (le_trans (hInv.diagW i) (by linarith only [hDWLe]))
        (prevLat.get i).legal.1 (le_trans (latentScalar_abs_le (prevLat.get i)) (by norm_num))
      have hP : |(1 / 100) * numerical64 e *
          numerical32 (prevLat.get i).value| ≤ 11 / 1000 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)]
        have h1 := mul_le_mul hE.2 (latentScalar_abs_le (prevLat.get i))
          (abs_nonneg _) (by norm_num)
        linarith only [h1]
      have hEx : |numerical32 (sl.diagWeights.get i).value +
          (1 / 100) * numerical64 e * numerical32 (prevLat.get i).value| ≤ DW + 11 / 1000 :=
        le_trans (abs_add_le _ _) (by linarith only [hInv.diagW i, hP])
      have h1 := plan_q_abs_le_of_sub hUpd hEx; linarith only [h1]
    · simp only [↓reduceIte]
      rw [updateWeight64_zero_dir _ (sl.diagWeights.get i) (prevLat.get i).value
        (hLatErr i).1 (by linarith only [(hLatErr i).2])
        (prevLat.get i).legal.1 (hZPrev rfl i)]
      exact hInv.diagW i
  · change |numerical32 ((sl.updateCosted defaultPlannerStepSize prevLat nextLat
      rew).val.rankIn.get i).value| ≤ _
    rw [hUW.2.2.1, plan_vec_get_ofFn]
    cases hZero
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hUpd := updateWeight64_approx cGrad (sl.rankIn.get i) (prevLat.get i).value
        hCGrad.1 (by linarith only [hCGrad.2])
        (le_trans (hInv.rankIn i) (by linarith only [hRInLe]))
        (prevLat.get i).legal.1 (le_trans (latentScalar_abs_le (prevLat.get i)) (by norm_num))
      have hP : |(1 / 100) * numerical64 cGrad *
          numerical32 (prevLat.get i).value| ≤ 2 / 100 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)]
        have h1 := mul_le_mul hCGrad.2 (latentScalar_abs_le (prevLat.get i))
          (abs_nonneg _) (by norm_num)
        linarith only [h1]
      have hEx : |numerical32 (sl.rankIn.get i).value +
          (1 / 100) * numerical64 cGrad * numerical32 (prevLat.get i).value| ≤ RIn + 2 / 100 :=
        le_trans (abs_add_le _ _) (by linarith only [hInv.rankIn i, hP])
      have h1 := plan_q_abs_le_of_sub hUpd hEx; linarith only [h1]
    · simp only [↓reduceIte]
      rw [updateWeight64_zero_dir cGrad (sl.rankIn.get i) (prevLat.get i).value
        hCGrad.1 (by linarith only [hCGrad.2]) (prevLat.get i).legal.1 (hZPrev rfl i)]
      exact hInv.rankIn i
  · change |numerical32 ((sl.updateCosted defaultPlannerStepSize prevLat nextLat
      rew).val.rankOut.get i).value| ≤ _
    rw [hUW.2.1, plan_vec_get_ofFn]
    cases hZero
    · simp only [Bool.false_eq_true, ↓reduceIte]
      set e := (Conversion.widen (nextLat.get i).value).sub
        (Conversion.widen (pred.nextLatent.get i).value)
      have hE := hLatErr i
      have hUpd := updateWeight64_approx e (sl.rankOut.get i)
        (Conversion.narrow (dotProductWideCosted sl.rankIn prevLat).val)
        hE.1 (by linarith only [hE.2])
        (le_trans (hInv.rankOut i) (by linarith only [hROutLe]))
        hCoupNar.1 (by linarith only [hCoup32Abs])
      have hP : |(1 / 100) * numerical64 e *
          numerical32 (Conversion.narrow (dotProductWideCosted sl.rankIn prevLat).val)| ≤
          12 / 1000 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)]
        have h1 := mul_le_mul hE.2 hCoup32Abs (abs_nonneg _) (by norm_num)
        linarith only [h1]
      have hEx : |numerical32 (sl.rankOut.get i).value +
          (1 / 100) * numerical64 e *
            numerical32 (Conversion.narrow (dotProductWideCosted sl.rankIn prevLat).val)| ≤
          ROut + 12 / 1000 :=
        le_trans (abs_add_le _ _) (by linarith only [hInv.rankOut i, hP])
      have h1 := plan_q_abs_le_of_sub hUpd hEx; linarith only [h1]
    · simp only [↓reduceIte]
      have hC0 := dotProductWide_zeroLatent sl.rankIn prevLat (hZPrev rfl)
      have hCN0 := narrow_zero_of_num64 _ hC0.1 hC0.2
      rw [updateWeight64_zero_dir _ (sl.rankOut.get i) _ (hLatErr i).1
        (by linarith only [(hLatErr i).2]) hCN0.1 hCN0.2]
      exact hInv.rankOut i
  · change |numerical32 ((sl.updateCosted defaultPlannerStepSize prevLat nextLat
      rew).val.bias.get i).value| ≤ _
    rw [hUB.1, plan_vec_get_ofFn]
    set e := (Conversion.widen (nextLat.get i).value).sub
      (Conversion.widen (pred.nextLatent.get i).value)
    have hE := hLatErr i
    have hUpd := updateBias64_approx e (sl.bias.get i) hE.1 (by linarith only [hE.2])
      (le_trans (hInv.bias i) (by linarith only [hBLe]))
    have hEx : |numerical32 (sl.bias.get i).value + (1 / 100) * numerical64 e| ≤
        B + 11 / 1000 := by
      have hP : |(1 / 100) * numerical64 e| ≤ 11 / 1000 := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)]; linarith only [hE.2]
      exact le_trans (abs_add_le _ _) (by linarith only [hInv.bias i, hP])
    have h1 := plan_q_abs_le_of_sub hUpd hEx; linarith only [h1]
  · cases hZero
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hA := hRWApprox i
      have hEx : |numerical32 (sl.rewardWeights.get i).value +
          (1 / 100) * (numerical32 rew.value - numerical32 pred.reward.value) *
            numerical32 (prevLat.get i).value| ≤
          RW + (1 / 100) * (|numerical32 rew.value| + 16 * RW + RB + 1 / 10000) := by
        have hD : |numerical32 rew.value - numerical32 pred.reward.value| ≤
            |numerical32 rew.value| + 16 * RW + RB + 1 / 10000 :=
          le_trans (abs_sub _ _) (by linarith only [hPredRB])
        have hP : |(1 / 100) * (numerical32 rew.value - numerical32 pred.reward.value) *
            numerical32 (prevLat.get i).value| ≤
            (1 / 100) * (|numerical32 rew.value| + 16 * RW + RB + 1 / 10000) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)]
          have h1 := mul_le_mul hD (latentScalar_abs_le (prevLat.get i)) (abs_nonneg _)
            (by linarith only [abs_nonneg (numerical32 rew.value), hRWNN, hRBNN])
          linarith only [h1]
        exact le_trans (abs_add_le _ _) (by linarith only [hInv.rewW i, hP])
      exact plan_q_abs_le_of_sub hA hEx
    · simp only [↓reduceIte]; rw [hRWZero rfl i]; exact hInv.rewW i
  · have hEx : |numerical32 sl.rewardBias.value +
        (1 / 100) * (numerical32 rew.value - numerical32 pred.reward.value)| ≤
        RB + (1 / 100) * (|numerical32 rew.value| + 16 * RW + RB + 1 / 10000) := by
      have hD : |numerical32 rew.value - numerical32 pred.reward.value| ≤
          |numerical32 rew.value| + 16 * RW + RB + 1 / 10000 :=
        le_trans (abs_sub _ _) (by linarith only [hPredRB])
      have hP : |(1 / 100) * (numerical32 rew.value - numerical32 pred.reward.value)| ≤
          (1 / 100) * (|numerical32 rew.value| + 16 * RW + RB + 1 / 10000) := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)]; linarith only [hD]
      exact le_trans (abs_add_le _ _) (by linarith only [hInv.rewB, hP])
    exact plan_q_abs_le_of_sub hRBApprox hEx

end AcornVerif.V2.AgentV2PerceivingFrame2PlanStep
