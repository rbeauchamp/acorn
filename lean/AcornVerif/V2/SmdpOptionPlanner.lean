module

public import AcornContractsVerif.CurrentOrder
public import AcornPrimitives.AmortizedPlanner
public import AcornPrimitives.LatentActionModel
public import AcornPrimitives.SmdpOptionPlanner
public import AcornVerif.Intent.OneStream
public import AcornVerif.V2.ModelPlanWorlds

public section

namespace AcornVerif.V2.SmdpOptionPlanner

open Acorn Acorn.Checkpoint
open Acorn.V2 Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner
open AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder AcornVerif.Intent
open AcornVerif.V2.ModelPlanWorlds

private theorem rat_abs_mul (a b : ℚ) : |a * b| = |a| * |b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (mul_nonneg ha hb)]
  · rw [abs_of_nonneg ha, abs_of_nonpos hb,
      abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hb), mul_neg]
  · rw [abs_of_nonpos ha, abs_of_nonneg hb,
      abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ha hb), neg_mul]
  · rw [abs_of_nonpos ha, abs_of_nonpos hb,
      abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos ha hb), neg_mul_neg]

private theorem zero32_val : numerical32 (.zero : Binary32) = 0 := rfl

private theorem one32_val : Binary32.one.Finite ∧ numerical32 .one = 1 :=
  ⟨by decide, by change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = 1; norm_num⟩

private theorem maxGamma32_val :
    (⟨0x3f7fc000⟩ : Binary32).Finite ∧ numerical32 ⟨0x3f7fc000⟩ = 1023 / 1024 :=
  ⟨by decide, by change (1 : ℚ) * 16760832 * (2 : ℚ) ^ (-24 : Int) = 1023 / 1024; norm_num⟩

private theorem strictDiscount_bounds (g : StrictDiscount) :
    g.value.Finite ∧ 0 ≤ numerical32 g.value ∧ numerical32 g.value ≤ 1023 / 1024 := by
  have hLo := (numerical32_order strictDiscountRange.lower g.value
    strictDiscountRange.lowerFinite g.legal.1).mpr g.legal.2.1
  have hHi := (numerical32_order g.value strictDiscountRange.upper
    g.legal.1 strictDiscountRange.upperFinite).mpr g.legal.2.2
  change numerical32 .zero ≤ numerical32 g.value at hLo
  change numerical32 g.value ≤ numerical32 ⟨0x3f7fc000⟩ at hHi
  rw [zero32_val] at hLo; rw [maxGamma32_val.2] at hHi
  exact ⟨g.legal.1, hLo, hHi⟩

private theorem discountedCoord_abs_le (bound : StrictDiscount) (x : Binary32)
    (hContains : (discountedCoordRange bound).Contains x) :
    x.Finite ∧ |numerical32 x| ≤ numerical32 bound.value := by
  have hBound := strictDiscount_bounds bound
  have hLo : -bound.value.key ≤ x.key := by
    have h : bound.value.negate.key ≤ x.key := hContains.2.1
    rwa [binary32_negate_key] at h
  have hHi : x.key ≤ bound.value.key := hContains.2.2
  have hMag : x.magnitude ≤ bound.value.magnitude := by
    have hBoundNonneg : (0 : Int) ≤ bound.value.key := bound.legal.2.1
    simp only [Binary32.key_eq_negative] at hLo hHi hBoundNonneg
    cases hx : x.negative <;> cases hb : bound.value.negative <;>
      simp only [hx, hb, Bool.false_eq_true, ↓reduceIte] at hLo hHi hBoundNonneg <;> omega
  have hAbs := (numerical32_magnitude_order x bound.value hContains.1 hBound.1).mpr hMag
  rw [abs_of_nonneg hBound.2.1] at hAbs
  exact ⟨hContains.1, hAbs⟩

theorem optionDiscount_strict_contraction (gamma : StrictDiscount) (d : OptionDiscount gamma) :
    d.value.Finite ∧ 0 ≤ numerical32 d.value ∧ numerical32 d.value ≤ numerical32 gamma.value ∧
      numerical32 gamma.value ≤ 1023 / 1024 ∧ numerical32 d.value < 1 := by
  have hG := strictDiscount_bounds gamma
  have hLo := (numerical32_order (optionDiscountRange gamma).lower d.value
    (optionDiscountRange gamma).lowerFinite d.legal.1).mpr d.legal.2.1
  have hHi := (numerical32_order d.value (optionDiscountRange gamma).upper
    d.legal.1 (optionDiscountRange gamma).upperFinite).mpr d.legal.2.2
  change numerical32 .zero ≤ numerical32 d.value at hLo
  change numerical32 d.value ≤ numerical32 gamma.value at hHi
  rw [zero32_val] at hLo
  exact ⟨d.legal.1, hLo, hHi, hG.2.2, lt_of_le_of_lt (le_trans hHi hG.2.2) (by norm_num)⟩

theorem smdpGammaTauTarget_strict_contraction (gamma : StrictDiscount) (termProb : UnitProb)
    (nextGammaTau : OptionDiscount gamma) :
    let out := smdpGammaTauTarget gamma termProb nextGammaTau
    out.value.Finite ∧ 0 ≤ numerical32 out.value ∧
      numerical32 out.value ≤ numerical32 gamma.value ∧
      numerical32 gamma.value ≤ 1023 / 1024 ∧ numerical32 out.value < 1 :=
  optionDiscount_strict_contraction gamma (smdpGammaTauTarget gamma termProb nextGammaTau)

theorem smdpOptionPrediction_finite_and_contractive {d : Nat} {gamma : StrictDiscount}
    (pred : SmdpOptionPrediction d gamma) :
    pred.reward.value.Finite ∧ pred.gammaTau.value.Finite ∧
      0 ≤ numerical32 pred.gammaTau.value ∧
      numerical32 pred.gammaTau.value ≤ numerical32 gamma.value ∧
      numerical32 pred.gammaTau.value ≤ 1023 / 1024 ∧ numerical32 pred.gammaTau.value < 1 ∧
      ∀ i : Fin d, (pred.discountedLatent.get i).value.Finite ∧
        |numerical32 (pred.discountedLatent.get i).value| ≤ numerical32 pred.gammaTau.value ∧
        |numerical32 (pred.discountedLatent.get i).value| < 1 := by
  have hGt := optionDiscount_strict_contraction gamma pred.gammaTau
  refine ⟨pred.reward.legal.1, hGt.1, hGt.2.1, hGt.2.2.1,
    le_trans hGt.2.2.1 hGt.2.2.2.1, hGt.2.2.2.2, fun i => ?_⟩
  have hC := discountedCoord_abs_le pred.gammaTau.toStrictDiscount
    (pred.discountedLatent.get i).value (pred.discountedLatentBound i)
  exact ⟨hC.1, hC.2, lt_of_le_of_lt hC.2 hGt.2.2.2.2⟩

theorem smdpOptionModel_lastGammaTau_contractive {d actionCount : Nat}
    (m : SmdpOptionModel d actionCount) :
    m.gamma.value.Finite ∧ m.lastGammaTau.value.Finite ∧
      0 ≤ numerical32 m.lastGammaTau.value ∧
      numerical32 m.lastGammaTau.value ≤ numerical32 m.gamma.value ∧
      numerical32 m.gamma.value ≤ 1023 / 1024 ∧ numerical32 m.lastGammaTau.value < 1 :=
  let hOpt := optionDiscount_strict_contraction m.gamma
    (OptionDiscount.ofStrictDiscount m.lastGammaTau m.lastGammaTauLe)
  ⟨m.gamma.legal.1, hOpt.1, hOpt.2.1, hOpt.2.2.1, hOpt.2.2.2.1, hOpt.2.2.2.2⟩

@[expose] def SmdpOptionSliceAllFinite {d : Nat} (s : SmdpOptionSlice d) : Prop :=
  (∀ i : Fin d, (s.rewardWeights.get i).value.Finite ∧ (s.gammaTauWeights.get i).value.Finite ∧
    (s.outcomeDiag.get i).value.Finite ∧ (s.outcomeBias.get i).value.Finite ∧
    (s.trace.get i).value.Finite) ∧
  s.rewardBias.value.Finite ∧ s.gammaTauBias.value.Finite ∧ s.biasTrace.value.Finite

@[expose] def SmdpPlannerStateAllFinite {cfg : PlannerConfig}
    (s : SmdpPlannerState cfg) : Prop :=
  (∀ a : Fin cfg.model.actionCount,
    (∀ i : Fin cfg.model.latentDim, ((s.transitions.get a).diagWeights.get i).value.Finite ∧
      ((s.transitions.get a).rankIn.get i).value.Finite ∧
      ((s.transitions.get a).rankOut.get i).value.Finite ∧
      ((s.transitions.get a).bias.get i).value.Finite ∧
      ((s.transitions.get a).rewardWeights.get i).value.Finite) ∧
    (s.transitions.get a).rewardBias.value.Finite) ∧
  (∀ o : Fin cfg.model.optionCount,
    (s.smdpOptions.get o).gamma.value.Finite ∧ (s.smdpOptions.get o).lastTraceCoeff.value.Finite ∧
      (s.smdpOptions.get o).lastGammaTau.value.Finite ∧
      ∀ a : Fin cfg.model.actionCount,
        SmdpOptionSliceAllFinite ((s.smdpOptions.get o).slices.get a)) ∧
  (∀ g : Fin cfg.model.gvfCount,
    (∀ i : Fin cfg.model.latentDim, ((s.gvfs.get g).weights.get i).value.Finite ∧
      ((s.gvfs.get g).trace.get i).value.Finite) ∧
    (s.gvfs.get g).bias.value.Finite ∧ (s.gvfs.get g).prediction.value.Finite) ∧
  (∀ q : Fin cfg.queryCapacity, ∀ i : Fin cfg.model.latentDim,
    ((s.queries.entries.get q).latent.get i).value.Finite) ∧
  ((∀ i : Fin cfg.model.latentDim, (s.stateValue.weights.get i).value.Finite) ∧
    s.stateValue.bias.value.Finite) ∧
  (∀ a : Fin cfg.model.actionCount,
    (∀ i : Fin cfg.model.latentDim, ((s.actionValues.get a).weights.get i).value.Finite) ∧
    (s.actionValues.get a).bias.value.Finite) ∧
  (∀ o : Fin cfg.model.optionCount,
    (∀ i : Fin cfg.model.latentDim, ((s.optionValues.get o).weights.get i).value.Finite) ∧
    (s.optionValues.get o).bias.value.Finite)

theorem smdpPlannerState_allFinite {cfg : PlannerConfig} (s : SmdpPlannerState cfg) :
    SmdpPlannerStateAllFinite s :=
  ⟨fun a => ⟨fun i => ⟨((s.transitions.get a).diagWeights.get i).legal.1,
      ((s.transitions.get a).rankIn.get i).legal.1, ((s.transitions.get a).rankOut.get i).legal.1,
      ((s.transitions.get a).bias.get i).legal.1,
      ((s.transitions.get a).rewardWeights.get i).legal.1⟩,
      (s.transitions.get a).rewardBias.legal.1⟩,
   fun o => ⟨(s.smdpOptions.get o).gamma.legal.1, (s.smdpOptions.get o).lastTraceCoeff.legal.1,
      (s.smdpOptions.get o).lastGammaTau.legal.1, fun a =>
        ⟨fun i => ⟨(((s.smdpOptions.get o).slices.get a).rewardWeights.get i).legal.1,
           (((s.smdpOptions.get o).slices.get a).gammaTauWeights.get i).legal.1,
           (((s.smdpOptions.get o).slices.get a).outcomeDiag.get i).legal.1,
           (((s.smdpOptions.get o).slices.get a).outcomeBias.get i).legal.1,
           (((s.smdpOptions.get o).slices.get a).trace.get i).legal.1⟩,
         ((s.smdpOptions.get o).slices.get a).rewardBias.legal.1,
         ((s.smdpOptions.get o).slices.get a).gammaTauBias.legal.1,
         ((s.smdpOptions.get o).slices.get a).biasTrace.legal.1⟩⟩,
   fun g => ⟨fun i => ⟨((s.gvfs.get g).weights.get i).legal.1,
      ((s.gvfs.get g).trace.get i).legal.1⟩,
      (s.gvfs.get g).bias.legal.1, (s.gvfs.get g).prediction.legal.1⟩,
   fun q i => ((s.queries.entries.get q).latent.get i).legal.1,
   ⟨fun i => (s.stateValue.weights.get i).legal.1, s.stateValue.bias.legal.1⟩,
   fun a => ⟨fun i => ((s.actionValues.get a).weights.get i).legal.1,
      (s.actionValues.get a).bias.legal.1⟩,
   fun o => ⟨fun i => ((s.optionValues.get o).weights.get i).legal.1,
      (s.optionValues.get o).bias.legal.1⟩⟩

theorem smdpOutputs_allFinite {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) (input : SmdpTransitionInput cfg.model)
    (z : LatentVec cfg.model.latentDim) (opt : Fin cfg.model.optionCount)
    (a : Fin cfg.model.actionCount) (policyProbs : Vector UnitProb cfg.model.actionCount) :
    let expPred := ((state.smdpOptions.get opt).expectedPredictCosted z policyProbs).val
    SmdpPlannerStateAllFinite (smdpLearnAndPlan state optionPolicy input).1 ∧
      SmdpPlannerStateAllFinite (smdpDynaBackupStep state optionPolicy) ∧
      ((smdpBellmanTargetCosted state.stateValue
        ((state.smdpOptions.get opt).predictCosted z a).val).val).value.Finite ∧
      expPred.reward.value.Finite ∧ expPred.gammaTau.value.Finite :=
  ⟨smdpPlannerState_allFinite _, smdpPlannerState_allFinite _,
   (smdpBellmanTargetCosted state.stateValue _).val.legal.1,
   ((state.smdpOptions.get opt).expectedPredictCosted z policyProbs).val.reward.legal.1,
   ((state.smdpOptions.get opt).expectedPredictCosted z policyProbs).val.gammaTau.legal.1⟩
@[expose] def smdpGammaTauTargetRat (gamma beta nextGammaTau : ℚ) : ℚ :=
  gamma * (1 - beta) * nextGammaTau + gamma * beta
@[expose] def smdpRewardTargetRat (gamma beta r nextR : ℚ) : ℚ :=
  r + gamma * (1 - beta) * nextR
@[expose] def smdpOutcomeCoordTargetRat (gamma beta zNext nextP : ℚ) : ℚ :=
  gamma * beta * zNext + gamma * (1 - beta) * nextP
theorem smdpGammaTauTargetRat_bounds {gamma beta nextGammaTau : ℚ}
    (hG0 : 0 ≤ gamma) (hGMax : gamma ≤ 1023 / 1024)
    (hB0 : 0 ≤ beta) (hB1 : beta ≤ 1) (hN0 : 0 ≤ nextGammaTau) (hN1 : nextGammaTau ≤ 1) :
    0 ≤ smdpGammaTauTargetRat gamma beta nextGammaTau ∧
      smdpGammaTauTargetRat gamma beta nextGammaTau ≤ gamma ∧
      smdpGammaTauTargetRat gamma beta nextGammaTau ≤ 1023 / 1024 ∧
      smdpGammaTauTargetRat gamma beta nextGammaTau < 1 := by
  unfold smdpGammaTauTargetRat
  have h1B : 0 ≤ 1 - beta := sub_nonneg.mpr hB1
  have hLo : 0 ≤ gamma * (1 - beta) * nextGammaTau + gamma * beta :=
    add_nonneg (mul_nonneg (mul_nonneg hG0 h1B) hN0) (mul_nonneg hG0 hB0)
  have hHi : gamma * (1 - beta) * nextGammaTau + gamma * beta ≤ gamma := by
    have h1 := mul_le_mul_of_nonneg_left hN1 (mul_nonneg hG0 h1B); linarith only [h1]
  exact ⟨hLo, hHi, le_trans hHi hGMax, lt_of_le_of_lt (le_trans hHi hGMax) (by norm_num)⟩
theorem smdpGammaTauTargetRat_term_cont (gamma nextGammaTau : ℚ) :
    smdpGammaTauTargetRat gamma 1 nextGammaTau = gamma ∧
      smdpGammaTauTargetRat gamma 0 nextGammaTau = gamma * nextGammaTau := by
  simp only [smdpGammaTauTargetRat, sub_self, mul_zero, zero_mul, zero_add, mul_one, sub_zero,
    add_zero, and_self]
theorem smdpGammaTauTargetRat_contraction {gamma beta e1 e2 : ℚ}
    (hG0 : 0 ≤ gamma) (hB0 : 0 ≤ beta) (hB1 : beta ≤ 1) :
    |smdpGammaTauTargetRat gamma beta e1 - smdpGammaTauTargetRat gamma beta e2| =
        gamma * (1 - beta) * |e1 - e2| ∧
      |smdpGammaTauTargetRat gamma beta e1 - smdpGammaTauTargetRat gamma beta e2| ≤
        gamma * |e1 - e2| := by
  unfold smdpGammaTauTargetRat
  have h1B : 0 ≤ 1 - beta := sub_nonneg.mpr hB1
  have hEq : gamma * (1 - beta) * e1 + gamma * beta - (gamma * (1 - beta) * e2 + gamma * beta) =
      gamma * (1 - beta) * (e1 - e2) := by rw [add_sub_add_right_eq_sub, ← mul_sub]
  rw [hEq, rat_abs_mul, abs_of_nonneg (mul_nonneg hG0 h1B)]
  have hLe : gamma * (1 - beta) ≤ gamma := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (sub_le_self 1 hB0) hG0
  exact ⟨rfl, mul_le_mul_of_nonneg_right hLe (abs_nonneg _)⟩
@[expose] def smdpGammaTauUnrollRat (gamma : ℚ) : Nat → ℚ
  | 0 => smdpGammaTauTargetRat gamma 1 0
  | k + 1 => smdpGammaTauTargetRat gamma 0 (smdpGammaTauUnrollRat gamma k)
theorem smdpGammaTauUnrollRat_exact (gamma : ℚ) (k : Nat) :
    smdpGammaTauUnrollRat gamma k = gamma ^ (k + 1) := by
  induction k with
  | zero =>
    simp only [smdpGammaTauUnrollRat, smdpGammaTauTargetRat, sub_self, mul_zero, zero_add,
      mul_one, pow_one]
  | succ k ih =>
    simp only [smdpGammaTauUnrollRat, smdpGammaTauTargetRat, ih, sub_zero, mul_one, mul_zero,
      add_zero, pow_succ']
theorem smdpGammaTauTargetRat_geometric_fixedPoint {gamma beta : ℚ}
    (hG0 : 0 ≤ gamma) (hG1 : gamma < 1) (hB0 : 0 < beta) (hB1 : beta ≤ 1) :
    let eStar := gamma * beta / (1 - gamma * (1 - beta))
    smdpGammaTauTargetRat gamma beta eStar = eStar ∧ 0 ≤ eStar ∧ eStar ≤ gamma := by
  have hProdLt : gamma * (1 - beta) < 1 :=
    lt_of_le_of_lt (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (sub_le_self 1 (le_of_lt hB0)) hG0) hG1
  have hDenPos : 0 < 1 - gamma * (1 - beta) := sub_pos.mpr hProdLt
  have hDenNe : 1 - gamma * (1 - beta) ≠ 0 := ne_of_gt hDenPos
  dsimp only [smdpGammaTauTargetRat]
  refine ⟨?_, div_nonneg (mul_nonneg hG0 (le_of_lt hB0)) (le_of_lt hDenPos), ?_⟩
  · apply mul_right_cancel₀ hDenNe
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hDenNe]; ring
  · rw [div_le_iff₀ hDenPos]
    have hNonneg : 0 ≤ gamma * (1 - beta) * (1 - gamma) :=
      mul_nonneg (mul_nonneg hG0 (sub_nonneg.mpr hB1)) (sub_nonneg.mpr (le_of_lt hG1))
    have hDiff : gamma * (1 - gamma * (1 - beta)) - gamma * beta =
        gamma * (1 - beta) * (1 - gamma) := by ring
    exact sub_nonneg.mp (hDiff ▸ hNonneg)
theorem smdpRewardTargetRat_exact {gamma beta r r1 r2 : ℚ}
    (hG0 : 0 ≤ gamma) (hB1 : beta ≤ 1) :
    smdpRewardTargetRat gamma 1 r r1 = r ∧ smdpRewardTargetRat gamma 0 r r1 = r + gamma * r1 ∧
      |smdpRewardTargetRat gamma beta r r1 - smdpRewardTargetRat gamma beta r r2| =
        gamma * (1 - beta) * |r1 - r2| := by
  unfold smdpRewardTargetRat
  refine ⟨by simp only [sub_self, mul_zero, zero_mul, add_zero],
    by simp only [sub_zero, mul_one], ?_⟩
  have hEq : r + gamma * (1 - beta) * r1 - (r + gamma * (1 - beta) * r2) =
      gamma * (1 - beta) * (r1 - r2) := by rw [add_sub_add_left_eq_sub, ← mul_sub]
  rw [hEq, rat_abs_mul, abs_of_nonneg (mul_nonneg hG0 (sub_nonneg.mpr hB1))]
theorem smdpOutcomeCoordTargetRat_exact {gamma beta zNext nextP nextGammaTau : ℚ}
    (hG0 : 0 ≤ gamma) (hB0 : 0 ≤ beta) (hB1 : beta ≤ 1)
    (hZ : |zNext| ≤ 1) (hP : |nextP| ≤ nextGammaTau) :
    smdpOutcomeCoordTargetRat gamma 1 zNext nextP = gamma * zNext ∧
      smdpOutcomeCoordTargetRat gamma 0 zNext nextP = gamma * nextP ∧
      smdpOutcomeCoordTargetRat gamma beta 1 nextGammaTau =
        smdpGammaTauTargetRat gamma beta nextGammaTau ∧
      |smdpOutcomeCoordTargetRat gamma beta zNext nextP| ≤
        smdpGammaTauTargetRat gamma beta nextGammaTau := by
  unfold smdpOutcomeCoordTargetRat smdpGammaTauTargetRat
  refine ⟨by simp only [mul_one, sub_self, mul_zero, zero_mul, add_zero],
    by simp only [mul_zero, zero_mul, sub_zero, mul_one, zero_add],
    by rw [mul_one, add_comm], ?_⟩
  have h1B : 0 ≤ 1 - beta := sub_nonneg.mpr hB1
  calc
    |gamma * beta * zNext + gamma * (1 - beta) * nextP|
        ≤ |gamma * beta * zNext| + |gamma * (1 - beta) * nextP| := abs_add_le _ _
    _ = gamma * beta * |zNext| + gamma * (1 - beta) * |nextP| := by
      rw [rat_abs_mul (gamma * beta), rat_abs_mul (gamma * (1 - beta)),
        abs_of_nonneg (mul_nonneg hG0 hB0), abs_of_nonneg (mul_nonneg hG0 h1B)]
    _ ≤ gamma * beta * 1 + gamma * (1 - beta) * nextGammaTau :=
      add_le_add (mul_le_mul_of_nonneg_left hZ (mul_nonneg hG0 hB0))
        (mul_le_mul_of_nonneg_left hP (mul_nonneg hG0 h1B))
    _ = gamma * (1 - beta) * nextGammaTau + gamma * beta := by rw [mul_one, add_comm]
@[expose] def dotSumRat {d : Nat} (w z : Fin d → ℚ) : ℚ :=
  (List.finRange d).foldl (fun acc i => acc + w i * z i) 0
@[expose] def linearValueRat {d : Nat} (w : Fin d → ℚ) (b : ℚ) (z : Fin d → ℚ) : ℚ :=
  dotSumRat w z + b
@[expose] def smdpBellmanTargetRat {d : Nat} (w : Fin d → ℚ) (b rOpt gammaTau : ℚ)
    (pOpt : Fin d → ℚ) : ℚ :=
  rOpt + dotSumRat w pOpt + b * gammaTau

private theorem foldl_sum_shift {α : Type} (xs : List α) (f : α → ℚ) (init : ℚ) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp only [List.foldl_nil, add_zero]
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [ih (init + f hd), ih (0 + f hd), zero_add, add_assoc]

private theorem dotSumRat_linear {d : Nat} (c1 c2 : ℚ) (w z1 z2 : Fin d → ℚ) :
    dotSumRat w (fun i => c1 * z1 i + c2 * z2 i) = c1 * dotSumRat w z1 + c2 * dotSumRat w z2 := by
  unfold dotSumRat
  suffices h : ∀ (xs : List (Fin d)),
      xs.foldl (fun acc i => acc + w i * (c1 * z1 i + c2 * z2 i)) 0 =
        c1 * xs.foldl (fun acc i => acc + w i * z1 i) 0 +
          c2 * xs.foldl (fun acc i => acc + w i * z2 i) 0 from h (List.finRange d)
  intro xs
  induction xs with
  | nil => simp only [List.foldl_nil, mul_zero, add_zero]
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [foldl_sum_shift tl (fun i => w i * (c1 * z1 i + c2 * z2 i)),
      foldl_sum_shift tl (fun i => w i * z1 i), foldl_sum_shift tl (fun i => w i * z2 i), ih]; ring
private theorem dotSumRat_sub_weights {d : Nat} (w1 w2 p : Fin d → ℚ) :
    dotSumRat w1 p - dotSumRat w2 p = dotSumRat (fun i => w1 i - w2 i) p := by
  unfold dotSumRat
  suffices h : ∀ (xs : List (Fin d)),
      xs.foldl (fun acc i => acc + w1 i * p i) 0 - xs.foldl (fun acc i => acc + w2 i * p i) 0 =
        xs.foldl (fun acc i => acc + (w1 i - w2 i) * p i) 0 from h (List.finRange d)
  intro xs; induction xs with
  | nil => simp only [List.foldl_nil, sub_self]
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [foldl_sum_shift tl (fun i => w1 i * p i), foldl_sum_shift tl (fun i => w2 i * p i),
      foldl_sum_shift tl (fun i => (w1 i - w2 i) * p i), ← ih]; ring
@[expose] def l1WeightDiffRat {d : Nat} (w1 w2 : Fin d → ℚ) : ℚ :=
  (List.finRange d).foldl (fun acc i => acc + |w1 i - w2 i|) 0
private theorem dotSumRat_abs_le_gammaTau {d : Nat} (u p : Fin d → ℚ) (gammaTau : ℚ)
    (hP : ∀ i : Fin d, |p i| ≤ gammaTau) :
    |dotSumRat u p| ≤ gammaTau * (List.finRange d).foldl (fun acc i => acc + |u i|) 0 := by
  unfold dotSumRat
  suffices h : ∀ (xs : List (Fin d)),
      |xs.foldl (fun acc i => acc + u i * p i) 0| ≤
        gammaTau * xs.foldl (fun acc i => acc + |u i|) 0 from h (List.finRange d)
  intro xs; induction xs with
  | nil => simp only [List.foldl_nil, abs_zero, mul_zero, le_refl]
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [foldl_sum_shift tl (fun i => u i * p i), foldl_sum_shift tl (fun i => |u i|), zero_add,
      zero_add]
    calc
      |u hd * p hd + tl.foldl (fun acc i => acc + u i * p i) 0|
          ≤ |u hd * p hd| + |tl.foldl (fun acc i => acc + u i * p i) 0| := abs_add_le _ _
      _ = |u hd| * |p hd| + |tl.foldl (fun acc i => acc + u i * p i) 0| := by rw [rat_abs_mul]
      _ ≤ |u hd| * gammaTau + gammaTau * tl.foldl (fun acc i => acc + |u i|) 0 :=
            add_le_add (mul_le_mul_of_nonneg_left (hP hd) (abs_nonneg _)) ih
      _ = gammaTau * (|u hd| + tl.foldl (fun acc i => acc + |u i|) 0) := by
            rw [mul_add, mul_comm |u hd| gammaTau]
structure SmdpOutcomeBranch (d : Nat) where
  prob : ℚ
  duration : Nat
  cumReward : ℚ
  termLatent : Fin d → ℚ
@[expose] def expectedOutcomeReward {d : Nat} : List (SmdpOutcomeBranch d) → ℚ
  | [] => 0
  | br :: rest => br.prob * br.cumReward + expectedOutcomeReward rest
@[expose] def expectedOutcomeGammaTau {d : Nat} (gamma : ℚ) : List (SmdpOutcomeBranch d) → ℚ
  | [] => 0
  | br :: rest => br.prob * gamma ^ br.duration + expectedOutcomeGammaTau gamma rest
@[expose] def expectedOutcomeLatent {d : Nat} (gamma : ℚ) :
    List (SmdpOutcomeBranch d) → Fin d → ℚ
  | [], _ => 0
  | br :: rest, i =>
      br.prob * gamma ^ br.duration * br.termLatent i + expectedOutcomeLatent gamma rest i
@[expose] def expectedOutcomeBellman {d : Nat} (gamma : ℚ) (w : Fin d → ℚ) (b : ℚ) :
    List (SmdpOutcomeBranch d) → ℚ
  | [] => 0
  | br :: rest =>
      br.prob * (br.cumReward + gamma ^ br.duration * linearValueRat w b br.termLatent) +
        expectedOutcomeBellman gamma w b rest
theorem smdpBellmanTargetRat_eq_expected_linearValue {d : Nat} (gamma : ℚ)
    (w : Fin d → ℚ) (b : ℚ) (branches : List (SmdpOutcomeBranch d)) :
    smdpBellmanTargetRat w b (expectedOutcomeReward branches)
        (expectedOutcomeGammaTau gamma branches) (expectedOutcomeLatent gamma branches) =
      expectedOutcomeBellman gamma w b branches := by
  induction branches with
  | nil =>
    have hZ : dotSumRat w (fun _ => 0) = 0 := by
      have hL := dotSumRat_linear 0 0 w (fun _ => 0) (fun _ => 0)
      simp only [zero_mul, add_zero] at hL; exact hL
    simp only [smdpBellmanTargetRat, expectedOutcomeReward, expectedOutcomeGammaTau,
      expectedOutcomeLatent, expectedOutcomeBellman, hZ, mul_zero, add_zero]
  | cons br rest ih =>
    simp only [smdpBellmanTargetRat, expectedOutcomeReward, expectedOutcomeGammaTau,
      expectedOutcomeLatent, expectedOutcomeBellman, linearValueRat] at ih ⊢
    have hLat : dotSumRat w (fun i =>
          br.prob * gamma ^ br.duration * br.termLatent i +
            1 * expectedOutcomeLatent gamma rest i) =
        br.prob * gamma ^ br.duration * dotSumRat w br.termLatent +
          1 * dotSumRat w (expectedOutcomeLatent gamma rest) :=
      dotSumRat_linear (br.prob * gamma ^ br.duration) 1 w br.termLatent
        (expectedOutcomeLatent gamma rest)
    simp only [one_mul] at hLat; rw [hLat]
    have hAdd : br.prob * br.cumReward + expectedOutcomeReward rest +
        (br.prob * gamma ^ br.duration * dotSumRat w br.termLatent +
          dotSumRat w (expectedOutcomeLatent gamma rest)) +
        b * (br.prob * gamma ^ br.duration + expectedOutcomeGammaTau gamma rest) =
        br.prob * (br.cumReward + gamma ^ br.duration * (dotSumRat w br.termLatent + b)) +
        (expectedOutcomeReward rest + dotSumRat w (expectedOutcomeLatent gamma rest) +
          b * expectedOutcomeGammaTau gamma rest) := by ring
    rw [hAdd, ih]
theorem smdpBellmanTargetRat_oneStep_reduction {d : Nat} (gamma r : ℚ)
    (w z' : Fin d → ℚ) (b : ℚ) :
    smdpBellmanTargetRat w b r gamma (fun i => gamma * z' i) =
      r + gamma * linearValueRat w b z' := by
  unfold smdpBellmanTargetRat linearValueRat
  have hS := dotSumRat_linear gamma 0 w z' (fun _ => 0)
  simp only [zero_mul, add_zero] at hS
  rw [hS, mul_add, add_assoc, mul_comm b gamma]
theorem smdpBellmanTargetRat_oneStep_recursion {d : Nat} (gamma beta r rNext gtNext : ℚ)
    (w z' pNext : Fin d → ℚ) (b : ℚ) :
    smdpBellmanTargetRat w b (smdpRewardTargetRat gamma beta r rNext)
        (smdpGammaTauTargetRat gamma beta gtNext)
        (fun i => smdpOutcomeCoordTargetRat gamma beta (z' i) (pNext i)) =
      r + gamma * beta * linearValueRat w b z' +
        gamma * (1 - beta) * smdpBellmanTargetRat w b rNext gtNext pNext := by
  unfold smdpBellmanTargetRat smdpRewardTargetRat smdpGammaTauTargetRat
    smdpOutcomeCoordTargetRat linearValueRat
  rw [dotSumRat_linear (gamma * beta) (gamma * (1 - beta)) w z' pNext]; ring
theorem smdpBellmanTargetRat_shift_contraction {d : Nat} (w pOpt : Fin d → ℚ)
    (b c rOpt gammaTau : ℚ) (hGt : 0 ≤ gammaTau) :
    |smdpBellmanTargetRat w (b + c) rOpt gammaTau pOpt -
        smdpBellmanTargetRat w b rOpt gammaTau pOpt| = gammaTau * |c| := by
  unfold smdpBellmanTargetRat
  have hEq : rOpt + dotSumRat w pOpt + (b + c) * gammaTau -
      (rOpt + dotSumRat w pOpt + b * gammaTau) = gammaTau * c := by
    rw [add_sub_add_left_eq_sub, add_mul, add_sub_cancel_left, mul_comm]
  rw [hEq, rat_abs_mul, abs_of_nonneg hGt]
theorem smdpBellmanTargetRat_l1_contraction {d : Nat} (w1 w2 pOpt : Fin d → ℚ)
    (b1 b2 rOpt gammaTau : ℚ) (hGt : 0 ≤ gammaTau) (hP : ∀ i : Fin d, |pOpt i| ≤ gammaTau) :
    |smdpBellmanTargetRat w1 b1 rOpt gammaTau pOpt -
        smdpBellmanTargetRat w2 b2 rOpt gammaTau pOpt| ≤
      gammaTau * (l1WeightDiffRat w1 w2 + |b1 - b2|) := by
  unfold smdpBellmanTargetRat l1WeightDiffRat
  have hEq : rOpt + dotSumRat w1 pOpt + b1 * gammaTau -
      (rOpt + dotSumRat w2 pOpt + b2 * gammaTau) =
      dotSumRat (fun i => w1 i - w2 i) pOpt + (b1 - b2) * gammaTau := by
    rw [← dotSumRat_sub_weights]; ring
  rw [hEq]
  have hDot := dotSumRat_abs_le_gammaTau (fun i => w1 i - w2 i) pOpt gammaTau hP
  calc
    |dotSumRat (fun i => w1 i - w2 i) pOpt + (b1 - b2) * gammaTau|
        ≤ |dotSumRat (fun i => w1 i - w2 i) pOpt| + |(b1 - b2) * gammaTau| := abs_add_le _ _
    _ = |dotSumRat (fun i => w1 i - w2 i) pOpt| + |b1 - b2| * gammaTau := by
        rw [rat_abs_mul, abs_of_nonneg hGt]
    _ ≤ gammaTau * (List.finRange d).foldl (fun acc i => acc + |w1 i - w2 i|) 0 +
          |b1 - b2| * gammaTau := add_le_add hDot (le_refl _)
    _ = gammaTau * ((List.finRange d).foldl (fun acc i => acc + |w1 i - w2 i|) 0 + |b1 - b2|) := by
        rw [mul_add, mul_comm |b1 - b2| gammaTau]
@[expose] def smdpActiveTraceRat (gamma : ℚ) (beta c phi : Nat → ℚ) : Nat → ℚ
  | 0 => phi 0
  | t + 1 => gamma * (1 - beta t) * c (t + 1) * smdpActiveTraceRat gamma beta c phi t + phi (t + 1)
@[expose] def smdpStoredTraceRat (gamma : ℚ) (beta c phi : Nat → ℚ) (t : Nat) : ℚ :=
  gamma * (1 - beta t) * smdpActiveTraceRat gamma beta c phi t
theorem smdpTraceRat_eq_munosWeightedSum (gamma : ℚ) (beta c phi : Nat → ℚ) (t : Nat) :
    smdpActiveTraceRat gamma beta c phi t =
      munosEq25Sum gamma (fun j => (1 - beta (j - 1)) * c j) phi t := by
  have hRec : ∀ n, smdpActiveTraceRat gamma beta c phi n =
      streamingTraceRat gamma (fun j => (1 - beta (j - 1)) * c j) phi n := by
    intro n; induction n with
    | zero => rfl
    | succ k ih =>
      simp only [smdpActiveTraceRat, streamingTraceRat, ih, Nat.add_sub_cancel, mul_assoc]
  rw [hRec t, streamingTraceRat_eq_munosEq25]
theorem smdpTraceRat_termination_and_offPolicy_cut (gamma : ℚ) (beta c phi : Nat → ℚ) (t : Nat) :
    (beta t = 1 → smdpStoredTraceRat gamma beta c phi t = 0 ∧
      smdpActiveTraceRat gamma beta c phi (t + 1) = phi (t + 1)) ∧
    (c (t + 1) = 0 → smdpActiveTraceRat gamma beta c phi (t + 1) = phi (t + 1)) :=
  ⟨fun hBeta => by
      simp only [smdpStoredTraceRat, smdpActiveTraceRat, hBeta, sub_self, mul_zero, zero_mul,
        zero_add, and_self],
   fun hC => by simp only [smdpActiveTraceRat, hC, mul_zero, zero_mul, zero_add]⟩

private theorem binary32_zero_not_less_of_num_zero (x : Binary32)
    (hFin : x.Finite) (hZero : numerical32 x = 0) : Binary32.zero.less x = false := by
  rw [numerical32_less .zero x (by decide) hFin, zero32_val, hZero]; decide
private theorem binary32_not_less_one_of_num_one (x : Binary32)
    (hFin : x.Finite) (hOne : numerical32 x = 1) : x.less .one = false := by
  rw [numerical32_less x .one hFin one32_val.1, one32_val.2, hOne]; decide
private theorem vector_get_ofFn_eq {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt
private theorem vector_get_mapFinIdx_eq {α β : Type} {n : Nat} (v : Vector α n)
    (f : (idx : Nat) → α → idx < n → β) (i : Fin n) :
    (v.mapFinIdx f).get i = f i.val (v.get i) i.isLt := Vector.getElem_mapFinIdx i.isLt
private theorem storeTrace_term (g : StrictDiscount) (b : UnitProb) (t : ModelTrace)
    (h : b.value.less .one = false) : storeTraceAfterTermination g b t = zeroTrace := by
  simp only [storeTraceAfterTermination, h, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
private theorem storeTrace_zero_gamma (g : StrictDiscount) (b : UnitProb) (t : ModelTrace)
    (h : Binary32.zero.less g.value = false) : storeTraceAfterTermination g b t = zeroTrace := by
  simp only [storeTraceAfterTermination, h, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
private theorem activateTrace_zero_nontaken (tc : UnitProb) (st : ModelTrace) (f : LatentScalar)
    (h : Binary32.zero.less tc.value = false) : activateTraceEntry tc st f false = zeroTrace := by
  simp only [activateTraceEntry, h, Bool.false_eq_true, ↓reduceIte]
private theorem safeUpdate_zero (s : UnitProb) (e : Binary64) (w : ModelWeight) :
    safeUpdateWeight64 s e w zeroTrace = w := by
  have hZ : zeroTrace.value.magnitudeEq 0 = true := by decide
  simp only [safeUpdateWeight64, hZ, ↓reduceIte]
private theorem b32_zero_not_less_zeroUnit : Binary32.zero.less zeroUnit.value = false := by decide

private theorem applyTd_zeroCoeff_nontaken_noWeightUpdate {d : Nat} (slice : SmdpOptionSlice d)
    (gamma : StrictDiscount) (stepSize termProb : UnitProb) (prevLatent : LatentVec d)
    (dR dG : Binary64) (dL : Vector Binary64 d) :
    let next := (slice.applyTdCosted gamma stepSize zeroUnit termProb prevLatent false dR dG dL).val
    next.rewardWeights = slice.rewardWeights ∧ next.rewardBias = slice.rewardBias ∧
      next.gammaTauWeights = slice.gammaTauWeights ∧ next.gammaTauBias = slice.gammaTauBias ∧
      next.outcomeDiag = slice.outcomeDiag ∧ next.outcomeBias = slice.outcomeBias := by
  have hActVec : ∀ i : Fin d,
      ((activateSliceTracesCosted slice zeroUnit prevLatent false).val.1).get i = zeroTrace := by
    intro i
    simp only [activateSliceTracesCosted, CostedWith.bind_val, CostedWith.ofFn_val,
      CostedWith.op_val, CostedWith.pure_val, vector_get_ofFn_eq,
      activateTrace_zero_nontaken _ _ _ b32_zero_not_less_zeroUnit]
  have hActBias :
      (activateSliceTracesCosted slice zeroUnit prevLatent false).val.2 = zeroTrace := by
    simp only [activateSliceTracesCosted, activateBiasTrace, CostedWith.bind_val,
      CostedWith.ofFn_val, CostedWith.op_val, CostedWith.pure_val,
      activateTrace_zero_nontaken _ _ _ b32_zero_not_less_zeroUnit]
  have hHead : ∀ (ws : Vector ModelWeight d) (b : ModelWeight) (delta : Binary64)
      (tr : Vector ModelTrace d) (hTr : ∀ i : Fin d, tr.get i = zeroTrace),
      (updateSliceScalarHeadCosted ws b stepSize delta tr zeroTrace).val = (ws, b) := by
    intro ws b delta tr hTr
    simp only [updateSliceScalarHeadCosted, CostedWith.bind_val, CostedWith.ofFn_val,
      CostedWith.op_val, CostedWith.pure_val, safeUpdate_zero]
    refine Prod.ext (Vector.ext fun i hi => ?_) rfl
    rw [Vector.getElem_ofFn, hTr ⟨i, hi⟩, safeUpdate_zero]; rfl
  have hOut : ∀ (tr : Vector ModelTrace d) (hTr : ∀ i : Fin d, tr.get i = zeroTrace),
      (updateSliceOutcomeCosted slice.outcomeDiag slice.outcomeBias stepSize dL tr zeroTrace).val =
        (slice.outcomeDiag, slice.outcomeBias) := by
    intro tr hTr
    simp only [updateSliceOutcomeCosted, CostedWith.bind_val, CostedWith.ofFn_val,
      CostedWith.op_val, CostedWith.pure_val]
    refine Prod.ext (Vector.ext fun i hi => ?_) (Vector.ext fun i hi => ?_)
    · rw [Vector.getElem_ofFn, hTr ⟨i, hi⟩, safeUpdate_zero]; rfl
    · rw [Vector.getElem_ofFn, safeUpdate_zero]; rfl
  dsimp only
  simp only [SmdpOptionSlice.applyTdCosted, CostedWith.bind_val, CostedWith.op_val, hActBias,
    hHead slice.rewardWeights slice.rewardBias dR _ hActVec,
    hHead slice.gammaTauWeights slice.gammaTauBias dG _ hActVec,
    hOut _ hActVec, and_self]

private theorem smdpOption_store_cuts_all {d actionCount : Nat}
    (optModel : SmdpOptionModel d actionCount) (mode : OffPolicyTraceMode)
    (lambda stepSize piProb muProb termProb : UnitProb)
    (hCut : ∀ tr, storeTraceAfterTermination optModel.gamma termProb tr = zeroTrace)
    (nextPolicyProbs : Vector UnitProb actionCount)
    (prevLatent nextLatent : LatentVec d) (action : Fin actionCount) (reward : ModelReward)
    (a : Fin actionCount) :
    let updated := (optModel.updateCosted mode lambda stepSize piProb muProb termProb
      nextPolicyProbs prevLatent nextLatent action reward).val.slices.get a
    (∀ coord : Fin d, updated.trace.get coord = zeroTrace) ∧ updated.biasTrace = zeroTrace := by
  refine ⟨fun coord => ?_, ?_⟩ <;>
    simp only [SmdpOptionModel.updateCosted, SmdpOptionSlice.applyTdCosted, storeSliceTracesCosted,
      CostedWith.bind_val, CostedWith.mapFinIdx_val, CostedWith.ofFn_val, CostedWith.op_val,
      CostedWith.pure_val, vector_get_mapFinIdx_eq, vector_get_ofFn_eq, hCut]

theorem smdpOption_terminal_cuts_all_action_traces {d actionCount : Nat}
    (optModel : SmdpOptionModel d actionCount) (mode : OffPolicyTraceMode)
    (lambda stepSize piProb muProb termProb : UnitProb) (hTerm : numerical32 termProb.value = 1)
    (nextPolicyProbs : Vector UnitProb actionCount)
    (prevLatent nextLatent : LatentVec d) (action : Fin actionCount) (reward : ModelReward)
    (a : Fin actionCount) :
    let updated := (optModel.updateCosted mode lambda stepSize piProb muProb termProb
      nextPolicyProbs prevLatent nextLatent action reward).val.slices.get a
    (∀ coord : Fin d, updated.trace.get coord = zeroTrace) ∧ updated.biasTrace = zeroTrace :=
  smdpOption_store_cuts_all optModel mode lambda stepSize piProb muProb termProb
    (fun tr => storeTrace_term _ _ tr (binary32_not_less_one_of_num_one _ termProb.legal.1 hTerm))
    nextPolicyProbs prevLatent nextLatent action reward a

theorem smdpOption_zero_gamma_cuts_all_action_traces {d actionCount : Nat}
    (optModel : SmdpOptionModel d actionCount) (hZeroGamma : numerical32 optModel.gamma.value = 0)
    (mode : OffPolicyTraceMode) (lambda stepSize piProb muProb termProb : UnitProb)
    (nextPolicyProbs : Vector UnitProb actionCount)
    (prevLatent nextLatent : LatentVec d) (action : Fin actionCount) (reward : ModelReward)
    (a : Fin actionCount) :
    let updated := (optModel.updateCosted mode lambda stepSize piProb muProb termProb
      nextPolicyProbs prevLatent nextLatent action reward).val.slices.get a
    (∀ coord : Fin d, updated.trace.get coord = zeroTrace) ∧ updated.biasTrace = zeroTrace :=
  smdpOption_store_cuts_all optModel mode lambda stepSize piProb muProb termProb
    (fun tr => storeTrace_zero_gamma _ _ tr
      (binary32_zero_not_less_of_num_zero _ optModel.gamma.legal.1 hZeroGamma))
    nextPolicyProbs prevLatent nextLatent action reward a

theorem smdpOption_zeroTarget_nontaken_noWeightUpdate {d actionCount : Nat}
    (optModel : SmdpOptionModel d actionCount) (mode : OffPolicyTraceMode)
    (lambda stepSize piProb muProb termProb : UnitProb) (hZeroTarget : numerical32 piProb.value = 0)
    (nextPolicyProbs : Vector UnitProb actionCount)
    (prevLatent nextLatent : LatentVec d) (action : Fin actionCount) (reward : ModelReward)
    (a : Fin actionCount) (hNe : a ≠ action) :
    let prevSlice := optModel.slices.get a
    let nextSlice := (optModel.updateCosted mode lambda stepSize piProb muProb termProb
      nextPolicyProbs prevLatent nextLatent action reward).val.slices.get a
    nextSlice.rewardWeights = prevSlice.rewardWeights ∧
      nextSlice.rewardBias = prevSlice.rewardBias ∧
      nextSlice.gammaTauWeights = prevSlice.gammaTauWeights ∧
      nextSlice.gammaTauBias = prevSlice.gammaTauBias ∧
      nextSlice.outcomeDiag = prevSlice.outcomeDiag ∧
      nextSlice.outcomeBias = prevSlice.outcomeBias ∧
      (optModel.updateCosted mode lambda stepSize piProb muProb termProb
        nextPolicyProbs prevLatent nextLatent action reward).val.lastTraceCoeff = zeroUnit := by
  have hCoeff : offPolicyTraceWeight mode lambda piProb muProb = zeroUnit :=
    offPolicyTraceWeight_not_pos_target mode lambda piProb muProb
      (binary32_zero_not_less_of_num_zero piProb.value piProb.legal.1 hZeroTarget)
  have hNeVal : (a.val == action.val) = false := beq_false_of_ne (fun h => hNe (Fin.ext h))
  dsimp only
  simp only [SmdpOptionModel.updateCosted, hCoeff, CostedWith.bind_val, CostedWith.mapFinIdx_val,
    CostedWith.op_val, vector_get_mapFinIdx_eq, hNeVal]
  have hNo := applyTd_zeroCoeff_nontaken_noWeightUpdate (optModel.slices.get a) optModel.gamma
    stepSize termProb prevLatent
  exact ⟨(hNo _ _ _).1, (hNo _ _ _).2.1, (hNo _ _ _).2.2.1, (hNo _ _ _).2.2.2.1,
    (hNo _ _ _).2.2.2.2.1, (hNo _ _ _).2.2.2.2.2, trivial⟩

theorem smdpOption_treeBackup_independent_of_behaviorProb {d actionCount : Nat}
    (optModel : SmdpOptionModel d actionCount)
    (lambda stepSize piProb mu1 mu2 termProb : UnitProb)
    (nextPolicyProbs : Vector UnitProb actionCount)
    (prevLatent nextLatent : LatentVec d) (action : Fin actionCount) (reward : ModelReward) :
    (optModel.updateCosted .treeBackup lambda stepSize piProb mu1 termProb nextPolicyProbs
      prevLatent nextLatent action reward).val =
    (optModel.updateCosted .treeBackup lambda stepSize piProb mu2 termProb nextPolicyProbs
      prevLatent nextLatent action reward).val := by
  unfold SmdpOptionModel.updateCosted offPolicyTraceWeight; rfl

theorem smdpOptionBackup_uses_optionPolicy_expectedPredict {cfg : PlannerConfig}
    (state : SmdpPlannerState cfg) (optionPolicy : OptionPolicyFn cfg.model)
    (latent : LatentVec cfg.model.latentDim) (hOpt : 0 < cfg.model.optionCount) :
    let opt : Fin cfg.model.optionCount :=
      ⟨state.totalBackups.toNat % cfg.model.optionCount, Nat.mod_lt _ hOpt⟩
    let expPred := ((state.smdpOptions.get opt).expectedPredictCosted
      latent (optionPolicy opt latent)).val
    let target := (smdpBellmanTargetCosted state.stateValue expPred).val
    let res := (smdpOptionBackupCosted state optionPolicy latent).val
    res.1 = target ∧ res.2.2 = true ∧
      res.2.1.get opt = ((state.optionValues.get opt).updateCosted
        cfg.planStepSize latent target).val ∧
      (∀ o : Fin cfg.model.optionCount, o ≠ opt → res.2.1.get o = state.optionValues.get o) ∧
      (∀ (hPop : 0 < state.queries.populatedCount),
        (state.queries.nextPopulatedQuery hPop).2.1.latent = latent →
        (smdpDynaBackupStep state optionPolicy).optionValues = res.2.1) := by
  have hRes : (smdpOptionBackupCosted state optionPolicy latent).val =
      let opt : Fin cfg.model.optionCount :=
        ⟨state.totalBackups.toNat % cfg.model.optionCount, Nat.mod_lt _ hOpt⟩
      let target := (smdpBellmanTargetCosted state.stateValue
        ((state.smdpOptions.get opt).expectedPredictCosted latent
          (optionPolicy opt latent)).val).val
      (target, state.optionValues.set opt.val
        ((state.optionValues.get opt).updateCosted cfg.planStepSize latent target).val opt.isLt,
        true) := by
    simp only [smdpOptionBackupCosted, CostedWith.dite_val, dite_eq_left hOpt, CostedWith.bind_val,
      CostedWith.op_val, CostedWith.mapSite_val]
  refine ⟨by rw [hRes], by rw [hRes], ?_, fun o hNe => ?_, fun hPop hLat => ?_⟩
  · rw [hRes]; exact Vector.getElem_set_self (Nat.mod_lt _ hOpt)
  · have hNeVal : (state.totalBackups.toNat % cfg.model.optionCount) ≠ o.val :=
      fun h => hNe (Fin.ext h.symm)
    rw [hRes]; exact Vector.getElem_set_ne (hi := Nat.mod_lt _ hOpt) (hj := o.isLt) hNeVal
  · simp only [smdpDynaBackupStep, smdpDynaBackupStepCosted, CostedWith.dite_val,
      dite_eq_left hPop, CostedWith.bind_val, CostedWith.op_val, hLat]

theorem smdpDynaBackupStep_unpopulated_noop {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) (hEmpty : state.queries.populatedCount = 0) :
    smdpDynaBackupStep state optionPolicy = state := by
  have hNotPos : ¬ (0 < state.queries.populatedCount) := by omega
  simp only [smdpDynaBackupStep, smdpDynaBackupStepCosted, CostedWith.dite_val,
    dite_eq_right hNotPos, CostedWith.op_val]
private theorem smdpDynaBackupStep_fields {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) :
    (smdpDynaBackupStep state optionPolicy).queries.populatedCount = state.queries.populatedCount ∧
      (smdpDynaBackupStep state optionPolicy).track = state.track ∧
      (smdpDynaBackupStep state optionPolicy).smdpOptions = state.smdpOptions ∧
      (0 < state.queries.populatedCount →
        (smdpDynaBackupStep state optionPolicy).queries.readCursor.val =
          (state.queries.readCursor.val + 1) % state.queries.populatedCount ∧
        (smdpDynaBackupStep state optionPolicy).totalBackups = state.totalBackups + 1) := by
  by_cases hPop : 0 < state.queries.populatedCount
  · simp only [smdpDynaBackupStep, smdpDynaBackupStepCosted, CostedWith.dite_val, hPop,
      ↓reduceDIte, CostedWith.bind_val, CostedWith.op_val, QuerySet.nextPopulatedQuery,
      true_implies, and_self]
  · refine ⟨?_, ?_, ?_, fun h => absurd h hPop⟩ <;>
      simp only [smdpDynaBackupStep, smdpDynaBackupStepCosted, CostedWith.dite_val,
        dite_eq_right hPop, CostedWith.op_val]
private theorem smdpDynaBackupStep_preserves_populatedSatisfies {cfg : PlannerConfig}
    (state : SmdpPlannerState cfg) (optionPolicy : OptionPolicyFn cfg.model)
    (P : LatentQuery cfg.model.latentDim cfg.model.actionCount → Prop)
    (hSat : state.queries.PopulatedSatisfies P) :
    (smdpDynaBackupStep state optionPolicy).queries.PopulatedSatisfies P := by
  by_cases hPop : 0 < state.queries.populatedCount
  · have hEq : (smdpDynaBackupStep state optionPolicy).queries =
        (state.queries.nextPopulatedQuery hPop).2.2 := by
      simp only [smdpDynaBackupStep, smdpDynaBackupStepCosted, CostedWith.dite_val,
        dite_eq_left hPop, CostedWith.bind_val, CostedWith.op_val]
    rw [hEq]; exact (state.queries.nextPopulatedQuery_satisfies hPop P hSat).2
  · rw [smdpDynaBackupStep_unpopulated_noop state optionPolicy (by omega)]; exact hSat
private theorem foldl_smdpBackups_invariants {cfg : PlannerConfig} (items : List Nat)
    (state : SmdpPlannerState cfg) (optionPolicy : OptionPolicyFn cfg.model)
    (count : Nat) (hPop : 0 < state.queries.populatedCount) :
    let res := items.foldl (fun (acc : SmdpPlannerState cfg × Nat) (_ : Nat) =>
      if 0 < acc.1.queries.populatedCount then (smdpDynaBackupStep acc.1 optionPolicy, acc.2 + 1)
      else acc) (state, count)
    res.2 = count + items.length ∧
      res.1.queries.readCursor.val =
        (if items.length = 0 then state.queries.readCursor.val
         else (state.queries.readCursor.val + items.length) % state.queries.populatedCount) ∧
      res.1.totalBackups = state.totalBackups + items.length.toUInt64 ∧
      res.1.track = state.track ∧ res.1.smdpOptions = state.smdpOptions ∧
      res.1.queries.populatedCount = state.queries.populatedCount := by
  induction items generalizing state count with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, ↓reduceIte, Nat.toUInt64]
    exact ⟨rfl, trivial, (UInt64.add_zero _).symm, trivial, trivial, trivial⟩
  | cons _ tail ih =>
    simp only [List.foldl_cons, List.length_cons, hPop, ↓reduceIte]
    have hF := smdpDynaBackupStep_fields state optionPolicy
    have hNextPop : 0 < (smdpDynaBackupStep state optionPolicy).queries.populatedCount := by
      rw [hF.1]; exact hPop
    have hRest := ih (smdpDynaBackupStep state optionPolicy) (count + 1) hNextPop
    have hPos := hF.2.2.2 hPop
    refine ⟨by omega, ?_, ?_, by rw [hRest.2.2.2.1, hF.2.1], by rw [hRest.2.2.2.2.1, hF.2.2.1],
      by rw [hRest.2.2.2.2.2, hF.1]⟩
    · rw [ite_eq_right (Nat.succ_ne_zero tail.length)]
      cases tail with
      | nil =>
        simp only [List.length_nil, ↓reduceIte] at hRest; rw [hRest.2.1, hPos.1]; rfl
      | cons _ tl =>
        simp only [List.length_cons] at hRest
        rw [ite_eq_right (Nat.succ_ne_zero tl.length)] at hRest
        rw [hRest.2.1, hF.1, hPos.1, Nat.mod_add_mod]; congr 1; simp only [List.length_cons]; omega
    · rw [hRest.2.2.1, hPos.2]; apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, Nat.toUInt64, UInt64.toNat_ofNat']
      have h1 : (1 : UInt64).toNat = 1 := rfl; rw [h1]; omega
private theorem foldl_smdpBackups_preserves_sat {cfg : PlannerConfig} (items : List Nat)
    (state : SmdpPlannerState cfg) (optionPolicy : OptionPolicyFn cfg.model) (count : Nat)
    (P : LatentQuery cfg.model.latentDim cfg.model.actionCount → Prop)
    (hSat : state.queries.PopulatedSatisfies P) :
    (items.foldl (fun (acc : SmdpPlannerState cfg × Nat) (_ : Nat) =>
      if 0 < acc.1.queries.populatedCount then (smdpDynaBackupStep acc.1 optionPolicy, acc.2 + 1)
      else acc) (state, count)).1.queries.PopulatedSatisfies P := by
  induction items generalizing state count with
  | nil => exact hSat
  | cons _ tail ih =>
    simp only [List.foldl_cons]; split
    · exact ih _ _ (smdpDynaBackupStep_preserves_populatedSatisfies state optionPolicy P hSat)
    · exact ih state count hSat
private def afterSmdpLearn {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (input : SmdpTransitionInput cfg.model) : SmdpPlannerState cfg :=
  let learned := (smdpModelLearnCosted state input).val
  let target := bellmanTarget cfg.gamma input.reward
    (learned.stateValue.evalCosted input.nextLatent).val
  { learned with
    queries := learned.queries.push cfg.queryCapacityPos ⟨input.prevLatent, input.action⟩
    stateValue := (learned.stateValue.updateCosted cfg.planStepSize input.prevLatent target).val
    actionValues := learned.actionValues.set input.action.val
      ((learned.actionValues.get input.action).updateCosted
        cfg.planStepSize input.prevLatent target).val
      input.action.isLt }
private theorem runSmdpBackups_eq_foldl {cfg : PlannerConfig} (budget : Nat)
    (state : SmdpPlannerState cfg) (optionPolicy : OptionPolicyFn cfg.model) :
    runSmdpBackups budget state optionPolicy = (List.range budget).foldl
      (fun (acc : SmdpPlannerState cfg × Nat) (_ : Nat) =>
        if 0 < acc.1.queries.populatedCount then (smdpDynaBackupStep acc.1 optionPolicy, acc.2 + 1)
        else acc) (state, 0) := by
  simp only [runSmdpBackups, runSmdpBackupsCosted, CostedWith.bind_val, CostedWith.range_val,
    CostedWith.foldl_val, CostedWith.dite_val, CostedWith.pure_val, smdpDynaBackupStep,
    dite_eq_ite]
private theorem smdpLearnAndPlan_eq_run {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) (input : SmdpTransitionInput cfg.model) :
    smdpLearnAndPlan state optionPolicy input =
      let planned := runSmdpBackups cfg.planBudget (afterSmdpLearn state input) optionPolicy
      (planned.1, ⟨planned.2, .learnCurrent :: List.replicate planned.2 .planBackup⟩) := by
  simp only [smdpLearnAndPlan, smdpLearnAndPlanCosted, afterSmdpLearn, runSmdpBackups,
    CostedWith.bind_val, CostedWith.op_val, CostedWith.mapSite_val]
private theorem afterSmdpLearn_popPos {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (input : SmdpTransitionInput cfg.model) :
    0 < (afterSmdpLearn state input).queries.populatedCount :=
  QuerySet.push_populatedCount_pos _ cfg.queryCapacityPos ⟨input.prevLatent, input.action⟩
private theorem smdpLearnAndPlan_foldl_inv {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) (input : SmdpTransitionInput cfg.model) :
    let res := smdpLearnAndPlan state optionPolicy input
    res.2.backupsExecuted = cfg.planBudget ∧
      res.2.updates = .learnCurrent :: List.replicate cfg.planBudget .planBackup ∧
      res.1.queries.readCursor.val =
        (state.queries.readCursor.val + cfg.planBudget) %
          min (state.queries.populatedCount + 1) cfg.queryCapacity ∧
      res.1.totalBackups = state.totalBackups + cfg.planBudget.toUInt64 ∧
      res.1.track = advanceTrack state.track input.optionTermProbs input.trackEvent ∧
      res.1.smdpOptions = (afterSmdpLearn state input).smdpOptions ∧
      res.1.queries.populatedCount = min (state.queries.populatedCount + 1) cfg.queryCapacity := by
  rw [smdpLearnAndPlan_eq_run]; dsimp only; rw [runSmdpBackups_eq_foldl]
  have hInv := foldl_smdpBackups_invariants (List.range cfg.planBudget)
    (afterSmdpLearn state input) optionPolicy 0 (afterSmdpLearn_popPos state input)
  have hNe : cfg.planBudget ≠ 0 := Nat.ne_of_gt cfg.planBudgetPos
  simp only [List.length_range, Nat.zero_add, hNe, ↓reduceIte] at hInv
  have hML : (smdpModelLearnCosted state input).val.queries = state.queries ∧
      (smdpModelLearnCosted state input).val.totalBackups = state.totalBackups ∧
      (smdpModelLearnCosted state input).val.track =
        advanceTrack state.track input.optionTermProbs input.trackEvent := by
    simp only [smdpModelLearnCosted, CostedWith.bind_val, CostedWith.op_val, and_self]
  refine ⟨hInv.1, by rw [hInv.1], ?_, ?_, ?_, hInv.2.2.2.2.1, ?_⟩
  · simpa only [afterSmdpLearn, QuerySet.push, hML.1] using hInv.2.1
  · simpa only [afterSmdpLearn, hML.2.1] using hInv.2.2.1
  · simpa only [afterSmdpLearn, hML.2.2] using hInv.2.2.2.1
  · simpa only [afterSmdpLearn, QuerySet.push, hML.1] using hInv.2.2.2.2.2
theorem smdpLearnAndPlan_updates {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) (input : SmdpTransitionInput cfg.model) :
    (smdpLearnAndPlan state optionPolicy input).2.updates =
      .learnCurrent :: List.replicate cfg.planBudget .planBackup :=
  (smdpLearnAndPlan_foldl_inv state optionPolicy input).2.1
theorem smdpPlanner_plansEveryStep_exact {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) (input : SmdpTransitionInput cfg.model) :
    (smdpLearnAndPlan state optionPolicy input).2.backupsExecuted = cfg.planBudget ∧
      (smdpLearnAndPlan state optionPolicy input).1.queries.readCursor.val =
        (state.queries.readCursor.val + cfg.planBudget) %
          min (state.queries.populatedCount + 1) cfg.queryCapacity ∧
      (smdpLearnAndPlan state optionPolicy input).1.totalBackups =
        state.totalBackups + cfg.planBudget.toUInt64 ∧
      PlannerUpdateKind.planBackup ∈ (smdpLearnAndPlan state optionPolicy input).2.updates :=
  let h := smdpLearnAndPlan_foldl_inv state optionPolicy input
  ⟨h.1, h.2.2.1, h.2.2.2.1, by
    rw [h.2.1]
    exact List.mem_cons_of_mem _ (List.mem_replicate.mpr ⟨Nat.ne_of_gt cfg.planBudgetPos, rfl⟩)⟩
theorem smdpLearnAndPlan_track_legal {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) (input : SmdpTransitionInput cfg.model) :
    let next := (smdpLearnAndPlan state optionPolicy input).1
    next.track = advanceTrack state.track input.optionTermProbs input.trackEvent ∧
      ¬ (next.track.isExecuting = true ∧ next.track.isFollowing = true) ∧
      next.track.Valid cfg.model.optionCount ∧
      (∀ o1 o2, state.track = .executing o1 → next.track ≠ .following o2) ∧
      (∀ o1 o2, state.track = .following o1 → next.track ≠ .executing o2) ∧
      (∀ opt : Fin cfg.model.optionCount,
        (state.track = .executing opt.val ∨ state.track = .following opt.val) →
        numerical32 (input.optionTermProbs.get opt).value = 1 → next.track = .idle) := by
  have hTrk := (smdpLearnAndPlan_foldl_inv state optionPolicy input).2.2.2.2.1
  refine ⟨hTrk, optionTrack_exclusive _,
    (smdpLearnAndPlan state optionPolicy input).1.trackValid, ?_, ?_, ?_⟩
  · intro o1 o2 hEq; rw [hTrk, hEq]; unfold advanceTrack; split
    · exact OptionTrack.noConfusion
    · cases input.trackEvent <;> exact OptionTrack.noConfusion
  · intro o1 o2 hEq; rw [hTrk, hEq]; unfold advanceTrack; split
    · exact OptionTrack.noConfusion
    · cases input.trackEvent <;> exact OptionTrack.noConfusion
  · intro opt hCur hBeta
    have hNL := binary32_not_less_one_of_num_one _ (input.optionTermProbs.get opt).legal.1 hBeta
    rw [hTrk]
    rcases hCur with h | h <;>
      simp only [h, advanceTrack, optionMustTerminate, opt.isLt, ↓reduceDIte, hNL, Bool.not_false,
        ↓reduceIte]
theorem smdpLearnAndPlan_option_get {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) (input : SmdpTransitionInput cfg.model)
    (opt : Fin cfg.model.optionCount) :
    (smdpLearnAndPlan state optionPolicy input).1.smdpOptions.get opt =
      ((state.smdpOptions.get opt).updateCosted cfg.model.traceMode cfg.model.lambda
        cfg.model.stepSize (input.optionTargetProbs.get opt) input.behaviorProb
        (input.optionTermProbs.get opt) (input.optionNextPolicies.get opt)
        input.prevLatent input.nextLatent input.action input.reward).val := by
  rw [(smdpLearnAndPlan_foldl_inv state optionPolicy input).2.2.2.2.2.1]
  simp only [afterSmdpLearn, smdpModelLearnCosted, CostedWith.bind_val, CostedWith.attach_val,
    CostedWith.mapFinIdx_val, CostedWith.op_val, vector_get_mapFinIdx_eq]
theorem smdpDynaBackup_samples_only_populated {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) (input : SmdpTransitionInput cfg.model)
    (P : LatentQuery cfg.model.latentDim cfg.model.actionCount → Prop) :
    (∀ hPop : 0 < state.queries.populatedCount,
      (state.queries.nextPopulatedQuery hPop).1.val < state.queries.populatedCount ∧
        (state.queries.PopulatedSatisfies P → P (state.queries.nextPopulatedQuery hPop).2.1)) ∧
    (state.queries.populatedCount = 0 → smdpDynaBackupStep state optionPolicy = state) ∧
    (0 < (smdpLearnAndPlan state optionPolicy input).1.queries.populatedCount ∧
      (smdpLearnAndPlan state optionPolicy input).1.queries.populatedCount =
        min (state.queries.populatedCount + 1) cfg.queryCapacity) ∧
    (state.queries.PopulatedSatisfies P → P ⟨input.prevLatent, input.action⟩ →
      (smdpLearnAndPlan state optionPolicy input).1.queries.PopulatedSatisfies P) := by
  have hPopEq := (smdpLearnAndPlan_foldl_inv state optionPolicy input).2.2.2.2.2.2
  refine ⟨fun hPop => ⟨state.queries.nextPopulatedQuery_slot_lt hPop,
      fun hSat => (state.queries.nextPopulatedQuery_satisfies hPop P hSat).1⟩,
    smdpDynaBackupStep_unpopulated_noop state optionPolicy,
    ⟨by rw [hPopEq]; have := cfg.queryCapacityPos; omega, hPopEq⟩, fun hSat hCur => ?_⟩
  rw [smdpLearnAndPlan_eq_run]; dsimp only; rw [runSmdpBackups_eq_foldl]
  apply foldl_smdpBackups_preserves_sat
  have hQ : (smdpModelLearnCosted state input).val.queries = state.queries := by
    simp only [smdpModelLearnCosted, CostedWith.bind_val, CostedWith.op_val]
  change ((smdpModelLearnCosted state input).val.queries.push cfg.queryCapacityPos
    ⟨input.prevLatent, input.action⟩).PopulatedSatisfies P
  rw [hQ]; exact state.queries.push_populatedSatisfies cfg.queryCapacityPos _ P hSat hCur

private theorem smdpChooseFold_spec {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (z : LatentVec cfg.model.latentDim) (allowed : Vector Bool cfg.model.actionCount) :
    ∀ (items : List (Fin cfg.model.actionCount))
      (acc : Option ({ a : Fin cfg.model.actionCount // allowed[a] = true } × ValueScalar)),
      (∀ p, acc = some p → p.2 = ((state.actionValues.get p.1.val).evalCosted z).val) →
      ∀ res, items.foldl (fun a c => (smdpChooseFoldStep state z allowed a c).val) acc = some res →
        res.2 = ((state.actionValues.get res.1.val).evalCosted z).val ∧
        (∀ p, acc = some p → p.2.value.key ≤ res.2.value.key) ∧
        (∀ a ∈ items, allowed[a] = true →
          (((state.actionValues.get a).evalCosted z).val).value.key ≤ res.2.value.key)
  | [], acc, hAcc, res, hRes => by
    simp only [List.foldl_nil] at hRes
    refine ⟨hAcc res hRes, fun p hp => ?_, fun _ hm => nomatch hm⟩
    rw [hp] at hRes; cases hRes; exact Int.le_refl _
  | head :: tail, acc, hAcc, res, hRes => by
    simp only [List.foldl_cons] at hRes
    let nextAcc := (smdpChooseFoldStep state z allowed acc head).val
    have hNextAcc : ∀ p, nextAcc = some p →
        p.2 = ((state.actionValues.get p.1.val).evalCosted z).val := by
      intro p hp; dsimp only [nextAcc] at hp; unfold smdpChooseFoldStep at hp
      by_cases hHead : allowed[head] = true
      · rw [CostedWith.dite_val, dite_eq_left hHead, CostedWith.bind_val,
          CostedWith.mapSite_val, CostedWith.op_val] at hp
        cases acc with
        | none => cases hp; rfl
        | some prev =>
          dsimp only [pickBetterAction] at hp
          let hv := ((state.actionValues.get head).evalCosted z).val.value
          by_cases hL : prev.2.value.less hv = true
          · rw [ite_eq_left hL] at hp; cases hp; rfl
          · rw [ite_eq_right hL] at hp; exact hAcc p hp
      · rw [CostedWith.dite_val, dite_eq_right hHead, CostedWith.op_val] at hp
        exact hAcc p hp
    have ih := smdpChooseFold_spec state z allowed tail nextAcc hNextAcc res hRes
    refine ⟨ih.1, fun p hp => ?_, fun a hm ha => ?_⟩
    · by_cases hHead : allowed[head] = true
      · have hStep : nextAcc = pickBetterAction (some p) ⟨head, hHead⟩
            ((state.actionValues.get head).evalCosted z).val := by
          dsimp only [nextAcc]; unfold smdpChooseFoldStep
          rw [CostedWith.dite_val, dite_eq_left hHead, CostedWith.bind_val,
            CostedWith.mapSite_val, CostedWith.op_val, hp]
        dsimp only [pickBetterAction] at hStep
        let hv := ((state.actionValues.get head).evalCosted z).val.value
        by_cases hL : p.2.value.less hv = true
        · rw [ite_eq_left hL] at hStep
          rw [Binary32.less_finite _ _ p.2.legal.1
            ((state.actionValues.get head).evalCosted z).val.legal.1, decide_eq_true_eq] at hL
          exact Int.le_trans (Int.le_of_lt hL)
            (ih.2.1 (⟨head, hHead⟩, ((state.actionValues.get head).evalCosted z).val) hStep)
        · rw [ite_eq_right hL] at hStep; exact ih.2.1 p hStep
      · have hStep : nextAcc = some p := by
          dsimp only [nextAcc]; unfold smdpChooseFoldStep
          rw [CostedWith.dite_val, dite_eq_right hHead, CostedWith.op_val, hp]
        exact ih.2.1 p hStep
    · rcases List.mem_cons.mp hm with rfl | hTail
      · have hStep : nextAcc = pickBetterAction acc ⟨a, ha⟩
            ((state.actionValues.get a).evalCosted z).val := by
          dsimp only [nextAcc]; unfold smdpChooseFoldStep
          rw [CostedWith.dite_val, dite_eq_left ha, CostedWith.bind_val,
            CostedWith.mapSite_val, CostedWith.op_val]
        cases acc with
        | none =>
          exact ih.2.1 (⟨a, ha⟩, ((state.actionValues.get a).evalCosted z).val) hStep
        | some prev =>
          dsimp only [pickBetterAction] at hStep
          let av := ((state.actionValues.get a).evalCosted z).val.value
          by_cases hL : prev.2.value.less av = true
          · rw [ite_eq_left hL] at hStep
            exact ih.2.1 (⟨a, ha⟩, ((state.actionValues.get a).evalCosted z).val) hStep
          · have hF : prev.2.value.less av = false := Bool.eq_false_iff.mpr hL
            rw [ite_eq_right hL] at hStep
            rw [Binary32.less_finite _ _ prev.2.legal.1
              ((state.actionValues.get a).evalCosted z).val.legal.1,
              decide_eq_false_iff_not] at hF
            exact Int.le_trans (Int.not_lt.mp hF) (ih.2.1 prev hStep)
      · exact ih.2.2 a hTail ha

theorem smdpChooseAction_legal_and_optimal {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (z : LatentVec cfg.model.latentDim) (allowed : Vector Bool cfg.model.actionCount)
    (hNonempty : ∃ a : Fin cfg.model.actionCount, allowed[a] = true) :
    let chosen := smdpChooseAction state z allowed hNonempty
    allowed[chosen] = true ∧
      ∀ a : Fin cfg.model.actionCount, allowed[a] = true →
        numerical32 ((state.actionValues.get a).evalCosted z).val.value ≤
          numerical32 ((state.actionValues.get chosen).evalCosted z).val.value := by
  refine ⟨smdpChooseAction_legal state z allowed hNonempty, fun a ha => ?_⟩
  have hIsSome := smdpChooseFold_isSome state z allowed (List.finRange cfg.model.actionCount) none
    (Or.inr (let ⟨a0, ha0⟩ := hNonempty; ⟨a0, List.mem_finRange a0, ha0⟩))
  cases hFold : (List.finRange cfg.model.actionCount).foldl
      (fun acc c => (smdpChooseFoldStep state z allowed acc c).val) none with
  | none => rw [hFold] at hIsSome; exact Bool.noConfusion hIsSome
  | some res =>
    have hSpec := smdpChooseFold_spec state z allowed (List.finRange cfg.model.actionCount) none
      (fun _ hp => nomatch hp) res hFold
    have hChosen : smdpChooseAction state z allowed hNonempty = res.1.val := by
      unfold smdpChooseAction smdpChooseActionCosted
      simp only [CostedWith.bind_val]
      have hBestVal : (CostedWith.attach (CostedWith.foldl (smdpChooseFoldStep state z allowed)
          none (CostedWith.attach (@CostedWith.finRange SmdpSite _
            cfg.model.actionCount)).val.val)).val.val = some res := by
        rw [CostedWith.attach_val, CostedWith.foldl_val, CostedWith.attach_val,
          CostedWith.finRange_val, hFold]
      split
      · rename_i pair hEq; rw [hBestVal] at hEq; cases hEq; rw [CostedWith.pure_val]
      · rename_i hEq; rw [hBestVal] at hEq; contradiction
    have hKeyLe : ((state.actionValues.get a).evalCosted z).val.value.key ≤
        ((state.actionValues.get
          (smdpChooseAction state z allowed hNonempty)).evalCosted z).val.value.key := by
      rw [hChosen, ← hSpec.1]; exact hSpec.2.2 a (List.mem_finRange a) ha
    exact (numerical32_order _ _ ((state.actionValues.get a).evalCosted z).val.legal.1
      ((state.actionValues.get _).evalCosted z).val.legal.1).mpr hKeyLe

private def sliceToWords {d : Nat} (s : SmdpOptionSlice d) : List Binary32 :=
  s.rewardWeights.toList.map Bounded32.value ++ [s.rewardBias.value] ++
    s.gammaTauWeights.toList.map Bounded32.value ++ [s.gammaTauBias.value] ++
    s.outcomeDiag.toList.map Bounded32.value ++ s.outcomeBias.toList.map Bounded32.value ++
    s.trace.toList.map Bounded32.value ++ [s.biasTrace.value]
private theorem sliceToWords_spec {d : Nat} (s : SmdpOptionSlice d) :
    (smdpOptionSliceFormat d).encode s = (sliceToWords s).flatMap smdpBinary32Format.encode ∧
      (sliceToWords s).length = 5 * d + 3 ∧ ∀ w ∈ sliceToWords s, w.Finite := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [smdpOptionSliceFormat, smdpWeightFormat, smdpTraceFormat, Checkpoint.Format.map,
      Checkpoint.Format.pair, Checkpoint.Format.vector, smdpBounded32Format,
      Checkpoint.Format.filterMap, sliceToWords, List.flatMap_map, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  · simp only [sliceToWords, List.length_append, List.length_map, List.length_cons,
      List.length_nil, Vector.length_toList]; omega
  · intro w hw
    simp only [sliceToWords, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    rcases hw with (((((((⟨x, _, rfl⟩ | rfl) | ⟨x, _, rfl⟩) | rfl) | ⟨x, _, rfl⟩) |
      ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩) | rfl)
    · exact x.legal.1
    · exact s.rewardBias.legal.1
    · exact x.legal.1
    · exact s.gammaTauBias.legal.1
    · exact x.legal.1
    · exact x.legal.1
    · exact x.legal.1
    · exact s.biasTrace.legal.1
private def smdpOptionModelToWords {d actionCount : Nat}
    (m : SmdpOptionModel d actionCount) : List Binary32 :=
  [m.gamma.value] ++ m.slices.toList.flatMap sliceToWords ++
    [m.lastTraceCoeff.value, m.lastGammaTau.value]
private theorem flatMap_sliceToWords_length {d : Nat} (xs : List (SmdpOptionSlice d)) :
    (xs.flatMap sliceToWords).length = xs.length * (5 * d + 3) := by
  induction xs with
  | nil => simp only [List.flatMap_nil, List.length_nil, Nat.zero_mul]
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.length_append, (sliceToWords_spec hd).2.1, ih,
      List.length_cons, Nat.add_mul, Nat.one_mul]; omega
private theorem flatMap_sliceToWords_encode {d : Nat} (xs : List (SmdpOptionSlice d)) :
    xs.flatMap (smdpOptionSliceFormat d).encode =
      (xs.flatMap sliceToWords).flatMap smdpBinary32Format.encode := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.flatMap_append, (sliceToWords_spec hd).1, ih]
private theorem smdpOptionModelToWords_spec {d actionCount : Nat}
    (m : SmdpOptionModel d actionCount) :
    (smdpOptionModelFormat d actionCount).encode m =
        (smdpOptionModelToWords m).flatMap smdpBinary32Format.encode ∧
      (smdpOptionModelToWords m).length = smdpOptionModelWords d actionCount ∧
      ∀ w ∈ smdpOptionModelToWords m, w.Finite := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [smdpOptionModelFormat, smdpStrictDiscountFormat, smdpUnitProbFormat,
      smdpBounded32Format, Checkpoint.Format.filterMap, Checkpoint.Format.pair,
      Checkpoint.Format.vector, smdpOptionModelToWords, flatMap_sliceToWords_encode,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  · simp only [smdpOptionModelToWords, List.length_append, List.length_cons, List.length_nil,
      flatMap_sliceToWords_length, Vector.length_toList, smdpOptionModelWords]; omega
  · intro w hw
    simp only [smdpOptionModelToWords, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_flatMap] at hw
    rcases hw with ((rfl | ⟨sl, _, hsl⟩) | rfl | rfl)
    · exact m.gamma.legal.1
    · exact (sliceToWords_spec sl).2.2 w hsl
    · exact m.lastTraceCoeff.legal.1
    · exact m.lastGammaTau.legal.1
private theorem flatMap_b32_length (words : List Binary32) :
    (words.flatMap smdpBinary32Format.encode).length = 4 * words.length := by
  induction words with
  | nil => rfl
  | cons hd tl ih =>
    have h4 : (smdpBinary32Format.encode hd).length = 4 := Checkpoint.Codec.binary32Codec_length hd
    simp only [List.flatMap_cons, List.length_append, h4, ih, List.length_cons]; omega
private theorem envelope_invalidPayload_of_decode_none {α : Type} (spec : EnvelopeSpec)
    (fmt : Checkpoint.Format α) (payload : List UInt8)
    (hLen : payload.length ≤ spec.maxPayloadBytes) (hNone : fmt.decode payload = none) :
    let header := envelopeHeaderFormat.encode
      ⟨spec.version, spec.schemaTag, payload.length.toUInt32⟩
    decodeEnvelopeExact spec fmt (header ++ payload) = .error .invalidPayload := by
  let env : Envelope spec := ⟨payload, hLen⟩
  have hEnvBytes := (decodeEnvelopeBytes_ok_iff spec ((envelopeFormat spec).encode env ++ [])
    env []).mpr ((envelopeFormat_exact spec).lawful env [])
  have hEncEq : (envelopeFormat spec).encode env ++ [] =
      envelopeHeaderFormat.encode ⟨spec.version, spec.schemaTag, payload.length.toUInt32⟩ ++
        payload := by
    simp only [envelopeFormat, admittedEnvelopeHeaderFormat, Checkpoint.Format.filterMap,
      List.append_nil, env]
  rw [hEncEq] at hEnvBytes
  simp only [decodeEnvelopeExact, hEnvBytes, decodeEnvelopePayloadExact, env, hNone, bind,
    Except.bind, List.isEmpty_nil, ↓reduceIte]

theorem smdpOptionModel_refuses_nonfinite (d actionCount : Nat) (words : List Binary32)
    (hLen : words.length = smdpOptionModelWords d actionCount)
    (hBad : ∃ w ∈ words, ¬ w.Finite) :
    (∀ suffix : List UInt8,
      (smdpOptionModelFormat d actionCount).decode
        (words.flatMap smdpBinary32Format.encode ++ suffix) = none) ∧
    (∀ hFits : smdpOptionModelMaxBytes d actionCount < 2 ^ 32,
      let payload := words.flatMap smdpBinary32Format.encode
      let header := envelopeHeaderFormat.encode
        ⟨1, smdpOptionModelSchemaTag, payload.length.toUInt32⟩
      decodeEnvelopeExact (smdpOptionModelEnvelopeSpec d actionCount hFits)
        (smdpOptionModelFormat d actionCount) (header ++ payload) = .error .invalidPayload) := by
  have hRaw : ∀ suffix : List UInt8,
      (smdpOptionModelFormat d actionCount).decode
        (words.flatMap smdpBinary32Format.encode ++ suffix) = none := by
    intro suffix
    cases hDec : (smdpOptionModelFormat d actionCount).decode
        (words.flatMap smdpBinary32Format.encode ++ suffix) with
    | none => rfl
    | some found =>
      obtain ⟨m, rest⟩ := found
      have hBytes :=
        (smdpOptionModelFormat_boundedExact d actionCount).exact.canonical _ m rest hDec
      rw [(smdpOptionModelToWords_spec m).1] at hBytes
      have hL := Checkpoint.Format.decodeInto_lawful
        smdpBinary32Format_boundedExact.exact.lawful words suffix []
      have hR := Checkpoint.Format.decodeInto_lawful
        smdpBinary32Format_boundedExact.exact.lawful (smdpOptionModelToWords m) rest []
      rw [hLen, hBytes] at hL
      rw [(smdpOptionModelToWords_spec m).2.1] at hR
      rw [hL] at hR
      simp only [List.reverse_nil, List.nil_append, Option.some.injEq, Prod.mk.injEq] at hR
      obtain ⟨w, hwMem, hwNonFin⟩ := hBad
      exact False.elim (hwNonFin ((smdpOptionModelToWords_spec m).2.2 w (hR.1 ▸ hwMem)))
  refine ⟨hRaw, fun hFits => ?_⟩
  have hPayLen : (words.flatMap smdpBinary32Format.encode).length ≤
      (smdpOptionModelEnvelopeSpec d actionCount hFits).maxPayloadBytes := by
    rw [flatMap_b32_length, hLen]; exact Nat.le_refl _
  exact envelope_invalidPayload_of_decode_none (smdpOptionModelEnvelopeSpec d actionCount hFits)
    (smdpOptionModelFormat d actionCount) _ hPayLen (by simpa only [List.append_nil] using hRaw [])

theorem smdpOptionModel_refuses_outOfRange_discounts (d actionCount : Nat) :
    (∀ (raw : Binary32) (tail : List UInt8), ¬ strictDiscountRange.Contains raw →
      (smdpOptionModelFormat d actionCount).decode (binary32Codec.encode raw ++ tail) = none) ∧
    (∀ (gamma : StrictDiscount) (slices : Vector (SmdpOptionSlice d) actionCount)
        (tc : UnitProb) (gt : StrictDiscount) (suffix : List UInt8),
      gamma.value.less gt.value = true →
      let rawBody := smdpStrictDiscountFormat.encode gamma ++
        ((smdpOptionSliceFormat d).vector actionCount).encode slices ++
        smdpUnitProbFormat.encode tc ++ smdpStrictDiscountFormat.encode gt
      (smdpOptionModelFormat d actionCount).decode (rawBody ++ suffix) = none ∧
      (∀ hFits : smdpOptionModelMaxBytes d actionCount < 2 ^ 32,
        let header := envelopeHeaderFormat.encode
          ⟨1, smdpOptionModelSchemaTag, rawBody.length.toUInt32⟩
        decodeEnvelopeExact (smdpOptionModelEnvelopeSpec d actionCount hFits)
          (smdpOptionModelFormat d actionCount) (header ++ rawBody) = .error .invalidPayload)) := by
  refine ⟨fun raw tail hBad => ?_, fun gamma slices tc gt suffix hGt => ?_⟩
  · have hDec := binary32Codec.roundtrip raw tail
    have hAdm := (Bounded32.admit_refuses strictDiscountRange raw).mpr hBad
    simp only [smdpOptionModelFormat, smdpStrictDiscountFormat, smdpBounded32Format,
      smdpBinary32Format, Checkpoint.Format.filterMap, Checkpoint.Format.pair,
      Checkpoint.Codec.format, bind, Option.bind, hDec, hAdm]
  · let rawFmt := (smdpBounded32Format strictDiscountRange).pair
      (((smdpOptionSliceFormat d).vector actionCount).pair
        ((smdpBounded32Format Acorn.Poly.unitInterval).pair
          (smdpBounded32Format strictDiscountRange)))
    let hRawBe : rawFmt.BoundedExact := Checkpoint.Format.pair_boundedExact
      (smdpBounded32Format_boundedExact strictDiscountRange)
      (Checkpoint.Format.pair_boundedExact
        (Checkpoint.Format.vector_boundedExact (smdpOptionSliceFormat_boundedExact d) actionCount)
        (Checkpoint.Format.pair_boundedExact
          (smdpBounded32Format_boundedExact Acorn.Poly.unitInterval)
          (smdpBounded32Format_boundedExact strictDiscountRange)))
    have hEncRaw : smdpStrictDiscountFormat.encode gamma ++
        ((smdpOptionSliceFormat d).vector actionCount).encode slices ++
        smdpUnitProbFormat.encode tc ++ smdpStrictDiscountFormat.encode gt =
        rawFmt.encode (gamma, (slices, (tc, gt))) := by
      simp only [rawFmt, smdpStrictDiscountFormat, smdpUnitProbFormat,
        Checkpoint.Format.pair, List.append_assoc]
    have hRawNone : ∀ rest : List UInt8,
        (smdpOptionModelFormat d actionCount).decode
          (rawFmt.encode (gamma, (slices, (tc, gt))) ++ rest) = none := by
      intro rest
      have hRaw := hRawBe.exact.lawful (gamma, (slices, (tc, gt))) rest
      simp only [smdpOptionModelFormat, smdpStrictDiscountFormat, smdpUnitProbFormat,
        Checkpoint.Format.filterMap]
      rw [hRaw]; simp only [bind, Option.bind, hGt, Bool.true_eq_false, ↓reduceDIte]
    dsimp only; rw [hEncRaw]
    refine ⟨hRawNone suffix, fun hFits => ?_⟩
    have hLen : (rawFmt.encode (gamma, (slices, (tc, gt)))).length ≤
        (smdpOptionModelEnvelopeSpec d actionCount hFits).maxPayloadBytes :=
      Nat.le_trans (hRawBe.encodedBounded _)
        (Nat.le_of_eq (smdpOptionModelFormat_maxBytes d actionCount))
    exact envelope_invalidPayload_of_decode_none (smdpOptionModelEnvelopeSpec d actionCount hFits)
      (smdpOptionModelFormat d actionCount) _ hLen
      (by simpa only [List.append_nil] using hRawNone [])

theorem smdpOptionModelEnvelope_certified (d actionCount : Nat)
    (hFits : smdpOptionModelMaxBytes d actionCount < 2 ^ 32) :
    let spec := smdpOptionModelEnvelopeSpec d actionCount hFits
    (smdpOptionModelFormat d actionCount).Exact ∧
      (smdpOptionModelEnvelopeFormat d actionCount hFits).Exact ∧
      (∀ m : SmdpOptionModel d actionCount,
        decodeEnvelopeExact spec (smdpOptionModelFormat d actionCount)
          (encodeEnvelope spec (smdpOptionModelFormat d actionCount) m) = .ok m) ∧
      (∀ bytes m,
        decodeEnvelopeExact spec (smdpOptionModelFormat d actionCount) bytes = .ok m →
          bytes = encodeEnvelope spec (smdpOptionModelFormat d actionCount) m) := by
  let be := smdpOptionModelFormat_boundedExact d actionCount
  have hLe : be.bounds.maxBytes ≤
      (smdpOptionModelEnvelopeSpec d actionCount hFits).maxPayloadBytes :=
    Nat.le_of_eq (smdpOptionModelFormat_maxBytes d actionCount)
  exact ⟨be.exact, (smdpOptionModelEnvelopeFormat_boundedExact d actionCount hFits).exact,
    fun m => decodeEnvelopeExact_roundtrip _ be hLe m,
    fun bytes m h => decodeEnvelopeExact_canonical _ be hLe bytes m h⟩
theorem smdpPlannerStateFormat_certified (cfg : PlannerConfig) :
    (smdpPlannerStateFormat cfg).Exact ∧
      (∀ (state : SmdpPlannerState cfg) (suffix : List UInt8),
        (smdpPlannerStateFormat cfg).decode
          ((smdpPlannerStateFormat cfg).encode state ++ suffix) = some (state, suffix)) ∧
      (∀ (bytes : List UInt8) (state : SmdpPlannerState cfg) (rest : List UInt8),
        (smdpPlannerStateFormat cfg).decode bytes = some (state, rest) →
          bytes = (smdpPlannerStateFormat cfg).encode state ++ rest) ∧
      (∀ state : SmdpPlannerState cfg,
        ((smdpPlannerStateFormat cfg).encode state).length ≤ smdpPlannerMaxBytes cfg) :=
  let be := smdpPlannerStateFormat_boundedExact cfg
  ⟨be.exact, be.exact.lawful, be.exact.canonical, be.encodedBounded⟩
theorem smdpPlannerEnvelope_certified (cfg : PlannerConfig)
    (hFits : smdpPlannerMaxBytes cfg < 2 ^ 32) :
    let spec := smdpPlannerEnvelopeSpec cfg hFits
    (smdpPlannerEnvelopeFormat cfg hFits).Exact ∧
      (∀ state : SmdpPlannerState cfg,
        decodeEnvelopeExact spec (smdpPlannerStateFormat cfg)
          (encodeEnvelope spec (smdpPlannerStateFormat cfg) state) = .ok state) ∧
      (∀ bytes state,
        decodeEnvelopeExact spec (smdpPlannerStateFormat cfg) bytes = .ok state →
          bytes = encodeEnvelope spec (smdpPlannerStateFormat cfg) state) :=
  let be := smdpPlannerStateFormat_boundedExact cfg
  ⟨(smdpPlannerEnvelopeFormat_boundedExact cfg hFits).exact,
   fun s => decodeEnvelopeExact_roundtrip _ be (Nat.le_refl _) s,
   fun bs s h => decodeEnvelopeExact_canonical _ be (Nat.le_refl _) bs s h⟩
theorem smdpPlanner_refuses_badGamma_and_nonfinite (cfg : PlannerConfig) (raw : Binary32)
    (hBad : ¬ raw.Finite ∨ ¬ strictDiscountRange.Contains raw ∨ raw ≠ cfg.gamma.value)
    (tail : List UInt8) :
    (smdpPlannerStateFormat cfg).decode (binary32Codec.encode raw ++ tail) = none ∧
    (∀ (hFits : smdpPlannerMaxBytes cfg < 2 ^ 32),
      (binary32Codec.encode raw ++ tail).length ≤ smdpPlannerMaxBytes cfg →
      let payload := binary32Codec.encode raw ++ tail
      let header := envelopeHeaderFormat.encode
        ⟨1, smdpPlannerSchemaTag, payload.length.toUInt32⟩
      decodeEnvelopeExact (smdpPlannerEnvelopeSpec cfg hFits)
        (smdpPlannerStateFormat cfg) (header ++ payload) = .error .invalidPayload) := by
  have hRaw : (smdpPlannerStateFormat cfg).decode (binary32Codec.encode raw ++ tail) = none := by
    have hDec := binary32Codec.roundtrip raw tail
    simp only [smdpPlannerStateFormat, smdpModelsBundleFormat, exactGammaFormat,
      smdpStrictDiscountFormat, smdpBounded32Format, smdpBinary32Format, Checkpoint.Format.map,
      Checkpoint.Format.filterMap, Checkpoint.Format.pair, Checkpoint.Codec.format,
      bind, Option.bind, hDec]
    cases hAdm : Bounded32.admit strictDiscountRange raw with
    | none => rfl
    | some g =>
      have hEx := Bounded32.admit_exact strictDiscountRange raw g hAdm
      have hNe : g ≠ cfg.gamma := by
        intro hEq; subst hEq
        rcases hBad with hNF | hNC | hNV
        · exact hNF hEx.2.1
        · exact hNC hEx.2
        · exact hNV hEx.1.symm
      simp only [hNe, ↓reduceIte]
  exact ⟨hRaw, fun hFits hLen =>
    envelope_invalidPayload_of_decode_none (smdpPlannerEnvelopeSpec cfg hFits)
      (smdpPlannerStateFormat cfg) _ hLen hRaw⟩
@[expose] def resumeSmdpPlannerState {cfg : PlannerConfig} (state : SmdpPlannerState cfg) :
    SmdpPlannerState cfg :=
  match (smdpPlannerStateFormat cfg).decode ((smdpPlannerStateFormat cfg).encode state) with
  | some (restored, []) => restored
  | _ => SmdpPlannerState.initial cfg
theorem resumeSmdpPlannerState_roundtrip {cfg : PlannerConfig} (state : SmdpPlannerState cfg) :
    resumeSmdpPlannerState state = state := by
  have hRt := (smdpPlannerStateFormat_boundedExact cfg).exact.lawful state []
  rw [List.append_nil] at hRt; simp only [resumeSmdpPlannerState, hRt]
private def allBytes : List UInt8 := (List.range 256).map UInt8.ofNat
private theorem mem_allBytes (b : UInt8) : b ∈ allBytes :=
  List.mem_map.mpr ⟨b.toNat, List.mem_range.mpr b.toNat_lt, UInt8.ofNat_toNat⟩
private def byteListsOfLength : Nat → List (List UInt8)
  | 0 => [[]]
  | n + 1 => allBytes.flatMap fun b => (byteListsOfLength n).map fun rest => b :: rest
private theorem mem_byteListsOfLength : ∀ (xs : List UInt8), xs ∈ byteListsOfLength xs.length
  | [] => List.mem_cons_self
  | b :: rest => by
    simp only [List.length_cons, byteListsOfLength, List.mem_flatMap, List.mem_map]
    exact ⟨b, mem_allBytes b, rest, mem_byteListsOfLength rest, rfl⟩
private def byteListsUpTo : Nat → List (List UInt8)
  | 0 => byteListsOfLength 0
  | n + 1 => byteListsUpTo n ++ byteListsOfLength (n + 1)
private theorem mem_byteListsUpTo :
    ∀ (n : Nat) (xs : List UInt8), xs.length ≤ n → xs ∈ byteListsUpTo n
  | 0, xs, h => by
    cases xs with
    | nil => exact List.mem_cons_self
    | cons _ _ => simp only [List.length_cons] at h; omega
  | n + 1, xs, h => by
    unfold byteListsUpTo; rw [List.mem_append]
    by_cases hEq : xs.length = n + 1
    · right; rw [← hEq]; exact mem_byteListsOfLength xs
    · left; exact mem_byteListsUpTo n xs (by omega)
private def allSmdpPlannerStates (cfg : PlannerConfig) : List (SmdpPlannerState cfg) :=
  (byteListsUpTo (smdpPlannerMaxBytes cfg)).filterMap fun bs =>
    match (smdpPlannerStateFormat cfg).decode bs with
    | some (s, []) => some s
    | _ => none
theorem smdpPlannerState_finite_enumeration (cfg : PlannerConfig) :
    ∃ L : List (SmdpPlannerState cfg), ∀ s : SmdpPlannerState cfg, s ∈ L := by
  refine ⟨allSmdpPlannerStates cfg, fun state => List.mem_filterMap.mpr
    ⟨(smdpPlannerStateFormat cfg).encode state,
      mem_byteListsUpTo _ _ ((smdpPlannerStateFormat_boundedExact cfg).encodedBounded state), ?_⟩⟩
  have hDec := (smdpPlannerStateFormat_boundedExact cfg).exact.lawful state []
  rw [List.append_nil] at hDec; rw [hDec]

abbrev SmdpActionMask (cfg : PlannerConfig) : Type :=
  { mask : Vector Bool cfg.model.actionCount // ∃ a : Fin cfg.model.actionCount, mask[a] = true }
@[expose] def coupledSmdpPlannerAgentMasked (W : WorldInterface.World) (cfg : PlannerConfig)
    (optionPolicy : OptionPolicyFn cfg.model)
    (mkInput : SmdpPlannerState cfg → W.Obs × Rat → SmdpTransitionInput cfg.model)
    (mkMask : SmdpPlannerState cfg → W.Obs × Rat → SmdpActionMask cfg)
    (decodeAct : Fin cfg.model.actionCount → W.Act) : WorldInterface.Agent W.Obs W.Act where
  Memory := SmdpPlannerState cfg
  initial := SmdpPlannerState.initial cfg
  act state pair :=
    let inp := mkInput state pair; let res := smdpLearnAndPlan state optionPolicy inp
    let mask := mkMask state pair
    (decodeAct (smdpChooseAction res.1 inp.nextLatent mask.val mask.property), res.1)
@[expose] noncomputable def smdpLearnAndPlanActualWork {cfg : PlannerConfig}
    (κ : CostsOf SmdpSite) (s : SmdpPlannerState cfg) (optPol : OptionPolicyFn cfg.model)
    (i : SmdpTransitionInput cfg.model) : Nat :=
  Classical.choose ((smdpLearnAndPlanCosted s optPol i).single κ)
theorem smdpLearnAndPlanActualWork_le_bound {cfg : PlannerConfig} (κ : CostsOf SmdpSite)
    (s : SmdpPlannerState cfg) (optPol : OptionPolicyFn cfg.model)
    (i : SmdpTransitionInput cfg.model) :
    smdpLearnAndPlanActualWork κ s optPol i ≤ smdpLearnAndPlanWorkBound cfg κ :=
  smdpLearnAndPlanCosted_within s optPol i κ _
    (Classical.choose_spec ((smdpLearnAndPlanCosted s optPol i).single κ)).1
@[expose] noncomputable def smdpChooseActionActualWork {cfg : PlannerConfig}
    (κ : CostsOf SmdpSite) (s : SmdpPlannerState cfg) (z : LatentVec cfg.model.latentDim)
    (allowed : Vector Bool cfg.model.actionCount)
    (h : ∃ a : Fin cfg.model.actionCount, allowed[a] = true) : Nat :=
  Classical.choose ((smdpChooseActionCosted s z allowed h).single κ)
theorem smdpChooseActionActualWork_le_bound {cfg : PlannerConfig} (κ : CostsOf SmdpSite)
    (s : SmdpPlannerState cfg) (z : LatentVec cfg.model.latentDim)
    (allowed : Vector Bool cfg.model.actionCount)
    (h : ∃ a : Fin cfg.model.actionCount, allowed[a] = true) :
    smdpChooseActionActualWork κ s z allowed h ≤ smdpChooseActionWorkBound cfg κ :=
  smdpChooseActionCosted_within s z allowed h κ _
    (Classical.choose_spec ((smdpChooseActionCosted s z allowed h).single κ)).1
@[expose] noncomputable def coupledSmdpPlannerLearnerMasked (W : WorldInterface.World)
    (cfg : PlannerConfig) (optionPolicy : OptionPolicyFn cfg.model)
    (mkInput : SmdpPlannerState cfg → W.Obs × Rat → SmdpTransitionInput cfg.model)
    (mkMask : SmdpPlannerState cfg → W.Obs × Rat → SmdpActionMask cfg)
    (decodeAct : Fin cfg.model.actionCount → W.Act) : OneStream.Learner :=
  OneStream.learner W (coupledSmdpPlannerAgentMasked W cfg optionPolicy mkInput mkMask decodeAct)
    (fun s pair =>
      (smdpLearnAndPlan s optionPolicy (mkInput s pair)).2.updates.map toOneStreamUpdate)
    (fun s pair =>
      let inp := mkInput s pair; let res := smdpLearnAndPlan s optionPolicy inp
      let mask := mkMask s pair
      smdpLearnAndPlanActualWork (fun _ => 1) s optionPolicy inp +
        smdpChooseActionActualWork (fun _ => 1) res.1 inp.nextLatent mask.val mask.property)
    resumeSmdpPlannerState
@[expose] noncomputable def coupledSmdpPlannerLearner (W : WorldInterface.World)
    (cfg : PlannerConfig) (optionPolicy : OptionPolicyFn cfg.model)
    (mkInput : SmdpPlannerState cfg → W.Obs × Rat → SmdpTransitionInput cfg.model)
    (decodeAct : Fin cfg.model.actionCount → W.Act) : OneStream.Learner :=
  coupledSmdpPlannerLearnerMasked W cfg optionPolicy mkInput (fun _ _ => allActionsMask cfg)
    decodeAct
theorem coupledSmdpPlannerMasked_meets_oneStream (W : WorldInterface.World) (cfg : PlannerConfig)
    (optionPolicy : OptionPolicyFn cfg.model)
    (mkInput : SmdpPlannerState cfg → W.Obs × Rat → SmdpTransitionInput cfg.model)
    (mkMask : SmdpPlannerState cfg → W.Obs × Rat → SmdpActionMask cfg)
    (decodeAct : Fin cfg.model.actionCount → W.Act) :
    OneStream.oneStream.Meets
      (coupledSmdpPlannerLearnerMasked W cfg optionPolicy mkInput mkMask decodeAct) := by
  refine OneStream.learner_meets W
    (coupledSmdpPlannerAgentMasked W cfg optionPolicy mkInput mkMask decodeAct) _ _
    resumeSmdpPlannerState ?_ ?_ (smdpPlannerState_finite_enumeration cfg) ?_ ?_ ?_
    resumeSmdpPlannerState_roundtrip
  · intro m o d hMem; change SmdpPlannerState cfg at m; rw [smdpLearnAndPlan_updates] at hMem
    simp only [List.map_cons, List.map_replicate, toOneStreamUpdate, List.mem_cons,
      List.mem_replicate] at hMem
    rcases hMem with hEq | ⟨_, hEq⟩
    · exact OneStream.Update.learn.inj hEq
    · exact OneStream.Update.noConfusion hEq
  · refine ⟨max (smdpLearnAndPlanWorkBound cfg (fun _ => 1) +
        smdpChooseActionWorkBound cfg (fun _ => 1)) (cfg.planBudget + 1), fun m o => ?_⟩
    change SmdpPlannerState cfg at m
    have hL := smdpLearnAndPlanActualWork_le_bound (fun _ => 1) m optionPolicy (mkInput m o)
    have hC := smdpChooseActionActualWork_le_bound (fun _ => 1)
      (smdpLearnAndPlan m optionPolicy (mkInput m o)).1 (mkInput m o).nextLatent
      (mkMask m o).val (mkMask m o).property
    have hLen :
        ((smdpLearnAndPlan m optionPolicy (mkInput m o)).2.updates.map toOneStreamUpdate).length =
        cfg.planBudget + 1 := by
      rw [smdpLearnAndPlan_updates]
      simp only [List.length_map, List.length_cons, List.length_replicate]
    exact ⟨le_trans (Nat.add_le_add hL hC) (le_max_left _ _),
      le_trans (le_of_eq hLen) (le_max_right _ _)⟩
  · exact Or.inl fun m o => ⟨.stream 0, by
      change SmdpPlannerState cfg at m; rw [smdpLearnAndPlan_updates]; exact List.mem_cons_self⟩
  · exact Or.inl fun m o => by
      change SmdpPlannerState cfg at m; rw [smdpLearnAndPlan_updates]
      simp only [List.map_cons, List.map_replicate, toOneStreamUpdate, List.mem_cons,
        List.mem_replicate]
      exact Or.inr ⟨Nat.ne_of_gt cfg.planBudgetPos, trivial⟩
  · intro m o hMem; change SmdpPlannerState cfg at m; rw [smdpLearnAndPlan_updates] at hMem
    simp only [List.map_cons, List.map_replicate, toOneStreamUpdate, List.mem_cons,
      List.mem_replicate] at hMem
    rcases hMem with hEq | ⟨_, hEq⟩ <;> exact OneStream.Update.noConfusion hEq
theorem coupledSmdpPlanner_meets_oneStream (W : WorldInterface.World) (cfg : PlannerConfig)
    (optionPolicy : OptionPolicyFn cfg.model)
    (mkInput : SmdpPlannerState cfg → W.Obs × Rat → SmdpTransitionInput cfg.model)
    (decodeAct : Fin cfg.model.actionCount → W.Act) :
    OneStream.oneStream.Meets (coupledSmdpPlannerLearner W cfg optionPolicy mkInput decodeAct) :=
  coupledSmdpPlannerMasked_meets_oneStream W cfg optionPolicy mkInput
    (fun _ _ => allActionsMask cfg) decodeAct
theorem coupledSmdpPlannerMasked_answersAvailable (W : WorldInterface.World) (cfg : PlannerConfig)
    (optionPolicy : OptionPolicyFn cfg.model)
    (mkInput : SmdpPlannerState cfg → W.Obs × Rat → SmdpTransitionInput cfg.model)
    (mkMask : SmdpPlannerState cfg → W.Obs × Rat → SmdpActionMask cfg)
    (decodeAct : Fin cfg.model.actionCount → W.Act)
    (hAvail : ∀ s m a, (mkMask m (W.observe s, W.reward s)).val[a] = true →
      W.available s (decodeAct a)) :
    WorldInterface.answersAvailable.holds
      (coupledSmdpPlannerLearnerMasked W cfg optionPolicy mkInput mkMask decodeAct).toSystem :=
  fun _ _ s m _ => hAvail s m _ (smdpChooseAction_legal _ _ _ _)
theorem coupledSmdpPlannerMasked_meets_worldInterface (W : WorldInterface.World)
    (cfg : PlannerConfig) (optionPolicy : OptionPolicyFn cfg.model)
    (mkInput : SmdpPlannerState cfg → W.Obs × Rat → SmdpTransitionInput cfg.model)
    (mkMask : SmdpPlannerState cfg → W.Obs × Rat → SmdpActionMask cfg)
    (decodeAct : Fin cfg.model.actionCount → W.Act)
    (hFixed : ∀ s s' a, W.available s a ↔ W.available s' a)
    (hAvail : ∀ s m o a, (mkMask m o).val[a] = true → W.available s (decodeAct a)) :
    WorldInterface.worldInterface.Meets
      (coupledSmdpPlannerLearnerMasked W cfg optionPolicy mkInput mkMask decodeAct).toSystem :=
  WorldInterface.couple_meets W
    (coupledSmdpPlannerAgentMasked W cfg optionPolicy mkInput mkMask decodeAct)
    hFixed fun s m o => hAvail s m o _ (smdpChooseAction_legal _ _ _ _)
theorem smdpPlanner_plans_while_option_active {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) (input : SmdpTransitionInput cfg.model) (opt : Nat)
    (_hActive : state.track = .executing opt ∨ state.track = .following opt) :
    (smdpLearnAndPlan state optionPolicy input).2.backupsExecuted = cfg.planBudget ∧
      OneStream.Update.plan ∈
        ((smdpLearnAndPlan state optionPolicy input).2.updates.map toOneStreamUpdate) := by
  refine ⟨(smdpPlanner_plansEveryStep_exact state optionPolicy input).1, ?_⟩
  rw [smdpLearnAndPlan_updates]
  simp only [List.map_cons, List.map_replicate, toOneStreamUpdate, List.mem_cons,
    List.mem_replicate]
  exact Or.inr ⟨Nat.ne_of_gt cfg.planBudgetPos, trivial⟩
theorem smdpPlanBackupsWorkBound_linear (budget actionCount d : Nat) :
    smdpPlanBackupsWorkBound budget actionCount d (fun _ => 1) =
      budget * (11 * actionCount * d + 20 * actionCount + 34 * d + 52) + 2 := by
  simp only [smdpPlanBackupsWorkBound, smdpSingleBackupWork, smdpOptionBackupWork,
    smdpExpectedPredictWork, policySumWork, weightedScalarWork, expectedOutcomeVecWork,
    smdpSlicePredictWork, smdpPredictGammaTauWork, smdpBellmanTargetWork, transitionPredictWork,
    linearEvalWork, linearUpdateWork, affineWideWork, dotProductWideWork, Library.work,
    Library.control, Library.passes]; ring
theorem smdpOptionModelUpdateWork_exact (actionCount d : Nat) :
    smdpOptionModelUpdateWork actionCount d (fun _ => 1) =
      actionCount * (23 * d + 32) + 15 * d + 27 := by
  simp only [smdpOptionModelUpdateWork, smdpSlicePredictWork, smdpPredictGammaTauWork,
    smdpExpectedPredictWork, policySumWork, weightedScalarWork, expectedOutcomeVecWork,
    smdpSliceApplyTdWork, sliceVecScalarWork, updateSliceOutcomeWork, affineWideWork,
    dotProductWideWork, Library.work, Library.control, Library.passes]; ring
theorem smdpStep_work_linear_in_params (cfg : PlannerConfig) :
    smdpLearnAndPlanWorkBound cfg (fun _ => 1) + smdpChooseActionWorkBound cfg (fun _ => 1) ≤
      768 * smdpParamCount cfg + 3500 := by
  have hd := cfg.model.latentDimPos; have hA := cfg.model.actionCountPos
  have hB : cfg.planBudget ≤ 64 := cfg.planBudgetBound
  have hBd := Nat.mul_le_mul_right cfg.model.latentDim hB
  have hBA := Nat.mul_le_mul_right cfg.model.actionCount hB
  have hBAd := Nat.mul_le_mul_right (cfg.model.actionCount * cfg.model.latentDim) hB
  have hOA := Nat.le_mul_of_pos_right cfg.model.optionCount hA
  have hOAd := Nat.mul_le_mul_right cfg.model.latentDim hOA
  have hAd := Nat.le_mul_of_pos_left cfg.model.latentDim hA
  unfold smdpLearnAndPlanWorkBound smdpModelLearnWork smdpChooseActionWorkBound smdpParamCount
  rw [smdpPlanBackupsWorkBound_linear, smdpOptionModelUpdateWork_exact]
  simp only [transitionUpdateWork, transitionPredictWork, gvfPredictWork, gvfHeadUpdateWork,
    linearEvalWork, linearUpdateWork, affineWideWork, dotProductWideWork, Library.work,
    Library.control, Library.passes]
  ring_nf at hBd hBA hBAd hOA hOAd hAd ⊢; omega
theorem smdpChooseOption_work_linear_in_params (cfg : PlannerConfig) :
    smdpChooseOptionWorkBound cfg (fun _ => 1) ≤ 6 * smdpParamCount cfg + 12 := by
  have hd := cfg.model.latentDimPos; have hA := cfg.model.actionCountPos
  have hOA := Nat.le_mul_of_pos_right cfg.model.optionCount hA
  have hAd := Nat.le_mul_of_pos_left cfg.model.latentDim hA
  unfold smdpChooseOptionWorkBound smdpParamCount
  simp only [linearEvalWork, affineWideWork, dotProductWideWork, Library.work,
    Library.control, Library.passes]
  ring_nf at hOA hAd ⊢; omega
@[expose] def SmdpOptionPlannerCertified : Prop :=
  (∀ (g : StrictDiscount) (b : UnitProb) (gt : OptionDiscount g),
    let out := smdpGammaTauTarget g b gt
    out.value.Finite ∧ 0 ≤ numerical32 out.value ∧ numerical32 out.value ≤ numerical32 g.value ∧
      numerical32 g.value ≤ 1023 / 1024 ∧ numerical32 out.value < 1) ∧
  (∀ {d : Nat} {g : StrictDiscount} (p : SmdpOptionPrediction d g),
    p.reward.value.Finite ∧ p.gammaTau.value.Finite ∧ 0 ≤ numerical32 p.gammaTau.value ∧
      numerical32 p.gammaTau.value ≤ numerical32 g.value ∧ numerical32 p.gammaTau.value < 1 ∧
      ∀ i : Fin d, (p.discountedLatent.get i).value.Finite ∧
        |numerical32 (p.discountedLatent.get i).value| ≤ numerical32 p.gammaTau.value) ∧
  (∀ {d : Nat} (g : ℚ) (w : Fin d → ℚ) (b : ℚ) (bs : List (SmdpOutcomeBranch d)),
    smdpBellmanTargetRat w b (expectedOutcomeReward bs) (expectedOutcomeGammaTau g bs)
      (expectedOutcomeLatent g bs) = expectedOutcomeBellman g w b bs) ∧
  (∀ {d aCount : Nat} (m : SmdpOptionModel d aCount) (mode : OffPolicyTraceMode)
      (lam ss pi mu tp : UnitProb) (np : Vector UnitProb aCount) (pl nl : LatentVec d)
      (act : Fin aCount) (r : ModelReward),
    (numerical32 tp.value = 1 → ∀ a : Fin aCount,
      let u := (m.updateCosted mode lam ss pi mu tp np pl nl act r).val.slices.get a
      (∀ i : Fin d, u.trace.get i = zeroTrace) ∧ u.biasTrace = zeroTrace) ∧
    (numerical32 pi.value = 0 → ∀ a : Fin aCount, a ≠ act →
      let p := m.slices.get a
      let n := (m.updateCosted mode lam ss pi mu tp np pl nl act r).val.slices.get a
      n.rewardWeights = p.rewardWeights ∧ n.rewardBias = p.rewardBias ∧
        n.gammaTauWeights = p.gammaTauWeights ∧ n.gammaTauBias = p.gammaTauBias ∧
        n.outcomeDiag = p.outcomeDiag ∧ n.outcomeBias = p.outcomeBias)) ∧
  (∀ (d aCount : Nat) (hFits : smdpOptionModelMaxBytes d aCount < 2 ^ 32),
    let spec := smdpOptionModelEnvelopeSpec d aCount hFits
    (smdpOptionModelEnvelopeFormat d aCount hFits).Exact ∧
      (∀ m, decodeEnvelopeExact spec (smdpOptionModelFormat d aCount)
        (encodeEnvelope spec (smdpOptionModelFormat d aCount) m) = .ok m) ∧
      (∀ ws : List Binary32, ws.length = smdpOptionModelWords d aCount → (∃ w ∈ ws, ¬ w.Finite) →
        let pl := ws.flatMap smdpBinary32Format.encode
        let hdr := envelopeHeaderFormat.encode ⟨1, smdpOptionModelSchemaTag, pl.length.toUInt32⟩
        decodeEnvelopeExact spec (smdpOptionModelFormat d aCount) (hdr ++ pl) =
          .error .invalidPayload)) ∧
  (∀ (cfg : PlannerConfig) (hFits : smdpPlannerMaxBytes cfg < 2 ^ 32),
    let spec := smdpPlannerEnvelopeSpec cfg hFits
    (smdpPlannerEnvelopeFormat cfg hFits).Exact ∧
      (∀ s, decodeEnvelopeExact spec (smdpPlannerStateFormat cfg)
        (encodeEnvelope spec (smdpPlannerStateFormat cfg) s) = .ok s)) ∧
  (∀ (cfg : PlannerConfig) (s : SmdpPlannerState cfg) (optPol : OptionPolicyFn cfg.model)
      (inp : SmdpTransitionInput cfg.model),
    (smdpLearnAndPlan s optPol inp).2.backupsExecuted = cfg.planBudget ∧
      ¬ ((smdpLearnAndPlan s optPol inp).1.track.isExecuting = true ∧
        (smdpLearnAndPlan s optPol inp).1.track.isFollowing = true)) ∧
  (∀ (cfg : PlannerConfig) (s : SmdpPlannerState cfg) (optPol : OptionPolicyFn cfg.model)
      (z : LatentVec cfg.model.latentDim) (hOpt : 0 < cfg.model.optionCount),
    let opt : Fin cfg.model.optionCount :=
      ⟨s.totalBackups.toNat % cfg.model.optionCount, Nat.mod_lt _ hOpt⟩
    (smdpOptionBackupCosted s optPol z).val.1 =
      (smdpBellmanTargetCosted s.stateValue
        ((s.smdpOptions.get opt).expectedPredictCosted z (optPol opt z)).val).val) ∧
  (∀ (W : WorldInterface.World) (cfg : PlannerConfig) (optPol : OptionPolicyFn cfg.model)
      (mkIn : SmdpPlannerState cfg → W.Obs × Rat → SmdpTransitionInput cfg.model)
      (mkM : SmdpPlannerState cfg → W.Obs × Rat → SmdpActionMask cfg)
      (dec : Fin cfg.model.actionCount → W.Act),
    OneStream.oneStream.Meets (coupledSmdpPlannerLearnerMasked W cfg optPol mkIn mkM dec)) ∧
  (∀ cfg : PlannerConfig,
    smdpLearnAndPlanWorkBound cfg (fun _ => 1) + smdpChooseActionWorkBound cfg (fun _ => 1) ≤
      768 * smdpParamCount cfg + 3500)
theorem smdpOptionPlanner_certified : SmdpOptionPlannerCertified :=
  ⟨smdpGammaTauTarget_strict_contraction,
   fun p => let h := smdpOptionPrediction_finite_and_contractive p
     ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1,
       fun i => ⟨(h.2.2.2.2.2.2 i).1, (h.2.2.2.2.2.2 i).2.1⟩⟩,
   smdpBellmanTargetRat_eq_expected_linearValue,
   fun m mode lam ss pi mu tp np pl nl a r =>
     ⟨fun hT i =>
        smdpOption_terminal_cuts_all_action_traces m mode lam ss pi mu tp hT np pl nl a r i,
      fun hZ i hNe =>
        let h := smdpOption_zeroTarget_nontaken_noWeightUpdate
          m mode lam ss pi mu tp hZ np pl nl a r i hNe
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩⟩,
   fun d a hFits => let hE := smdpOptionModelEnvelope_certified d a hFits
     ⟨hE.2.1, hE.2.2.1, fun ws hL hB => (smdpOptionModel_refuses_nonfinite d a ws hL hB).2 hFits⟩,
   fun cfg hFits => let hE := smdpPlannerEnvelope_certified cfg hFits; ⟨hE.1, hE.2.1⟩,
   fun _ s optPol inp =>
     ⟨(smdpPlanner_plansEveryStep_exact s optPol inp).1,
       (smdpLearnAndPlan_track_legal s optPol inp).2.1⟩,
   fun _ s optPol z hOpt => (smdpOptionBackup_uses_optionPolicy_expectedPredict s optPol z hOpt).1,
   coupledSmdpPlannerMasked_meets_oneStream, smdpStep_work_linear_in_params⟩

end AcornVerif.V2.SmdpOptionPlanner
