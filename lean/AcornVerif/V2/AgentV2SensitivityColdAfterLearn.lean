module

public import AcornVerif.V2.AgentV2SensitivityColdPlan

@[expose] public section

namespace AcornVerif.V2.AgentV2SensitivityColdAfterLearn

open Acorn Acorn.Poly Acorn.Wire
open Acorn.V2.Agent Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.V2.RealSwiftTd AcornVerif.V2.AgentV2Sensitivity
open AcornVerif.V2.AgentV2SensitivityColdFloat AcornVerif.V2.AgentV2SensitivityColdCtrl
open AcornVerif.V2.AgentV2SensitivityColdPlan

private theorem q_pos (n : Nat) (h : Nat.ble 1 n = true) : (0 : ℚ) < (n : ℚ) :=
  Nat.cast_pos.mpr (Nat.le_of_ble_eq_true h)

private theorem q_div_nn (a b : Nat) : (0 : ℚ) ≤ (a : ℚ) / (b : ℚ) :=
  div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)

private theorem q_div_le_div (a b c d : Nat) (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true)
    (h : Nat.ble (a * d) (c * b) = true) : (a : ℚ) / (b : ℚ) ≤ (c : ℚ) / (d : ℚ) := by
  rw [div_le_div_iff₀ (q_pos b hb) (q_pos d hd), ← Nat.cast_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)

private theorem q_div_le_nat (a b c : Nat) (hb : Nat.ble 1 b = true)
    (h : Nat.ble a (c * b) = true) : (a : ℚ) / (b : ℚ) ≤ (c : ℚ) := by
  rw [div_le_iff₀ (q_pos b hb), ← Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)

private theorem q_nat_le_div (c a b : Nat) (hb : Nat.ble 1 b = true)
    (h : Nat.ble (c * b) a = true) : (c : ℚ) ≤ (a : ℚ) / (b : ℚ) := by
  rw [le_div_iff₀ (q_pos b hb), ← Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)

private theorem q_div_mul_div_le_nat (a b c d n : Nat)
    (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true)
    (h : Nat.ble (a * c) (n * (b * d)) = true) :
    (a : ℚ) / (b : ℚ) * ((c : ℚ) / (d : ℚ)) ≤ (n : ℚ) := by
  rw [div_mul_div_comm, div_le_iff₀ (mul_pos (q_pos b hb) (q_pos d hd)),
    ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)

private theorem q_nat_add_div_le_div (n a b c d : Nat)
    (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true)
    (h : Nat.ble ((n * b + a) * d) (c * b) = true) :
    (n : ℚ) + (a : ℚ) / (b : ℚ) ≤ (c : ℚ) / (d : ℚ) := by
  have hb0 := q_pos b hb
  rw [← mul_div_cancel_right₀ (n : ℚ) hb0.ne', ← add_div, div_le_div_iff₀ hb0 (q_pos d hd),
    ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)

private theorem q_abs_le_of_sub {x y c e : ℚ} (h : |x - y| ≤ e) (hy : |y| ≤ c) :
    |x| ≤ c + e := by
  have h1 := sub_le_iff_le_add.mp (le_trans (abs_sub_abs_le_abs_sub x y) h)
  rw [add_comm] at h1; exact h1.trans (add_le_add hy le_rfl)

private theorem q_delta_id (d t b g : ℚ) :
    d - (1 - (1 - g) * b) = (d - (t - b)) + (t - (1 + g * b)) := by
  have hL : d - (1 - (1 - g) * b) = (d + b) - (1 + g * b) := by
    rw [sub_mul, one_mul, sub_sub_eq_add_sub, ← add_sub_assoc, sub_sub, add_comm (g * b) 1]
  have hR : (d - (t - b)) + (t - (1 + g * b)) = (d + b) - (1 + g * b) := by
    rw [sub_sub_eq_add_sub, sub_add_sub_cancel]
  exact hL.trans hR.symm

private theorem q_div_add_div_le (a b c d e f : Nat)
    (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true) (hf : Nat.ble 1 f = true)
    (h : Nat.ble ((a * d + b * c) * f) (e * (b * d)) = true) :
    (a : ℚ) / (b : ℚ) + (c : ℚ) / (d : ℚ) ≤ (e : ℚ) / (f : ℚ) := by
  have hb0 := q_pos b hb
  have hd0 := q_pos d hd
  rw [div_add_div _ _ hb0.ne' hd0.ne', div_le_div_iff₀ (mul_pos hb0 hd0) (q_pos f hf),
    ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_mul,
    ← Nat.cast_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)

private theorem q_div_add_div_le_nat (a b c d n : Nat)
    (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true)
    (h : Nat.ble (a * d + b * c) (n * (b * d)) = true) :
    (a : ℚ) / (b : ℚ) + (c : ℚ) / (d : ℚ) ≤ (n : ℚ) := by
  have hb0 := q_pos b hb
  have hd0 := q_pos d hd
  rw [div_add_div _ _ hb0.ne' hd0.ne', div_le_iff₀ (mul_pos hb0 hd0),
    ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)

private theorem q_div_mul_div_le (a b c d e f : Nat)
    (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true) (hf : Nat.ble 1 f = true)
    (h : Nat.ble (a * c * f) (e * (b * d)) = true) :
    (a : ℚ) / (b : ℚ) * ((c : ℚ) / (d : ℚ)) ≤ (e : ℚ) / (f : ℚ) := by
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (q_pos b hb) (q_pos d hd)) (q_pos f hf),
    ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)

private theorem q_div_le_div_mul_div (a b c d e f : Nat)
    (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true) (hf : Nat.ble 1 f = true)
    (h : Nat.ble (a * (d * f)) (c * e * b) = true) :
    (a : ℚ) / (b : ℚ) ≤ (c : ℚ) / (d : ℚ) * ((e : ℚ) / (f : ℚ)) := by
  rw [div_mul_div_comm, div_le_div_iff₀ (q_pos b hb) (mul_pos (q_pos d hd) (q_pos f hf)),
    ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)

private theorem q_div_mul_div_add_div_le (a b c d e f g h : Nat)
    (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true) (hf : Nat.ble 1 f = true)
    (hh : Nat.ble 1 h = true)
    (hle : Nat.ble ((a * c * f + b * d * e) * h) (g * (b * d * f)) = true) :
    (a : ℚ) / (b : ℚ) * ((c : ℚ) / (d : ℚ)) + (e : ℚ) / (f : ℚ) ≤
      (g : ℚ) / (h : ℚ) := by
  have hb0 := q_pos b hb
  have hd0 := q_pos d hd
  have hf0 := q_pos f hf
  rw [div_mul_div_comm, div_add_div _ _ (mul_pos hb0 hd0).ne' hf0.ne',
    div_le_div_iff₀ (mul_pos (mul_pos hb0 hd0) hf0) (q_pos h hh),
    ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul,
    ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.le_of_ble_eq_true hle)

private theorem q_div_le_one_sub_div (a b c d : Nat)
    (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true)
    (h : Nat.ble (a * d + b * c) (b * d) = true) :
    (a : ℚ) / (b : ℚ) ≤ 1 - (c : ℚ) / (d : ℚ) := by
  exact le_sub_iff_add_le.mpr (q_div_add_div_le_nat a b c d 1 hb hd (by simpa only [Nat.one_mul]))

private theorem q_div_le_div_sub_div (a b c d e f : Nat)
    (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true) (hf : Nat.ble 1 f = true)
    (h : Nat.ble ((a * f + b * e) * d) (c * (b * f)) = true) :
    (a : ℚ) / (b : ℚ) ≤ (c : ℚ) / (d : ℚ) - (e : ℚ) / (f : ℚ) :=
  le_sub_iff_add_le.mpr (q_div_add_div_le a b e f c d hb hf hd h)

private theorem q_sgn_abs {s : ℚ} (hS : s = 1 ∨ s = -1) : |s| = 1 := by
  rcases hS with rfl | rfl
  · exact abs_one
  · rw [abs_neg, abs_one]

private theorem q_sgn_sq {s : ℚ} (hS : s = 1 ∨ s = -1) : s * s = 1 := by
  rcases hS with rfl | rfl
  · exact one_mul 1
  · rw [neg_mul_neg, one_mul]

private theorem q_abs_mul_sgn {s x : ℚ} (hS : s = 1 ∨ s = -1) : |s * x| = |x| := by
  rw [abs_mul, q_sgn_abs hS, one_mul]

private theorem q_abs_sub_sgn {s x y e : ℚ} (hS : s = 1 ∨ s = -1) (h : |x - y| ≤ e) :
    |s * x - s * y| ≤ e := by
  rw [← mul_sub, q_abs_mul_sgn hS]; exact h

private theorem q_abs_of_nonneg_sgn {s x hi : ℚ} (hS : s = 1 ∨ s = -1)
    (h1 : 0 ≤ s * x) (h2 : s * x ≤ hi) : |x| ≤ hi := by
  rw [← q_abs_mul_sgn hS, abs_of_nonneg h1]; exact h2

private theorem q_lower_of_abs {x y e : ℚ} (h : |x - y| ≤ e) : y - e ≤ x :=
  sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp (abs_le.mp h).1)

private theorem q_upper_of_abs {x y e : ℚ} (h : |x - y| ≤ e) : x ≤ y + e := by
  have h1 := sub_le_iff_le_add.mp (abs_le.mp h).2
  rwa [add_comm] at h1

private theorem q_step_bounds_dir {sgn w' w a e t hi0 hi1 loB dtLo dtZ : ℚ}
    (hSgn : sgn = 1 ∨ sgn = -1)
    (hUpd : |w' - (w + a * e * t)| ≤ 1 / 2097152)
    (hA1 : (9 / 1024 : ℚ) ≤ a) (hA2 : a ≤ 11 / 1024)
    (hW0 : loB ≤ sgn * w ∨ w = 0) (hWHi : sgn * w ≤ hi0) (hStep : hi0 + 1 / 8 ≤ hi1)
    (hDTLo : dtLo ≤ (sgn * e) * t) (hDTLoNN : 0 ≤ dtLo)
    (hDTLoGe : (1 / 2097152 : ℚ) ≤ (9 / 1024) * dtLo)
    (hDTHi : (sgn * e) * t ≤ 51 / 8)
    (hZeroCase : w = 0 → dtZ ≤ (sgn * e) * t) (hDTZNN : 0 ≤ dtZ)
    (hZeroB : loB ≤ (9 / 1024) * dtZ - 1 / 2097152) :
    loB ≤ sgn * w' ∧ sgn * w' ≤ hi1 := by
  have hU := q_abs_sub_sgn hSgn hUpd
  have hMulEq : sgn * (a * e * t) = a * ((sgn * e) * t) := by
    rw [mul_assoc a e t, mul_left_comm sgn a, ← mul_assoc sgn e t]
  rw [mul_add, hMulEq] at hU
  have hANN : 0 ≤ a := (q_div_nn 9 1024).trans hA1
  have hDTNN : 0 ≤ (sgn * e) * t := hDTLoNN.trans hDTLo
  refine ⟨?_, ?_⟩
  · rcases hW0 with hGe | hZ
    · have hP : (1 / 2097152 : ℚ) ≤ a * ((sgn * e) * t) :=
        hDTLoGe.trans (mul_le_mul hA1 hDTLo hDTLoNN hANN)
      have hSub : 0 ≤ a * ((sgn * e) * t) - 1 / 2097152 := sub_nonneg.mpr hP
      have h1 : sgn * w ≤ sgn * w + a * ((sgn * e) * t) - 1 / 2097152 := by
        rw [add_sub_assoc]; exact le_add_of_nonneg_right hSub
      exact (hGe.trans h1).trans (q_lower_of_abs hU)
    · have hZ' := hZeroCase hZ
      rw [hZ, mul_zero, zero_add] at hU
      have hP : (9 / 1024 : ℚ) * dtZ ≤ a * ((sgn * e) * t) :=
        mul_le_mul hA1 hZ' hDTZNN hANN
      exact (hZeroB.trans (sub_le_sub_right hP _)).trans (q_lower_of_abs hU)
  · have hP : a * ((sgn * e) * t) ≤ (11 / 1024) * (51 / 8) :=
      mul_le_mul hA2 hDTHi hDTNN (q_div_nn 11 1024)
    have hInc : a * ((sgn * e) * t) + 1 / 2097152 ≤ 1 / 8 :=
      (add_le_add hP le_rfl).trans
        (q_div_mul_div_add_div_le 11 1024 51 8 1 2097152 1 8 rfl rfl rfl rfl rfl)
    have h1 := q_upper_of_abs hU
    rw [add_assoc] at h1
    exact h1.trans ((add_le_add hWHi hInc).trans hStep)

private theorem q_t3_add_54 (tHi0 : ℚ) (hT : tHi0 ≤ 3) :
    (7 / 8 : ℚ) * tHi0 + 5 / 4 ≤ 4 := by
  have h1 : (7 / 8 : ℚ) * tHi0 ≤ 21 / 8 := by
    have h := mul_le_mul_of_nonneg_left hT (q_div_nn 7 8)
    exact h.trans (by
      rw [div_mul_eq_mul_div]
      change ((7 : Nat) : ℚ) * ((3 : Nat) : ℚ) / ((8 : Nat) : ℚ) ≤ _
      rw [← Nat.cast_mul]; exact le_rfl)
  exact (add_le_add h1 le_rfl).trans (q_div_add_div_le_nat 21 8 5 4 4 rfl rfl rfl)

private theorem q_32_t54 (tHi0 : ℚ) (hT : tHi0 ≤ 3) :
    (3 / 2 : ℚ) * (tHi0 + 5 / 4) ≤ 51 / 8 := by
  have h1 : tHi0 + 5 / 4 ≤ 17 / 4 := by
    have h := add_le_add hT (le_rfl : (5 / 4 : ℚ) ≤ 5 / 4)
    have h3 : (3 : ℚ) = (12 : Nat) / (4 : Nat) := by
      exact (eq_div_iff (q_pos 4 rfl).ne').mpr (by
        change ((3 : Nat) : ℚ) * ((4 : Nat) : ℚ) = ((12 : Nat) : ℚ)
        rw [← Nat.cast_mul])
    rw [h3] at h
    exact h.trans (q_div_add_div_le 12 4 5 4 17 4 rfl rfl rfl rfl)
  exact (mul_le_mul_of_nonneg_left h1 (q_div_nn 3 2)).trans
    (q_div_mul_div_le 3 2 17 4 51 8 rfl rfl rfl rfl)

theorem smdpOptionSlice_predictWithJac_zero_reward_num
    (sl : SmdpOptionSlice 16) (gamma : StrictDiscount) :
    numerical32 (sl.predictWithJacCosted gamma
      (Vector.replicate 16 zeroLatent)).val.pred.reward.value =
      numerical32 sl.rewardBias.value := by
  rw [SmdpOptionSlice.predictWithJacCosted_pred_eq]
  exact smdpOptionSlice_predict_zero_reward_num sl gamma
theorem smdpOptionSlice_predictWithJac_zero_outcome_num
    (sl : SmdpOptionSlice 16) (gamma : StrictDiscount)
    (hBias0 : ∀ j : Fin 16, numerical32 (sl.outcomeBias.get j).value = 0) (j : Fin 16) :
    numerical32 ((sl.predictWithJacCosted gamma
      (Vector.replicate 16 zeroLatent)).val.pred.discountedLatent.get j).value = 0 := by
  rw [SmdpOptionSlice.predictWithJacCosted_pred_eq]
  exact smdpOptionSlice_predict_zero_outcome_num sl gamma hBias0 j
theorem runSmdpBackups4_eq {cfg : PlannerConfig}
    (st : SmdpPlannerState cfg)
    (optPol : OptionPolicyFn cfg.model)
    (h0 : 0 < st.queries.populatedCount)
    (h1 : 0 < (smdpDynaBackupStep st optPol).queries.populatedCount)
    (h2 : 0 < (smdpDynaBackupStep (smdpDynaBackupStep st optPol) optPol).queries.populatedCount)
    (h3 : 0 < (smdpDynaBackupStep (smdpDynaBackupStep (smdpDynaBackupStep st optPol) optPol)
      optPol).queries.populatedCount) :
    (runSmdpBackups 4 st optPol).1 =
      smdpDynaBackupStep (smdpDynaBackupStep (smdpDynaBackupStep (smdpDynaBackupStep st optPol)
        optPol) optPol) optPol := by
  unfold runSmdpBackups runSmdpBackupsCosted
  simp only [CostedWith.bind_val, CostedWith.range_val, CostedWith.foldl_val]
  change (([0, 1, 2, 3].foldl _ (st, 0)).1) = _
  simp only [List.foldl_cons, List.foldl_nil, CostedWith.dite_val, CostedWith.bind_val,
    CostedWith.pure_val]
  rw [dite_eq_left h0]
  dsimp only [smdpDynaBackupStep] at h1 h2 h3 ⊢
  rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left h3]

theorem smdpLearnAndPlan_fst_eq {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) (input : SmdpTransitionInput cfg.model) :
    (smdpLearnAndPlan state optionPolicy input).1 =
      (runSmdpBackups cfg.planBudget (AcornVerif.V2.SmdpOptionPlanner.afterSmdpLearn state input)
        optionPolicy).1 := by
  simp only [smdpLearnAndPlan, smdpLearnAndPlanCosted,
    AcornVerif.V2.SmdpOptionPlanner.afterSmdpLearn, runSmdpBackups, CostedWith.bind_val,
    CostedWith.op_val, CostedWith.mapSite_val]
theorem v2OptionTargetProbs_maskOnly0_all_one (w : WireInterface) (opt : Fin 4) :
    (v2OptionTargetProbs (AgentConfig.forWire w) maskOnly0
      ⟨0, w.iface.maxActions.positive⟩).get opt = oneUnit := by
  unfold v2OptionTargetProbs
  have hLt : opt.val < (AgentConfig.forWire w).optionCount := opt.isLt
  change (Vector.ofFn (fun o : Fin (AgentConfig.forWire w).optionCount =>
    if 0 = (v2OptionTargetAction (AgentConfig.forWire w) maskOnly0 o).val then oneUnit
    else zeroUnit))[opt.val]'hLt = oneUnit
  rw [Vector.getElem_ofFn, v2OptionTargetAction_maskOnly0]; rfl

private theorem coldStart_afterLearn_smdpOpt (w : WireInterface) (sgn : ℚ)
    (hSgn : sgn = 1 ∨ sgn = -1) (rHi0 tHi0 rHi1 tHi1 : ℚ)
    (hrHi0 : rHi0 ≤ 1 / 8) (htHi0 : tHi0 ≤ 3)
    (hStepR : rHi0 + 1 / 8 ≤ rHi1) (hStepT : (7 / 8) * tHi0 + 5 / 4 ≤ tHi1)
    (p : SmdpPlannerState (AgentConfig.forWire w).plannerConfig)
    (inp : SmdpTransitionInput (AgentConfig.forWire w).modelConfig)
    (hOptR : ∀ opt : Fin 4,
      0 ≤ sgn * numerical32 ((p.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).rewardBias.value ∧
      sgn * numerical32 ((p.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).rewardBias.value ≤ rHi0 ∧
      0 ≤ numerical32 ((p.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).biasTrace.value ∧
      numerical32 ((p.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).biasTrace.value ≤ tHi0)
    (hOpt0 : ∀ opt : Fin 4,
      (1 / 128 : ℚ) ≤ sgn * numerical32
        ((p.smdpOptions.get opt).slices.get ⟨0, w.iface.maxActions.positive⟩).rewardBias.value ∨
      numerical32 ((p.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).rewardBias.value = 0)
    (hOptOutBias0 : ∀ opt : Fin 4, ∀ j : Fin 16,
      numerical32 (((p.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).outcomeBias.get j).value = 0)
    (hRew : numerical32 inp.reward.value = sgn)
    (hOptNP : ∀ opt : Fin 4,
      (inp.optionNextPolicies.get opt).get ⟨0, w.iface.maxActions.positive⟩ = oneUnit ∧
      ∀ a : Fin w.iface.maxActions.word.toNat, a.val ≠ 0 →
        (inp.optionNextPolicies.get opt).get a = zeroUnit)
    (learned : SmdpPlannerState (AgentConfig.forWire w).plannerConfig)
    (hGetOpt : ∀ opt : Fin 4, learned.smdpOptions.get opt =
      ((p.smdpOptions.get opt).updateCosted .retrace defaultPlannerLambda defaultPlannerStepSize
        oneUnit oneUnit defaultOptionTermProb (inp.optionNextPolicies.get opt)
        (Vector.replicate 16 zeroLatent) (Vector.replicate 16 zeroLatent)
        ⟨0, w.iface.maxActions.positive⟩ inp.reward).val) :
    (∀ opt : Fin 4,
      (1 / 128 : ℚ) ≤ sgn * numerical32 ((learned.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).rewardBias.value ∧
      sgn * numerical32 ((learned.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).rewardBias.value ≤ rHi1 ∧
      0 ≤ numerical32 ((learned.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).biasTrace.value ∧
      numerical32 ((learned.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).biasTrace.value ≤ tHi1) ∧
    (∀ opt : Fin 4, ∀ j : Fin 16,
      numerical32 (((learned.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).outcomeBias.get j).value = 0) := by
  have hAB := defaultPlannerStepSize_bounds
  have hGB := defaultPlannerGamma_bounds
  have hGNN : 0 ≤ numerical32 defaultPlannerGamma.value := (q_div_nn 62 64).trans hGB.1
  have hRewAbs : |numerical32 inp.reward.value| ≤ 1 := by
    rw [hRew, q_sgn_abs hSgn]
  have hOptNew : ∀ opt : Fin 4,
      (1 / 128 : ℚ) ≤ sgn * numerical32 ((learned.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).rewardBias.value ∧
      sgn * numerical32 ((learned.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).rewardBias.value ≤ rHi1 ∧
      0 ≤ numerical32 ((learned.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).biasTrace.value ∧
      numerical32 ((learned.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).biasTrace.value ≤ tHi1 := by
    intro opt
    rw [hGetOpt opt]; unfold SmdpOptionModel.updateCosted
    simp only [CostedWith.bind_val, CostedWith.mapVector_val, CostedWith.ofFn_val,
      CostedWith.mapFinIdx_val, CostedWith.op_val]
    set om := p.smdpOptions.get opt
    set sl := om.slices.get ⟨0, w.iface.maxActions.positive⟩
    have hGam : om.gamma = defaultPlannerGamma := p.optionsGammaAligned opt
    have hPos : 0 < (AgentConfig.forWire w).plannerConfig.model.actionCount :=
      w.iface.maxActions.positive
    have hSlGet : ∀ (f : (idx : Nat) →
        SmdpOptionSlice (AgentConfig.forWire w).plannerConfig.model.latentDim →
        idx < (AgentConfig.forWire w).plannerConfig.model.actionCount →
        SmdpOptionSlice (AgentConfig.forWire w).plannerConfig.model.latentDim),
        (om.slices.mapFinIdx f).get ⟨0, hPos⟩ = f 0 sl hPos := fun f =>
      Vector.getElem_mapFinIdx hPos
    have hRTCR : offPolicyTraceWeight .retrace defaultPlannerLambda oneUnit oneUnit =
        defaultPlannerLambda := by decide
    rw [hSlGet, hRTCR]; simp only [beq_self_eq_true]
    unfold SmdpOptionSlice.applyTdCosted activateSliceTracesCosted
      updateSliceScalarHeadCosted storeSliceTracesCosted
    simp only [CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val, CostedWith.pure_val]
    have hGamR : smdpRewardTarget64 om.gamma = smdpRewardTarget64 defaultPlannerGamma :=
      congrArg smdpRewardTarget64 hGam
    have hGamS : storeTraceAfterTermination om.gamma =
        storeTraceAfterTermination defaultPlannerGamma :=
      congrArg storeTraceAfterTermination hGam
    rw [hGamR, hGamS]
    have hOptRSl : (0 : ℚ) ≤ sgn * numerical32 sl.rewardBias.value ∧
        sgn * numerical32 sl.rewardBias.value ≤ rHi0 ∧
        0 ≤ numerical32 sl.biasTrace.value ∧ numerical32 sl.biasTrace.value ≤ tHi0 := hOptR opt
    have hOpt0Sl : (1 / 128 : ℚ) ≤ sgn * numerical32 sl.rewardBias.value ∨
        numerical32 sl.rewardBias.value = 0 := hOpt0 opt
    have hPredPrevN : numerical32 ((sl.predictWithJacCosted om.gamma
        (Vector.replicate 16 zeroLatent)).val.pred.reward.value) =
        numerical32 sl.rewardBias.value :=
      smdpOptionSlice_predictWithJac_zero_reward_num sl om.gamma
    have hPredNextN : numerical32 ((om.expectedPredictCosted (Vector.replicate 16 zeroLatent)
        (inp.optionNextPolicies.get opt)).val.reward.value) = numerical32 sl.rewardBias.value :=
      expectedPredict_maskOnly0_reward w.iface.maxActions.positive om _
        (hOptNP opt).1 (hOptNP opt).2
    have hOldAbs : |numerical32 sl.rewardBias.value| ≤ 1 / 8 :=
      (q_abs_of_nonneg_sgn hSgn hOptRSl.1 hOptRSl.2.1).trans hrHi0
    have hTgt64 := smdpRewardTarget64_approx inp.reward
      ((om.expectedPredictCosted (Vector.replicate 16 zeroLatent)
        (inp.optionNextPolicies.get opt)).val.reward) hRewAbs
      (by rw [hPredNextN]; exact hOldAbs.trans (q_div_le_nat 1 8 1 rfl rfl))
    set tgt64 := smdpRewardTarget64 defaultPlannerGamma defaultOptionTermProb inp.reward
      ((om.expectedPredictCosted (Vector.replicate 16 zeroLatent)
        (inp.optionNextPolicies.get opt)).val.reward)
    have hTgt64' : tgt64.Finite ∧ |numerical64 tgt64 - (numerical32 inp.reward.value +
        numerical32 defaultPlannerGamma.value * (3 / 4) * numerical32 sl.rewardBias.value)| ≤
        1 / 1048576 := by simpa only [hPredNextN] using hTgt64
    have hG34Le : numerical32 defaultPlannerGamma.value * (3 / 4) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hGB.2 (q_div_nn 3 4)).trans
        (q_div_mul_div_le_nat 127 128 3 4 1 rfl rfl rfl)
    have hTgtAbs : |numerical64 tgt64| ≤ 2 := by
      have hP : |numerical32 defaultPlannerGamma.value * (3 / 4) *
          numerical32 sl.rewardBias.value| ≤ 1 / 8 := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ numerical32 defaultPlannerGamma.value * (3 / 4) from
          mul_nonneg hGNN (q_div_nn 3 4))]
        simpa only [one_mul] using mul_le_mul hG34Le hOldAbs (abs_nonneg _) zero_le_one
      have hSum : |numerical32 inp.reward.value +
          numerical32 defaultPlannerGamma.value * (3 / 4) * numerical32 sl.rewardBias.value| ≤
          1 + 1 / 8 := (abs_add_le _ _).trans (add_le_add hRewAbs hP)
      have hB := q_abs_le_of_sub hTgt64'.2 hSum
      rw [add_assoc] at hB
      exact hB.trans ((add_le_add le_rfl (q_div_add_div_le_nat 1 8 1 1048576 1 rfl rfl rfl)).trans
        (by
          change ((1 : Nat) : ℚ) + ((1 : Nat) : ℚ) ≤ ((2 : Nat) : ℚ)
          rw [← Nat.cast_add]))
    set predRew := (sl.predictWithJacCosted om.gamma
      (Vector.replicate 16 zeroLatent)).val.pred.reward
    set delta64 := tgt64.sub (Conversion.widen predRew.value)
    have hDelta := b64_sub_err_8 tgt64 (Conversion.widen predRew.value)
      hTgt64'.1 (Conversion.widen_finite _ predRew.legal.1)
      (hTgtAbs.trans (Nat.cast_le.mpr (Nat.le_of_ble_eq_true rfl)))
      (by
        rw [numerical_widen_exact _ predRew.legal.1, hPredPrevN]
        exact hOldAbs.trans (q_div_le_nat 1 8 8 rfl rfl))
    have hD2 : |numerical64 delta64 - (numerical64 tgt64 - numerical32 sl.rewardBias.value)| ≤
        1 / 68719476736 := by
      simpa only [numerical_widen_exact _ predRew.legal.1, hPredPrevN] using hDelta.2
    have hSgnDelta : |sgn * numerical64 delta64 -
        (1 - (1 - numerical32 defaultPlannerGamma.value * (3 / 4)) *
          (sgn * numerical32 sl.rewardBias.value))| ≤ 1 / 1048576 + 1 / 68719476736 := by
      have h1 := q_abs_sub_sgn hSgn hD2
      have h2 := q_abs_sub_sgn hSgn hTgt64'.2
      rw [mul_sub] at h1
      rw [hRew, mul_add, q_sgn_sq hSgn, mul_left_comm sgn] at h2
      rw [q_delta_id _ (sgn * numerical64 tgt64), add_comm (1 / 1048576 : ℚ)]
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have hErrSmall : (1 / 1048576 : ℚ) + 1 / 68719476736 ≤ 1 / 512 :=
      q_div_add_div_le 1 1048576 1 68719476736 1 512 rfl rfl rfl rfl
    have hDeltaSgn : (1 / 2 : ℚ) ≤ sgn * numerical64 delta64 ∧
        sgn * numerical64 delta64 ≤ 3 / 2 := by
      have hK0 : 0 ≤ 1 - numerical32 defaultPlannerGamma.value * (3 / 4) := sub_nonneg.mpr hG34Le
      have hK1 : 1 - numerical32 defaultPlannerGamma.value * (3 / 4) ≤ 1 / 2 := by
        have hG34Lo : (1 / 2 : ℚ) ≤ numerical32 defaultPlannerGamma.value * (3 / 4) :=
          (q_div_le_div_mul_div 1 2 62 64 3 4 rfl rfl rfl rfl).trans
            (mul_le_mul_of_nonneg_right hGB.1 (q_div_nn 3 4))
        exact sub_le_iff_le_add.mpr (by
          have h := add_le_add (le_rfl : (1 / 2 : ℚ) ≤ 1 / 2) hG34Lo
          have h12 : (1 : ℚ) ≤ (1 / 2 : ℚ) + 1 / 2 := by
            rw [add_halves]
          exact h12.trans h)
      have hSub0 : 0 ≤ (1 - numerical32 defaultPlannerGamma.value * (3 / 4)) *
          (sgn * numerical32 sl.rewardBias.value) := mul_nonneg hK0 hOptRSl.1
      have hSub1 : (1 - numerical32 defaultPlannerGamma.value * (3 / 4)) *
          (sgn * numerical32 sl.rewardBias.value) ≤ 1 / 16 :=
        (mul_le_mul hK1 (hOptRSl.2.1.trans hrHi0) hOptRSl.1 (q_div_nn 1 2)).trans
          (q_div_mul_div_le 1 2 1 8 1 16 rfl rfl rfl rfl)
      refine ⟨?_, ?_⟩
      · have h1 := q_lower_of_abs (hSgnDelta.trans hErrSmall)
        have hLo : (1 / 2 : ℚ) ≤ 1 - 1 / 16 - 1 / 512 := by
          rw [sub_sub]
          have h16 : (1 / 16 : ℚ) + 1 / 512 ≤ 1 / 2 :=
            q_div_add_div_le 1 16 1 512 1 2 rfl rfl rfl rfl
          exact (q_div_le_one_sub_div 1 2 1 2 rfl rfl rfl).trans (sub_le_sub_left h16 1)
        exact (hLo.trans (sub_le_sub_right (sub_le_sub_left hSub1 1) _)).trans h1
      · have h1 := q_upper_of_abs (hSgnDelta.trans hErrSmall)
        have hHi : (1 : ℚ) - 0 + 1 / 512 ≤ 3 / 2 := by
          rw [sub_zero]; exact q_nat_add_div_le_div 1 1 512 3 2 rfl rfl rfl
        exact h1.trans ((add_le_add (sub_le_sub_left hSub0 1) le_rfl).trans hHi)
    have hDeltaAbs : |numerical64 delta64| ≤ 4 :=
      (q_abs_of_nonneg_sgn hSgn ((q_div_nn 1 2).trans hDeltaSgn.1) hDeltaSgn.2).trans
        (q_div_le_nat 3 2 4 rfl rfl)
    set actTr := activateBiasTrace defaultPlannerLambda sl.biasTrace true
    have hActB := activateBiasTrace_default_bounds sl.biasTrace tHi0 htHi0
      hOptRSl.2.2.1 hOptRSl.2.2.2
    have hActB1 : (1 - 1 / 1024 : ℚ) ≤ numerical32 actTr.value := hActB.1
    have hActB2 : numerical32 actTr.value ≤ (7 / 8) * tHi0 + 5 / 4 := hActB.2
    have hActPos : (0 : ℚ) < numerical32 actTr.value :=
      lt_of_lt_of_le (sub_pos.mpr (lt_of_le_of_lt (q_div_le_div 1 1024 1 2 rfl rfl rfl)
        (by rw [div_lt_one (q_pos 2 rfl)]; exact Nat.cast_lt.mpr (by decide)))) hActB1
    have hActNz : actTr.value.magnitudeEq 0 = false :=
      magnitudeEq_zero_false_of_pos _ actTr.legal.1 hActPos
    have hSafeEq : safeUpdateWeight64 defaultPlannerStepSize delta64 sl.rewardBias actTr =
        updateWeight64 defaultPlannerStepSize delta64 sl.rewardBias actTr.value := by
      unfold safeUpdateWeight64; rw [hActNz]; rfl
    have hUpd := updateWeight64_approx delta64 sl.rewardBias actTr.value hDelta.1 hDeltaAbs
      (hOldAbs.trans (q_div_le_nat 1 8 2 rfl rfl)) actTr.legal.1 hActPos.le
      (hActB2.trans (q_t3_add_54 tHi0 htHi0))
    have hStoredB := storeTrace_default_bounds actTr ((7 / 8) * tHi0 + 5 / 4)
      (q_t3_add_54 tHi0 htHi0) hActPos.le hActB2
    have hActLo : (1 / 2 : ℚ) ≤ numerical32 actTr.value :=
      (q_div_le_one_sub_div 1 2 1 1024 rfl rfl rfl).trans hActB1
    have hDTLo : (1 / 4 : ℚ) ≤ (sgn * numerical64 delta64) * numerical32 actTr.value :=
      (q_div_le_div_mul_div 1 4 1 2 1 2 rfl rfl rfl rfl).trans
        (mul_le_mul hDeltaSgn.1 hActLo (q_div_nn 1 2) ((q_div_nn 1 2).trans hDeltaSgn.1))
    have hDTHi : (sgn * numerical64 delta64) * numerical32 actTr.value ≤ 51 / 8 := by
      have htNN : 0 ≤ tHi0 := hOptRSl.2.2.1.trans hOptRSl.2.2.2
      have h78 : (7 / 8 : ℚ) ≤ 1 := q_div_le_nat 7 8 1 rfl rfl
      have hActLe : numerical32 actTr.value ≤ tHi0 + 5 / 4 := by
        have hMul := mul_le_mul_of_nonneg_right h78 htNN
        rw [one_mul] at hMul
        exact hActB2.trans (add_le_add hMul le_rfl)
      exact (mul_le_mul hDeltaSgn.2 hActLe hActPos.le (q_div_nn 3 2)).trans (q_32_t54 tHi0 htHi0)
    have hZeroDT : numerical32 sl.rewardBias.value = 0 →
        (63 / 64 : ℚ) ≤ (sgn * numerical64 delta64) * numerical32 actTr.value := fun hZ => by
      have h1 := q_lower_of_abs (hSgnDelta.trans hErrSmall)
      rw [hZ, mul_zero, mul_zero, sub_zero] at h1
      have hP1 : (511 / 512 : ℚ) ≤ sgn * numerical64 delta64 :=
        (q_div_le_one_sub_div 511 512 1 512 rfl rfl rfl).trans h1
      have hA1 : (1023 / 1024 : ℚ) ≤ numerical32 actTr.value :=
        (q_div_le_one_sub_div 1023 1024 1 1024 rfl rfl rfl).trans hActB1
      exact (q_div_le_div_mul_div 63 64 511 512 1023 1024 rfl rfl rfl rfl).trans
        (mul_le_mul hP1 hA1 (q_div_nn 1023 1024) ((q_div_nn 511 512).trans hP1))
    have hMain := q_step_bounds_dir hSgn hUpd hAB.1 hAB.2 hOpt0Sl hOptRSl.2.1 hStepR
      hDTLo (q_div_nn 1 4) (q_div_le_div_mul_div 1 2097152 9 1024 1 4 rfl rfl rfl rfl) hDTHi
      hZeroDT (q_div_nn 63 64) (by
        have h963 : (567 / 65536 : ℚ) ≤ (9 / 1024) * (63 / 64) :=
          q_div_le_div_mul_div 567 65536 9 1024 63 64 rfl rfl rfl rfl
        exact (q_div_le_div_sub_div 1 128 567 65536 1 2097152 rfl rfl rfl rfl).trans
          (sub_le_sub_right h963 _))
    rw [hSafeEq]
    exact ⟨hMain.1, hMain.2, hStoredB.1, hStoredB.2.trans hStepT⟩
  have hOptOutNew : ∀ opt : Fin 4, ∀ j : Fin 16,
      numerical32 (((learned.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).outcomeBias.get j).value = 0 := by
    intro opt j
    rw [hGetOpt opt]; unfold SmdpOptionModel.updateCosted
    simp only [CostedWith.bind_val, CostedWith.mapVector_val, CostedWith.ofFn_val,
      CostedWith.mapFinIdx_val, CostedWith.op_val]
    set om := p.smdpOptions.get opt
    set sl := om.slices.get ⟨0, w.iface.maxActions.positive⟩
    have hGam : om.gamma = defaultPlannerGamma := p.optionsGammaAligned opt
    have hPos : 0 < (AgentConfig.forWire w).plannerConfig.model.actionCount :=
      w.iface.maxActions.positive
    have hSlGet : ∀ (f : (idx : Nat) →
        SmdpOptionSlice (AgentConfig.forWire w).plannerConfig.model.latentDim →
        idx < (AgentConfig.forWire w).plannerConfig.model.actionCount →
        SmdpOptionSlice (AgentConfig.forWire w).plannerConfig.model.latentDim),
        (om.slices.mapFinIdx f).get ⟨0, hPos⟩ = f 0 sl hPos := fun f =>
      Vector.getElem_mapFinIdx hPos
    have hRTCR : offPolicyTraceWeight .retrace defaultPlannerLambda oneUnit oneUnit =
        defaultPlannerLambda := by decide
    rw [hSlGet, hRTCR]; simp only [beq_self_eq_true]
    unfold SmdpOptionSlice.applyTdCosted updateSliceOutcomeCosted
    simp only [CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val, CostedWith.pure_val]
    have hOfFnOut : ∀ {α : Type}
        (f : Fin (AgentConfig.forWire w).plannerConfig.model.latentDim → α),
        (Vector.ofFn f).get j = f j := fun _ => Vector.getElem_ofFn j.isLt
    rw [hOfFnOut, hOfFnOut]
    have hPredNext0 : numerical32 ((om.expectedPredictCosted (Vector.replicate 16 zeroLatent)
        (inp.optionNextPolicies.get opt)).val.discountedLatent.get j).value = 0 :=
      expectedPredict_maskOnly0_zero_outcome_num w.iface.maxActions.positive om _
        (hOptNP opt).1 (hOptNP opt).2 (hOptOutBias0 opt) j
    have hPredPrev0 : numerical32 ((sl.predictWithJacCosted om.gamma
        (Vector.replicate 16 zeroLatent)).val.pred.discountedLatent.get j).value = 0 :=
      smdpOptionSlice_predictWithJac_zero_outcome_num sl om.gamma (hOptOutBias0 opt) j
    have hTgtEq : smdpOutcomeCoordTarget64 om.gamma defaultOptionTermProb
        ((Vector.replicate 16 zeroLatent).get j)
        ((om.expectedPredictCosted (Vector.replicate 16 zeroLatent)
          (inp.optionNextPolicies.get opt)).val.discountedLatent.get j) =
        smdpOutcomeCoordTarget64 defaultPlannerGamma defaultOptionTermProb zeroLatent
          ((om.expectedPredictCosted (Vector.replicate 16 zeroLatent)
            (inp.optionNextPolicies.get opt)).val.discountedLatent.get j) := by
      have hNextZ : (Vector.replicate 16 zeroLatent).get j = zeroLatent :=
        AgentV2SensitivityFloat.vec_get_replicate zeroLatent j
      exact (congrArg (fun g => smdpOutcomeCoordTarget64 g defaultOptionTermProb
        ((Vector.replicate 16 zeroLatent).get j) _) hGam).trans
        (congrArg (fun x => smdpOutcomeCoordTarget64 defaultPlannerGamma
          defaultOptionTermProb x _) hNextZ)
    set tgt64 := smdpOutcomeCoordTarget64 om.gamma defaultOptionTermProb
      ((Vector.replicate 16 zeroLatent).get j)
      ((om.expectedPredictCosted (Vector.replicate 16 zeroLatent)
        (inp.optionNextPolicies.get opt)).val.discountedLatent.get j)
    have hTgt0 : tgt64.Finite ∧ numerical64 tgt64 = 0 :=
      hTgtEq.symm ▸ smdpOutcomeCoordTarget64_zero _ hPredNext0
    set prevOut := (sl.predictWithJacCosted om.gamma
      (Vector.replicate 16 zeroLatent)).val.pred.discountedLatent.get j
    have hDiff0 : (tgt64.sub (Conversion.widen prevOut.value)).Finite ∧
        numerical64 (tgt64.sub (Conversion.widen prevOut.value)) = 0 := by
      rcases b64_zero_or_negZero _ hTgt0.1 hTgt0.2 with hT | hT <;>
      rcases b32_zero_or_negZero _ prevOut.legal.1 hPredPrev0 with hP | hP <;>
        rw [hT, hP] <;> exact ⟨by decide, by decide⟩
    exact safeUpdateWeight64_zero_of_zero_err _ (sl.outcomeBias.get j) _ hDiff0.1 hDiff0.2
      (hOptOutBias0 opt j)
  exact ⟨hOptNew, hOptOutNew⟩

private theorem coldStart_afterLearn_realVal (w : WireInterface) (sgn : ℚ)
    (hSgn : sgn = 1 ∨ sgn = -1) (vHi0 tHi0 vHi1 tHi1 : ℚ)
    (hvHi0 : vHi0 ≤ 1 / 4) (htHi0 : tHi0 ≤ 3)
    (hStepV : vHi0 + 1 / 8 ≤ vHi1) (hStepT : (7 / 8) * tHi0 + 5 / 4 ≤ tHi1)
    (p : SmdpPlannerState (AgentConfig.forWire w).plannerConfig)
    (inp : SmdpTransitionInput (AgentConfig.forWire w).modelConfig)
    (hSVTB : 0 ≤ numerical32 p.stateValueTrace.bias.value ∧
      numerical32 p.stateValueTrace.bias.value ≤ tHi0)
    (hSVB : 0 ≤ sgn * numerical32 p.stateValue.bias.value ∧
      sgn * numerical32 p.stateValue.bias.value ≤ vHi0)
    (hSV0 : (1 / 256 : ℚ) ≤ sgn * numerical32 p.stateValue.bias.value ∨
      numerical32 p.stateValue.bias.value = 0)
    (hAV : ∀ a : Fin w.iface.maxActions.word.toNat, a.val ≠ 0 →
      p.actionValues.get a = LinearHead.initial 16 ∧
      p.actionValueTraces.get a = LinearTrace.zero 16)
    (hPrevLat : inp.prevLatent = Vector.replicate 16 zeroLatent)
    (hNextLat : inp.nextLatent = Vector.replicate 16 zeroLatent)
    (hAct : inp.action = ⟨0, w.iface.maxActions.positive⟩)
    (hRew : numerical32 inp.reward.value = sgn)
    (hBeh : inp.behaviorProb = oneUnit) (hTgt : inp.targetProb = oneUnit) :
    let after := AcornVerif.V2.SmdpOptionPlanner.afterSmdpLearn p inp
    (0 ≤ numerical32 after.stateValueTrace.bias.value ∧
      numerical32 after.stateValueTrace.bias.value ≤ tHi1) ∧
    ((1 / 256 : ℚ) ≤ sgn * numerical32 after.stateValue.bias.value ∧
      sgn * numerical32 after.stateValue.bias.value ≤ vHi1) ∧
    (∀ a : Fin w.iface.maxActions.word.toNat, a.val ≠ 0 →
      after.actionValues.get a = LinearHead.initial 16 ∧
      after.actionValueTraces.get a = LinearTrace.zero 16) := by
  intro after
  have hAB := defaultPlannerStepSize_bounds
  have hGB := defaultPlannerGamma_bounds
  have hGNN : 0 ≤ numerical32 defaultPlannerGamma.value := (q_div_nn 62 64).trans hGB.1
  have hGLe1 : numerical32 defaultPlannerGamma.value ≤ 1 :=
    hGB.2.trans (q_div_le_nat 127 128 1 rfl rfl)
  have hRewAbs : |numerical32 inp.reward.value| ≤ 1 := by
    rw [hRew, q_sgn_abs hSgn]
  have hRealRho : realTransitionWeight (AgentConfig.forWire w).plannerConfig.model.traceMode
      oneUnit oneUnit = oneUnit := by
    change realTransitionWeight .retrace oneUnit oneUnit = oneUnit; decide
  have hRealTC : offPolicyTraceWeight (AgentConfig.forWire w).plannerConfig.model.traceMode
      (AgentConfig.forWire w).plannerConfig.model.lambda oneUnit oneUnit =
      defaultPlannerLambda := by
    change offPolicyTraceWeight .retrace defaultPlannerLambda oneUnit oneUnit =
      defaultPlannerLambda; decide
  have hGamCfg : (AgentConfig.forWire w).plannerConfig.gamma = defaultPlannerGamma := rfl
  have hStpCfg : (AgentConfig.forWire w).plannerConfig.planStepSize = defaultPlannerStepSize := rfl
  have hStepEq := AcornVerif.V2.SmdpOptionPlanner.smdpRealUpdate_step_eq p inp
  dsimp only at hStepEq
  have hAfterSVTB : 0 ≤ numerical32 after.stateValueTrace.bias.value ∧
      numerical32 after.stateValueTrace.bias.value ≤ tHi1 := by
    rw [hStepEq.1, hTgt, hBeh, hRealRho, hRealTC, hGamCfg]
    have hB := updateStateTraceEntry_default_bounds p.stateValueTrace.bias tHi0 htHi0
      hSVTB.1 hSVTB.2
    exact ⟨(q_div_nn 15 16).trans hB.1, hB.2.trans hStepT⟩
  have hAfterSVB : (1 / 256 : ℚ) ≤ sgn * numerical32 after.stateValue.bias.value ∧
      sgn * numerical32 after.stateValue.bias.value ≤ vHi1 := by
    rw [hStepEq.2.2.1, hStepEq.1, hPrevLat, hNextLat, hTgt, hBeh, hRealRho, hRealTC, hGamCfg,
      hStpCfg]
    have hTrB := updateStateTraceEntry_default_bounds p.stateValueTrace.bias tHi0 htHi0
      hSVTB.1 hSVTB.2
    have hTrPos : (0 : ℚ) < numerical32 (updateStateTraceEntry defaultPlannerGamma
        defaultPlannerLambda oneUnit p.stateValueTrace.bias oneLatent).value :=
      lt_of_lt_of_le (div_pos (q_pos 15 rfl) (q_pos 16 rfl)) hTrB.1
    have hTrNz : (updateStateTraceEntry defaultPlannerGamma defaultPlannerLambda oneUnit
        p.stateValueTrace.bias oneLatent).value.magnitudeEq 0 = false :=
      magnitudeEq_zero_false_of_pos _ (updateStateTraceEntry _ _ _ _ _).legal.1 hTrPos
    unfold safeUpdateWeight64; rw [hTrNz]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hVN : numerical32 (p.stateValue.eval (Vector.replicate 16 zeroLatent)).value =
        numerical32 p.stateValue.bias.value := linearHead_eval_zero_num p.stateValue
    have hOldAbs : |numerical32 p.stateValue.bias.value| ≤ 1 / 4 :=
      (q_abs_of_nonneg_sgn hSgn hSVB.1 hSVB.2).trans hvHi0
    set realTgt := bellmanTarget defaultPlannerGamma inp.reward
      (p.stateValue.eval (Vector.replicate 16 zeroLatent))
    have hRealTgtApp := bellmanTarget_approx defaultPlannerGamma inp.reward
      (p.stateValue.eval (Vector.replicate 16 zeroLatent)) hRewAbs
      (by rw [hVN]; exact hOldAbs.trans (q_div_le_nat 1 4 1 rfl rfl))
    rw [hVN] at hRealTgtApp
    have hRTgtAbs : |numerical32 realTgt.value| ≤ 2 := by
      have hP : |numerical32 defaultPlannerGamma.value *
          numerical32 p.stateValue.bias.value| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_nonneg hGNN]
        simpa only [one_mul] using mul_le_mul hGLe1 hOldAbs (abs_nonneg _) zero_le_one
      have hSum : |numerical32 inp.reward.value +
          numerical32 defaultPlannerGamma.value * numerical32 p.stateValue.bias.value| ≤
          1 + 1 / 4 := (abs_add_le _ _).trans (add_le_add hRewAbs hP)
      have hB := q_abs_le_of_sub hRealTgtApp hSum
      rw [add_assoc] at hB
      exact hB.trans ((add_le_add le_rfl (q_div_add_div_le_nat 1 4 1 2097152 1 rfl rfl rfl)).trans
        (by
          change ((1 : Nat) : ℚ) + ((1 : Nat) : ℚ) ≤ ((2 : Nat) : ℚ)
          rw [← Nat.cast_add]))
    set err64 := (Conversion.widen realTgt.value).sub
      (Conversion.widen (p.stateValue.eval (Vector.replicate 16 zeroLatent)).value)
    have hErr := b64_sub_err_8 (Conversion.widen realTgt.value)
      (Conversion.widen (p.stateValue.eval (Vector.replicate 16 zeroLatent)).value)
      (Conversion.widen_finite _ realTgt.legal.1)
      (Conversion.widen_finite _ (p.stateValue.eval (Vector.replicate 16 zeroLatent)).legal.1)
      (by
        rw [numerical_widen_exact _ realTgt.legal.1]
        exact hRTgtAbs.trans (Nat.cast_le.mpr (Nat.le_of_ble_eq_true rfl)))
      (by
        rw [numerical_widen_exact _ (p.stateValue.eval (Vector.replicate 16 zeroLatent)).legal.1,
          hVN]
        exact hOldAbs.trans (q_div_le_nat 1 4 8 rfl rfl))
    have hE2 : |numerical64 err64 - (numerical32 realTgt.value -
        numerical32 p.stateValue.bias.value)| ≤ 1 / 68719476736 := by
      simpa only [numerical_widen_exact _ realTgt.legal.1,
        numerical_widen_exact _ (p.stateValue.eval (Vector.replicate 16 zeroLatent)).legal.1,
        hVN] using hErr.2
    have hSgnErr : |sgn * numerical64 err64 -
        (1 - (1 - numerical32 defaultPlannerGamma.value) *
          (sgn * numerical32 p.stateValue.bias.value))| ≤ 1 / 2097152 + 1 / 68719476736 := by
      have h1 := q_abs_sub_sgn hSgn hE2
      have h2 := q_abs_sub_sgn hSgn hRealTgtApp
      rw [mul_sub] at h1
      rw [hRew, mul_add, q_sgn_sq hSgn, mul_left_comm sgn] at h2
      rw [q_delta_id _ (sgn * numerical32 realTgt.value), add_comm (1 / 2097152 : ℚ)]
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have hErrSmall : (1 / 2097152 : ℚ) + 1 / 68719476736 ≤ 1 / 512 :=
      q_div_add_div_le 1 2097152 1 68719476736 1 512 rfl rfl rfl rfl
    have hErrSgn : (1 / 2 : ℚ) ≤ sgn * numerical64 err64 ∧ sgn * numerical64 err64 ≤ 3 / 2 := by
      have hK0 : 0 ≤ 1 - numerical32 defaultPlannerGamma.value := sub_nonneg.mpr hGLe1
      have hK1 : 1 - numerical32 defaultPlannerGamma.value ≤ 1 / 32 := by
        have h1 : (31 / 32 : ℚ) ≤ numerical32 defaultPlannerGamma.value :=
          (q_div_le_div 31 32 62 64 rfl rfl rfl).trans hGB.1
        have h2 : (1 : ℚ) - numerical32 defaultPlannerGamma.value ≤ 1 - 31 / 32 :=
          sub_le_sub_left h1 1
        have h3 : (1 : ℚ) - 31 / 32 = 1 / 32 := by
          have hSum : (31 : ℚ) / 32 + 1 / 32 = 1 := by
            rw [← add_div]
            exact (div_eq_one_iff_eq (q_pos 32 rfl).ne').mpr (by
              change ((31 : Nat) : ℚ) + ((1 : Nat) : ℚ) = ((32 : Nat) : ℚ)
              rw [← Nat.cast_add])
          exact (eq_sub_of_add_eq' hSum).symm
        rwa [h3] at h2
      have hSub0 : 0 ≤ (1 - numerical32 defaultPlannerGamma.value) *
          (sgn * numerical32 p.stateValue.bias.value) := mul_nonneg hK0 hSVB.1
      have hSub1 : (1 - numerical32 defaultPlannerGamma.value) *
          (sgn * numerical32 p.stateValue.bias.value) ≤ 1 / 16 :=
        (mul_le_mul hK1 (hSVB.2.trans hvHi0) hSVB.1 (q_div_nn 1 32)).trans
          (q_div_mul_div_le 1 32 1 4 1 16 rfl rfl rfl rfl)
      refine ⟨?_, ?_⟩
      · have h1 := q_lower_of_abs (hSgnErr.trans hErrSmall)
        have hLo : (1 / 2 : ℚ) ≤ 1 - 1 / 16 - 1 / 512 := by
          rw [sub_sub]
          have h16 : (1 / 16 : ℚ) + 1 / 512 ≤ 1 / 2 :=
            q_div_add_div_le 1 16 1 512 1 2 rfl rfl rfl rfl
          exact (q_div_le_one_sub_div 1 2 1 2 rfl rfl rfl).trans (sub_le_sub_left h16 1)
        exact (hLo.trans (sub_le_sub_right (sub_le_sub_left hSub1 1) _)).trans h1
      · have h1 := q_upper_of_abs (hSgnErr.trans hErrSmall)
        have hHi : (1 : ℚ) - 0 + 1 / 512 ≤ 3 / 2 := by
          rw [sub_zero]; exact q_nat_add_div_le_div 1 1 512 3 2 rfl rfl rfl
        exact h1.trans ((add_le_add (sub_le_sub_left hSub0 1) le_rfl).trans hHi)
    have hErrAbs : |numerical64 err64| ≤ 4 :=
      (q_abs_of_nonneg_sgn hSgn ((q_div_nn 1 2).trans hErrSgn.1) hErrSgn.2).trans
        (q_div_le_nat 3 2 4 rfl rfl)
    have hUpd := updateWeight64_approx err64 p.stateValue.bias _ hErr.1 hErrAbs
      (hOldAbs.trans (q_div_le_nat 1 4 2 rfl rfl)) (updateStateTraceEntry _ _ _ _ _).legal.1
      hTrPos.le (hTrB.2.trans (q_t3_add_54 tHi0 htHi0))
    set trB := updateStateTraceEntry defaultPlannerGamma defaultPlannerLambda oneUnit
      p.stateValueTrace.bias oneLatent
    have hTrB1 : (15 / 16 : ℚ) ≤ numerical32 trB.value := hTrB.1
    have hTrB2 : numerical32 trB.value ≤ (7 / 8) * tHi0 + 5 / 4 := hTrB.2
    have hETLo : (15 / 32 : ℚ) ≤ (sgn * numerical64 err64) * numerical32 trB.value :=
      (q_div_le_div_mul_div 15 32 1 2 15 16 rfl rfl rfl rfl).trans
        (mul_le_mul hErrSgn.1 hTrB1 (q_div_nn 15 16) ((q_div_nn 1 2).trans hErrSgn.1))
    have hETHi : (sgn * numerical64 err64) * numerical32 trB.value ≤ 51 / 8 := by
      have htNN : 0 ≤ tHi0 := hSVTB.1.trans hSVTB.2
      have h78 : (7 / 8 : ℚ) ≤ 1 := q_div_le_nat 7 8 1 rfl rfl
      have hTrLe : numerical32 trB.value ≤ tHi0 + 5 / 4 := by
        have hMul := mul_le_mul_of_nonneg_right h78 htNN
        rw [one_mul] at hMul
        exact hTrB2.trans (add_le_add hMul le_rfl)
      exact (mul_le_mul hErrSgn.2 hTrLe hTrPos.le (q_div_nn 3 2)).trans (q_32_t54 tHi0 htHi0)
    change (1 / 256 : ℚ) ≤ sgn * numerical32
        (updateWeight64 defaultPlannerStepSize err64 p.stateValue.bias trB.value).value ∧
      sgn * numerical32
        (updateWeight64 defaultPlannerStepSize err64 p.stateValue.bias trB.value).value ≤ vHi1
    exact q_step_bounds_dir hSgn hUpd hAB.1 hAB.2 hSV0 hSVB.2 hStepV
      hETLo (q_div_nn 15 32) (q_div_le_div_mul_div 1 2097152 9 1024 15 32 rfl rfl rfl rfl) hETHi
      (fun _ => hETLo) (q_div_nn 15 32) (by
        have h915 : (135 / 32768 : ℚ) ≤ (9 / 1024) * (15 / 32) :=
          q_div_le_div_mul_div 135 32768 9 1024 15 32 rfl rfl rfl rfl
        exact (q_div_le_div_sub_div 1 256 135 32768 1 2097152 rfl rfl rfl rfl).trans
          (sub_le_sub_right h915 _))
  have hAfterAV : ∀ a : Fin w.iface.maxActions.word.toNat, a.val ≠ 0 →
      after.actionValues.get a = LinearHead.initial 16 ∧
      after.actionValueTraces.get a = LinearTrace.zero 16 := by
    intro a ha
    have hBeqF : (a.val == inp.action.val) = false := beq_false_of_ne (by rw [hAct]; exact ha)
    have hAvOld := hAV a ha
    have hNT := hStepEq.2.2.2.2.1 a
    rcases hNT with ⟨hNTB, hNTW, hNHB, hNHW⟩
    have hTrEq : after.actionValueTraces.get a = LinearTrace.zero 16 := by
      cases hAT : after.actionValueTraces.get a with | mk ws bs =>
      unfold LinearTrace.zero; congr 1
      · ext i hi
        have hGi := hNTW ⟨i, hi⟩
        rw [hAT, hAvOld.2, hTgt, hBeh, hRealTC, hGamCfg, hBeqF] at hGi
        have hZ : (LinearTrace.zero 16).weights.get ⟨i, hi⟩ = zeroTrace :=
          AgentV2SensitivityFloat.vec_get_replicate zeroTrace ⟨i, hi⟩
        have hGi' : ws.get ⟨i, hi⟩ = updateActionTraceEntry defaultPlannerGamma
            defaultPlannerLambda zeroTrace (inp.prevLatent.get ⟨i, hi⟩) false :=
          hGi.trans (congrArg (fun t => updateActionTraceEntry defaultPlannerGamma
            defaultPlannerLambda t (inp.prevLatent.get ⟨i, hi⟩) false) hZ)
        have hDec : updateActionTraceEntry defaultPlannerGamma defaultPlannerLambda zeroTrace
            (inp.prevLatent.get ⟨i, hi⟩) false = zeroTrace := by
          unfold updateActionTraceEntry; simp only [Bool.false_eq_true, ↓reduceIte]; decide
        rw [hDec] at hGi'
        exact hGi'.trans (AgentV2SensitivityFloat.vec_get_replicate zeroTrace ⟨i, hi⟩).symm
      · rw [hAT, hAvOld.2, hTgt, hBeh, hRealTC, hGamCfg, hBeqF] at hNTB
        have hDec : updateActionTraceEntry defaultPlannerGamma defaultPlannerLambda zeroTrace
            oneLatent false = zeroTrace := by unfold updateActionTraceEntry; decide
        rw [show (LinearTrace.zero 16).bias = zeroTrace from rfl, hDec] at hNTB
        exact hNTB
    have hHeadEq : after.actionValues.get a = LinearHead.initial 16 := by
      have hSame : after.actionValues.get a = p.actionValues.get a := by
        cases hAH : after.actionValues.get a with | mk ws1 bs1 =>
        cases hPH : p.actionValues.get a with | mk ws2 bs2 =>
        congr 1
        · ext i hi
          have hGi := hNHW ⟨i, hi⟩
          rw [hAH, hPH, hTrEq] at hGi
          have hZ : (LinearTrace.zero 16).weights.get ⟨i, hi⟩ = zeroTrace :=
            AgentV2SensitivityFloat.vec_get_replicate zeroTrace ⟨i, hi⟩
          have hGi' : ws1.get ⟨i, hi⟩ = safeUpdateWeight64
              (AgentConfig.forWire w).plannerConfig.planStepSize _ (ws2.get ⟨i, hi⟩) zeroTrace :=
            hGi.trans (congrArg (safeUpdateWeight64 _ _ (ws2.get ⟨i, hi⟩)) hZ)
          unfold safeUpdateWeight64 at hGi'
          have hM0 : zeroTrace.value.magnitudeEq 0 = true := by decide
          rw [hM0] at hGi'; simp only [↓reduceIte] at hGi'; exact hGi'
        · rw [hAH, hPH, hTrEq] at hNHB
          rw [show (LinearTrace.zero 16).bias = zeroTrace from rfl] at hNHB
          unfold safeUpdateWeight64 at hNHB
          have hM0 : zeroTrace.value.magnitudeEq 0 = true := by decide
          rw [hM0] at hNHB; simp only [↓reduceIte] at hNHB; exact hNHB
      exact hSame.trans hAvOld.1
    exact ⟨hHeadEq, hTrEq⟩
  exact ⟨hAfterSVTB, hAfterSVB, hAfterAV⟩

theorem coldStart_afterLearn_step (w : WireInterface) (sgn : ℚ) (hSgn : sgn = 1 ∨ sgn = -1)
    (rHi0 vHi0 oLo0 oHi0 tHi0 rHi1 vHi1 tHi1 : ℚ)
    (hrHi0 : rHi0 ≤ 1 / 8) (hvHi0 : vHi0 ≤ 1 / 4) (htHi0 : tHi0 ≤ 3)
    (hStepR : rHi0 + 1 / 8 ≤ rHi1) (hStepV : vHi0 + 1 / 8 ≤ vHi1)
    (hStepT : (7 / 8) * tHi0 + 5 / 4 ≤ tHi1)
    (p : SmdpPlannerState (AgentConfig.forWire w).plannerConfig)
    (hInv : ColdStartPlanInv w sgn 0 rHi0 0 vHi0 oLo0 oHi0 tHi0 p)
    (hRB0 : (1 / 128 : ℚ) ≤ sgn * numerical32
        (p.transitions.get ⟨0, w.iface.maxActions.positive⟩).rewardBias.value ∨
      numerical32 (p.transitions.get ⟨0, w.iface.maxActions.positive⟩).rewardBias.value = 0)
    (hOpt0 : ∀ opt : Fin 4,
      (1 / 128 : ℚ) ≤ sgn * numerical32
        ((p.smdpOptions.get opt).slices.get ⟨0, w.iface.maxActions.positive⟩).rewardBias.value ∨
      numerical32 ((p.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).rewardBias.value = 0)
    (hSV0 : (1 / 256 : ℚ) ≤ sgn * numerical32 p.stateValue.bias.value ∨
      numerical32 p.stateValue.bias.value = 0)
    (inp : SmdpTransitionInput (AgentConfig.forWire w).modelConfig)
    (hPrevLat : inp.prevLatent = Vector.replicate 16 zeroLatent)
    (hNextLat : inp.nextLatent = Vector.replicate 16 zeroLatent)
    (hAct : inp.action = ⟨0, w.iface.maxActions.positive⟩)
    (hRew : numerical32 inp.reward.value = sgn)
    (hBeh : inp.behaviorProb = oneUnit) (hTgt : inp.targetProb = oneUnit)
    (hOptTP : ∀ opt : Fin 4, inp.optionTargetProbs.get opt = oneUnit)
    (hOptTerm : inp.optionTermProbs = Vector.replicate 4 defaultOptionTermProb)
    (hOptNP : ∀ opt : Fin 4,
      (inp.optionNextPolicies.get opt).get ⟨0, w.iface.maxActions.positive⟩ = oneUnit ∧
      ∀ a : Fin w.iface.maxActions.word.toNat, a.val ≠ 0 →
        (inp.optionNextPolicies.get opt).get a = zeroUnit) :
    let after := AcornVerif.V2.SmdpOptionPlanner.afterSmdpLearn p inp
    ColdStartPlanInv w sgn (1 / 128) rHi1 (1 / 256) vHi1 oLo0 oHi0 tHi1 after ∧
      0 < after.queries.populatedCount ∧
      after.track = advanceTrack p.track inp.optionTermProbs inp.trackEvent ∧
      after.totalBackups = p.totalBackups ∧
      after.optionValues = p.optionValues := by
  intro after
  rcases hInv with ⟨hTrR, hOptR, hTrBias0, hOptOutBias0, hSVTB, hSVB, hOptV, hAV, hQSat⟩
  have hAB := defaultPlannerStepSize_bounds
  have hRewAbs : |numerical32 inp.reward.value| ≤ 1 := by
    rw [hRew, q_sgn_abs hSgn]
  set learned := (smdpModelLearnCosted p inp).val
  have hTrGet : learned.transitions.get ⟨0, w.iface.maxActions.positive⟩ =
      ((p.transitions.get ⟨0, w.iface.maxActions.positive⟩).updateCosted defaultPlannerStepSize
        (Vector.replicate 16 zeroLatent) (Vector.replicate 16 zeroLatent) inp.reward).val := by
    dsimp only [learned]; unfold smdpModelLearnCosted
    simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val,
      CostedWith.attach_val]
    set updT := ((p.transitions.get inp.action).updateCosted
      (AgentConfig.forWire w).plannerConfig.model.stepSize inp.prevLatent inp.nextLatent
      inp.reward).val
    have hSet : (p.transitions.set inp.action.val updT inp.action.isLt).get inp.action = updT :=
      Vector.getElem_set_self inp.action.isLt
    have hEq0 : (p.transitions.set inp.action.val updT inp.action.isLt).get
        ⟨0, w.iface.maxActions.positive⟩ = updT := hAct ▸ hSet
    rw [hEq0]; dsimp only [updT]; rw [hAct, hPrevLat, hNextLat]; rfl
  have hTrNew : (1 / 128 : ℚ) ≤
      sgn * numerical32 (learned.transitions.get
        ⟨0, w.iface.maxActions.positive⟩).rewardBias.value ∧
      sgn * numerical32 (learned.transitions.get
        ⟨0, w.iface.maxActions.positive⟩).rewardBias.value ≤ rHi1 := by
    rw [hTrGet]
    set sl := p.transitions.get ⟨0, w.iface.maxActions.positive⟩
    have hTrRSl : (0 : ℚ) ≤ sgn * numerical32 sl.rewardBias.value ∧
        sgn * numerical32 sl.rewardBias.value ≤ rHi0 := hTrR
    have hRB0Sl : (1 / 128 : ℚ) ≤ sgn * numerical32 sl.rewardBias.value ∨
        numerical32 sl.rewardBias.value = 0 := hRB0
    rw [(TransitionSlice.updateCosted_bias_eq sl defaultPlannerStepSize
      (Vector.replicate 16 zeroLatent) (Vector.replicate 16 zeroLatent) inp.reward).2]
    have hPredN : numerical32 (sl.predictCosted (Vector.replicate 16 zeroLatent)).val.reward.value =
        numerical32 sl.rewardBias.value := transitionSlice_predict_zero_reward_num sl
    have hOldAbs : |numerical32 sl.rewardBias.value| ≤ 1 / 8 :=
      (q_abs_of_nonneg_sgn hSgn hTrRSl.1 hTrRSl.2).trans hrHi0
    set err64 := (Conversion.widen inp.reward.value).sub
      (Conversion.widen (sl.predictCosted (Vector.replicate 16 zeroLatent)).val.reward.value)
    have hSub := b64_sub_err_8 (Conversion.widen inp.reward.value)
      (Conversion.widen (sl.predictCosted (Vector.replicate 16 zeroLatent)).val.reward.value)
      (Conversion.widen_finite _ inp.reward.legal.1)
      (Conversion.widen_finite _
        (sl.predictCosted (Vector.replicate 16 zeroLatent)).val.reward.legal.1)
      (by
        rw [numerical_widen_exact _ inp.reward.legal.1]
        exact hRewAbs.trans (Nat.cast_le.mpr (Nat.le_of_ble_eq_true rfl)))
      (by
        rw [numerical_widen_exact _
          (sl.predictCosted (Vector.replicate 16 zeroLatent)).val.reward.legal.1, hPredN]
        exact hOldAbs.trans (q_div_le_nat 1 8 8 rfl rfl))
    have hS2 : |numerical64 err64 - (sgn - numerical32 sl.rewardBias.value)| ≤
        1 / 68719476736 := by
      simpa only [numerical_widen_exact _ inp.reward.legal.1,
        numerical_widen_exact _
          (sl.predictCosted (Vector.replicate 16 zeroLatent)).val.reward.legal.1,
        hPredN, hRew] using hSub.2
    have hSgnE : |sgn * numerical64 err64 - (1 - sgn * numerical32 sl.rewardBias.value)| ≤
        1 / 68719476736 := by
      have h1 := q_abs_sub_sgn hSgn hS2
      rwa [mul_sub, q_sgn_sq hSgn] at h1
    have hErrLo : (1 / 2 : ℚ) ≤ sgn * numerical64 err64 := by
      have h1 := q_lower_of_abs hSgnE
      have hLo : (1 / 2 : ℚ) ≤ 1 - 1 / 8 - 1 / 68719476736 := by
        rw [sub_sub]
        have h18 : (1 / 8 : ℚ) + 1 / 68719476736 ≤ 1 / 2 :=
          q_div_add_div_le 1 8 1 68719476736 1 2 rfl rfl rfl rfl
        exact (q_div_le_one_sub_div 1 2 1 2 rfl rfl rfl).trans (sub_le_sub_left h18 1)
      exact (hLo.trans (sub_le_sub_right (sub_le_sub_left (hTrRSl.2.trans hrHi0) 1) _)).trans h1
    have hErrHi : sgn * numerical64 err64 ≤ 2 := by
      have h1 := q_upper_of_abs hSgnE
      have hHi : (1 : ℚ) - 0 + 1 / 68719476736 ≤ 2 := by
        rw [sub_zero]
        exact (add_le_add le_rfl (q_div_le_nat 1 68719476736 1 rfl rfl)).trans (by
          change ((1 : Nat) : ℚ) + ((1 : Nat) : ℚ) ≤ ((2 : Nat) : ℚ)
          rw [← Nat.cast_add])
      exact h1.trans ((add_le_add (sub_le_sub_left hTrRSl.1 1) le_rfl).trans hHi)
    have hSubAbs : |numerical64 err64| ≤ 4 :=
      (q_abs_of_nonneg_sgn hSgn ((q_div_nn 1 2).trans hErrLo) hErrHi).trans
        (Nat.cast_le.mpr (Nat.le_of_ble_eq_true rfl))
    have hUpd := updateBias64_approx err64 sl.rewardBias hSub.1 hSubAbs
      (hOldAbs.trans (q_div_le_nat 1 8 2 rfl rfl))
    have hUpd1 : |numerical32 (updateBias64 defaultPlannerStepSize err64 sl.rewardBias).value -
        (numerical32 sl.rewardBias.value +
          numerical32 defaultPlannerStepSize.value * numerical64 err64 * 1)| ≤ 1 / 2097152 := by
      simpa only [mul_one] using hUpd
    have hZeroE : numerical32 sl.rewardBias.value = 0 →
        (15 / 16 : ℚ) ≤ (sgn * numerical64 err64) * 1 := fun hZ => by
      rw [mul_one]
      have h1 := q_lower_of_abs hSgnE
      rw [hZ, mul_zero, sub_zero] at h1
      exact (q_div_le_one_sub_div 15 16 1 68719476736 rfl rfl rfl).trans h1
    exact q_step_bounds_dir hSgn hUpd1 hAB.1 hAB.2 hRB0Sl hTrRSl.2 hStepR
      (by rw [mul_one]; exact hErrLo) (show (0 : ℚ) ≤ 1 / 2 from q_div_nn 1 2)
      (q_div_le_div_mul_div 1 2097152 9 1024 1 2 rfl rfl rfl rfl)
      (by rw [mul_one]; exact hErrHi.trans (q_nat_le_div 2 51 8 rfl rfl))
      hZeroE (q_div_nn 15 16) (by
        have h915 : (135 / 16384 : ℚ) ≤ (9 / 1024) * (15 / 16) :=
          q_div_le_div_mul_div 135 16384 9 1024 15 16 rfl rfl rfl rfl
        exact (q_div_le_div_sub_div 1 128 135 16384 1 2097152 rfl rfl rfl rfl).trans
          (sub_le_sub_right h915 _))
  have hTrBiasNew : ∀ j : Fin 16,
      numerical32 ((learned.transitions.get ⟨0, w.iface.maxActions.positive⟩).bias.get j).value =
        0 := fun j => by
    rw [hTrGet]; exact transitionSlice_update_zero_bias_num _ hTrBias0 inp.reward j
  have hGetOpt : ∀ opt : Fin 4, learned.smdpOptions.get opt =
      ((p.smdpOptions.get opt).updateCosted .retrace defaultPlannerLambda defaultPlannerStepSize
        oneUnit oneUnit defaultOptionTermProb (inp.optionNextPolicies.get opt)
        (Vector.replicate 16 zeroLatent) (Vector.replicate 16 zeroLatent)
        ⟨0, w.iface.maxActions.positive⟩ inp.reward).val := fun opt => by
    dsimp only [learned]; unfold smdpModelLearnCosted
    simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val,
      CostedWith.attach_val, CostedWith.mapFinIdx_val]
    have hOptLt : opt.val < (AgentConfig.forWire w).plannerConfig.model.optionCount := opt.isLt
    change (p.smdpOptions.mapFinIdx _)[opt.val]'hOptLt = _
    rw [Vector.getElem_mapFinIdx hOptLt]
    change ((p.smdpOptions.get opt).updateCosted .retrace defaultPlannerLambda
      defaultPlannerStepSize (inp.optionTargetProbs.get opt) inp.behaviorProb
      (inp.optionTermProbs.get opt) (inp.optionNextPolicies.get opt) inp.prevLatent
      inp.nextLatent inp.action inp.reward).val = _
    have hTermG : inp.optionTermProbs.get opt = defaultOptionTermProb := by
      have h1 : inp.optionTermProbs.get opt = (Vector.replicate 4 defaultOptionTermProb).get opt :=
        congrArg (fun v => v.get opt) hOptTerm
      exact h1.trans (AgentV2SensitivityFloat.vec_get_replicate _ opt)
    rw [hOptTP opt, hBeh, hTermG, hPrevLat, hNextLat, hAct]; rfl
  have hOptAll := coldStart_afterLearn_smdpOpt w sgn hSgn rHi0 tHi0 rHi1 tHi1 hrHi0 htHi0
    hStepR hStepT p inp hOptR hOpt0 hOptOutBias0 hRew hOptNP learned hGetOpt
  have hOptNew := hOptAll.1
  have hOptOutNew := hOptAll.2
  have hLOptV : learned.optionValues = p.optionValues := by
    dsimp only [learned]; unfold smdpModelLearnCosted
    simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val,
      CostedWith.attach_val]
  have hLTrk : learned.track = advanceTrack p.track inp.optionTermProbs inp.trackEvent := by
    dsimp only [learned]; unfold smdpModelLearnCosted
    simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val,
      CostedWith.attach_val]; rfl
  have hLTB : learned.totalBackups = p.totalBackups := by
    dsimp only [learned]; unfold smdpModelLearnCosted
    simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val,
      CostedWith.attach_val]
  have hLQ : learned.queries = p.queries := by
    dsimp only [learned]; unfold smdpModelLearnCosted
    simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val,
      CostedWith.attach_val]
  have hRealAll := coldStart_afterLearn_realVal w sgn hSgn vHi0 tHi0 vHi1 tHi1 hvHi0 htHi0
    hStepV hStepT p inp hSVTB hSVB hSV0 hAV hPrevLat hNextLat hAct hRew hBeh hTgt
  dsimp only at hRealAll
  have hAfterSVTB := hRealAll.1
  have hAfterSVB := hRealAll.2.1
  have hAfterAV := hRealAll.2.2
  have hAfterQ : after.queries.PopulatedSatisfies
      (fun q => q.latent = Vector.replicate 16 zeroLatent ∧
        q.action = ⟨0, w.iface.maxActions.positive⟩) := by
    change (learned.queries.push (AgentConfig.forWire w).plannerConfig.queryCapacityPos
      ⟨inp.prevLatent, inp.action⟩).PopulatedSatisfies _
    rw [hLQ]
    exact QuerySet.push_populatedSatisfies p.queries _ ⟨inp.prevLatent, inp.action⟩ _ hQSat
      ⟨hPrevLat, hAct⟩
  refine ⟨⟨hTrNew, hOptNew, hTrBiasNew, hOptOutNew, hAfterSVTB, hAfterSVB, ?_, hAfterAV,
    hAfterQ⟩, QuerySet.push_populatedCount_pos learned.queries
      (AgentConfig.forWire w).plannerConfig.queryCapacityPos _, hLTrk, hLTB, hLOptV⟩
  change ∀ opt : Fin 4, oLo0 ≤ sgn * numerical32 (learned.optionValues.get opt).bias.value ∧
    sgn * numerical32 (learned.optionValues.get opt).bias.value ≤ oHi0
  rw [hLOptV]; exact hOptV

end AcornVerif.V2.AgentV2SensitivityColdAfterLearn
