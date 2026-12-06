module

public import AcornVerif.V2.AgentV2RegimeShiftFrame2PlanBase

@[expose] public section

namespace AcornVerif.V2.AgentV2RegimeShiftFrame2PlanStep

open Acorn Acorn.Poly Acorn.Wire
open Acorn.V2.Agent
open Acorn.V2.LatentActionModel
open Acorn.V2.AmortizedPlanner
open Acorn.V2.SmdpOptionPlanner
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic
open AcornVerif.V2.RealSwiftTd AcornVerif.V2.AgentV2Frame2
open AcornVerif.V2.AgentV2Frame2Float
open AcornVerif.V2.AgentV2PerceivingFrame2PlanAux
open AcornVerif.V2.AgentV2PerceivingFrame2PlanOps
open AcornVerif.V2.AgentV2PerceivingFrame2PlanStep
open AcornVerif.V2.AgentV2PerceivingFrame2PlanBackup
open AcornVerif.V2.AgentV2PerceivingFrame2PlanPrefix
open AcornVerif.V2.AgentV2RegimeShiftFrame2PlanBase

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
    (a : ℚ) / (b : ℚ) * ((c : ℚ) / (d : ℚ)) + (e : ℚ) / (f : ℚ) ≤ (g : ℚ) / (h : ℚ) := by
  have hb0 := q_pos b hb
  have hd0 := q_pos d hd
  have hf0 := q_pos f hf
  rw [div_mul_div_comm, div_add_div _ _ (mul_pos hb0 hd0).ne' hf0.ne',
    div_le_div_iff₀ (mul_pos (mul_pos hb0 hd0) hf0) (q_pos h hh),
    ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul,
    ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.le_of_ble_eq_true hle)

private theorem q_sgn_abs {s : ℚ} (hS : s = 1 ∨ s = -1) : |s| = 1 := by
  rcases hS with rfl | rfl
  · exact abs_one
  · rw [abs_neg, abs_one]

private theorem q_abs_mul_sgn {s x : ℚ} (hS : s = 1 ∨ s = -1) : |s * x| = |x| := by
  rw [abs_mul, q_sgn_abs hS, one_mul]

private theorem q_abs_sub_sgn {s x y e : ℚ} (hS : s = 1 ∨ s = -1) (h : |x - y| ≤ e) :
    |s * x - s * y| ≤ e := by
  rw [← mul_sub, q_abs_mul_sgn hS]; exact h

private theorem q_abs_of_sgn_bounds {s x lo hi B : ℚ} (hS : s = 1 ∨ s = -1)
    (hLo : -lo ≤ s * x) (hHi : s * x ≤ hi) (hLoB : lo ≤ B) (hHiB : hi ≤ B) : |x| ≤ B := by
  rw [← q_abs_mul_sgn hS]
  exact abs_le.mpr ⟨(neg_le_neg hLoB).trans hLo, hHi.trans hHiB⟩

private theorem q_99p01 : (99 : ℚ) / 100 + 1 / 100 = 1 := by
  rw [← add_div]
  exact (div_eq_one_iff_eq (q_pos 100 rfl).ne').mpr (by
    change ((99 : Nat) : ℚ) + ((1 : Nat) : ℚ) = ((100 : Nat) : ℚ)
    rw [← Nat.cast_add])

private theorem q_127p1 : (127 : ℚ) / 128 + 1 / 128 = 1 := by
  rw [← add_div]
  exact (div_eq_one_iff_eq (q_pos 128 rfl).ne').mpr (by
    change ((127 : Nat) : ℚ) + ((1 : Nat) : ℚ) = ((128 : Nat) : ℚ)
    rw [← Nat.cast_add])

private theorem q_mul_le_self_of_nonneg {c x : ℚ} (hc1 : c ≤ 1) (hx : 0 ≤ x) :
    c * x ≤ x := by
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 hx

private theorem q_mul_ge_neg_of_nonneg {c x B : ℚ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hB : 0 ≤ B)
    (hx : -B ≤ x) : -B ≤ c * x := by
  have h1 : -(c * B) ≤ c * x := by
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left hx hc0
  exact (neg_le_neg (q_mul_le_self_of_nonneg hc1 hB)).trans h1

private theorem q_mul_le_of_nonneg {c x B : ℚ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hB : 0 ≤ B)
    (hx : x ≤ B) : c * x ≤ B :=
  (mul_le_mul_of_nonneg_left hx hc0).trans (q_mul_le_self_of_nonneg hc1 hB)

private theorem q_99_sub_id (u r p : ℚ) :
    u - (99 / 100) * r = (u - (r + (1 / 100) * (-p))) - (1 / 100) * (p - r) := by
  have h1 : (1 : ℚ) - 1 / 100 = 99 / 100 := (eq_sub_of_add_eq q_99p01).symm
  have hSum : r + (1 / 100) * (-p) + (1 / 100) * (p - r) = (99 / 100) * r := by
    rw [add_assoc, ← mul_add, neg_add_eq_sub, sub_sub_cancel_left, mul_neg,
      ← sub_eq_add_neg, ← h1, sub_mul, one_mul]
  rw [sub_sub, hSum]

private theorem q_rb_contract {u r B : ℚ}
    (hU : |u - (99 / 100) * r| ≤ 1 / 25000) (hR : |r| ≤ B) (hC : (1 / 25000 : ℚ) ≤ (1 / 100) * B) :
    |u| ≤ B := by
  have h99 : |(99 / 100 : ℚ) * r| ≤ (99 / 100) * B := by
    rw [abs_mul, abs_of_nonneg (show (0 : ℚ) ≤ 99 / 100 from q_div_nn 99 100)]
    exact mul_le_mul_of_nonneg_left hR (q_div_nn 99 100)
  have hS := plan_q_abs_le_of_sub hU h99
  have h1 : (99 / 100 : ℚ) * B + 1 / 25000 ≤ (99 / 100) * B + (1 / 100) * B :=
    add_le_add le_rfl hC
  rw [← add_mul, q_99p01, one_mul] at h1
  exact hS.trans h1

private theorem q_sgn_upper_shift {s a b B e : ℚ} (hS : s = 1 ∨ s = -1)
    (hShift : |a - b| ≤ e) (hB : s * b ≤ B) : s * a ≤ B + e := by
  have h1 := sub_le_iff_le_add.mp (abs_le.mp (q_abs_sub_sgn hS hShift)).2
  rw [add_comm] at h1
  exact h1.trans (add_le_add hB le_rfl)

private theorem q_sgn_lower_shift {s a b B e : ℚ} (hS : s = 1 ∨ s = -1)
    (hShift : |a - b| ≤ e) (hB : -B ≤ s * b) : -(B + e) ≤ s * a := by
  have h1 : s * b - e ≤ s * a :=
    sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp (abs_le.mp (q_abs_sub_sgn hS hShift)).1)
  have h2 : -(B + e) = -B - e := by rw [neg_add, ← sub_eq_add_neg]
  exact (h2 ▸ sub_le_sub_right hB e).trans h1

private theorem q_shift_of_upd {u a d t e B : ℚ}
    (hA : |u - (a + (1 / 100) * d * t)| ≤ e)
    (hP : |(1 / 100) * d * t| ≤ B) : |u - a| ≤ B + e := by
  have hId : u - a = (u - (a + (1 / 100) * d * t)) + (1 / 100) * d * t := by
    rw [sub_add_eq_sub_sub, sub_add_cancel]
  rw [hId, add_comm B e]
  exact (abs_add_le _ _).trans (add_le_add hA hP)

private theorem regime_zeroReward_learn
    (st : SmdpPlannerState probeCfg.plannerConfig)
    (a2 act : Fin 2) (s3 : ℚ) (hS3 : s3 = 1 ∨ s3 = -1)
    (zPrev zNext : LatentVec 16) (hZP : ZeroLatentVec zPrev)
    (mask : ActionMask probeCfg.maxActions) (r : ModelReward) (hR0 : numerical32 r.value = 0)
    (beh tgt : UnitProb) (optTgt : Vector UnitProb 4) (ext : Vector LatentScalar 4)
    (trEv : TrackEvent probeCfg.plannerConfig.model.optionCount)
    (pop : Nat) (hPopLt : pop < 16)
    (TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo gap eVHi eQHi eQDiff : ℚ)
    (hTBLe : TB ≤ 3 / 80) (_hRMin : 146 / 1000 ≤ RMin)
    (hOWNN : 0 ≤ OW) (hOWLe : OW ≤ 1 / 2000) (hOBLe : OB ≤ 5 / 10)
    (_hOTrWNN : 0 ≤ OTrW) (hOTrWLe : OTrW ≤ 1 / 4000)
    (_hOTrBNN : 0 ≤ OTrB) (hOTrBLe : OTrB ≤ 22 / 10)
    (hVAbsGe : 1 / 100 ≤ VAbs) (hVAbsLe : VAbs ≤ 5 / 10)
    (hVNegNN : 0 ≤ VNeg) (_hVNegLe : VNeg ≤ 15 / 100)
    (_hQHiNN : 0 ≤ QHi) (hQHiLe : QHi ≤ 4 / 10) (hQLoNN : 0 ≤ QLo) (hQLoLe : QLo ≤ 1 / 10)
    (hEVHiNN : 0 ≤ eVHi) (hEVHiLe : eVHi ≤ 35 / 10)
    (hEQHiLo : 1 / 1000 ≤ eQHi) (hEQHiLe : eQHi ≤ 3) (_hEQDiffLe : eQDiff ≤ 2)
    (hDQDom : QHi + VNeg + 1 / 50000 ≤ VAbs + QLo)
    (hInv : RegimeInv a2 s3 pop TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo gap
      eVHi eQHi eQDiff st) :
    let inp : SmdpTransitionInput probeCfg.plannerConfig.model :=
      ⟨zPrev, act, r, zNext, beh, tgt, optTgt, v2OptionTermProbs probeCfg,
        v2OptionNextPolicies probeCfg mask zNext, Vector.replicate 4 tgt, ext, trEv⟩
    let learned := (smdpModelLearnCosted st inp).val
    let realTc := offPolicyTraceWeight .retrace defaultPlannerLambda tgt beh
    let realRho := realTransitionWeight .retrace tgt beh
    let realTgt := bellmanTarget defaultPlannerGamma r (st.stateValue.eval zNext)
    let qRes := (updateRealActionValuesCosted defaultPlannerGamma defaultPlannerStepSize realTc
      st.actionValues st.actionValueTraces zPrev act realTgt).val
    let vRes := (updateRealStateValueCosted defaultPlannerGamma defaultPlannerStepSize realTc
      realRho st.stateValue st.stateValueTrace zPrev realTgt).val
    let afterLearn : SmdpPlannerState probeCfg.plannerConfig :=
      { learned with
        queries := learned.queries.push probeCfg.plannerConfig.queryCapacityPos ⟨zPrev, act⟩
        stateValue := vRes.1
        stateValueTrace := vRes.2
        actionValues := qRes.1
        actionValueTraces := qRes.2 }
    afterLearn.track = advanceTrack st.track (v2OptionTermProbs probeCfg) trEv ∧
    (smdpLearnAndPlanCosted st (v2OptionPolicy probeCfg mask) inp).val.1 =
      (runSmdpBackups 4 afterLearn (v2OptionPolicy probeCfg mask)).1 ∧
    RegimeInv a2 s3 (pop + 1) (TB + 1 / 80) (RMin - 2 / 1000) (OW + 1 / 10000) (OB + 4 / 100)
      (1 / 4000) ((3 / 4) * (OTrB + 1 + 1 / 50000) + 1 / 50000)
      (VAbs + 2 / 10000) (VNeg + 2 / 10000)
      (QHi + (1 / 100) * (VAbs + QLo) * ((8 / 10) * eQHi + 1 + 1 / 50000) + 1 / 30000)
      (QLo + (1 / 100) * (VAbs + QLo) * ((8 / 10) * eQHi + 1 + 1 / 50000) + 1 / 30000)
      (gap - (1 / 100) * (VAbs + QLo) * ((8 / 10) * eQDiff + 1 + 2 / 50000) - 2 / 30000)
      ((4 / 5) * eVHi + 1 + 1 / 50000) ((8 / 10) * eQHi + 1 + 1 / 50000)
      ((8 / 10) * eQDiff + 1 + 2 / 50000) afterLearn := by
  intro inp learned realTc realRho realTgt qRes vRes afterLearn
  have hVAbsNN : 0 ≤ VAbs := (q_div_nn 1 100).trans hVAbsGe
  have hEQHiNN : 0 ≤ eQHi := (q_div_nn 1 1000).trans hEQHiLo
  have hEQDiffNN : 0 ≤ eQDiff := le_trans (abs_nonneg _) hInv.qTBDiff
  have hML := smdpModelLearn_fields st inp
  dsimp only [inp] at hML
  set trAct : TransitionSlice 16 := st.transitions.get act
  have hSmall : (0 : ℚ) + (16 * (1 / 16) + 1 / 1000000) * 0 + TB ≤ 3 / 50 := by
    rw [mul_zero, add_zero, zero_add]
    exact hTBLe.trans (q_div_le_div 3 80 3 50 rfl rfl rfl)
  have hTrU := transitionSlice_update_bounds trAct zPrev zNext r 0 (1 / 16) 0
    TB 0 (2 / 10) (hInv.tr act) hSmall zero_le_one le_rfl (q_div_nn 1 20)
    (hTBLe.trans (q_div_le_nat 3 80 1 rfl rfl)) zero_le_two (q_div_le_nat 2 10 10 rfl rfl)
    (by rw [hR0, abs_zero, mul_zero, zero_add, zero_add]; exact q_div_le_nat 2 10 38 rfl rfl)
    true (fun _ => hZP)
  dsimp only at hTrU
  have hTP := transitionSlice_predict_bounds trAct zPrev 0 (1 / 16) 0 TB 0
    (2 / 10) (hInv.tr act) hSmall (q_div_le_nat 1 16 1 rfl rfl)
    (Nat.cast_nonneg 3) (q_div_le_nat 2 10 15 rfl rfl)
  have hPredDiff : |numerical32 (trAct.predictCosted zPrev).val.reward.value -
      numerical32 trAct.rewardBias.value| ≤ 1 / 50000 := by
    have h1 := hTP.2
    have hS0 : ((List.finRange 16).map fun i =>
        numerical32 (trAct.rewardWeights.get i).value *
          numerical32 (zPrev.get i).value).sum = 0 :=
      list_sum16_zero_right
        (fun i => numerical32 (trAct.rewardWeights.get i).value) zPrev hZP
    rw [hS0, zero_add] at h1; exact h1
  have hRBUpd : |numerical32 (trAct.updateCosted defaultPlannerStepSize zPrev
      zNext r).val.rewardBias.value -
      (99 / 100) * numerical32 trAct.rewardBias.value| ≤ 1 / 25000 := by
    have hA : |numerical32 (trAct.updateCosted defaultPlannerStepSize zPrev
        zNext r).val.rewardBias.value - (numerical32 trAct.rewardBias.value +
        (1 / 100) * (numerical32 r.value -
          numerical32 (trAct.predictCosted zPrev).val.reward.value))| ≤
        1 / 30000 := hTrU.2.2.1
    rw [hR0, zero_sub] at hA
    rw [q_99_sub_id _ _ (numerical32 (trAct.predictCosted zPrev).val.reward.value)]
    have hP : |(1 / 100 : ℚ) * (numerical32 (trAct.predictCosted zPrev).val.reward.value -
        numerical32 trAct.rewardBias.value)| ≤ (1 / 100) * (1 / 50000) := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℚ) ≤ 1 / 100 from q_div_nn 1 100)]
      exact mul_le_mul_of_nonneg_left hPredDiff (q_div_nn 1 100)
    have hC : (1 / 100 : ℚ) * (1 / 50000) + 1 / 30000 ≤ 1 / 25000 :=
      q_div_mul_div_add_div_le 1 100 1 50000 1 30000 1 25000 rfl rfl rfl rfl rfl
    exact (abs_sub _ _).trans ((add_le_add hA hP).trans (by rw [add_comm]; exact hC))
  have hLTr : ∀ a : Fin 2, TransInv 0 (1 / 16) 0 (TB + 1 / 80) 0 (2 / 10)
      (learned.transitions.get a) := fun a => by
    by_cases hEq : a = act
    · rw [hEq, hML.1]
      have h1 := hTrU.1; simp only [↓reduceIte, hR0, abs_zero] at h1
      have hRB' : |numerical32 (trAct.updateCosted defaultPlannerStepSize zPrev
          zNext r).val.rewardBias.value| ≤ 2 / 10 :=
        q_rb_contract hRBUpd (hInv.tr act).rewB
          (q_div_le_div_mul_div 1 25000 1 100 2 10 rfl rfl rfl rfl)
      exact ⟨h1.diagW, h1.rankIn, h1.rankOut, h1.bias, h1.rewW, hRB'⟩
    · rw [hML.2.1 a hEq]
      exact transInv_mono (hInv.tr a) le_rfl le_rfl le_rfl
        (le_add_of_nonneg_right (q_div_nn 1 80)) le_rfl le_rfl
  have hLTrA2 :
      RMin - 2 / 1000 ≤ s3 * numerical32 (learned.transitions.get a2).rewardBias.value ∧
      s3 * numerical32 (learned.transitions.get a2).rewardBias.value ≤ 18 / 100 ∧
      |numerical32 (learned.transitions.get (otherFin2 a2)).rewardBias.value| ≤ 15 / 1000 := by
    have hM1 : learned.transitions.get act =
        (trAct.updateCosted defaultPlannerStepSize zPrev zNext r).val := hML.1
    have hM2 : ∀ a : Fin 2, a ≠ act →
        learned.transitions.get a = st.transitions.get a := hML.2.1
    rcases fin2_eq_or_eq_other a2 act with rfl | rfl
    · have hO : learned.transitions.get (otherFin2 act) = st.transitions.get (otherFin2 act) :=
        hM2 (otherFin2 act) (otherFin2_ne act)
      have hLo : RMin ≤ s3 * numerical32 trAct.rewardBias.value := hInv.trA2Lo
      have hHi : s3 * numerical32 trAct.rewardBias.value ≤ 18 / 100 := hInv.trA2Hi
      rw [hO, hM1]
      have hU := q_abs_sub_sgn hS3 hRBUpd
      rw [mul_left_comm s3 (99 / 100)] at hU
      have hU1 : (99 / 100) * (s3 * numerical32 trAct.rewardBias.value) - 1 / 25000 ≤
          s3 * numerical32
            (trAct.updateCosted defaultPlannerStepSize zPrev zNext r).val.rewardBias.value :=
        sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp (abs_le.mp hU).1)
      have hU2 : s3 * numerical32
            (trAct.updateCosted defaultPlannerStepSize zPrev zNext r).val.rewardBias.value ≤
          (99 / 100) * (s3 * numerical32 trAct.rewardBias.value) + 1 / 25000 := by
        have h := sub_le_iff_le_add.mp (abs_le.mp hU).2
        rwa [add_comm] at h
      have hSubLo : RMin - 2 / 1000 ≤
          (99 / 100) * (s3 * numerical32 trAct.rewardBias.value) - 1 / 25000 := by
        have hEq99 : (99 / 100 : ℚ) * (s3 * numerical32 trAct.rewardBias.value) =
            s3 * numerical32 trAct.rewardBias.value -
              (1 / 100) * (s3 * numerical32 trAct.rewardBias.value) := by
          have h1 : (1 : ℚ) - 1 / 100 = 99 / 100 := (eq_sub_of_add_eq q_99p01).symm
          rw [← h1, sub_mul, one_mul]
        rw [hEq99, sub_sub]
        have hSlip : (1 / 100 : ℚ) * (s3 * numerical32 trAct.rewardBias.value) + 1 / 25000 ≤
            2 / 1000 :=
          (add_le_add (mul_le_mul_of_nonneg_left hHi (q_div_nn 1 100)) le_rfl).trans
            (q_div_mul_div_add_div_le 1 100 18 100 1 25000 2 1000 rfl rfl rfl rfl rfl)
        exact sub_le_sub hLo hSlip
      have hSubHi : (99 / 100) * (s3 * numerical32 trAct.rewardBias.value) + 1 / 25000 ≤
          18 / 100 :=
        (add_le_add (mul_le_mul_of_nonneg_left hHi (q_div_nn 99 100)) le_rfl).trans
          (q_div_mul_div_add_div_le 99 100 18 100 1 25000 18 100 rfl rfl rfl rfl rfl)
      exact ⟨hSubLo.trans hU1, hU2.trans hSubHi, hInv.trOth⟩
    · have hA : learned.transitions.get a2 = st.transitions.get a2 :=
        hM2 a2 (fun h => otherFin2_ne a2 h.symm)
      have hOth : |numerical32 trAct.rewardBias.value| ≤ 15 / 1000 := hInv.trOth
      rw [hA, hM1]
      exact ⟨(sub_le_self RMin (q_div_nn 2 1000)).trans hInv.trA2Lo, hInv.trA2Hi,
        q_rb_contract hRBUpd hOth (q_div_le_div_mul_div 1 25000 1 100 15 1000 rfl rfl rfl rfl)⟩
  have hLOpt : ∀ o : Fin 4, OptRewardInv (OW + 1 / 10000) (OB + 4 / 100) (1 / 4000)
      ((3 / 4) * (OTrB + 1 + 1 / 50000) + 1 / 50000) (learned.smdpOptions.get o) := by
    intro o; rw [hML.2.2.1 o]
    change OptRewardInv _ _ _ _ (((st.smdpOptions.get o).updateCosted .retrace
      defaultPlannerLambda defaultPlannerStepSize (optTgt.get o) beh
      ((v2OptionTermProbs probeCfg).get o) ((v2OptionNextPolicies probeCfg mask zNext).get o)
      zPrev zNext act r).val)
    rw [v2OptionTermProbs_get o, v2OptionNextPolicies_get mask zNext o]
    have hDGe : (0 : ℚ) + 2 * (16 * OW + OB) + 1 / 1000 ≤ 11 / 10 := by
      rw [zero_add]
      have h16 : (16 : ℚ) * OW ≤ 16 / 2000 := by
        have h := mul_le_mul_of_nonneg_left hOWLe (Nat.cast_nonneg 16)
        rwa [mul_one_div] at h
      have hSum : 16 * OW + OB ≤ 508 / 1000 :=
        (add_le_add h16 hOBLe).trans (q_div_add_div_le 16 2000 5 10 508 1000 rfl rfl rfl rfl)
      have h2S : 2 * (16 * OW + OB) ≤ 1016 / 1000 := by
        have h := mul_le_mul_of_nonneg_left hSum zero_le_two
        rw [← mul_div_assoc] at h
        exact h.trans (by
          change ((2 : Nat) : ℚ) * ((508 : Nat) : ℚ) / ((1000 : Nat) : ℚ) ≤ _
          rw [← Nat.cast_mul]; exact le_rfl)
      exact (add_le_add h2S le_rfl).trans
        (q_div_add_div_le 1016 1000 1 1000 11 10 rfl rfl rfl rfl)
    have hU := smdpOptionModel_update_reward_inv (st.smdpOptions.get o)
      (st.optionsGammaAligned o) mask o (optTgt.get o) beh zPrev zNext act r 0 OW OB OTrW OTrB 0
      (11 / 10) (hInv.opt o) (by rw [hR0, abs_zero]) (fun i => by rw [hZP i, abs_zero])
      zero_le_one hOWNN (hOWLe.trans (q_div_le_nat 1 2000 2 rfl rfl))
      (hOBLe.trans (q_div_le_nat 5 10 5 rfl rfl))
      (hOTrWLe.trans (q_div_le_nat 1 4000 3 rfl rfl))
      (hOTrBLe.trans (q_div_le_nat 22 10 3 rfl rfl))
      hDGe (q_div_le_nat 11 10 40 rfl rfl)
    have h0111 : (1 / 100 : ℚ) * (11 / 10) = 11 / 1000 := by
      rw [div_mul_div_comm, one_mul]
      exact congrArg ((11 : ℚ) / ·) (by
        change ((100 : Nat) : ℚ) * ((10 : Nat) : ℚ) = ((1000 : Nat) : ℚ)
        rw [← Nat.cast_mul])
    have hOWM : OW + (1 / 100) * (11 / 10) * (OTrW + 0 + 1 / 50000) + 1 / 35000 ≤
        OW + 1 / 10000 := by
      rw [add_zero, h0111, add_assoc]
      have h1 : OTrW + 1 / 50000 ≤ 27 / 100000 :=
        (add_le_add hOTrWLe le_rfl).trans
          (q_div_add_div_le 1 4000 1 50000 27 100000 rfl rfl rfl rfl)
      exact add_le_add le_rfl
        ((add_le_add (mul_le_mul_of_nonneg_left h1 (q_div_nn 11 1000)) le_rfl).trans
          (q_div_mul_div_add_div_le 11 1000 27 100000 1 35000 1 10000 rfl rfl rfl rfl rfl))
    have hOBM : OB + (1 / 100) * (11 / 10) * (OTrB + 1 + 1 / 50000) + 1 / 35000 ≤
        OB + 4 / 100 := by
      rw [h0111, add_assoc]
      have h1 : OTrB + 1 ≤ 32 / 10 := by
        have h := add_le_add hOTrBLe (le_rfl : (1 : ℚ) ≤ 1)
        exact h.trans (by
          rw [show (1 : ℚ) = (10 : Nat) / (10 : Nat) from (div_self (q_pos 10 rfl).ne').symm]
          exact q_div_add_div_le 22 10 10 10 32 10 rfl rfl rfl rfl)
      have h2 : OTrB + 1 + 1 / 50000 ≤ 33 / 10 :=
        (add_le_add h1 le_rfl).trans (q_div_add_div_le 32 10 1 50000 33 10 rfl rfl rfl rfl)
      exact add_le_add le_rfl
        ((add_le_add (mul_le_mul_of_nonneg_left h2 (q_div_nn 11 1000)) le_rfl).trans
          (q_div_mul_div_add_div_le 11 1000 33 10 1 35000 4 100 rfl rfl rfl rfl rfl))
    have hOTWM : (3 / 4) * (OTrW + 0 + 1 / 50000) + 1 / 50000 ≤ 1 / 4000 := by
      rw [add_zero]
      have h1 : OTrW + 1 / 50000 ≤ 27 / 100000 :=
        (add_le_add hOTrWLe le_rfl).trans
          (q_div_add_div_le 1 4000 1 50000 27 100000 rfl rfl rfl rfl)
      exact (add_le_add (mul_le_mul_of_nonneg_left h1 (q_div_nn 3 4)) le_rfl).trans
        (q_div_mul_div_add_div_le 3 4 27 100000 1 50000 1 4000 rfl rfl rfl rfl rfl)
    exact optRewardInv_mono hU hOWM hOBM hOTWM le_rfl
  have hTcB : 0 ≤ numerical32 realTc.value ∧ numerical32 realTc.value ≤ 801 / 1000 :=
    retraceWeight_default_bounds tgt beh
  have hVNext : numerical32 (st.stateValue.eval zNext).value =
      numerical32 st.stateValue.bias.value :=
    linearHead_eval16_zeroWeights st.stateValue zNext hInv.vZW
  have hRTApprox := bellmanTarget_approx r (st.stateValue.eval zNext)
    (by rw [hR0, abs_zero]; exact Nat.cast_nonneg 40)
    (by rw [hVNext]; exact hInv.vAbs.trans (hVAbsLe.trans (q_div_le_nat 5 10 20 rfl rfl)))
  have hRT0 : |numerical32 realTgt.value - (127 / 128) * numerical32 st.stateValue.bias.value| ≤
      1 / 50000 := by
    simpa only [hR0, zero_add, hVNext] using hRTApprox
  have hRTAbs' : |numerical32 realTgt.value| ≤ VAbs + 1 / 50000 := by
    have h127 : |(127 / 128 : ℚ) * numerical32 st.stateValue.bias.value| ≤ VAbs := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℚ) ≤ 127 / 128 from q_div_nn 127 128)]
      exact q_mul_le_of_nonneg (q_div_nn 127 128) (q_div_le_nat 127 128 1 rfl rfl) hVAbsNN
        hInv.vAbs
    exact plan_q_abs_le_of_sub hRT0 h127
  have hQBA : ∀ a : Fin 2, |numerical32 (st.actionValues.get a).bias.value| ≤ 1 := fun a => by
    rcases fin2_eq_or_eq_other a2 a with rfl | rfl
    · exact q_abs_of_sgn_bounds hS3 hInv.qA2Lo hInv.qA2Hi
        (hQLoLe.trans (q_div_le_nat 1 10 1 rfl rfl))
        (hQHiLe.trans (q_div_le_nat 4 10 1 rfl rfl))
    · exact q_abs_of_sgn_bounds hS3 hInv.qOthLo hInv.qOthHi
        (hQLoLe.trans (q_div_le_nat 1 10 1 rfl rfl))
        (hQHiLe.trans (q_div_le_nat 4 10 1 rfl rfl))
  have hQTBA : ∀ a : Fin 2, |numerical32 (st.actionValueTraces.get a).bias.value| ≤ eQHi :=
    fun a => abs_le.mpr ⟨(neg_le_neg hEQHiLo).trans (hInv.qTBLo a), hInv.qTBHi a⟩
  have hTot38 : VAbs + 1 / 50000 + 16 * 0 + 1 ≤ 38 := by
    rw [mul_zero, add_zero]
    have h1 : VAbs + 1 / 50000 ≤ 1 :=
      (add_le_add hVAbsLe le_rfl).trans (q_div_add_div_le_nat 5 10 1 50000 1 rfl rfl rfl)
    exact (add_le_add h1 le_rfl).trans (by
      change ((1 : Nat) : ℚ) + ((1 : Nat) : ℚ) ≤ ((38 : Nat) : ℚ)
      rw [← Nat.cast_add]; exact Nat.cast_le.mpr (Nat.le_of_ble_eq_true rfl))
  have hQU := updateRealActionValues_bounds realTc st.actionValues st.actionValueTraces zPrev act
    realTgt 0 1 0 eQHi (VAbs + 1 / 50000)
    (fun a => headZeroWeights_abs_zero (hInv.qZW a)) hQBA
    (fun a => traceZeroWeights_abs_zero (hInv.qTZ a)) hQTBA hRTAbs'
    zero_le_two (Nat.cast_le.mpr (Nat.le_of_ble_eq_true rfl)) (Nat.cast_nonneg 3) hEQHiLe hTot38
  have hVU := updateRealStateValue_bounds realTc realRho st.stateValue st.stateValueTrace zPrev
    realTgt 0 VAbs 0 eVHi (VAbs + 1 / 50000) hTcB.2
    (headZeroWeights_abs_zero hInv.vZW) hInv.vAbs
    (traceZeroWeights_abs_zero hInv.vTZ) hInv.vTBLo hInv.vTBHi hEVHiNN
    hRTAbs' zero_le_two (hVAbsLe.trans (q_div_le_nat 5 10 10 rfl rfl)) (Nat.cast_nonneg 3)
    (hEVHiLe.trans (q_div_le_nat 35 10 4 rfl rfl))
    ((add_le_add le_rfl (hVAbsLe.trans (q_div_le_nat 5 10 1 rfl rfl))).trans hTot38)
  dsimp only at hQU hVU
  have hQPred : numerical32 ((st.actionValues.get act).eval zPrev).value =
      numerical32 (st.actionValues.get act).bias.value := hQU.2.2.2.2.2.2.2.2.2 (hInv.qZW act)
  have hVPred : numerical32 (st.stateValue.eval zPrev).value =
      numerical32 st.stateValue.bias.value := hVU.2.2.2.2.2.2.2 hInv.vZW
  have hDeltaQ : |numerical32 realTgt.value - numerical32 (st.actionValues.get act).bias.value| ≤
      VAbs + QLo := by
    have hRT := q_abs_sub_sgn hS3 hRT0
    rw [mul_left_comm s3 (127 / 128)] at hRT
    have hQAct : -QLo ≤ s3 * numerical32 (st.actionValues.get act).bias.value ∧
        s3 * numerical32 (st.actionValues.get act).bias.value ≤ QHi := by
      rcases fin2_eq_or_eq_other a2 act with rfl | rfl
      · exact ⟨hInv.qA2Lo, hInv.qA2Hi⟩
      · exact ⟨hInv.qOthLo, hInv.qOthHi⟩
    have hSVHi : s3 * numerical32 st.stateValue.bias.value ≤ VAbs :=
      (abs_le.mp (by rw [q_abs_mul_sgn hS3]; exact hInv.vAbs)).2
    have hRTHi : s3 * numerical32 realTgt.value ≤ VAbs := by
      have h1 : s3 * numerical32 realTgt.value ≤
          (127 / 128) * (s3 * numerical32 st.stateValue.bias.value) + 1 / 50000 := by
        have h := sub_le_iff_le_add.mp (abs_le.mp hRT).2
        rwa [add_comm] at h
      have h2 : (127 / 128 : ℚ) * (s3 * numerical32 st.stateValue.bias.value) ≤
          (127 / 128) * VAbs := mul_le_mul_of_nonneg_left hSVHi (q_div_nn 127 128)
      have h3 : (1 / 50000 : ℚ) ≤ (1 / 128) * VAbs :=
        (q_div_le_div_mul_div 1 50000 1 128 1 100 rfl rfl rfl rfl).trans
          (mul_le_mul_of_nonneg_left hVAbsGe (q_div_nn 1 128))
      have h4 := add_le_add h2 h3
      rw [← add_mul, q_127p1, one_mul] at h4
      exact h1.trans h4
    have hRTLo : -(VNeg + 1 / 50000) ≤ s3 * numerical32 realTgt.value := by
      have h1 : (127 / 128) * (s3 * numerical32 st.stateValue.bias.value) - 1 / 50000 ≤
          s3 * numerical32 realTgt.value :=
        sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp (abs_le.mp hRT).1)
      have h127 := q_mul_ge_neg_of_nonneg (q_div_nn 127 128) (q_div_le_nat 127 128 1 rfl rfl)
        hVNegNN hInv.vNeg
      have hEq : -(VNeg + 1 / 50000 : ℚ) = -VNeg - 1 / 50000 := by rw [neg_add, ← sub_eq_add_neg]
      exact (hEq ▸ sub_le_sub_right h127 _).trans h1
    rw [← q_abs_mul_sgn hS3, mul_sub]
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h1 := sub_le_sub hRTLo hQAct.2
      have hEq : -(VNeg + 1 / 50000 : ℚ) - QHi = -(QHi + VNeg + 1 / 50000) := by
        rw [neg_add, neg_add, neg_add, sub_eq_add_neg, add_right_comm (-VNeg), add_comm (-VNeg)]
      rw [hEq] at h1
      exact (neg_le_neg hDQDom).trans h1
    · have h1 := sub_le_sub hRTHi hQAct.1
      rwa [sub_neg_eq_add] at h1
  have hQTB' : (∀ a : Fin 2, -(1 / 1000) ≤ numerical32 (qRes.2.get a).bias.value) ∧
      (∀ a : Fin 2, numerical32 (qRes.2.get a).bias.value ≤ (8 / 10) * eQHi + 1 + 1 / 50000) ∧
      |numerical32 (qRes.2.get a2).bias.value -
        numerical32 (qRes.2.get (otherFin2 a2)).bias.value| ≤
        (8 / 10) * eQDiff + 1 + 2 / 50000 := by
    have hGammaTc : 0 ≤ (127 / 128) * numerical32 realTc.value ∧
        (127 / 128) * numerical32 realTc.value ≤ 8 / 10 :=
      ⟨mul_nonneg (q_div_nn 127 128) hTcB.1,
       (mul_le_mul_of_nonneg_left hTcB.2 (q_div_nn 127 128)).trans
         (q_div_mul_div_le 127 128 801 1000 8 10 rfl rfl rfl rfl)⟩
    have hQUB : ∀ a : Fin 2, |numerical32 (qRes.2.get a).bias.value -
        ((127 / 128) * numerical32 realTc.value *
          numerical32 (st.actionValueTraces.get a).bias.value +
          if a = act then 1 else 0)| ≤ 1 / 50000 := hQU.1
    refine ⟨fun a => ?_, fun a => ?_, ?_⟩
    · have h1 : (127 / 128) * numerical32 realTc.value *
          numerical32 (st.actionValueTraces.get a).bias.value +
          (if a = act then 1 else 0) - 1 / 50000 ≤ numerical32 (qRes.2.get a).bias.value :=
        sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp (abs_le.mp (hQUB a)).1)
      have hP : -((8 / 10 : ℚ) * (1 / 1000)) ≤ (127 / 128) * numerical32 realTc.value *
          numerical32 (st.actionValueTraces.get a).bias.value := by
        have hM1 := mul_le_mul_of_nonneg_left (hInv.qTBLo a) hGammaTc.1
        rw [mul_neg] at hM1
        have hM2 := neg_le_neg (mul_le_mul_of_nonneg_right hGammaTc.2 (q_div_nn 1 1000))
        exact hM2.trans hM1
      have hIfNN : (0 : ℚ) ≤ if a = act then 1 else 0 := by
        split_ifs
        · exact zero_le_one
        · exact le_rfl
      have hC : (8 / 10 : ℚ) * (1 / 1000) + 1 / 50000 ≤ 1 / 1000 :=
        q_div_mul_div_add_div_le 8 10 1 1000 1 50000 1 1000 rfl rfl rfl rfl rfl
      have hLo : -(1 / 1000 : ℚ) ≤ -((8 / 10) * (1 / 1000)) + 0 - 1 / 50000 := by
        rw [add_zero, sub_eq_add_neg, ← neg_add]
        exact neg_le_neg hC
      exact hLo.trans ((sub_le_sub_right (add_le_add hP hIfNN) _).trans h1)
    · have h1 : numerical32 (qRes.2.get a).bias.value ≤
          (127 / 128) * numerical32 realTc.value *
            numerical32 (st.actionValueTraces.get a).bias.value +
            (if a = act then 1 else 0) + 1 / 50000 := by
        have h := sub_le_iff_le_add.mp (abs_le.mp (hQUB a)).2
        rwa [add_comm] at h
      have hP : (127 / 128) * numerical32 realTc.value *
          numerical32 (st.actionValueTraces.get a).bias.value ≤ (8 / 10) * eQHi :=
        (mul_le_mul_of_nonneg_left (hInv.qTBHi a) hGammaTc.1).trans
          (mul_le_mul_of_nonneg_right hGammaTc.2 hEQHiNN)
      have hIfLe : (if a = act then (1 : ℚ) else 0) ≤ 1 := by
        split_ifs
        · exact le_rfl
        · exact zero_le_one
      exact h1.trans (add_le_add (add_le_add hP hIfLe) le_rfl)
    · have h1 := hQUB a2
      have h2 := hQUB (otherFin2 a2)
      have hP : |(127 / 128) * numerical32 realTc.value *
          (numerical32 (st.actionValueTraces.get a2).bias.value -
            numerical32 (st.actionValueTraces.get (otherFin2 a2)).bias.value)| ≤
          (8 / 10) * eQDiff := by
        rw [abs_mul, abs_of_nonneg hGammaTc.1]
        exact mul_le_mul hGammaTc.2 hInv.qTBDiff (abs_nonneg _) (q_div_nn 8 10)
      have hIfD : |(if a2 = act then (1 : ℚ) else 0) -
          (if otherFin2 a2 = act then (1 : ℚ) else 0)| ≤ 1 := by
        have hNeO : otherFin2 a2 ≠ a2 := otherFin2_ne a2
        rcases fin2_eq_or_eq_other a2 act with hEq | hEq
        · rw [hEq]; simp only [↓reduceIte, hNeO, sub_zero, abs_one, le_rfl]
        · have hNeO' : a2 ≠ otherFin2 a2 := fun h => hNeO h.symm
          rw [hEq]; simp only [↓reduceIte, hNeO', zero_sub, abs_neg, abs_one, le_rfl]
      set g := (127 / 128) * numerical32 realTc.value
      set t1 := g * numerical32 (st.actionValueTraces.get a2).bias.value +
          (if a2 = act then (1 : ℚ) else 0)
      set t2 := g * numerical32 (st.actionValueTraces.get (otherFin2 a2)).bias.value +
          (if otherFin2 a2 = act then (1 : ℚ) else 0)
      have hSubT : |t1 - t2| ≤ (8 / 10) * eQDiff + 1 := by
        have hIdT : t1 - t2 = g * (numerical32 (st.actionValueTraces.get a2).bias.value -
            numerical32 (st.actionValueTraces.get (otherFin2 a2)).bias.value) +
            ((if a2 = act then (1 : ℚ) else 0) -
              (if otherFin2 a2 = act then (1 : ℚ) else 0)) := by
          dsimp only [t1, t2]
          rw [mul_sub, add_sub_add_comm]
        rw [hIdT]
        exact (abs_add_le _ _).trans (add_le_add hP hIfD)
      have hIdD : numerical32 (qRes.2.get a2).bias.value -
          numerical32 (qRes.2.get (otherFin2 a2)).bias.value =
          (t1 - t2) + ((numerical32 (qRes.2.get a2).bias.value - t1) -
            (numerical32 (qRes.2.get (otherFin2 a2)).bias.value - t2)) := by
        rw [sub_sub_sub_comm, add_sub_cancel]
      rw [hIdD]
      have hErr2 : (1 / 50000 : ℚ) + 1 / 50000 ≤ 2 / 50000 :=
        q_div_add_div_le 1 50000 1 50000 2 50000 rfl rfl rfl rfl
      exact (abs_add_le _ _).trans
        (add_le_add hSubT ((abs_sub _ _).trans ((add_le_add h1 h2).trans hErr2)))
  have hQUBias : ∀ a : Fin 2, |numerical32 (qRes.1.get a).bias.value -
      (numerical32 (st.actionValues.get a).bias.value +
        (1 / 100) * (numerical32 realTgt.value -
          numerical32 (st.actionValues.get act).bias.value) *
          numerical32 (qRes.2.get a).bias.value)| ≤ 1 / 30000 := fun a => by
    have h1 : |numerical32 (qRes.1.get a).bias.value -
        (numerical32 (st.actionValues.get a).bias.value +
          (1 / 100) * (numerical32 realTgt.value -
            numerical32 ((st.actionValues.get act).eval zPrev).value) *
            numerical32 (qRes.2.get a).bias.value)| ≤ 1 / 30000 := hQU.2.2.2.2.2.1 a
    rw [hQPred] at h1; exact h1
  have hQShift : ∀ a : Fin 2, |numerical32 (qRes.1.get a).bias.value -
      numerical32 (st.actionValues.get a).bias.value| ≤
      (1 / 100) * (VAbs + QLo) * ((8 / 10) * eQHi + 1 + 1 / 50000) + 1 / 30000 := fun a => by
    have hTA : |numerical32 (qRes.2.get a).bias.value| ≤ (8 / 10) * eQHi + 1 + 1 / 50000 := by
      have hLo : -((8 / 10) * eQHi + 1 + 1 / 50000) ≤ -(1 / 1000) := by
        apply neg_le_neg
        have h1 : (1 / 1000 : ℚ) ≤ 1 := q_div_le_nat 1 1000 1 rfl rfl
        have h2 : (1 : ℚ) ≤ (8 / 10) * eQHi + 1 :=
          le_add_of_nonneg_left (mul_nonneg (q_div_nn 8 10) hEQHiNN)
        exact h1.trans (h2.trans (le_add_of_nonneg_right (q_div_nn 1 50000)))
      exact abs_le.mpr ⟨hLo.trans (hQTB'.1 a), hQTB'.2.1 a⟩
    have hP : |(1 / 100) * (numerical32 realTgt.value -
        numerical32 (st.actionValues.get act).bias.value) *
        numerical32 (qRes.2.get a).bias.value| ≤
        (1 / 100) * (VAbs + QLo) * ((8 / 10) * eQHi + 1 + 1 / 50000) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℚ) ≤ 1 / 100 from q_div_nn 1 100),
        mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hDeltaQ hTA (abs_nonneg _) (add_nonneg hVAbsNN hQLoNN)) (q_div_nn 1 100)
    exact q_shift_of_upd (hQUBias a) hP
  have hQGap : gap - (1 / 100) * (VAbs + QLo) * ((8 / 10) * eQDiff + 1 + 2 / 50000) - 2 / 30000 ≤
      s3 * (numerical32 (qRes.1.get a2).bias.value -
        numerical32 (qRes.1.get (otherFin2 a2)).bias.value) := by
    have hA1 := hQUBias a2
    have hA2 := hQUBias (otherFin2 a2)
    have hP : |(1 / 100) * (numerical32 realTgt.value -
        numerical32 (st.actionValues.get act).bias.value) *
        (numerical32 (qRes.2.get a2).bias.value -
          numerical32 (qRes.2.get (otherFin2 a2)).bias.value)| ≤
        (1 / 100) * (VAbs + QLo) * ((8 / 10) * eQDiff + 1 + 2 / 50000) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℚ) ≤ 1 / 100 from q_div_nn 1 100),
        mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hDeltaQ hQTB'.2.2 (abs_nonneg _) (add_nonneg hVAbsNN hQLoNN)) (q_div_nn 1 100)
    set q1 := numerical32 (st.actionValues.get a2).bias.value
    set q2 := numerical32 (st.actionValues.get (otherFin2 a2)).bias.value
    set q1' := numerical32 (qRes.1.get a2).bias.value
    set q2' := numerical32 (qRes.1.get (otherFin2 a2)).bias.value
    set d := (1 / 100) * (numerical32 realTgt.value -
        numerical32 (st.actionValues.get act).bias.value)
    set e1 := numerical32 (qRes.2.get a2).bias.value
    set e2 := numerical32 (qRes.2.get (otherFin2 a2)).bias.value
    have hDiffE : |(q1' - q2') - (q1 - q2)| ≤
        (1 / 100) * (VAbs + QLo) * ((8 / 10) * eQDiff + 1 + 2 / 50000) + 2 / 30000 := by
      have hId : (q1' - q2') - (q1 - q2) =
          d * (e1 - e2) + ((q1' - (q1 + d * e1)) - (q2' - (q2 + d * e2))) := by
        have h1 : q1' - q1 = d * e1 + (q1' - (q1 + d * e1)) := by
          rw [sub_add_eq_sub_sub, add_sub_cancel]
        have h2 : q2' - q2 = d * e2 + (q2' - (q2 + d * e2)) := by
          rw [sub_add_eq_sub_sub, add_sub_cancel]
        rw [sub_sub_sub_comm, h1, h2, mul_sub, add_sub_add_comm]
      rw [hId]
      have h23 : (1 / 30000 : ℚ) + 1 / 30000 ≤ 2 / 30000 :=
        q_div_add_div_le 1 30000 1 30000 2 30000 rfl rfl rfl rfl
      exact (abs_add_le _ _).trans
        (add_le_add hP ((abs_sub _ _).trans ((add_le_add hA1 hA2).trans h23)))
    have hS := q_abs_sub_sgn hS3 hDiffE
    have h1 : s3 * (q1 - q2) -
        ((1 / 100) * (VAbs + QLo) * ((8 / 10) * eQDiff + 1 + 2 / 50000) + 2 / 30000) ≤
        s3 * (q1' - q2') :=
      sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp (abs_le.mp hS).1)
    rw [← sub_sub] at h1
    exact (sub_le_sub_right (sub_le_sub_right hInv.gapH _) _).trans h1
  have hVShift : |numerical32 vRes.1.bias.value - numerical32 st.stateValue.bias.value| ≤
      2 / 10000 := by
    have hA : |numerical32 vRes.1.bias.value - (numerical32 st.stateValue.bias.value +
        (1 / 100) * (numerical32 realTgt.value - numerical32 st.stateValue.bias.value) *
          numerical32 vRes.2.bias.value)| ≤ 1 / 30000 := by
      have h1 : |numerical32 vRes.1.bias.value - (numerical32 st.stateValue.bias.value +
          (1 / 100) * (numerical32 realTgt.value - numerical32 (st.stateValue.eval zPrev).value) *
            numerical32 vRes.2.bias.value)| ≤ 1 / 30000 := hVU.2.2.2.1
      rw [hVPred] at h1; exact h1
    have hVD : |numerical32 realTgt.value - numerical32 st.stateValue.bias.value| ≤
        (1 / 128) * VAbs + 1 / 50000 := by
      have hId : numerical32 realTgt.value - numerical32 st.stateValue.bias.value =
          (numerical32 realTgt.value - (127 / 128) * numerical32 st.stateValue.bias.value) -
          (1 / 128) * numerical32 st.stateValue.bias.value := by
        have h1 : (127 / 128 : ℚ) * numerical32 st.stateValue.bias.value +
            (1 / 128) * numerical32 st.stateValue.bias.value =
            numerical32 st.stateValue.bias.value := by
          rw [← add_mul, q_127p1, one_mul]
        rw [sub_sub, h1]
      rw [hId, add_comm]
      have h128 : |(1 / 128 : ℚ) * numerical32 st.stateValue.bias.value| ≤ (1 / 128) * VAbs := by
        rw [abs_mul, abs_of_nonneg (show (0 : ℚ) ≤ 1 / 128 from q_div_nn 1 128)]
        exact mul_le_mul_of_nonneg_left hInv.vAbs (q_div_nn 1 128)
      exact (abs_sub _ _).trans (add_le_add hRT0 h128)
    have hVTLo : -(1 / 1000) ≤ numerical32 vRes.2.bias.value := hVU.1.1
    have hVTHi : numerical32 vRes.2.bias.value ≤ (4 / 5) * eVHi + 1 + 1 / 50000 := hVU.1.2
    have hVT : |numerical32 vRes.2.bias.value| ≤ 4 := by
      have hLo : -(4 : ℚ) ≤ -(1 / 1000) := neg_le_neg (q_div_le_nat 1 1000 4 rfl rfl)
      have hHi : (4 / 5) * eVHi + 1 + 1 / 50000 ≤ 4 := by
        have h1 : (4 / 5) * eVHi ≤ 28 / 10 :=
          (mul_le_mul_of_nonneg_left hEVHiLe (q_div_nn 4 5)).trans
            (q_div_mul_div_le 4 5 35 10 28 10 rfl rfl rfl rfl)
        have h2 : (28 / 10 : ℚ) + 1 ≤ 38 / 10 := by
          rw [show (1 : ℚ) = (10 : Nat) / (10 : Nat) from (div_self (q_pos 10 rfl).ne').symm]
          exact q_div_add_div_le 28 10 10 10 38 10 rfl rfl rfl rfl
        exact (add_le_add ((add_le_add h1 le_rfl).trans h2) le_rfl).trans
          (q_div_add_div_le_nat 38 10 1 50000 4 rfl rfl rfl)
      exact abs_le.mpr ⟨hLo.trans hVTLo, hVTHi.trans hHi⟩
    have hP : |(1 / 100) * (numerical32 realTgt.value - numerical32 st.stateValue.bias.value) *
        numerical32 vRes.2.bias.value| ≤ 16 / 100000 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℚ) ≤ 1 / 100 from q_div_nn 1 100),
        mul_assoc]
      have hVD5 : (1 / 128) * VAbs + 1 / 50000 ≤ 4 / 1000 :=
        (add_le_add (mul_le_mul_of_nonneg_left hVAbsLe (q_div_nn 1 128)) le_rfl).trans
          (q_div_mul_div_add_div_le 1 128 5 10 1 50000 4 1000 rfl rfl rfl rfl rfl)
      have hM : |numerical32 realTgt.value - numerical32 st.stateValue.bias.value| *
          |numerical32 vRes.2.bias.value| ≤ (4 / 1000) * 4 :=
        mul_le_mul (hVD.trans hVD5) hVT (abs_nonneg _) (q_div_nn 4 1000)
      have h44 : (4 / 1000 : ℚ) * 4 ≤ 16 / 1000 := by
        rw [div_mul_eq_mul_div]
        change ((4 : Nat) : ℚ) * ((4 : Nat) : ℚ) / ((1000 : Nat) : ℚ) ≤ _
        rw [← Nat.cast_mul]; exact le_rfl
      exact (mul_le_mul_of_nonneg_left (hM.trans h44) (q_div_nn 1 100)).trans
        (q_div_mul_div_le 1 100 16 1000 16 100000 rfl rfl rfl rfl)
    exact (q_shift_of_upd hA hP).trans
      (q_div_add_div_le 16 100000 1 30000 2 10000 rfl rfl rfl rfl)
  have hPush := querySet_push_eq st.queries probeCfg.plannerConfig.queryCapacityPos ⟨zPrev, act⟩
    (by rw [hInv.popEq]; exact hPopLt)
  have hALQ : afterLearn.queries =
      st.queries.push probeCfg.plannerConfig.queryCapacityPos ⟨zPrev, act⟩ :=
    congrArg (fun qs => qs.push probeCfg.plannerConfig.queryCapacityPos ⟨zPrev, act⟩)
      hML.2.2.2.1
  have hQTZ : ∀ a : Fin 2, TraceZeroWeights (qRes.2.get a) := fun a i =>
    hQU.2.2.2.1 a i (hInv.qTZ a i) (Or.inr (hZP i))
  have hVTZ : TraceZeroWeights vRes.2 := fun i => hVU.2.2.1 i (hInv.vTZ i) (hZP i)
  have hPlanEq : (smdpLearnAndPlanCosted st (v2OptionPolicy probeCfg mask) inp).val.1 =
      (runSmdpBackupsCosted 4 afterLearn (v2OptionPolicy probeCfg mask)).val.1 := by
    have hF := smdpLearnAndPlan_fields st (v2OptionPolicy probeCfg mask) inp
    dsimp only at hF
    rw [hML.2.2.2.2.1, hML.2.2.2.2.2.1, hML.2.2.2.2.2.2.1, hML.2.2.2.2.2.2.2.1] at hF
    exact hF
  have hALPop : afterLearn.queries.populatedCount = pop + 1 :=
    (congrArg QuerySet.populatedCount hALQ).trans (hPush.1.trans (by rw [hInv.popEq]))
  have hALEnt : ∀ k : Fin 16, k.val < pop + 1 →
      ZeroLatentVec (afterLearn.queries.entries.get k).latent := by
    intro k hk
    by_cases hLt : k.val < pop
    · have hE : afterLearn.queries.entries.get k = st.queries.entries.get k :=
        (congrArg (fun qs => qs.entries.get k) hALQ).trans
          (hPush.2.2.2.2 k (by rw [hInv.popEq]; exact hLt))
      rw [hE]; exact hInv.ent k hLt
    · have hEqK : k.val = st.queries.populatedCount := by rw [hInv.popEq]; omega
      have hE : afterLearn.queries.entries.get k = ⟨zPrev, act⟩ :=
        (congrArg (fun qs => qs.entries.get k) hALQ).trans
          ((congrArg (fun idx => (st.queries.push probeCfg.plannerConfig.queryCapacityPos
            ⟨zPrev, act⟩).entries.get idx) (Fin.ext hEqK)).trans hPush.2.2.2.1)
      rw [hE]; exact hZP
  have hVAbs' : |numerical32 vRes.1.bias.value| ≤ VAbs + 2 / 10000 :=
    plan_q_abs_le_of_sub hVShift hInv.vAbs
  have hVNeg' : -(VNeg + 2 / 10000) ≤ s3 * numerical32 vRes.1.bias.value :=
    q_sgn_lower_shift hS3 hVShift hInv.vNeg
  have hQA2Hi' : s3 * numerical32 (qRes.1.get a2).bias.value ≤
      QHi + (1 / 100) * (VAbs + QLo) * ((8 / 10) * eQHi + 1 + 1 / 50000) + 1 / 30000 := by
    rw [add_assoc]; exact q_sgn_upper_shift hS3 (hQShift a2) hInv.qA2Hi
  have hQA2Lo' : -(QLo + (1 / 100) * (VAbs + QLo) * ((8 / 10) * eQHi + 1 + 1 / 50000) +
      1 / 30000) ≤ s3 * numerical32 (qRes.1.get a2).bias.value := by
    rw [add_assoc]; exact q_sgn_lower_shift hS3 (hQShift a2) hInv.qA2Lo
  have hQOthHi' : s3 * numerical32 (qRes.1.get (otherFin2 a2)).bias.value ≤
      QHi + (1 / 100) * (VAbs + QLo) * ((8 / 10) * eQHi + 1 + 1 / 50000) + 1 / 30000 := by
    rw [add_assoc]; exact q_sgn_upper_shift hS3 (hQShift (otherFin2 a2)) hInv.qOthHi
  have hQOthLo' : -(QLo + (1 / 100) * (VAbs + QLo) * ((8 / 10) * eQHi + 1 + 1 / 50000) +
      1 / 30000) ≤ s3 * numerical32 (qRes.1.get (otherFin2 a2)).bias.value := by
    rw [add_assoc]; exact q_sgn_lower_shift hS3 (hQShift (otherFin2 a2)) hInv.qOthLo
  exact ⟨hML.2.2.2.2.2.2.2.2, hPlanEq,
    ⟨hALPop, hALEnt, hLTr, hLTrA2.1, hLTrA2.2.1, hLTrA2.2.2, hLOpt,
     fun i => (hVU.2.2.2.2.2.1 i (hVTZ i)).trans (hInv.vZW i), hVTZ,
     hVAbs', hVNeg', hVU.1.1, hVU.1.2,
     fun a i => (hQU.2.2.2.2.2.2.2.1 a i (hQTZ a i)).trans (hInv.qZW a i), hQTZ,
     hQA2Hi', hQA2Lo', hQOthHi', hQOthLo', hQGap, hQTB'.1, hQTB'.2.1, hQTB'.2.2⟩⟩

theorem regime_zeroReward_step
    (st : SmdpPlannerState probeCfg.plannerConfig)
    (a2 act : Fin 2) (s3 : ℚ) (hS3 : s3 = 1 ∨ s3 = -1)
    (zPrev zNext : LatentVec 16) (hZP : ZeroLatentVec zPrev)
    (mask : ActionMask probeCfg.maxActions) (r : ModelReward) (hR0 : numerical32 r.value = 0)
    (beh tgt : UnitProb) (optTgt : Vector UnitProb 4) (ext : Vector LatentScalar 4)
    (trEv : TrackEvent probeCfg.plannerConfig.model.optionCount)
    (pop : Nat) (hPopLt : pop < 16)
    (TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo gap eVHi eQHi eQDiff : ℚ)
    (TB' RMin' OW' OB' OTrW' OTrB' VAbs' VNeg' QHi' QLo' gap' eVHi' eQHi' eQDiff' : ℚ)
    (M dV dN dH dL dG : ℚ)
    (hTBLe : TB ≤ 3 / 80) (hRMin : 146 / 1000 ≤ RMin)
    (hOWNN : 0 ≤ OW) (hOWLe : OW ≤ 1 / 2000) (hOBLe : OB ≤ 5 / 10)
    (hOTrWNN : 0 ≤ OTrW) (hOTrWLe : OTrW ≤ 1 / 4000)
    (hOTrBNN : 0 ≤ OTrB) (hOTrBLe : OTrB ≤ 22 / 10)
    (hVAbsGe : 1 / 100 ≤ VAbs) (hVAbsLe : VAbs ≤ 5 / 10)
    (hVNegNN : 0 ≤ VNeg) (hVNegLe : VNeg ≤ 15 / 100)
    (hQHiNN : 0 ≤ QHi) (hQHiLe : QHi ≤ 4 / 10) (hQLoNN : 0 ≤ QLo) (hQLoLe : QLo ≤ 1 / 10)
    (hEVHiNN : 0 ≤ eVHi) (hEVHiLe : eVHi ≤ 35 / 10)
    (hEQHiLo : 1 / 1000 ≤ eQHi) (hEQHiLe : eQHi ≤ 3) (hEQDiffLe : eQDiff ≤ 2)
    (hDQDom : QHi + VNeg + 1 / 50000 ≤ VAbs + QLo)
    (hTB' : TB + 1 / 80 ≤ TB') (hRM' : RMin' ≤ RMin - 2 / 1000)
    (hOW' : OW + 1 / 10000 ≤ OW') (hOB' : OB + 4 / 100 ≤ OB')
    (hOWt' : 1 / 4000 ≤ OTrW') (hOBt' : (3 / 4) * (OTrB + 1 + 1 / 50000) + 1 / 50000 ≤ OTrB')
    (hVA' : VAbs + 2 / 10000 ≤ VAbs') (hVN' : VNeg + 2 / 10000 ≤ VNeg')
    (hQH' : QHi + (1 / 100) * (VAbs + QLo) * ((8 / 10) * eQHi + 1 + 1 / 50000) + 1 / 30000 ≤ QHi')
    (hQL' : QLo + (1 / 100) * (VAbs + QLo) * ((8 / 10) * eQHi + 1 + 1 / 50000) + 1 / 30000 ≤ QLo')
    (hG' : gap' ≤ gap -
      (1 / 100) * (VAbs + QLo) * ((8 / 10) * eQDiff + 1 + 2 / 50000) - 2 / 30000)
    (hEV' : (4 / 5) * eVHi + 1 + 1 / 50000 ≤ eVHi')
    (hEQ' : (8 / 10) * eQHi + 1 + 1 / 50000 ≤ eQHi')
    (hED' : (8 / 10) * eQDiff + 1 + 2 / 50000 ≤ eQDiff')
    (hTB'Le : TB' ≤ 1 / 20) (hRM'Ge : 14 / 100 ≤ RMin')
    (hOW'NN : 0 ≤ OW') (hOW'Le : OW' ≤ 1 / 1000) (hOB'Le : OB' ≤ 6 / 10)
    (hM1 : 16 * OW' + OB' ≤ M) (hM2 : 2 / 10 ≤ M) (hMLe : M ≤ 6 / 10)
    (hDV : 0 ≤ dV) (hDN : 0 ≤ dN) (hDH : 0 ≤ dH) (hDL : 0 ≤ dL) (hDG : 0 ≤ dG)
    (hVAbs4 : VAbs' + 3 * dV ≤ 1) (hVNeg'NN : 0 ≤ VNeg') (hVNeg4 : VNeg' + 3 * dN ≤ 1)
    (hQHi'NN : 0 ≤ QHi') (hQHi4 : QHi' + 3 * dH ≤ 1)
    (hQLo'NN : 0 ≤ QLo') (hQLo4 : QLo' + 3 * dL ≤ 1)
    (hDom4 : (QHi' + 3 * dH) + (VNeg' + 3 * dN) - 14 / 100 ≤ 15 / 1000 + VAbs' + QLo')
    (hdV : (1 / 100) * M + 1 / 20000 ≤ dV)
    (hdN : (1 / 100) * (M + (VAbs' + 3 * dV)) + 1 / 20000 ≤ dN)
    (hdH : (1 / 100) * (18 / 100 + (VAbs' + 3 * dV)) + 1 / 20000 ≤ dH)
    (hdL : (1 / 100) * (15 / 1000 + (VNeg' + 3 * dN)) + 1 / 20000 ≤ dL)
    (hdG : (1 / 100) * (15 / 1000 + (VAbs' + 3 * dV) + (QLo' + 3 * dL)) + 1 / 20000 ≤ dG)
    (hInv : RegimeInv a2 s3 pop TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo gap
      eVHi eQHi eQDiff st) :
    let inp : SmdpTransitionInput probeCfg.plannerConfig.model :=
      ⟨zPrev, act, r, zNext, beh, tgt, optTgt, v2OptionTermProbs probeCfg,
        v2OptionNextPolicies probeCfg mask zNext, Vector.replicate 4 tgt, ext, trEv⟩
    RegimeInv a2 s3 (pop + 1) TB' RMin' OW' OB' OTrW' OTrB'
      (VAbs' + 4 * dV) (VNeg' + 4 * dN) (QHi' + 4 * dH) (QLo' + 4 * dL) (gap' - 4 * dG)
      eVHi' eQHi' eQDiff'
      (smdpLearnAndPlanCosted st (v2OptionPolicy probeCfg mask) inp).val.1 := by
  intro inp
  have hL := regime_zeroReward_learn st a2 act s3 hS3 zPrev zNext hZP mask r hR0 beh tgt optTgt
    ext trEv pop hPopLt TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo gap eVHi eQHi eQDiff
    hTBLe hRMin hOWNN hOWLe hOBLe hOTrWNN hOTrWLe hOTrBNN hOTrBLe hVAbsGe hVAbsLe
    hVNegNN hVNegLe hQHiNN hQHiLe hQLoNN hQLoLe hEVHiNN hEVHiLe hEQHiLo hEQHiLe hEQDiffLe
    hDQDom hInv
  dsimp only at hL
  have hAL := regimeInv_mono_all hL.2.2 hTB' hRM' hOW' hOB' hOWt' hOBt'
    hVA' hVN' hQH' hQL' hG' hEV' hEQ' hED'
  have hB4 := regime_backup_4 _ mask a2 s3 hS3 (pop + 1) (Nat.succ_pos pop) hPopLt
    TB' RMin' OW' OB' OTrW' OTrB' VAbs' VNeg' QHi' QLo' gap' eVHi' eQHi' eQDiff'
    M dV dN dH dL dG hTB'Le hRM'Ge hOW'NN hOW'Le hOB'Le hM1 hM2 hMLe
    hDV hDN hDH hDL hDG hVAbs4 hVNeg'NN hVNeg4 hQHi'NN hQHi4 hQLo'NN hQLo4
    hDom4 hdV hdN hdH hdL hdG hAL
  rw [hL.2.1, runSmdpBackups_4_eq _ (v2OptionPolicy probeCfg mask) (hAL.popEq ▸ Nat.succ_pos pop)]
  exact hB4

end AcornVerif.V2.AgentV2RegimeShiftFrame2PlanStep
