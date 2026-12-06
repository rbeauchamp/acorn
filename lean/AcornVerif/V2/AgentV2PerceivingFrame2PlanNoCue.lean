module

public import AcornVerif.V2.AgentV2PerceivingFrame2PlanPrefix2

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2PlanNoCue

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
open AcornVerif.V2.AgentV2PerceivingFrame2PlanPrefix2

private structure NoCueBkInv (t1 : Fin 2) (refA : Fin 2 → ℚ) (VB dQ gap : ℚ)
    (st : SmdpPlannerState probeCfg.plannerConfig) : Prop where
  pop : st.queries.populatedCount = 4
  ent : ∀ k : Fin 4,
    ZeroLatentVec (st.queries.entries.get ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩).latent
  tr : ∀ a : Fin 2, TransInv 0 (1 / 16) 0 (2 / 80) 0 (1 / 2) (st.transitions.get a) ∧
    |numerical32 (st.transitions.get a).rewardBias.value - refA a| ≤ 1 / 1000
  opt : ∀ o : Fin 4, OptRewardInv (1 / 5000) (75 / 100) 1 2 (st.smdpOptions.get o)
  vZW : HeadZeroWeights st.stateValue
  qZW : ∀ a : Fin 2, HeadZeroWeights (st.actionValues.get a)
  vB : |numerical32 st.stateValue.bias.value| ≤ VB
  qRef : ∀ a : Fin 2, |numerical32 (st.actionValues.get a).bias.value - refA a| ≤ dQ
  gapH : gap ≤ numerical32 (st.actionValues.get t1).bias.value -
    numerical32 (st.actionValues.get (otherFin2 t1)).bias.value

private theorem q_30_eq : (30 / 100 : ℚ) = 3 / 10 := by norm_num
private theorem q_1_30_eq : (1 : ℚ) * (30 / 100) = 3 / 10 := by norm_num

private theorem q_neg_mul_lo {x y xLo yHi : ℚ}
    (hxLo : xLo ≤ x) (hxNeg : x ≤ 0) (hyHi : y ≤ yHi) (hyPos : 0 ≤ yHi) :
    xLo * yHi ≤ x * y :=
  le_trans (mul_le_mul_of_nonneg_right hxLo hyPos) (mul_le_mul_of_nonpos_left hyHi hxNeg)

private theorem q_neg_mul_hi_pos {x y xHi yLo : ℚ}
    (hxHi : x ≤ xHi) (hxNeg : xHi ≤ 0) (hyLo : yLo ≤ y) (hyPos : 0 ≤ yLo) :
    x * y ≤ xHi * yLo :=
  le_trans (mul_le_mul_of_nonpos_left hyLo (le_trans hxHi hxNeg))
    (mul_le_mul_of_nonneg_right hxHi hyPos)

private theorem q_neg_mul_hi_neg {x y xLo yLo : ℚ}
    (hxLo : xLo ≤ x) (hxNeg : x ≤ 0) (hyLo : yLo ≤ y) (hyNeg : yLo ≤ 0) :
    x * y ≤ xLo * yLo :=
  le_trans (mul_le_mul_of_nonpos_left hyLo hxNeg) (mul_le_mul_of_nonpos_right hxLo hyNeg)

private theorem q_t3_vb {v' v rt tr : ℚ}
    (hA : |v' - (v + (1 / 100) * (rt - v) * tr)| ≤ 1 / 30000)
    (hV : |v| ≤ 335 / 1000) (hDiff : |rt - v| ≤ 1668 / 100) (hTr : |tr| ≤ 245 / 100) :
    |v'| ≤ 75 / 100 := by
  have hP : |(1 / 100) * (rt - v) * tr| ≤ 41 / 100 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100), mul_assoc]
    have h1 := mul_le_mul hDiff hTr (abs_nonneg _) (by norm_num)
    exact le_trans (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by norm_num)
  have hEx : |v + (1 / 100) * (rt - v) * tr| ≤ 745 / 1000 :=
    le_trans (abs_add_le _ _) (le_trans (add_le_add hV hP) (by norm_num))
  exact le_trans (plan_q_abs_le_of_sub hA hEx) (by norm_num)

private theorem q_t3_vw {w' w rt pred v tr : ℚ}
    (hA : |w' - (w + (1 / 100) * (rt - pred) * tr)| ≤ 1 / 30000)
    (hW0 : w = 0) (hPred : pred = v)
    (hDiff : |rt - v| ≤ 1668 / 100) (hTr : |tr| ≤ 0 + 1 + 1 / 50000) :
    |w'| ≤ 17 / 100 := by
  rw [hW0, zero_add, hPred] at hA
  rw [zero_add] at hTr
  have hP : |(1 / 100) * (rt - v) * tr| ≤ 167 / 1000 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100), mul_assoc]
    have h1 := mul_le_mul hDiff hTr (abs_nonneg _) (by norm_num)
    exact le_trans (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by norm_num)
  exact le_trans (plan_q_abs_le_of_sub hA hP) (by norm_num)

private theorem q_abs_sub_mid {a b c e1 e2 : ℚ}
    (h1 : |a - c| ≤ e1) (h2 : |b - c| ≤ e2) : |a - b| ≤ e1 + e2 := by
  have hId : a - b = (a - c) - (b - c) := by ring
  rw [hId]; exact le_trans (abs_sub _ _) (add_le_add h1 h2)

private theorem q_abs_add_mid {a b c e1 e2 : ℚ}
    (h1 : |a - b| ≤ e1) (h2 : |b - c| ≤ e2) : |a - c| ≤ e1 + e2 := by
  have hId : a - c = (a - b) + (b - c) := by ring
  rw [hId]; exact le_trans (abs_add_le _ _) (add_le_add h1 h2)

private theorem q_abs_sub_bounds {x c e : ℚ} (h : |x - c| ≤ e) : c - e ≤ x ∧ x ≤ c + e :=
  ⟨by rw [sub_eq_add_neg, add_comm]; exact le_sub_iff_add_le.mp (abs_le.mp h).1,
   sub_le_iff_le_add'.mp (abs_le.mp h).2⟩

private theorem q_abs_sub_of_bounds {x c e : ℚ} (hLo : c - e ≤ x) (hHi : x ≤ c + e) :
    |x - c| ≤ e :=
  abs_le.mpr ⟨by rw [sub_eq_add_neg, add_comm] at hLo; exact le_sub_iff_add_le.mpr hLo,
    sub_le_iff_le_add'.mpr hHi⟩

private theorem q_upd_diff_bounds {q0' q1' qb0 qb1 dq qt0 qt1 e bLo bHi pLo pHi : ℚ}
    (hU0 : |q0' - (qb0 + (1 / 100) * dq * qt0)| ≤ e)
    (hU1 : |q1' - (qb1 + (1 / 100) * dq * qt1)| ≤ e)
    (hB : bLo ≤ qb0 - qb1 ∧ qb0 - qb1 ≤ bHi)
    (hP : pLo ≤ dq * (qt0 - qt1) ∧ dq * (qt0 - qt1) ≤ pHi) :
    bLo + (1 / 100) * pLo - 2 * e ≤ q0' - q1' ∧ q0' - q1' ≤ bHi + (1 / 100) * pHi + 2 * e := by
  have u0 := q_abs_sub_bounds hU0; have u1 := q_abs_sub_bounds hU1
  have h1 := sub_le_sub u0.1 u1.2; have h2 := sub_le_sub u0.2 u1.1
  have hL : (qb0 + (1 / 100) * dq * qt0 - e) - (qb1 + (1 / 100) * dq * qt1 + e) =
      (qb0 - qb1) + (1 / 100) * (dq * (qt0 - qt1)) - 2 * e := by ring
  have hR : (qb0 + (1 / 100) * dq * qt0 + e) - (qb1 + (1 / 100) * dq * qt1 - e) =
      (qb0 - qb1) + (1 / 100) * (dq * (qt0 - qt1)) + 2 * e := by ring
  rw [hL] at h1; rw [hR] at h2
  exact ⟨le_trans (sub_le_sub_right
      (add_le_add hB.1 (mul_le_mul_of_nonneg_left hP.1 (by norm_num))) _) h1,
    le_trans h2 (add_le_add
      (add_le_add hB.2 (mul_le_mul_of_nonneg_left hP.2 (by norm_num))) le_rfl)⟩

private theorem q_upd_single_bounds {q' qb dq qt e bLo bHi pLo pHi : ℚ}
    (hU : |q' - (qb + (1 / 100) * dq * qt)| ≤ e)
    (hB : bLo ≤ qb ∧ qb ≤ bHi) (hP : pLo ≤ dq * qt ∧ dq * qt ≤ pHi) :
    bLo + (1 / 100) * pLo - e ≤ q' ∧ q' ≤ bHi + (1 / 100) * pHi + e := by
  have u := q_abs_sub_bounds hU
  have hP' : (1 / 100) * pLo ≤ (1 / 100) * dq * qt ∧ (1 / 100) * dq * qt ≤ (1 / 100) * pHi := by
    rw [mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hP.1 (by norm_num),
      mul_le_mul_of_nonneg_left hP.2 (by norm_num)⟩
  exact ⟨le_trans (sub_le_sub_right (add_le_add hB.1 hP'.1) _) u.1,
    le_trans u.2 (add_le_add (add_le_add hB.2 hP'.2) le_rfl)⟩

private theorem q_t3_rt_bounds {rt r vNext vb : ℚ}
    (hA : |rt - (r + (127 / 128) * vNext)| ≤ 1 / 50000)
    (hR : r = -16) (hVN : vNext = vb) (hVB : |vb| ≤ 335 / 1000) :
    (-(16335 / 1000 : ℚ) ≤ rt ∧ rt ≤ -(15665 / 1000)) ∧ |rt| ≤ 1634 / 100 := by
  rw [hR, hVN] at hA
  have h1 := q_abs_sub_bounds hA; have h2 := abs_le.mp hVB
  have hLo : -(16335 / 1000 : ℚ) ≤ rt :=
    le_trans (by norm_num)
      (le_trans (sub_le_sub_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2.1 (by norm_num))) _) h1.1)
  have hHi : rt ≤ -(15665 / 1000 : ℚ) :=
    le_trans h1.2 (le_trans (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left h2.2 (by norm_num))) le_rfl) (by norm_num))
  exact ⟨⟨hLo, hHi⟩, abs_le.mpr ⟨le_trans (by norm_num) hLo, le_trans hHi (by norm_num)⟩⟩

private theorem q_t3_tc_bounds {tc e0 : ℚ}
    (hTcB : 0 ≤ tc ∧ tc ≤ 801 / 1000)
    (hE0 : |e0 - (127 / 128) * (4 / 5)| ≤ 1 / 5000) :
    (0 ≤ (127 / 128) * tc * e0 ∧ (127 / 128) * tc * e0 ≤ 6315 / 10000) ∧
    (0 ≤ (127 / 128) * tc * 1 ∧ (127 / 128) * tc * 1 ≤ 7950 / 10000) ∧
    (0 ≤ (127 / 128) * tc * (1 - e0) ∧ (127 / 128) * tc * (1 - e0) ≤ 1645 / 10000) := by
  have h1 := q_abs_sub_bounds hE0
  have hE0Lo : (7935 / 10000 : ℚ) ≤ e0 := le_trans (by norm_num) h1.1
  have hE0Hi : e0 ≤ 7940 / 10000 := le_trans h1.2 (by norm_num)
  have hE0NN : (0 : ℚ) ≤ e0 := le_trans (by norm_num) hE0Lo
  have h1SubNN : (0 : ℚ) ≤ 1 - e0 := sub_nonneg.mpr (le_trans hE0Hi (by norm_num))
  have h1SubHi : 1 - e0 ≤ 2065 / 10000 := le_trans (sub_le_sub_left hE0Lo 1) (by norm_num)
  have hTc127NN : (0 : ℚ) ≤ (127 / 128) * tc := mul_nonneg (by norm_num) hTcB.1
  have hTc127Hi : (127 / 128 : ℚ) * tc ≤ (127 / 128) * (801 / 1000) :=
    mul_le_mul_of_nonneg_left hTcB.2 (by norm_num)
  exact ⟨⟨mul_nonneg hTc127NN hE0NN,
      le_trans (mul_le_mul hTc127Hi hE0Hi hE0NN (by norm_num)) (by norm_num)⟩,
    ⟨mul_nonneg hTc127NN zero_le_one,
      le_trans (mul_le_mul_of_nonneg_right hTc127Hi zero_le_one) (by norm_num)⟩,
    ⟨mul_nonneg hTc127NN h1SubNN,
      le_trans (mul_le_mul hTc127Hi h1SubHi h1SubNN (by norm_num)) (by norm_num)⟩⟩

private theorem q_t3_bias_case0 {rt qb0 qb1 tc e0 qt0 qt1 q0' q1' : ℚ}
    (hRTB : -(16335 / 1000 : ℚ) ≤ rt ∧ rt ≤ -(15665 / 1000))
    (hQB0 : |qb0 - 1 * (3 / 10)| ≤ 32 / 1000) (hQB1 : |qb1| ≤ 85 / 10000)
    (hTcB : 0 ≤ tc ∧ tc ≤ 801 / 1000) (hE0 : |e0 - (127 / 128) * (4 / 5)| ≤ 1 / 5000)
    (hQT0 : |qt0 - ((127 / 128) * tc * e0 + 1)| ≤ 1 / 50000)
    (hQT1 : |qt1 - ((127 / 128) * tc * 1 + 0)| ≤ 1 / 50000)
    (hU0 : |q0' - (qb0 + (1 / 100) * (rt - qb0) * qt0)| ≤ 1 / 30000)
    (hU1 : |q1' - (qb1 + (1 / 100) * (rt - qb0) * qt1)| ≤ 1 / 30000) :
    (69 / 1000 : ℚ) ≤ q0' - q1' ∧ q0' - q1' ≤ 211 / 1000 ∧
    |q0' - 137 / 1000| ≤ 15 / 100 ∧ |q1' - 0| ≤ 15 / 100 := by
  obtain ⟨hTcE0, hTcE1, hTcDiff⟩ := q_t3_tc_bounds hTcB hE0
  have hT0 := q_abs_sub_bounds hQT0; have hT1 := q_abs_sub_bounds hQT1
  have h0 := q_abs_sub_bounds hQB0; have h1 := abs_le.mp hQB1
  have hDQ0Lo : -(1667 / 100 : ℚ) ≤ rt - qb0 :=
    le_trans (by norm_num) (sub_le_sub hRTB.1 h0.2)
  have hDQ0Hi : rt - qb0 ≤ -(1593 / 100 : ℚ) :=
    le_trans (sub_le_sub hRTB.2 h0.1) (by norm_num)
  have hDQ0Neg : rt - qb0 ≤ 0 := le_trans hDQ0Hi (by norm_num)
  have hDT1 := sub_le_sub hT0.1 hT1.2; have hDT2 := sub_le_sub hT0.2 hT1.1
  have hDTL : ((127 / 128) * tc * e0 + 1 - 1 / 50000) - ((127 / 128) * tc * 1 + 0 + 1 / 50000) =
      1 - (127 / 128) * tc * (1 - e0) - 2 / 50000 := by ring
  have hDTR : ((127 / 128) * tc * e0 + 1 + 1 / 50000) - ((127 / 128) * tc * 1 + 0 - 1 / 50000) =
      1 - (127 / 128) * tc * (1 - e0) + 2 / 50000 := by ring
  rw [hDTL] at hDT1; rw [hDTR] at hDT2
  have hDTLo : (8354 / 10000 : ℚ) ≤ qt0 - qt1 :=
    le_trans (by norm_num) (le_trans (sub_le_sub_right (sub_le_sub_left hTcDiff.2 1) _) hDT1)
  have hDTHi : qt0 - qt1 ≤ 10001 / 10000 :=
    le_trans hDT2 (le_trans (add_le_add (sub_le_sub_left hTcDiff.1 1) le_rfl) (by norm_num))
  have hP0Lo := q_neg_mul_lo hDQ0Lo hDQ0Neg
    (le_trans hT0.2 (add_le_add (add_le_add hTcE0.2 le_rfl) le_rfl)) (by norm_num)
  have hP0Hi := q_neg_mul_hi_pos hDQ0Hi (by norm_num)
    (le_trans (sub_le_sub_right (add_le_add hTcE0.1 le_rfl) _) hT0.1) (by norm_num)
  have hP1Lo := q_neg_mul_lo hDQ0Lo hDQ0Neg
    (le_trans hT1.2 (add_le_add (add_le_add hTcE1.2 le_rfl) le_rfl)) (by norm_num)
  have hP1Hi := q_neg_mul_hi_neg hDQ0Lo hDQ0Neg
    (le_trans (sub_le_sub_right (add_le_add hTcE1.1 le_rfl) _) hT1.1) (by norm_num)
  have hDPLo := q_neg_mul_lo hDQ0Lo hDQ0Neg hDTHi (by norm_num)
  have hDPHi := q_neg_mul_hi_pos hDQ0Hi (by norm_num) hDTLo (by norm_num)
  have hDiff := q_upd_diff_bounds hU0 hU1
    ⟨sub_le_sub h0.1 h1.2, sub_le_sub h0.2 h1.1⟩ ⟨hDPLo, hDPHi⟩
  have hQ0 := q_upd_single_bounds hU0 h0 ⟨hP0Lo, hP0Hi⟩
  have hQ1 := q_upd_single_bounds hU1 h1 ⟨hP1Lo, hP1Hi⟩
  exact ⟨le_trans (by norm_num) hDiff.1, le_trans hDiff.2 (by norm_num),
    q_abs_sub_of_bounds (le_trans (by norm_num) hQ0.1) (le_trans hQ0.2 (by norm_num)),
    q_abs_sub_of_bounds (le_trans (by norm_num) hQ1.1) (le_trans hQ1.2 (by norm_num))⟩

private theorem q_t3_bias_case1 {rt qb0 qb1 tc e0 qt0 qt1 q0' q1' : ℚ}
    (hRTB : -(16335 / 1000 : ℚ) ≤ rt ∧ rt ≤ -(15665 / 1000))
    (hQB0 : |qb0 - (-1) * (3 / 10)| ≤ 32 / 1000) (hQB1 : |qb1| ≤ 85 / 10000)
    (hTcB : 0 ≤ tc ∧ tc ≤ 801 / 1000) (hE0 : |e0 - (127 / 128) * (4 / 5)| ≤ 1 / 5000)
    (hQT0 : |qt0 - ((127 / 128) * tc * e0 + 0)| ≤ 1 / 50000)
    (hQT1 : |qt1 - ((127 / 128) * tc * 1 + 1)| ≤ 1 / 50000)
    (hU0 : |q0' - (qb0 + (1 / 100) * (rt - qb1) * qt0)| ≤ 1 / 30000)
    (hU1 : |q1' - (qb1 + (1 / 100) * (rt - qb1) * qt1)| ≤ 1 / 30000) :
    (69 / 1000 : ℚ) ≤ q1' - q0' ∧ q1' - q0' ≤ 211 / 1000 ∧
    |q0' - -(3 / 10)| ≤ 15 / 100 ∧ |q1' - -(16 / 100)| ≤ 15 / 100 := by
  obtain ⟨hTcE0, hTcE1, hTcDiff⟩ := q_t3_tc_bounds hTcB hE0
  have hT0 := q_abs_sub_bounds hQT0; have hT1 := q_abs_sub_bounds hQT1
  have h0 := q_abs_sub_bounds hQB0; have h1 := abs_le.mp hQB1
  have hDQ1Lo : -(16344 / 1000 : ℚ) ≤ rt - qb1 :=
    le_trans (by norm_num) (sub_le_sub hRTB.1 h1.2)
  have hDQ1Hi : rt - qb1 ≤ -(15655 / 1000 : ℚ) :=
    le_trans (sub_le_sub hRTB.2 h1.1) (by norm_num)
  have hDQ1Neg : rt - qb1 ≤ 0 := le_trans hDQ1Hi (by norm_num)
  have hDT1 := sub_le_sub hT1.1 hT0.2; have hDT2 := sub_le_sub hT1.2 hT0.1
  have hDTL : ((127 / 128) * tc * 1 + 1 - 1 / 50000) - ((127 / 128) * tc * e0 + 0 + 1 / 50000) =
      1 + (127 / 128) * tc * (1 - e0) - 2 / 50000 := by ring
  have hDTR : ((127 / 128) * tc * 1 + 1 + 1 / 50000) - ((127 / 128) * tc * e0 + 0 - 1 / 50000) =
      1 + (127 / 128) * tc * (1 - e0) + 2 / 50000 := by ring
  rw [hDTL] at hDT1; rw [hDTR] at hDT2
  have hDTLo : (9999 / 10000 : ℚ) ≤ qt1 - qt0 :=
    le_trans (by norm_num) (le_trans (sub_le_sub_right (add_le_add le_rfl hTcDiff.1) _) hDT1)
  have hDTHi : qt1 - qt0 ≤ 11646 / 10000 :=
    le_trans hDT2 (le_trans (add_le_add (add_le_add le_rfl hTcDiff.2) le_rfl) (by norm_num))
  have hP0Lo := q_neg_mul_lo hDQ1Lo hDQ1Neg
    (le_trans hT0.2 (add_le_add (add_le_add hTcE0.2 le_rfl) le_rfl)) (by norm_num)
  have hP0Hi := q_neg_mul_hi_neg hDQ1Lo hDQ1Neg
    (le_trans (sub_le_sub_right (add_le_add hTcE0.1 le_rfl) _) hT0.1) (by norm_num)
  have hP1Lo := q_neg_mul_lo hDQ1Lo hDQ1Neg
    (le_trans hT1.2 (add_le_add (add_le_add hTcE1.2 le_rfl) le_rfl)) (by norm_num)
  have hP1Hi := q_neg_mul_hi_pos hDQ1Hi (by norm_num)
    (le_trans (sub_le_sub_right (add_le_add hTcE1.1 le_rfl) _) hT1.1) (by norm_num)
  have hDPLo := q_neg_mul_lo hDQ1Lo hDQ1Neg hDTHi (by norm_num)
  have hDPHi := q_neg_mul_hi_pos hDQ1Hi (by norm_num) hDTLo (by norm_num)
  have hDiff := q_upd_diff_bounds hU1 hU0
    ⟨sub_le_sub h1.1 h0.2, sub_le_sub h1.2 h0.1⟩ ⟨hDPLo, hDPHi⟩
  have hQ0 := q_upd_single_bounds hU0 h0 ⟨hP0Lo, hP0Hi⟩
  have hQ1 := q_upd_single_bounds hU1 h1 ⟨hP1Lo, hP1Hi⟩
  exact ⟨le_trans (by norm_num) hDiff.1, le_trans hDiff.2 (by norm_num),
    q_abs_sub_of_bounds (le_trans (by norm_num) hQ0.1) (le_trans hQ0.2 (by norm_num)),
    q_abs_sub_of_bounds (le_trans (by norm_num) hQ1.1) (le_trans hQ1.2 (by norm_num))⟩

theorem plan_list_sum16_abs_le (f : Fin 16 → ℚ) (B : ℚ) (hf : ∀ i : Fin 16, |f i| ≤ B) :
    |((List.finRange 16).map f).sum| ≤ 16 * B := by
  have hL : ∀ xs : List (Fin 16), |(xs.map f).sum| ≤ (xs.length : ℚ) * B := by
    intro xs; induction xs with
    | nil => simp
    | cons x rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 := le_trans (abs_add_le (f x) (rest.map f).sum) (add_le_add (hf x) ih)
      have hEq : B + (rest.length : ℚ) * B = ((rest.length : ℚ) + 1) * B := by ring
      exact hEq ▸ h1
  have h1 := hL (List.finRange 16)
  rw [List.length_finRange] at h1
  norm_num at h1; exact h1

theorem plan_list_sum16_sub (f g : Fin 16 → ℚ) :
    ((List.finRange 16).map f).sum - ((List.finRange 16).map g).sum =
      ((List.finRange 16).map fun i => f i - g i).sum := by
  have hL : ∀ xs : List (Fin 16),
      (xs.map f).sum - (xs.map g).sum = (xs.map fun i => f i - g i).sum := by
    intro xs; induction xs with
    | nil => simp
    | cons x rest ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring
  exact hL (List.finRange 16)

theorem plan_list_sum16_mul_const (c : ℚ) (f : Fin 16 → ℚ) :
    ((List.finRange 16).map fun i => c * f i).sum = c * ((List.finRange 16).map f).sum := by
  have hL : ∀ xs : List (Fin 16),
      (xs.map fun i => c * f i).sum = c * (xs.map f).sum := by
    intro xs; induction xs with
    | nil => simp
    | cons x rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  exact hL (List.finRange 16)

theorem plan_list_sum16_zero_left (f g : Fin 16 → ℚ) (hf : ∀ i : Fin 16, f i = 0) :
    ((List.finRange 16).map fun i => f i * g i).sum = 0 := by
  have hL : ∀ xs : List (Fin 16), (xs.map fun i => f i * g i).sum = 0 := by
    intro xs; induction xs with
    | nil => rfl
    | cons i rest ih => rw [List.map_cons, List.sum_cons, hf i, zero_mul, zero_add, ih]
  exact hL (List.finRange 16)

theorem advanceTrack_executing_terminate (opt : Fin 4) :
    advanceTrack (.executing opt.val) (v2OptionTermProbs probeCfg) .terminate = .idle := by
  unfold advanceTrack; split <;> rfl

theorem planner_t2_perceiving_gap
    (p2 : SmdpPlannerState probeCfg.plannerConfig)
    (a0 a1 t1 : Fin 2) (hNe : a1 ≠ a0) (z0 z2 : LatentVec 16)
    (s : ℚ) (hS : (a0 = t1 ∧ s = 1) ∨ (a0 ≠ t1 ∧ s = -1))
    (hP2 : PrefixP2 a0 a1 z0 s 30 p2) :
    (25 / 100 : ℚ) ≤ numerical32 ((p2.actionValues.get t1).eval z2).value -
      numerical32 ((p2.actionValues.get (otherFin2 t1)).eval z2).value ∧
    (∀ a : Fin 2, |numerical32 ((p2.actionValues.get a).eval z2).value| ≤ 1) := by
  have hEval : ∀ a : Fin 2,
      numerical32 ((p2.actionValues.get a).eval z2).value =
        numerical32 (p2.actionValues.get a).bias.value :=
    fun a => linearHead_eval16_zeroWeights (p2.actionValues.get a) z2 (hP2.qZW a)
  have hB0 : |numerical32 (p2.actionValues.get a0).bias.value - s * (3 / 10)| ≤ 16 / 1000 :=
    le_trans (q_30_eq ▸ hP2.qB0) (by norm_num)
  have hB1 : |numerical32 (p2.actionValues.get a1).bias.value| ≤ 1 / 3000 := hP2.qB1
  refine ⟨?_, ?_⟩
  · rw [hEval t1, hEval (otherFin2 t1)]
    rcases fin2_cases_t1 hNe hS with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have h0 := (q_abs_sub_bounds hB0).1; have h1 := (abs_le.mp hB1).2
      exact le_trans (by norm_num) (sub_le_sub h0 h1)
    · have h0 := (q_abs_sub_bounds hB0).2; have h1 := (abs_le.mp hB1).1
      exact le_trans (by norm_num) (sub_le_sub h1 h0)
  · intro a; rw [hEval a]
    rcases fin2_cases_ne hNe a with rfl | rfl
    · rcases hS with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact le_trans (plan_q_abs_le_of_sub hB0 (by norm_num : |(1 : ℚ) * (3 / 10)| ≤ 3 / 10))
          (by norm_num)
      · exact le_trans (plan_q_abs_le_of_sub hB0 (by norm_num : |(-1 : ℚ) * (3 / 10)| ≤ 3 / 10))
          (by norm_num)
    · exact le_trans hB1 (by norm_num)

theorem t3_real_q_bounds
    (p3 : SmdpPlannerState probeCfg.plannerConfig)
    (a0 a1 t1 : Fin 2) (hNe : a1 ≠ a0) (z0 z1 z2 z3 : LatentVec 16)
    (s : ℚ) (hS : (a0 = t1 ∧ s = 1) ∨ (a0 ≠ t1 ∧ s = -1))
    (hP3 : PrefixP3 a0 a1 z0 z1 s 30 p3)
    (r3 : ModelReward) (hR3 : numerical32 r3.value = -16) (beh2 tgt2 : UnitProb) :
    let realTc := offPolicyTraceWeight .retrace defaultPlannerLambda tgt2 beh2
    let realRho := realTransitionWeight .retrace tgt2 beh2
    let realTgt := bellmanTarget defaultPlannerGamma r3 (p3.stateValue.eval z3)
    let qRes := (updateRealActionValuesCosted defaultPlannerGamma defaultPlannerStepSize realTc
      p3.actionValues p3.actionValueTraces z2 t1 realTgt).val
    let vRes := (updateRealStateValueCosted defaultPlannerGamma defaultPlannerStepSize realTc
      realRho p3.stateValue p3.stateValueTrace z2 realTgt).val
    let deltaQ := numerical32 realTgt.value - numerical32 (p3.actionValues.get t1).bias.value
    (-(1667 / 100) ≤ deltaQ ∧ deltaQ ≤ -(1565 / 100)) ∧
    (69 / 1000 : ℚ) ≤ numerical32 (qRes.1.get t1).bias.value -
      numerical32 (qRes.1.get (otherFin2 t1)).bias.value ∧
    numerical32 (qRes.1.get t1).bias.value -
      numerical32 (qRes.1.get (otherFin2 t1)).bias.value ≤ 211 / 1000 ∧
    |numerical32 (qRes.1.get a0).bias.value - (if a0 = t1 then 137 / 1000 else -(3 / 10))| ≤
      15 / 100 ∧
    |numerical32 (qRes.1.get a1).bias.value - (if a1 = t1 then -(16 / 100) else 0)| ≤
      15 / 100 ∧
    HeadZeroWeights (qRes.1.get (otherFin2 t1)) ∧
    (∀ i : Fin 16, |numerical32 ((qRes.1.get t1).weights.get i).value -
      (1 / 100) * deltaQ * numerical32 (z2.get i).value| ≤ 1 / 30000) ∧
    (ZeroLatentVec z2 → HeadZeroWeights (qRes.1.get t1)) ∧
    |numerical32 vRes.1.bias.value| ≤ 75 / 100 ∧
    (∀ i : Fin 16, |numerical32 (vRes.1.weights.get i).value| ≤ 17 / 100) ∧
    (ZeroLatentVec z2 → HeadZeroWeights vRes.1) := by
  intro realTc realRho realTgt qRes vRes deltaQ
  have hVB3 : |numerical32 p3.stateValue.bias.value| ≤ 335 / 1000 :=
    le_trans hP3.vB (by norm_num)
  have hQB0 : |numerical32 (p3.actionValues.get a0).bias.value - s * (3 / 10)| ≤ 32 / 1000 :=
    le_trans (q_30_eq ▸ hP3.qB0) (by norm_num)
  have hQB1 : |numerical32 (p3.actionValues.get a1).bias.value| ≤ 85 / 10000 :=
    le_trans hP3.qB1 (by norm_num)
  have hTcB : 0 ≤ numerical32 realTc.value ∧ numerical32 realTc.value ≤ 801 / 1000 :=
    retraceWeight_default_bounds tgt2 beh2
  have hVNext : numerical32 (p3.stateValue.eval z3).value = numerical32 p3.stateValue.bias.value :=
    linearHead_eval16_zeroWeights p3.stateValue z3 hP3.vZW
  have hRTApprox := bellmanTarget_approx r3 (p3.stateValue.eval z3)
    (by rw [hR3]; norm_num) (by rw [hVNext]; exact le_trans hVB3 (by norm_num))
  obtain ⟨hRTB, hRTAbs⟩ := q_t3_rt_bounds hRTApprox hR3 hVNext hVB3
  have hQBAll : ∀ a : Fin 2, |numerical32 (p3.actionValues.get a).bias.value| ≤ 1 := fun a => by
    rcases fin2_cases_ne hNe a with rfl | rfl
    · rcases hS with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact le_trans (plan_q_abs_le_of_sub hQB0 (by norm_num : |(1 : ℚ) * (3 / 10)| ≤ 3 / 10))
          (by norm_num)
      · exact le_trans (plan_q_abs_le_of_sub hQB0 (by norm_num : |(-1 : ℚ) * (3 / 10)| ≤ 3 / 10))
          (by norm_num)
    · exact le_trans hQB1 (by norm_num)
  have hQTBAll : ∀ a : Fin 2, |numerical32 (p3.actionValueTraces.get a).bias.value| ≤ 1 :=
    fun a => by
      rcases fin2_cases_ne hNe a with rfl | rfl
      · exact le_trans (plan_q_abs_le_of_sub hP3.qTB0
          (by norm_num : |(127 / 128 : ℚ) * (4 / 5)| ≤ 795 / 1000)) (by norm_num)
      · rw [hP3.qTB1]; norm_num
  have hQU := updateRealActionValues_bounds realTc p3.actionValues p3.actionValueTraces z2 t1
    realTgt 0 1 0 1 (1634 / 100)
    (fun a => headZeroWeights_abs_zero (hP3.qZW a)) hQBAll
    (fun a => traceZeroWeights_abs_zero (hP3.qTZ a)) hQTBAll hRTAbs
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hVU := updateRealStateValue_bounds realTc realRho p3.stateValue p3.stateValueTrace z2
    realTgt 0 1 0 (9 / 5 + 1 / 1000) (1634 / 100) hTcB.2
    (headZeroWeights_abs_zero hP3.vZW) (le_trans hVB3 (by norm_num))
    (traceZeroWeights_abs_zero hP3.vTZ) hP3.vTBLo hP3.vTBHi (by norm_num) hRTAbs
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hQPred : numerical32 ((p3.actionValues.get t1).eval z2).value =
      numerical32 (p3.actionValues.get t1).bias.value :=
    hQU.2.2.2.2.2.2.2.2.2 (hP3.qZW t1)
  have hVPred : numerical32 (p3.stateValue.eval z2).value = numerical32 p3.stateValue.bias.value :=
    hVU.2.2.2.2.2.2.2 hP3.vZW
  have hDeltaQ : -(1667 / 100) ≤ deltaQ ∧ deltaQ ≤ -(1565 / 100) := by
    rcases fin2_cases_t1 hNe hS with ⟨rfl, _, rfl⟩ | ⟨_, rfl, rfl⟩
    · have h0 := abs_le.mp hQB0
      exact ⟨le_trans (by norm_num) (sub_le_sub hRTB.1 (sub_le_iff_le_add.mp h0.2)),
        le_trans (sub_le_sub hRTB.2 (le_sub_iff_add_le.mp h0.1)) (by norm_num)⟩
    · have h1 := abs_le.mp hQB1
      exact ⟨le_trans (by norm_num) (sub_le_sub hRTB.1 h1.2),
        le_trans (sub_le_sub hRTB.2 h1.1) (by norm_num)⟩
  have hQUpdB : ∀ a : Fin 2, |numerical32 (qRes.1.get a).bias.value -
      (numerical32 (p3.actionValues.get a).bias.value +
        (1 / 100) * deltaQ * numerical32 (qRes.2.get a).bias.value)| ≤ 1 / 30000 := fun a => by
    have h1 : |numerical32 (qRes.1.get a).bias.value -
        (numerical32 (p3.actionValues.get a).bias.value +
          (1 / 100) * (numerical32 realTgt.value -
            numerical32 ((p3.actionValues.get t1).eval z2).value) *
            numerical32 (qRes.2.get a).bias.value)| ≤ 1 / 30000 := hQU.2.2.2.2.2.1 a
    rw [hQPred] at h1; exact h1
  have hQT0Approx : |numerical32 (qRes.2.get a0).bias.value -
      ((127 / 128) * numerical32 realTc.value *
        numerical32 (p3.actionValueTraces.get a0).bias.value +
        if a0 = t1 then 1 else 0)| ≤ 1 / 50000 := hQU.1 a0
  have hQT1Approx : |numerical32 (qRes.2.get a1).bias.value -
      ((127 / 128) * numerical32 realTc.value * 1 +
        if a1 = t1 then 1 else 0)| ≤ 1 / 50000 := by
    have h1 : |numerical32 (qRes.2.get a1).bias.value -
        ((127 / 128) * numerical32 realTc.value *
          numerical32 (p3.actionValueTraces.get a1).bias.value +
          if a1 = t1 then 1 else 0)| ≤ 1 / 50000 := hQU.1 a1
    rw [hP3.qTB1] at h1; exact h1
  have hBiasMain : (69 / 1000 : ℚ) ≤ numerical32 (qRes.1.get t1).bias.value -
      numerical32 (qRes.1.get (otherFin2 t1)).bias.value ∧
      numerical32 (qRes.1.get t1).bias.value -
        numerical32 (qRes.1.get (otherFin2 t1)).bias.value ≤ 211 / 1000 ∧
      |numerical32 (qRes.1.get a0).bias.value - (if a0 = t1 then 137 / 1000 else -(3 / 10))| ≤
        15 / 100 ∧
      |numerical32 (qRes.1.get a1).bias.value - (if a1 = t1 then -(16 / 100) else 0)| ≤
        15 / 100 := by
    rcases fin2_cases_t1 hNe hS with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hNeT : otherFin2 a0 ≠ a0 := otherFin2_ne a0
      simp only [↓reduceIte, hNeT] at hQT0Approx hQT1Approx ⊢
      exact q_t3_bias_case0 hRTB hQB0 hQB1 hTcB hP3.qTB0 hQT0Approx hQT1Approx
        (hQUpdB a0) (hQUpdB (otherFin2 a0))
    · have hNeT : otherFin2 a1 ≠ a1 := otherFin2_ne a1
      simp only [↓reduceIte, hNeT] at hQT0Approx hQT1Approx ⊢
      exact q_t3_bias_case1 hRTB hQB0 hQB1 hTcB hP3.qTB0 hQT0Approx hQT1Approx
        (hQUpdB (otherFin2 a1)) (hQUpdB a1)
  have hOtherZW : HeadZeroWeights (qRes.1.get (otherFin2 t1)) := fun i => by
    have hT0 : numerical32 ((qRes.2.get (otherFin2 t1)).weights.get i).value = 0 :=
      hQU.2.2.2.1 (otherFin2 t1) i (hP3.qTZ (otherFin2 t1) i) (Or.inl (otherFin2_ne t1))
    exact (hQU.2.2.2.2.2.2.2.1 (otherFin2 t1) i hT0).trans (hP3.qZW (otherFin2 t1) i)
  have hT1W : ∀ i : Fin 16, |numerical32 ((qRes.1.get t1).weights.get i).value -
      (1 / 100) * deltaQ * numerical32 (z2.get i).value| ≤ 1 / 30000 := fun i => by
    have hTW : numerical32 ((qRes.2.get t1).weights.get i).value =
        numerical32 (z2.get i).value := hQU.2.2.2.2.1 t1 i (hP3.qTZ t1 i) rfl
    have hW0 : numerical32 ((p3.actionValues.get t1).weights.get i).value = 0 := hP3.qZW t1 i
    have h1 : |numerical32 ((qRes.1.get t1).weights.get i).value -
        (numerical32 ((p3.actionValues.get t1).weights.get i).value +
          (1 / 100) * (numerical32 realTgt.value -
            numerical32 ((p3.actionValues.get t1).eval z2).value) *
            numerical32 ((qRes.2.get t1).weights.get i).value)| ≤ 1 / 30000 :=
      hQU.2.2.2.2.2.2.1 t1 i
    rw [hW0, zero_add, hQPred, hTW] at h1; exact h1
  have hT1ZW : ZeroLatentVec z2 → HeadZeroWeights (qRes.1.get t1) := fun hZ2 i => by
    have hT0 : numerical32 ((qRes.2.get t1).weights.get i).value = 0 :=
      hQU.2.2.2.1 t1 i (hP3.qTZ t1 i) (Or.inr (hZ2 i))
    exact (hQU.2.2.2.2.2.2.2.1 t1 i hT0).trans (hP3.qZW t1 i)
  have hVDiff : |numerical32 realTgt.value - numerical32 p3.stateValue.bias.value| ≤ 1668 / 100 :=
    le_trans (abs_sub _ _) (le_trans (add_le_add hRTAbs hVB3) (by norm_num))
  have hVTB : |numerical32 vRes.2.bias.value| ≤ 245 / 100 :=
    abs_le.mpr ⟨le_trans (by norm_num) hVU.1.1, le_trans hVU.1.2 (by norm_num)⟩
  have hVB : |numerical32 vRes.1.bias.value| ≤ 75 / 100 :=
    q_t3_vb (hVPred ▸ hVU.2.2.2.1) hVB3 hVDiff hVTB
  have hVW : ∀ i : Fin 16, |numerical32 (vRes.1.weights.get i).value| ≤ 17 / 100 := fun i =>
    q_t3_vw (hVU.2.2.2.2.1 i) (hP3.vZW i) hVPred hVDiff (hVU.2.1 i)
  have hVZW : ZeroLatentVec z2 → HeadZeroWeights vRes.1 := fun hZ2 i =>
    (hVU.2.2.2.2.2.1 i (hVU.2.2.1 i (hP3.vTZ i) (hZ2 i))).trans (hP3.vZW i)
  exact ⟨hDeltaQ, hBiasMain.1, hBiasMain.2.1, hBiasMain.2.2.1, hBiasMain.2.2.2,
    hOtherZW, hT1W, hT1ZW, hVB, hVW, hVZW⟩

private theorem t3_model_trans_bounds_of
    (sl upd : TransitionSlice 16) (pred : TransitionPrediction 16)
    (a0 t1 : Fin 2) (z2 z3 : LatentVec 16)
    (r3 : ModelReward) (hR3 : numerical32 r3.value = -16) (hZero : Bool)
    (hZPrev : hZero = true → ZeroLatentVec z2)
    (hUpd : upd = (sl.updateCosted defaultPlannerStepSize z2 z3 r3).val)
    (hPred : pred = (sl.predictCosted z2).val)
    (hTrT1 : TransInv 0 (1 / 16) 0 (1 / 80) 0 (3 / 10 + 1 / 10000) sl)
    (hBias : |numerical32 sl.rewardBias.value - (if a0 = t1 then 3 / 10 else 0)| ≤ 1 / 20000) :
    TransInv (if hZero then 0 else 1 / 80) (if hZero then 1 / 16 else 7 / 80)
      (if hZero then 0 else 1 / 80) (2 / 80)
      (if hZero then 0 else 17 / 100) (1 / 2) upd ∧
    |numerical32 pred.reward.value| ≤ 301 / 1000 ∧
    |numerical32 upd.rewardBias.value - (if a0 = t1 then 137 / 1000 else -(16 / 100))| ≤
      1 / 1000 ∧
    (∀ i : Fin 16, |numerical32 (upd.rewardWeights.get i).value -
      (1 / 100) * (-16 - numerical32 pred.reward.value) * numerical32 (z2.get i).value| ≤
      1 / 30000) := by
  have hTP : (∀ i : Fin 16, |numerical32 (pred.nextLatent.get i).value| ≤ 1 / 14) ∧
      |numerical32 pred.reward.value - (((List.finRange 16).map fun i =>
        numerical32 (sl.rewardWeights.get i).value * numerical32 (z2.get i).value).sum +
        numerical32 sl.rewardBias.value)| ≤ 1 / 50000 := by
    rw [hPred]
    exact transitionSlice_predict_bounds sl z2 0 (1 / 16) 0 (1 / 80) 0 (3 / 10 + 1 / 10000)
      hTrT1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hRW0 : ∀ i : Fin 16, numerical32 (sl.rewardWeights.get i).value = 0 := fun i =>
    abs_eq_zero.mp (le_antisymm (hTrT1.rewW i) (abs_nonneg _))
  have hSum0 : ((List.finRange 16).map fun i =>
      numerical32 (sl.rewardWeights.get i).value * numerical32 (z2.get i).value).sum = 0 :=
    plan_list_sum16_zero_left (fun i => numerical32 (sl.rewardWeights.get i).value)
      (fun i => numerical32 (z2.get i).value) hRW0
  have hPredDiff : |numerical32 pred.reward.value - numerical32 sl.rewardBias.value| ≤
      1 / 50000 := by
    have h1 := hTP.2
    rw [hSum0, zero_add] at h1; exact h1
  have hPredAbs : |numerical32 pred.reward.value| ≤ 301 / 1000 :=
    le_trans (plan_q_abs_le_of_sub hPredDiff hTrT1.rewB) (by norm_num)
  have hTU := transitionSlice_update_bounds sl z2 z3 r3 0 (1 / 16) 0 (1 / 80) 0
    (3 / 10 + 1 / 10000) hTrT1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by rw [hR3]; norm_num) hZero hZPrev
  refine ⟨?_, hPredAbs, ?_, ?_⟩
  · rw [hUpd]
    cases hZero
    · simp only [Bool.false_eq_true, ↓reduceIte] at hTU ⊢
      exact transInv_mono hTU.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by rw [hR3]; norm_num) (by rw [hR3]; norm_num)
    · simp only [↓reduceIte] at hTU ⊢
      exact transInv_mono hTU.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by rw [hR3]; norm_num)
  · have hRB : |numerical32 upd.rewardBias.value - (numerical32 sl.rewardBias.value +
        (1 / 100) * (-16 - numerical32 pred.reward.value))| ≤ 1 / 30000 := by
      rw [hUpd, hPred]
      have h0 := hTU.2.2.1
      rw [hR3] at h0; exact h0
    by_cases hEq : a0 = t1
    · simp only [hEq, ↓reduceIte] at hBias ⊢
      have hId : numerical32 upd.rewardBias.value - 137 / 1000 =
          (numerical32 upd.rewardBias.value - (numerical32 sl.rewardBias.value +
            (1 / 100) * (-16 - numerical32 pred.reward.value))) +
          ((99 / 100) * (numerical32 sl.rewardBias.value - 3 / 10) -
            (1 / 100) * (numerical32 pred.reward.value - numerical32 sl.rewardBias.value)) := by
        ring
      rw [hId]
      have hT := abs_add_le
        (numerical32 upd.rewardBias.value - (numerical32 sl.rewardBias.value +
          (1 / 100) * (-16 - numerical32 pred.reward.value)))
        ((99 / 100) * (numerical32 sl.rewardBias.value - 3 / 10) -
          (1 / 100) * (numerical32 pred.reward.value - numerical32 sl.rewardBias.value))
      have hT2 := abs_sub ((99 / 100) * (numerical32 sl.rewardBias.value - 3 / 10))
        ((1 / 100) * (numerical32 pred.reward.value - numerical32 sl.rewardBias.value))
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 99 / 100)] at hT2
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)] at hT2
      have hS := le_trans hT2 (add_le_add (mul_le_mul_of_nonneg_left hBias (by norm_num))
        (mul_le_mul_of_nonneg_left hPredDiff (by norm_num)))
      exact le_trans (le_trans hT (add_le_add hRB hS)) (by norm_num)
    · simp only [hEq, ↓reduceIte, sub_zero] at hBias ⊢
      have hId : numerical32 upd.rewardBias.value - -(16 / 100) =
          (numerical32 upd.rewardBias.value - (numerical32 sl.rewardBias.value +
            (1 / 100) * (-16 - numerical32 pred.reward.value))) +
          ((99 / 100) * numerical32 sl.rewardBias.value -
            (1 / 100) * (numerical32 pred.reward.value - numerical32 sl.rewardBias.value)) := by
        ring
      rw [hId]
      have hT := abs_add_le
        (numerical32 upd.rewardBias.value - (numerical32 sl.rewardBias.value +
          (1 / 100) * (-16 - numerical32 pred.reward.value)))
        ((99 / 100) * numerical32 sl.rewardBias.value -
          (1 / 100) * (numerical32 pred.reward.value - numerical32 sl.rewardBias.value))
      have hT2 := abs_sub ((99 / 100) * numerical32 sl.rewardBias.value)
        ((1 / 100) * (numerical32 pred.reward.value - numerical32 sl.rewardBias.value))
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 99 / 100)] at hT2
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)] at hT2
      have hS := le_trans hT2 (add_le_add (mul_le_mul_of_nonneg_left hBias (by norm_num))
        (mul_le_mul_of_nonneg_left hPredDiff (by norm_num)))
      exact le_trans (le_trans hT (add_le_add hRB hS)) (by norm_num)
  · intro i
    rw [hUpd, hPred]
    have h1 := hTU.2.2.2 i
    rw [hRW0 i, zero_add, hR3] at h1; exact h1

theorem t3_model_trans_bounds
    (p3 : SmdpPlannerState probeCfg.plannerConfig)
    (a0 a1 t1 : Fin 2) (hNe : a1 ≠ a0) (z0 z1 z2 z3 : LatentVec 16)
    (s : ℚ) (hS : (a0 = t1 ∧ s = 1) ∨ (a0 ≠ t1 ∧ s = -1))
    (hP3 : PrefixP3 a0 a1 z0 z1 s 30 p3)
    (r3 : ModelReward) (hR3 : numerical32 r3.value = -16) (hZero : Bool)
    (hZPrev : hZero = true → ZeroLatentVec z2) :
    let sl := p3.transitions.get t1
    let upd := (sl.updateCosted defaultPlannerStepSize z2 z3 r3).val
    let pred := (sl.predictCosted z2).val
    TransInv (if hZero then 0 else 1 / 80) (if hZero then 1 / 16 else 7 / 80)
      (if hZero then 0 else 1 / 80) (2 / 80)
      (if hZero then 0 else 17 / 100) (1 / 2) upd ∧
    |numerical32 pred.reward.value| ≤ 301 / 1000 ∧
    |numerical32 upd.rewardBias.value - (if a0 = t1 then 137 / 1000 else -(16 / 100))| ≤
      1 / 1000 ∧
    (∀ i : Fin 16, |numerical32 (upd.rewardWeights.get i).value -
      (1 / 100) * (-16 - numerical32 pred.reward.value) * numerical32 (z2.get i).value| ≤
      1 / 30000) := by
  have hTrT1 : TransInv 0 (1 / 16) 0 (1 / 80) 0 (3 / 10 + 1 / 10000) (p3.transitions.get t1) := by
    rcases fin2_cases_t1 hNe hS with ⟨rfl, _, _⟩ | ⟨_, rfl, _⟩
    · exact transInv_mono hP3.tr0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    · exact transInv_mono hP3.tr1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
  have hBias : |numerical32 (p3.transitions.get t1).rewardBias.value -
      (if a0 = t1 then 3 / 10 else 0)| ≤ 1 / 20000 := by
    rcases fin2_cases_t1 hNe hS with ⟨rfl, _, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [↓reduceIte]
      exact le_trans (q_1_30_eq ▸ hP3.tr0B) (by norm_num)
    · have hNeT : otherFin2 a1 ≠ a1 := otherFin2_ne a1
      simp only [hNeT, ↓reduceIte, sub_zero]
      exact hP3.tr1B
  exact t3_model_trans_bounds_of (p3.transitions.get t1) _ _ a0 t1 z2 z3 r3 hR3 hZero hZPrev
    rfl rfl hTrT1 hBias

private theorem noCue_backup_step (st : SmdpPlannerState probeCfg.plannerConfig)
    (mask3 : ActionMask probeCfg.maxActions) (t1 : Fin 2) (refA : Fin 2 → ℚ)
    (hRefAbs : ∀ a : Fin 2, |refA a| ≤ 3 / 10)
    (VB dQ gap : ℚ) (hVBLe : VB ≤ 79 / 100) (hDQLe : dQ ≤ 19 / 100)
    (hInv : NoCueBkInv t1 refA VB dQ gap st) :
    NoCueBkInv t1 refA (VB + 8 / 1000) (dQ + 1 / 100) (gap - 1 / 100)
      (smdpDynaBackupStep st (v2OptionPolicy probeCfg mask3)) := by
  set st' := smdpDynaBackupStep st (v2OptionPolicy probeCfg mask3)
  have hPopS : 0 < st.queries.populatedCount := by rw [hInv.pop]; decide
  set q := (st.queries.nextPopulatedQuery hPopS).2.1
  have hSlotLt : st.queries.readCursor.val % 4 < 4 := Nat.mod_lt _ (by decide)
  have hNxt := querySet_next_eq st.queries hPopS
    ⟨st.queries.readCursor.val % 4, Nat.lt_trans hSlotLt (by decide)⟩ (by rw [hInv.pop])
  have hLatZ : ZeroLatentVec q.latent := by
    have h1 : q = st.queries.entries.get
        ⟨st.queries.readCursor.val % 4, Nat.lt_trans hSlotLt (by decide)⟩ := hNxt.1
    rw [h1]; exact hInv.ent ⟨st.queries.readCursor.val % 4, hSlotLt⟩
  have hQBAll : ∀ a : Fin 2, |numerical32 (st.actionValues.get a).bias.value| ≤ 1 := fun a =>
    le_trans (plan_q_abs_le_of_sub (hInv.qRef a) (hRefAbs a))
      (le_trans (add_le_add le_rfl hDQLe) (by norm_num))
  have hER : |numerical32 (st.transitions.get q.action).rewardBias.value -
      numerical32 (st.actionValues.get q.action).bias.value| ≤ dQ + 1 / 1000 := by
    rw [add_comm]; exact q_abs_sub_mid (hInv.tr q.action).2 (hInv.qRef q.action)
  have hBk := zeroLatent_backup_step st mask3 hPopS hLatZ 0 (1 / 16) 0 (2 / 80) 0 (1 / 2)
    (1 / 5000) (75 / 100) 1 2 VB 1 (76 / 100)
    (numerical32 (st.actionValues.get q.action).bias.value) (dQ + 1 / 1000) 0
    (hInv.tr q.action).1 (hInv.opt _) hInv.vZW hInv.qZW hInv.vB hQBAll
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (le_trans hVBLe (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hER (by rw [sub_self, abs_zero])
  have hQSt : st'.queries = (st.queries.nextPopulatedQuery hPopS).2.2 := hBk.2.2.2.2.2.1
  have hShift : |numerical32 (st'.actionValues.get q.action).bias.value -
      numerical32 (st.actionValues.get q.action).bias.value| ≤ 1 / 100 := by
    have h1 : |numerical32 (st'.actionValues.get q.action).bias.value -
        numerical32 (st.actionValues.get q.action).bias.value| ≤
        0 + (1 / 100) * (dQ + 1 / 1000 + VB) + 1 / 20000 := hBk.2.2.2.2.2.2.2.2.2.2
    rw [zero_add] at h1
    exact le_trans h1 (le_trans (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hDQLe le_rfl) hVBLe) (by norm_num)) le_rfl) (by norm_num))
  refine ⟨(congrArg QuerySet.populatedCount hQSt).trans (hNxt.2.2.2.1.trans hInv.pop),
    fun k => by
      have hEq := (congrArg (fun qs => qs.entries.get
          ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩) hQSt).trans
        (congrArg (fun v => v.get ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩) hNxt.2.1)
      rw [hEq]; exact hInv.ent k,
    fun a => by rw [hBk.1]; exact hInv.tr a,
    fun o => by rw [hBk.2.1]; exact hInv.opt o,
    hBk.2.2.2.2.2.2.1, hBk.2.2.2.2.2.2.2.1,
    by have h1 : |numerical32 st'.stateValue.bias.value| ≤ VB + (1 / 100) * (76 / 100) +
        1 / 20000 := hBk.2.2.2.2.2.2.2.2.1
       rw [add_assoc] at h1
       exact le_trans h1 (add_le_add le_rfl (by norm_num)),
    fun a => ?_, ?_⟩
  · by_cases hEq : a = q.action
    · subst hEq
      rw [add_comm]; exact q_abs_add_mid hShift (hInv.qRef q.action)
    · have hNE := hBk.2.2.2.2.2.2.2.2.2.1 a hEq
      change |numerical32 (st'.actionValues.get a).bias.value - refA a| ≤ _
      rw [hNE]; exact le_trans (hInv.qRef a) (le_add_of_nonneg_right (by norm_num))
  · by_cases hEq : q.action = t1
    · have hNE : st'.actionValues.get (otherFin2 t1) = st.actionValues.get (otherFin2 t1) :=
        hBk.2.2.2.2.2.2.2.2.2.1 (otherFin2 t1) (by rw [hEq]; exact otherFin2_ne t1)
      have h1 : numerical32 (st'.actionValues.get (otherFin2 t1)).bias.value =
          numerical32 (st.actionValues.get (otherFin2 t1)).bias.value := by rw [hNE]
      rw [h1]; rw [hEq] at hShift
      have hS1 := (q_abs_sub_bounds hShift).1
      have hSub := sub_le_sub_right hS1
        (numerical32 (st.actionValues.get (otherFin2 t1)).bias.value)
      have hRe : numerical32 (st.actionValues.get t1).bias.value - 1 / 100 -
          numerical32 (st.actionValues.get (otherFin2 t1)).bias.value =
          (numerical32 (st.actionValues.get t1).bias.value -
            numerical32 (st.actionValues.get (otherFin2 t1)).bias.value) - 1 / 100 := by ring
      rw [hRe] at hSub
      exact le_trans (sub_le_sub_right hInv.gapH (1 / 100)) hSub
    · have hOEq : q.action = otherFin2 t1 := by
        rcases fin2_eq_or_eq_other t1 q.action with h | h
        · exact False.elim (hEq h)
        · exact h
      have hNE : st'.actionValues.get t1 = st.actionValues.get t1 :=
        hBk.2.2.2.2.2.2.2.2.2.1 t1 (fun h => hEq h.symm)
      have h1 : numerical32 (st'.actionValues.get t1).bias.value =
          numerical32 (st.actionValues.get t1).bias.value := by rw [hNE]
      rw [h1]; rw [hOEq] at hShift
      have hS2 := (q_abs_sub_bounds hShift).2
      have hSub := sub_le_sub_left hS2 (numerical32 (st.actionValues.get t1).bias.value)
      have hRe : numerical32 (st.actionValues.get t1).bias.value -
          (numerical32 (st.actionValues.get (otherFin2 t1)).bias.value + 1 / 100) =
          (numerical32 (st.actionValues.get t1).bias.value -
            numerical32 (st.actionValues.get (otherFin2 t1)).bias.value) - 1 / 100 := by ring
      rw [hRe] at hSub
      exact le_trans (sub_le_sub_right hInv.gapH (1 / 100)) hSub

private theorem noCue_backup_4steps
    (st : SmdpPlannerState probeCfg.plannerConfig)
    (mask3 : ActionMask probeCfg.maxActions) (t1 : Fin 2) (z4 : LatentVec 16)
    (refA : Fin 2 → ℚ) (hRefAbs : ∀ a : Fin 2, |refA a| ≤ 3 / 10)
    (h0 : NoCueBkInv t1 refA (75 / 100) (15 / 100) (69 / 1000) st) :
    let p4 := (runSmdpBackups 4 st (v2OptionPolicy probeCfg mask3)).1
    (28 / 1000 : ℚ) ≤ numerical32 ((p4.actionValues.get t1).eval z4).value -
      numerical32 ((p4.actionValues.get (otherFin2 t1)).eval z4).value ∧
    (∀ a : Fin 2, |numerical32 ((p4.actionValues.get a).eval z4).value| ≤ 2) := by
  have hPop : 0 < st.queries.populatedCount := by rw [h0.pop]; decide
  have h1 := noCue_backup_step st mask3 t1 refA hRefAbs _ _ _ (by norm_num) (by norm_num) h0
  have h2 := noCue_backup_step _ mask3 t1 refA hRefAbs _ _ _ (by norm_num) (by norm_num) h1
  have h3 := noCue_backup_step _ mask3 t1 refA hRefAbs _ _ _ (by norm_num) (by norm_num) h2
  have h4 := noCue_backup_step _ mask3 t1 refA hRefAbs _ _ _ (by norm_num) (by norm_num) h3
  rw [runSmdpBackups_4_eq st (v2OptionPolicy probeCfg mask3) hPop]
  have hEv : ∀ a : Fin 2,
      numerical32 (((smdpDynaBackupStep (smdpDynaBackupStep (smdpDynaBackupStep
        (smdpDynaBackupStep st (v2OptionPolicy probeCfg mask3))
        (v2OptionPolicy probeCfg mask3)) (v2OptionPolicy probeCfg mask3))
        (v2OptionPolicy probeCfg mask3)).actionValues.get a).eval z4).value =
      numerical32 ((smdpDynaBackupStep (smdpDynaBackupStep (smdpDynaBackupStep
        (smdpDynaBackupStep st (v2OptionPolicy probeCfg mask3))
        (v2OptionPolicy probeCfg mask3)) (v2OptionPolicy probeCfg mask3))
        (v2OptionPolicy probeCfg mask3)).actionValues.get a).bias.value :=
    fun a => linearHead_eval16_zeroWeights _ z4 (h4.qZW a)
  refine ⟨?_, ?_⟩
  · rw [hEv t1, hEv (otherFin2 t1)]; exact le_trans (by norm_num) h4.gapH
  · intro a; rw [hEv a]
    exact le_trans (plan_q_abs_le_of_sub (h4.qRef a) (hRefAbs a)) (by norm_num)

private theorem pushed_queries_p3_zero (qs qs0 : QuerySet 16 2 16) (z0 z1 z2 : LatentVec 16)
    (a0 a1 t1 : Fin 2) (hZ0 : ZeroLatentVec z0) (hZ1 : ZeroLatentVec z1) (hZ2 : ZeroLatentVec z2)
    (hEq : qs = qs0) (hPop : qs0.populatedCount = 3)
    (hE0 : qs0.entries.get ⟨0, by decide⟩ = ⟨z0, a0⟩)
    (hE1 : qs0.entries.get ⟨1, by decide⟩ = ⟨z0, a0⟩)
    (hE2 : qs0.entries.get ⟨2, by decide⟩ = ⟨z1, a1⟩) :
    let qs' := qs.push probeCfg.plannerConfig.queryCapacityPos ⟨z2, t1⟩
    qs'.populatedCount = 4 ∧
    (∀ k : Fin 4,
      ZeroLatentVec (qs'.entries.get ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩).latent) := by
  subst hEq
  have hPush := querySet_push_eq qs probeCfg.plannerConfig.queryCapacityPos ⟨z2, t1⟩
    (by rw [hPop]; decide)
  refine ⟨hPush.1.trans (by rw [hPop]), fun k => ?_⟩
  match k with
  | ⟨0, _⟩ => rw [(hPush.2.2.2.2 ⟨0, by decide⟩ (by rw [hPop]; decide)).trans hE0]; exact hZ0
  | ⟨1, _⟩ => rw [(hPush.2.2.2.2 ⟨1, by decide⟩ (by rw [hPop]; decide)).trans hE1]; exact hZ0
  | ⟨2, _⟩ => rw [(hPush.2.2.2.2 ⟨2, by decide⟩ (by rw [hPop]; decide)).trans hE2]; exact hZ1
  | ⟨3, _⟩ =>
    rw [(congrArg (fun idx => (qs.push probeCfg.plannerConfig.queryCapacityPos ⟨z2, t1⟩).entries.get
      idx) (Fin.ext hPop)).symm.trans hPush.2.2.2.1]
    exact hZ2

theorem planner_t3_perceiving_noCue
    (p3 : SmdpPlannerState probeCfg.plannerConfig)
    (a0 a1 t1 : Fin 2) (hNe : a1 ≠ a0) (z0 z1 z2 z3 z4 : LatentVec 16)
    (hZ0 : ZeroLatentVec z0) (hZ1 : ZeroLatentVec z1) (hZ2 : ZeroLatentVec z2)
    (s : ℚ) (hS : (a0 = t1 ∧ s = 1) ∨ (a0 ≠ t1 ∧ s = -1))
    (hP3 : PrefixP3 a0 a1 z0 z1 s 30 p3)
    (mask3 : ActionMask probeCfg.maxActions)
    (r3 : ModelReward) (hR3 : numerical32 r3.value = -16)
    (beh2 tgt2 : UnitProb) (optTgt2 : Vector UnitProb 4) (ext2 : Vector LatentScalar 4)
    (trEv : TrackEvent probeCfg.plannerConfig.model.optionCount) :
    let inp3 : SmdpTransitionInput probeCfg.plannerConfig.model :=
      ⟨z2, t1, r3, z3, beh2, tgt2, optTgt2, v2OptionTermProbs probeCfg,
        v2OptionNextPolicies probeCfg mask3 z3, Vector.replicate 4 tgt2, ext2, trEv⟩
    let p4 := (smdpLearnAndPlanCosted p3 (v2OptionPolicy probeCfg mask3) inp3).val.1
    (28 / 1000 : ℚ) ≤ numerical32 ((p4.actionValues.get t1).eval z4).value -
      numerical32 ((p4.actionValues.get (otherFin2 t1)).eval z4).value ∧
    (∀ a : Fin 2, |numerical32 ((p4.actionValues.get a).eval z4).value| ≤ 2) := by
  intro inp3 p4
  have hML := smdpModelLearn_fields p3 inp3
  set learned := (smdpModelLearnCosted p3 inp3).val
  have hTrT1 := t3_model_trans_bounds p3 a0 a1 t1 hNe z0 z1 z2 z3 s hS hP3 r3 hR3
    true (fun _ => hZ2)
  dsimp only at hTrT1
  set refA : Fin 2 → ℚ := fun a =>
    if a = a0 then (if a0 = t1 then 137 / 1000 else -(3 / 10))
    else (if a1 = t1 then -(16 / 100) else 0)
  have hLTr : ∀ a : Fin 2,
      TransInv 0 (1 / 16) 0 (2 / 80) 0 (1 / 2) (learned.transitions.get a) ∧
      |numerical32 (learned.transitions.get a).rewardBias.value - refA a| ≤ 1 / 1000 := by
    intro a
    by_cases hEq : a = t1
    · subst hEq
      have hE : learned.transitions.get a =
          ((p3.transitions.get a).updateCosted defaultPlannerStepSize z2 z3 r3).val := hML.1
      rw [hE]; refine ⟨hTrT1.1, ?_⟩
      rcases fin2_cases_t1 hNe hS with ⟨rfl, _, _⟩ | ⟨_, rfl, _⟩
      · have h1 := hTrT1.2.2.1; simp only [refA, ↓reduceIte] at h1 ⊢; exact h1
      · have h1 := hTrT1.2.2.1; have hNe0 : a0 ≠ a1 := fun h => hNe h.symm
        simp only [refA, hNe, hNe0, ↓reduceIte] at h1 ⊢; exact h1
    · rw [hML.2.1 a hEq]
      rcases fin2_cases_ne hNe a with rfl | rfl
      · have h1 := hP3.tr0B
        rcases fin2_cases_t1 hNe hS with ⟨rfl, _, _⟩ | ⟨_, _, rfl⟩
        · exact False.elim (hEq rfl)
        · simp only [refA, hEq, ↓reduceIte]
          have hNorm : (-1 : ℚ) * (30 / 100) = -(3 / 10) := by norm_num
          rw [hNorm] at h1
          exact ⟨transInv_mono hP3.tr0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num), le_trans h1 (by norm_num)⟩
      · simp only [refA, hNe, hEq, ↓reduceIte, sub_zero]
        exact ⟨transInv_mono hP3.tr1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num), le_trans hP3.tr1B (by norm_num)⟩
  have hLOpt : ∀ o : Fin 4,
      OptRewardInv (1 / 5000) (75 / 100) 1 2 (learned.smdpOptions.get o) := by
    intro o; rw [hML.2.2.1 o]
    change OptRewardInv _ _ _ _ (((p3.smdpOptions.get o).updateCosted .retrace
      defaultPlannerLambda defaultPlannerStepSize (optTgt2.get o) beh2
      ((v2OptionTermProbs probeCfg).get o) ((v2OptionNextPolicies probeCfg mask3 z3).get o)
      z2 z3 t1 r3).val)
    rw [v2OptionTermProbs_get o, v2OptionNextPolicies_get mask3 z3 o]
    have hO3 : OptRewardInv (1 / 10000) (314 / 1000) (1 / 12000) (7 / 5) (p3.smdpOptions.get o) :=
      optRewardInv_mono (hP3.opt o) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hU := smdpOptionModel_update_reward_inv (p3.smdpOptions.get o)
      (p3.optionsGammaAligned o) mask3 o (optTgt2.get o) beh2 z2 z3 t1 r3 16 (1 / 10000)
      (314 / 1000) (1 / 12000) (7 / 5) 0 17 hO3 (by rw [hR3]; norm_num)
      (fun i => by rw [hZ2 i, abs_zero]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact optRewardInv_mono hU (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hReal := t3_real_q_bounds p3 a0 a1 t1 hNe z0 z1 z2 z3 s hS hP3 r3 hR3 beh2 tgt2
  dsimp only at hReal
  set realTc := offPolicyTraceWeight .retrace defaultPlannerLambda tgt2 beh2
  set realRho := realTransitionWeight .retrace tgt2 beh2
  set realTgt := bellmanTarget defaultPlannerGamma r3 (p3.stateValue.eval z3)
  set qRes := (updateRealActionValuesCosted defaultPlannerGamma defaultPlannerStepSize realTc
    p3.actionValues p3.actionValueTraces z2 t1 realTgt).val
  set vRes := (updateRealStateValueCosted defaultPlannerGamma defaultPlannerStepSize realTc
    realRho p3.stateValue p3.stateValueTrace z2 realTgt).val
  have hQZW : ∀ a : Fin 2, HeadZeroWeights (qRes.1.get a) := fun a => by
    rcases fin2_eq_or_eq_other t1 a with rfl | rfl
    · exact hReal.2.2.2.2.2.2.2.1 hZ2
    · exact hReal.2.2.2.2.2.1
  have hQRef : ∀ a : Fin 2, |numerical32 (qRes.1.get a).bias.value - refA a| ≤ 15 / 100 :=
    fun a => by
      rcases fin2_cases_ne hNe a with rfl | rfl
      · simp only [refA, ↓reduceIte]; exact hReal.2.2.2.1
      · simp only [refA, hNe, ↓reduceIte]; exact hReal.2.2.2.2.1
  have hVZW : HeadZeroWeights vRes.1 := hReal.2.2.2.2.2.2.2.2.2.2 hZ2
  have hRefAbs : ∀ a : Fin 2, |refA a| ≤ 3 / 10 := fun a => by
    rcases fin2_cases_ne hNe a with rfl | rfl
    · simp only [refA, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [refA, hNe, ↓reduceIte]; split_ifs <;> norm_num
  have hPQ := pushed_queries_p3_zero learned.queries p3.queries z0 z1 z2 a0 a1 t1
    hZ0 hZ1 hZ2 hML.2.2.2.1 hP3.pop hP3.e0 hP3.e1 hP3.e2
  have hLap : p4 = (runSmdpBackups 4 { learned with
        queries := learned.queries.push probeCfg.plannerConfig.queryCapacityPos ⟨z2, t1⟩
        stateValue := vRes.1
        stateValueTrace := vRes.2
        actionValues := qRes.1
        actionValueTraces := qRes.2 } (v2OptionPolicy probeCfg mask3)).1 := by
    have hF := smdpLearnAndPlan_fields p3 (v2OptionPolicy probeCfg mask3) inp3
    dsimp only at hF
    rw [hML.2.2.2.2.1, hML.2.2.2.2.2.1, hML.2.2.2.2.2.2.1, hML.2.2.2.2.2.2.2.1] at hF
    exact hF
  rw [hLap]
  exact noCue_backup_4steps _ mask3 t1 z4 refA hRefAbs
    ⟨hPQ.1, hPQ.2, hLTr, hLOpt, hVZW, hQZW, hReal.2.2.2.2.2.2.2.2.1, hQRef, hReal.2.1⟩

end AcornVerif.V2.AgentV2PerceivingFrame2PlanNoCue
