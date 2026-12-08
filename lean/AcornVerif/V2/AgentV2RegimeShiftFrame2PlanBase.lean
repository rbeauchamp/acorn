module

public import AcornVerif.V2.AgentV2PerceivingFrame2PlanPrefix

@[expose] public section

namespace AcornVerif.V2.AgentV2RegimeShiftFrame2PlanBase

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

private theorem q_0_le_99_100 : (0 : ℚ) ≤ 99 / 100 := by decide +kernel
private theorem q_99_100_le_1 : (99 : ℚ) / 100 ≤ 1 := by decide +kernel
private theorem q_0_le_1_100 : (0 : ℚ) ≤ 1 / 100 := by decide +kernel
private theorem q_0_le_127_128 : (0 : ℚ) ≤ 127 / 128 := by decide +kernel
private theorem q_127_128_le_1 : (127 : ℚ) / 128 ≤ 1 := by decide +kernel
private theorem q_0_le_1_20000 : (0 : ℚ) ≤ 1 / 20000 := by decide +kernel
private theorem q_0_le_18_100 : (0 : ℚ) ≤ 18 / 100 := by decide +kernel
private theorem q_0_le_15_1000 : (0 : ℚ) ≤ 15 / 1000 := by decide +kernel
private theorem q_0_le_14_100 : (0 : ℚ) ≤ 14 / 100 := by decide +kernel
private theorem q_1_20_le_3_50 : (1 : ℚ) / 20 ≤ 3 / 50 := by decide +kernel
private theorem q_1_16_le_1_8 : (1 : ℚ) / 16 ≤ 1 / 8 := by decide +kernel
private theorem q_2_10_le_5 : (2 : ℚ) / 10 ≤ 5 := by decide +kernel
private theorem q_1_1000_le_1 : (1 : ℚ) / 1000 ≤ 1 := by decide +kernel
private theorem q_6_10_le_5 : (6 : ℚ) / 10 ≤ 5 := by decide +kernel
private theorem q_2_50k_le_1_10k : (2 : ℚ) / 50000 ≤ 1 / 10000 := by decide +kernel
private theorem q_15_1000_le_18_100 : (15 : ℚ) / 1000 ≤ 18 / 100 := by decide +kernel
private theorem q_1_100_1e4_30k : (1 / 100 : ℚ) * (1 / 10000) + 1 / 30000 ≤ 1 / 20000 := by
  decide +kernel
private theorem q_1_100_2_50k_30k : (1 / 100 : ℚ) * (2 / 50000) + 1 / 30000 ≤ 1 / 20000 := by
  decide +kernel
private theorem q_1_50k_add_1_50k : (1 : ℚ) / 50000 + 1 / 50000 ≤ 2 / 50000 := by decide +kernel
private theorem q_6_10_1e4_le_1 : (6 : ℚ) / 10 + 1 / 10000 ≤ 1 := by decide +kernel
private theorem q_1_le_15 : (1 : ℚ) ≤ 15 := by decide
private theorem q_1_le_38 : (1 : ℚ) ≤ 38 := by decide
private theorem q_3_le_38 : (2 : ℚ) + 1 ≤ 38 := by decide +kernel
private theorem q_2_le_2 : (1 : ℚ) + 1 ≤ 2 := by decide +kernel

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

private theorem q_99p01 : (99 : ℚ) / 100 + 1 / 100 = 1 := by decide +kernel
private theorem q_99m1 : (99 : ℚ) / 100 - 1 = -(1 / 100) := by decide +kernel

private theorem q_ema_eq (b t : ℚ) :
    b + (1 / 100) * (t - b) = (99 / 100) * b + (1 / 100) * t := by
  have h2 : (1 : ℚ) - 1 / 100 = 99 / 100 := (eq_sub_of_add_eq q_99p01).symm
  rw [mul_sub, ← add_sub_assoc, add_sub_right_comm, ← h2, sub_mul, one_mul]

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

private theorem q_ema_abs_le {v' v jt VAbs M : ℚ}
    (hU : |v' - ((99 / 100) * v + (1 / 100) * jt)| ≤ 1 / 30000)
    (hV : |v| ≤ VAbs) (hJ : |jt| ≤ M + VAbs + 1 / 10000) :
    |v'| ≤ VAbs + (1 / 100) * M + 1 / 20000 := by
  have hEx : |(99 / 100) * v + (1 / 100) * jt| ≤
      VAbs + (1 / 100) * M + (1 / 100) * (1 / 10000) := by
    have hT := abs_add_le ((99 / 100) * v) ((1 / 100) * jt)
    rw [abs_mul, abs_mul, abs_of_nonneg q_0_le_99_100, abs_of_nonneg q_0_le_1_100] at hT
    have h1 := add_le_add (mul_le_mul_of_nonneg_left hV q_0_le_99_100)
      (mul_le_mul_of_nonneg_left hJ q_0_le_1_100)
    have hEq : (99 / 100 : ℚ) * VAbs + (1 / 100) * (M + VAbs + 1 / 10000) =
        VAbs + (1 / 100) * M + (1 / 100) * (1 / 10000) := by
      rw [mul_add, mul_add, ← add_assoc, ← add_assoc, add_right_comm ((99 / 100 : ℚ) * VAbs),
        ← add_mul, q_99p01, one_mul]
    exact hT.trans (hEq ▸ h1)
  have hS := plan_q_abs_le_of_sub hU hEx
  rw [add_assoc] at hS
  exact hS.trans (add_le_add le_rfl q_1_100_1e4_30k)

private theorem q_vneg_step {sv' sv sjt VNeg M VAbs : ℚ}
    (hU : |sv' - ((99 / 100) * sv + (1 / 100) * sjt)| ≤ 1 / 30000)
    (hVNeg : -VNeg ≤ sv) (hVNegNN : 0 ≤ VNeg)
    (hJ : |sjt| ≤ M + VAbs + 1 / 10000) :
    -(VNeg + (1 / 100) * (M + VAbs) + 1 / 20000) ≤ sv' := by
  have h2 : (99 / 100) * sv + (1 / 100) * sjt - 1 / 30000 ≤ sv' :=
    sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp (abs_le.mp hU).1)
  have hSV : -VNeg ≤ (99 / 100) * sv :=
    q_mul_ge_neg_of_nonneg q_0_le_99_100 q_99_100_le_1 hVNegNN hVNeg
  have hSJ : -(1 / 100) * (M + VAbs + 1 / 10000) ≤ (1 / 100) * sjt := by
    rw [neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (abs_le.mp hJ).1 q_0_le_1_100
  have hLo : -(VNeg + (1 / 100) * (M + VAbs) + 1 / 20000) ≤
      -VNeg + -(1 / 100) * (M + VAbs + 1 / 10000) - 1 / 30000 := by
    have hEqR : -VNeg + -(1 / 100) * (M + VAbs + 1 / 10000) - 1 / 30000 =
        -(VNeg + (1 / 100) * (M + VAbs) + ((1 / 100) * (1 / 10000) + 1 / 30000)) := by
      rw [neg_mul, mul_add (1 / 100 : ℚ) (M + VAbs), neg_add, sub_eq_add_neg,
        neg_add, neg_add, neg_add, add_assoc (-VNeg), add_assoc (-(1 / 100 * (M + VAbs))),
        ← add_assoc (-VNeg)]
    rw [hEqR]
    exact neg_le_neg (add_le_add le_rfl q_1_100_1e4_30k)
  exact hLo.trans ((sub_le_sub_right (add_le_add hSV hSJ) _).trans h2)

private theorem q_step_upper {sq' sq sr sv QHi VAbs : ℚ}
    (hU : |sq' - ((99 / 100) * sq + (1 / 100) * (sr + (127 / 128) * sv))| ≤ 1 / 20000)
    (hQ : sq ≤ QHi) (hQNN : 0 ≤ QHi) (hR : sr ≤ 18 / 100)
    (hV : sv ≤ VAbs) (hVNN : 0 ≤ VAbs) :
    sq' ≤ QHi + (1 / 100) * (18 / 100 + VAbs) + 1 / 20000 := by
  have h1 : sq' ≤ (99 / 100) * sq + (1 / 100) * (sr + (127 / 128) * sv) + 1 / 20000 := by
    have h := sub_le_iff_le_add.mp (abs_le.mp hU).2
    rwa [add_comm] at h
  have h99 := q_mul_le_of_nonneg q_0_le_99_100 q_99_100_le_1 hQNN hQ
  have h127 := q_mul_le_of_nonneg q_0_le_127_128 q_127_128_le_1 hVNN hV
  have hRV := mul_le_mul_of_nonneg_left (add_le_add hR h127) q_0_le_1_100
  exact h1.trans (add_le_add (add_le_add h99 hRV) le_rfl)

private theorem q_step_lower {sq' sq sr sv QLo VNeg : ℚ}
    (hU : |sq' - ((99 / 100) * sq + (1 / 100) * (sr + (127 / 128) * sv))| ≤ 1 / 20000)
    (hQ : -QLo ≤ sq) (hQNN : 0 ≤ QLo) (hR : -(15 / 1000) ≤ sr)
    (hV : -VNeg ≤ sv) (hVNN : 0 ≤ VNeg) :
    -(QLo + (1 / 100) * (15 / 1000 + VNeg) + 1 / 20000) ≤ sq' := by
  have h1 : (99 / 100) * sq + (1 / 100) * (sr + (127 / 128) * sv) - 1 / 20000 ≤ sq' :=
    sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp (abs_le.mp hU).1)
  have h99 := q_mul_ge_neg_of_nonneg q_0_le_99_100 q_99_100_le_1 hQNN hQ
  have h127 := q_mul_ge_neg_of_nonneg q_0_le_127_128 q_127_128_le_1 hVNN hV
  have hRV : -(1 / 100) * (15 / 1000 + VNeg) ≤ (1 / 100) * (sr + (127 / 128) * sv) := by
    rw [neg_mul, ← mul_neg, neg_add]
    exact mul_le_mul_of_nonneg_left (add_le_add hR h127) q_0_le_1_100
  have hEq : -(QLo + (1 / 100) * (15 / 1000 + VNeg) + 1 / 20000) =
      -QLo + -(1 / 100) * (15 / 1000 + VNeg) - 1 / 20000 := by
    rw [neg_mul, sub_eq_add_neg, neg_add, neg_add]
  exact (hEq ▸ sub_le_sub_right (add_le_add h99 hRV) _).trans h1

private theorem q_ema_sub_self (sq z : ℚ) :
    (99 / 100) * sq + (1 / 100) * z - sq = (1 / 100) * (z - sq) := by
  have h99 : (99 / 100 : ℚ) * sq - sq = -(1 / 100) * sq := by
    calc (99 / 100 : ℚ) * sq - sq = (99 / 100 - 1) * sq := by rw [sub_mul, one_mul]
      _ = -(1 / 100) * sq := by rw [q_99m1]
  rw [add_sub_right_comm, h99, neg_mul, add_comm, ← sub_eq_add_neg, ← mul_sub]

private theorem q_a2_delta {sq' sq sr sv QHi VNeg : ℚ}
    (hU : |sq' - ((99 / 100) * sq + (1 / 100) * (sr + (127 / 128) * sv))| ≤ 1 / 20000)
    (hQ : sq ≤ QHi) (hR : 14 / 100 ≤ sr) (hV : -VNeg ≤ sv) (hVNN : 0 ≤ VNeg) :
    -((1 / 100) * (QHi + VNeg - 14 / 100) + 1 / 20000) ≤ sq' - sq := by
  have h1 : (99 / 100) * sq + (1 / 100) * (sr + (127 / 128) * sv) - 1 / 20000 ≤ sq' :=
    sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp (abs_le.mp hU).1)
  have hSub := sub_le_sub_right h1 sq
  rw [sub_right_comm _ (1 / 20000) sq, q_ema_sub_self] at hSub
  have h127 := q_mul_ge_neg_of_nonneg q_0_le_127_128 q_127_128_le_1 hVNN hV
  have hIn : -(QHi + VNeg - 14 / 100) ≤ sr + (127 / 128) * sv - sq := by
    have hA := sub_le_sub (add_le_add hR h127) hQ
    have hRhs : (14 / 100 : ℚ) + -VNeg - QHi = -(QHi + VNeg - 14 / 100) := by
      rw [neg_sub, sub_eq_add_neg, sub_eq_add_neg, neg_add, add_comm (-QHi), add_assoc]
    rwa [hRhs] at hA
  have hM := mul_le_mul_of_nonneg_left hIn q_0_le_1_100
  rw [mul_neg] at hM
  have hEqR : -((1 / 100) * (QHi + VNeg - 14 / 100) + 1 / 20000) =
      -((1 / 100) * (QHi + VNeg - 14 / 100)) - 1 / 20000 := by
    rw [neg_add, ← sub_eq_add_neg]
  exact (hEqR ▸ sub_le_sub_right hM _).trans hSub

private theorem q_oth_delta {sq' sq sr sv QLo VAbs : ℚ}
    (hU : |sq' - ((99 / 100) * sq + (1 / 100) * (sr + (127 / 128) * sv))| ≤ 1 / 20000)
    (hQ : -QLo ≤ sq) (hR : sr ≤ 15 / 1000) (hV : sv ≤ VAbs) (hVNN : 0 ≤ VAbs) :
    sq' - sq ≤ (1 / 100) * (15 / 1000 + VAbs + QLo) + 1 / 20000 := by
  have h1 : sq' ≤ (99 / 100) * sq + (1 / 100) * (sr + (127 / 128) * sv) + 1 / 20000 := by
    have h := sub_le_iff_le_add.mp (abs_le.mp hU).2
    rwa [add_comm] at h
  have hSub := sub_le_sub_right h1 sq
  rw [add_sub_right_comm _ (1 / 20000) sq, q_ema_sub_self] at hSub
  have h127 := q_mul_le_of_nonneg q_0_le_127_128 q_127_128_le_1 hVNN hV
  have hIn : sr + (127 / 128) * sv - sq ≤ 15 / 1000 + VAbs + QLo := by
    have hA := sub_le_sub (add_le_add hR h127) hQ
    rwa [sub_neg_eq_add] at hA
  exact hSub.trans (add_le_add (mul_le_mul_of_nonneg_left hIn q_0_le_1_100) le_rfl)

private theorem q_prim_upd_approx {q' q pt rb v : ℚ}
    (h1 : |q' - ((99 / 100) * q + (1 / 100) * pt)| ≤ 1 / 30000)
    (hPrim : |pt - (rb + (127 / 128) * v)| ≤ 2 / 50000) :
    |q' - ((99 / 100) * q + (1 / 100) * (rb + (127 / 128) * v))| ≤ 1 / 20000 := by
  have hId : q' - ((99 / 100) * q + (1 / 100) * (rb + (127 / 128) * v)) =
      (q' - ((99 / 100) * q + (1 / 100) * pt)) +
      (1 / 100) * (pt - (rb + (127 / 128) * v)) := by
    rw [mul_sub, sub_add_eq_sub_sub, sub_add_eq_sub_sub, sub_add_sub_cancel]
  rw [hId]
  have hP : |(1 / 100 : ℚ) * (pt - (rb + (127 / 128) * v))| ≤ (1 / 100) * (2 / 50000) := by
    rw [abs_mul, abs_of_nonneg q_0_le_1_100]
    exact mul_le_mul_of_nonneg_left hPrim q_0_le_1_100
  exact (abs_add_le _ _).trans
    ((add_le_add h1 hP).trans (by rw [add_comm]; exact q_1_100_2_50k_30k))

private theorem q_backup_goals_a2 {s3 qa2' qa2 qoth ra2 v VAbs VNeg QHi QLo gap : ℚ}
    (hS3 : s3 = 1 ∨ s3 = -1) (hVAbsNN : 0 ≤ VAbs) (hVNegNN : 0 ≤ VNeg)
    (hQHiNN : 0 ≤ QHi) (hQLoNN : 0 ≤ QLo)
    (hDom : QHi + VNeg - 14 / 100 ≤ 15 / 1000 + VAbs + QLo)
    (hUpd : |qa2' - ((99 / 100) * qa2 + (1 / 100) * (ra2 + (127 / 128) * v))| ≤ 1 / 20000)
    (hR14 : 14 / 100 ≤ s3 * ra2) (hRHi : s3 * ra2 ≤ 18 / 100)
    (hSV : s3 * v ≤ VAbs) (hVNeg : -VNeg ≤ s3 * v)
    (hQA2Hi : s3 * qa2 ≤ QHi) (hQA2Lo : -QLo ≤ s3 * qa2)
    (hQOthHi : s3 * qoth ≤ QHi) (hQOthLo : -QLo ≤ s3 * qoth)
    (hGapH : gap ≤ s3 * (qa2 - qoth)) :
    s3 * qa2' ≤ QHi + (1 / 100) * (18 / 100 + VAbs) + 1 / 20000 ∧
    -(QLo + (1 / 100) * (15 / 1000 + VNeg) + 1 / 20000) ≤ s3 * qa2' ∧
    s3 * qoth ≤ QHi + (1 / 100) * (18 / 100 + VAbs) + 1 / 20000 ∧
    -(QLo + (1 / 100) * (15 / 1000 + VNeg) + 1 / 20000) ≤ s3 * qoth ∧
    gap - ((1 / 100) * (15 / 1000 + VAbs + QLo) + 1 / 20000) ≤ s3 * (qa2' - qoth) := by
  have hQA := q_abs_sub_sgn hS3 hUpd
  rw [mul_add, mul_left_comm s3 (99 / 100), mul_left_comm s3 (1 / 100),
    mul_add, mul_left_comm s3 (127 / 128)] at hQA
  have hRLo : -(15 / 1000) ≤ s3 * ra2 :=
    ((neg_nonpos.mpr q_0_le_15_1000).trans q_0_le_14_100).trans hR14
  have hDelDom : -((1 / 100) * (15 / 1000 + VAbs + QLo) + 1 / 20000) ≤ s3 * qa2' - s3 * qa2 :=
    (neg_le_neg (add_le_add (mul_le_mul_of_nonneg_left hDom q_0_le_1_100) le_rfl)).trans
      (q_a2_delta hQA hQA2Hi hR14 hVNeg hVNegNN)
  have hGap : gap - ((1 / 100) * (15 / 1000 + VAbs + QLo) + 1 / 20000) ≤ s3 * (qa2' - qoth) := by
    rw [mul_sub, sub_eq_add_neg gap]
    have hS := add_le_add hGapH hDelDom
    rwa [mul_sub, sub_add_sub_cancel'] at hS
  have hHInc : (0 : ℚ) ≤ (1 / 100) * (18 / 100 + VAbs) :=
    mul_nonneg q_0_le_1_100 (add_nonneg q_0_le_18_100 hVAbsNN)
  have hLInc : (0 : ℚ) ≤ (1 / 100) * (15 / 1000 + VNeg) :=
    mul_nonneg q_0_le_1_100 (add_nonneg q_0_le_15_1000 hVNegNN)
  exact ⟨q_step_upper hQA hQA2Hi hQHiNN hRHi hSV hVAbsNN,
    q_step_lower hQA hQA2Lo hQLoNN hRLo hVNeg hVNegNN,
    le_add_of_le_of_nonneg (le_add_of_le_of_nonneg hQOthHi hHInc) q_0_le_1_20000,
    (neg_le_neg (le_add_of_le_of_nonneg (le_add_of_nonneg_right hLInc) q_0_le_1_20000)).trans
      hQOthLo,
    hGap⟩

private theorem q_backup_goals_oth {s3 qa2 qoth' qoth roth v VAbs VNeg QHi QLo gap : ℚ}
    (hS3 : s3 = 1 ∨ s3 = -1) (hVAbsNN : 0 ≤ VAbs) (hVNegNN : 0 ≤ VNeg)
    (hQHiNN : 0 ≤ QHi) (hQLoNN : 0 ≤ QLo)
    (hUpd : |qoth' - ((99 / 100) * qoth + (1 / 100) * (roth + (127 / 128) * v))| ≤ 1 / 20000)
    (hROth : |roth| ≤ 15 / 1000)
    (hSV : s3 * v ≤ VAbs) (hVNeg : -VNeg ≤ s3 * v)
    (hQA2Hi : s3 * qa2 ≤ QHi) (hQA2Lo : -QLo ≤ s3 * qa2)
    (hQOthHi : s3 * qoth ≤ QHi) (hQOthLo : -QLo ≤ s3 * qoth)
    (hGapH : gap ≤ s3 * (qa2 - qoth)) :
    s3 * qa2 ≤ QHi + (1 / 100) * (18 / 100 + VAbs) + 1 / 20000 ∧
    -(QLo + (1 / 100) * (15 / 1000 + VNeg) + 1 / 20000) ≤ s3 * qa2 ∧
    s3 * qoth' ≤ QHi + (1 / 100) * (18 / 100 + VAbs) + 1 / 20000 ∧
    -(QLo + (1 / 100) * (15 / 1000 + VNeg) + 1 / 20000) ≤ s3 * qoth' ∧
    gap - ((1 / 100) * (15 / 1000 + VAbs + QLo) + 1 / 20000) ≤ s3 * (qa2 - qoth') := by
  have hQA := q_abs_sub_sgn hS3 hUpd
  rw [mul_add, mul_left_comm s3 (99 / 100), mul_left_comm s3 (1 / 100),
    mul_add, mul_left_comm s3 (127 / 128)] at hQA
  have hRO : |s3 * roth| ≤ 15 / 1000 := by rw [q_abs_mul_sgn hS3]; exact hROth
  have hDel := q_oth_delta hQA hQOthLo (abs_le.mp hRO).2 hSV hVAbsNN
  have hGap : gap - ((1 / 100) * (15 / 1000 + VAbs + QLo) + 1 / 20000) ≤ s3 * (qa2 - qoth') := by
    rw [mul_sub]
    have hS := sub_le_sub hGapH hDel
    rwa [mul_sub, sub_sub_sub_cancel_right] at hS
  have hHInc : (0 : ℚ) ≤ (1 / 100) * (18 / 100 + VAbs) :=
    mul_nonneg q_0_le_1_100 (add_nonneg q_0_le_18_100 hVAbsNN)
  have hLInc : (0 : ℚ) ≤ (1 / 100) * (15 / 1000 + VNeg) :=
    mul_nonneg q_0_le_1_100 (add_nonneg q_0_le_15_1000 hVNegNN)
  exact ⟨le_add_of_le_of_nonneg (le_add_of_le_of_nonneg hQA2Hi hHInc) q_0_le_1_20000,
    (neg_le_neg (le_add_of_le_of_nonneg (le_add_of_nonneg_right hLInc) q_0_le_1_20000)).trans
      hQA2Lo,
    q_step_upper hQA hQOthHi hQHiNN ((abs_le.mp hRO).2.trans q_15_1000_le_18_100) hSV hVAbsNN,
    q_step_lower hQA hQOthLo hQLoNN (abs_le.mp hRO).1 hVNeg hVNegNN,
    hGap⟩

theorem planner_t2_regimeShift_gap
    (p2 : SmdpPlannerState probeCfg.plannerConfig)
    (a0 a1 t1 : Fin 2) (hNe : a1 ≠ a0) (z0 z2 : LatentVec 16)
    (s : ℚ) (hS : (a0 = t1 ∧ s = 1) ∨ (a0 ≠ t1 ∧ s = -1))
    (hP2 : PrefixP2 a0 a1 z0 s 1 p2) :
    (8 / 1000 : ℚ) ≤ numerical32 ((p2.actionValues.get t1).eval z2).value -
      numerical32 ((p2.actionValues.get (otherFin2 t1)).eval z2).value ∧
    (∀ a : Fin 2, |numerical32 ((p2.actionValues.get a).eval z2).value| ≤ 1) := by
  have hEval : ∀ a : Fin 2,
      numerical32 ((p2.actionValues.get a).eval z2).value =
        numerical32 (p2.actionValues.get a).bias.value :=
    fun a => linearHead_eval16_zeroWeights (p2.actionValues.get a) z2 (hP2.qZW a)
  have hB0 : |numerical32 (p2.actionValues.get a0).bias.value - s * (1 / 100)| ≤ 15 / 10000 :=
    hP2.qB0.trans (by decide +kernel)
  have hB1 : |numerical32 (p2.actionValues.get a1).bias.value| ≤ 1 / 3000 := hP2.qB1
  refine ⟨?_, ?_⟩
  · rw [hEval t1, hEval (otherFin2 t1)]
    have hGapC : (8 / 1000 : ℚ) + (15 / 10000 + 1 / 3000) ≤ 1 / 100 := by decide +kernel
    rcases fin2_cases_t1 hNe hS with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [one_mul] at hB0
      have h0 : 1 / 100 - 15 / 10000 ≤ numerical32 (p2.actionValues.get a0).bias.value :=
        sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp (abs_le.mp hB0).1)
      have h1 : numerical32 (p2.actionValues.get (otherFin2 a0)).bias.value ≤ 1 / 3000 :=
        (abs_le.mp hB1).2
      have hSub := sub_le_sub h0 h1
      rw [sub_sub] at hSub
      exact (le_sub_iff_add_le.mpr hGapC).trans hSub
    · rw [neg_one_mul] at hB0
      have h0 : numerical32 (p2.actionValues.get (otherFin2 a1)).bias.value ≤
          -(1 / 100) + 15 / 10000 := by
        have h := sub_le_iff_le_add.mp (abs_le.mp hB0).2
        rwa [add_comm] at h
      have h1 : -(1 / 3000) ≤ numerical32 (p2.actionValues.get a1).bias.value :=
        (abs_le.mp hB1).1
      have hSub := sub_le_sub h1 h0
      have hRhs : -(1 / 3000 : ℚ) - (-(1 / 100) + 15 / 10000) =
          1 / 100 - (15 / 10000 + 1 / 3000) := by
        rw [sub_add_eq_sub_sub, sub_neg_eq_add, add_comm (-(1 / 3000 : ℚ)),
          ← sub_eq_add_neg, sub_sub, add_comm (1 / 3000 : ℚ)]
      rw [hRhs] at hSub
      exact (le_sub_iff_add_le.mpr hGapC).trans hSub
  · intro a; rw [hEval a]
    rcases fin2_cases_ne hNe a with rfl | rfl
    · have hSOr : s = 1 ∨ s = -1 := by
        rcases hS with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hSB : |s * (1 / 100)| ≤ 1 / 100 := by
        rw [q_abs_mul_sgn hSOr, abs_of_nonneg q_0_le_1_100]
      exact (plan_q_abs_le_of_sub hB0 hSB).trans (by decide +kernel)
    · exact hB1.trans (by decide +kernel)

structure RegimeInv (a2 : Fin 2) (s3 : ℚ) (pop : Nat)
    (TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo gap eVHi eQHi eQDiff : ℚ)
    (st : SmdpPlannerState probeCfg.plannerConfig) : Prop where
  popEq : st.queries.populatedCount = pop
  ent : ∀ k : Fin 16, k.val < pop → ZeroLatentVec (st.queries.entries.get k).latent
  tr : ∀ a : Fin 2, TransInv 0 (1 / 16) 0 TB 0 (2 / 10) (st.transitions.get a)
  trA2Lo : RMin ≤ s3 * numerical32 (st.transitions.get a2).rewardBias.value
  trA2Hi : s3 * numerical32 (st.transitions.get a2).rewardBias.value ≤ 18 / 100
  trOth : |numerical32 (st.transitions.get (otherFin2 a2)).rewardBias.value| ≤ 15 / 1000
  opt : ∀ o : Fin 4, OptRewardInv OW OB OTrW OTrB (st.smdpOptions.get o)
  vZW : HeadZeroWeights st.stateValue
  vTZ : TraceZeroWeights st.stateValueTrace
  vAbs : |numerical32 st.stateValue.bias.value| ≤ VAbs
  vNeg : -VNeg ≤ s3 * numerical32 st.stateValue.bias.value
  vTBLo : -(1 / 1000) ≤ numerical32 st.stateValueTrace.bias.value
  vTBHi : numerical32 st.stateValueTrace.bias.value ≤ eVHi
  qZW : ∀ a : Fin 2, HeadZeroWeights (st.actionValues.get a)
  qTZ : ∀ a : Fin 2, TraceZeroWeights (st.actionValueTraces.get a)
  qA2Hi : s3 * numerical32 (st.actionValues.get a2).bias.value ≤ QHi
  qA2Lo : -QLo ≤ s3 * numerical32 (st.actionValues.get a2).bias.value
  qOthHi : s3 * numerical32 (st.actionValues.get (otherFin2 a2)).bias.value ≤ QHi
  qOthLo : -QLo ≤ s3 * numerical32 (st.actionValues.get (otherFin2 a2)).bias.value
  gapH : gap ≤ s3 * (numerical32 (st.actionValues.get a2).bias.value -
    numerical32 (st.actionValues.get (otherFin2 a2)).bias.value)
  qTBLo : ∀ a : Fin 2, -(1 / 1000) ≤ numerical32 (st.actionValueTraces.get a).bias.value
  qTBHi : ∀ a : Fin 2, numerical32 (st.actionValueTraces.get a).bias.value ≤ eQHi
  qTBDiff : |numerical32 (st.actionValueTraces.get a2).bias.value -
    numerical32 (st.actionValueTraces.get (otherFin2 a2)).bias.value| ≤ eQDiff

theorem regimeInv_mono {a2 : Fin 2} {s3 : ℚ} {pop : Nat}
    {TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo gap eVHi eQHi eQDiff : ℚ}
    {VAbs' VNeg' QHi' QLo' gap' : ℚ} {st : SmdpPlannerState probeCfg.plannerConfig}
    (h : RegimeInv a2 s3 pop TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo gap eVHi eQHi eQDiff st)
    (hVA : VAbs ≤ VAbs') (hVN : VNeg ≤ VNeg') (hQH : QHi ≤ QHi') (hQL : QLo ≤ QLo')
    (hG : gap' ≤ gap) :
    RegimeInv a2 s3 pop TB RMin OW OB OTrW OTrB VAbs' VNeg' QHi' QLo' gap' eVHi eQHi eQDiff st :=
  ⟨h.popEq, h.ent, h.tr, h.trA2Lo, h.trA2Hi, h.trOth, h.opt, h.vZW, h.vTZ,
   le_trans h.vAbs hVA, (neg_le_neg hVN).trans h.vNeg, h.vTBLo, h.vTBHi,
   h.qZW, h.qTZ, le_trans h.qA2Hi hQH, (neg_le_neg hQL).trans h.qA2Lo,
   le_trans h.qOthHi hQH, (neg_le_neg hQL).trans h.qOthLo, le_trans hG h.gapH,
   h.qTBLo, h.qTBHi, h.qTBDiff⟩

theorem regimeInv_mono_all {a2 : Fin 2} {s3 : ℚ} {pop : Nat}
    {TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo gap eVHi eQHi eQDiff
      TB' RMin' OW' OB' OTrW' OTrB' VAbs' VNeg' QHi' QLo' gap' eVHi' eQHi' eQDiff' : ℚ}
    {st : SmdpPlannerState probeCfg.plannerConfig}
    (h : RegimeInv a2 s3 pop TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo gap eVHi eQHi eQDiff st)
    (hTB : TB ≤ TB') (hRM : RMin' ≤ RMin) (hOW : OW ≤ OW') (hOB : OB ≤ OB')
    (hOWt : OTrW ≤ OTrW') (hOBt : OTrB ≤ OTrB')
    (hVA : VAbs ≤ VAbs') (hVN : VNeg ≤ VNeg') (hQH : QHi ≤ QHi') (hQL : QLo ≤ QLo')
    (hG : gap' ≤ gap) (hEV : eVHi ≤ eVHi') (hEQ : eQHi ≤ eQHi') (hED : eQDiff ≤ eQDiff') :
    RegimeInv a2 s3 pop TB' RMin' OW' OB' OTrW' OTrB' VAbs' VNeg' QHi' QLo' gap'
      eVHi' eQHi' eQDiff' st :=
  ⟨h.popEq, h.ent,
   fun a => transInv_mono (h.tr a) le_rfl le_rfl le_rfl hTB le_rfl le_rfl,
   le_trans hRM h.trA2Lo, h.trA2Hi, h.trOth,
   fun o => optRewardInv_mono (h.opt o) hOW hOB hOWt hOBt,
   h.vZW, h.vTZ, le_trans h.vAbs hVA, (neg_le_neg hVN).trans h.vNeg, h.vTBLo,
   le_trans h.vTBHi hEV, h.qZW, h.qTZ, le_trans h.qA2Hi hQH, (neg_le_neg hQL).trans h.qA2Lo,
   le_trans h.qOthHi hQH, (neg_le_neg hQL).trans h.qOthLo, le_trans hG h.gapH,
   h.qTBLo, fun a => le_trans (h.qTBHi a) hEQ, le_trans h.qTBDiff hED⟩

private theorem regime_backup_step_core
    (st st' : SmdpPlannerState probeCfg.plannerConfig)
    (a2 : Fin 2) (s3 : ℚ) (hS3 : s3 = 1 ∨ s3 = -1) (pop : Nat)
    (TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo gap eVHi eQHi eQDiff M : ℚ)
    (hRMin : 14 / 100 ≤ RMin)
    (hM1 : 16 * OW + OB ≤ M) (hM2 : 2 / 10 ≤ M) (hMLe : M ≤ 6 / 10)
    (hVAbsLe : VAbs ≤ 1) (hVNegNN : 0 ≤ VNeg)
    (hQHiNN : 0 ≤ QHi) (hQHiLe : QHi ≤ 1) (hQLoNN : 0 ≤ QLo) (hQLoLe : QLo ≤ 1)
    (hDom : QHi + VNeg - 14 / 100 ≤ 15 / 1000 + VAbs + QLo)
    (hInv : RegimeInv a2 s3 pop TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo gap
      eVHi eQHi eQDiff st)
    (q : LatentQuery 16 2) (hZQ : ZeroLatentVec q.latent)
    (primPred : TransitionPrediction 16)
    (vNextPrim : ValueScalar) (hVNextEq : vNextPrim = st.stateValue.eval primPred.nextLatent)
    (primTarget jointTarget : ValueScalar)
    (hPopEq' : st'.queries.populatedCount = pop)
    (hEnt' : ∀ k : Fin 16, k.val < pop → ZeroLatentVec (st'.queries.entries.get k).latent)
    (hTrEq : st'.transitions = st.transitions)
    (hOptEq : st'.smdpOptions = st.smdpOptions)
    (hVTrEq : st'.stateValueTrace = st.stateValueTrace)
    (hQTrEq : st'.actionValueTraces = st.actionValueTraces)
    (hTrackEq : st'.track = st.track)
    (hQActUpd : st'.actionValues.get q.action =
      (st.actionValues.get q.action).update defaultPlannerStepSize q.latent primTarget)
    (hQOtherEq : ∀ a : Fin 2, a ≠ q.action → st'.actionValues.get a = st.actionValues.get a)
    (hVUpdEq : st'.stateValue = st.stateValue.update defaultPlannerStepSize q.latent jointTarget)
    (hRew : |numerical32 primPred.reward.value - (((List.finRange 16).map fun i =>
      numerical32 ((st.transitions.get q.action).rewardWeights.get i).value *
        numerical32 (q.latent.get i).value).sum +
      numerical32 (st.transitions.get q.action).rewardBias.value)| ≤ 1 / 50000)
    (hBell : |numerical32 primTarget.value - (numerical32 primPred.reward.value +
      (127 / 128) * numerical32 vNextPrim.value)| ≤ 1 / 50000)
    (hJAbs : |numerical32 jointTarget.value| ≤
      max (16 * 0 + 2 / 10 + (16 / 14) * 0 + VAbs + 1 / 10000)
        ((16 * OW + OB) + (16 * 0 + VAbs) + 1 / 10000)) :
    st'.track = st.track ∧
    RegimeInv a2 s3 pop TB RMin OW OB OTrW OTrB
      (VAbs + (1 / 100) * M + 1 / 20000)
      (VNeg + (1 / 100) * (M + VAbs) + 1 / 20000)
      (QHi + (1 / 100) * (18 / 100 + VAbs) + 1 / 20000)
      (QLo + (1 / 100) * (15 / 1000 + VNeg) + 1 / 20000)
      (gap - ((1 / 100) * (15 / 1000 + VAbs + QLo) + 1 / 20000))
      eVHi eQHi eQDiff st' := by
  have hVAbsNN : 0 ≤ VAbs := le_trans (abs_nonneg _) hInv.vAbs
  have hRewZ : |numerical32 primPred.reward.value -
      numerical32 (st.transitions.get q.action).rewardBias.value| ≤ 1 / 50000 := by
    have hS0 : ((List.finRange 16).map fun i =>
        numerical32 ((st.transitions.get q.action).rewardWeights.get i).value *
          numerical32 (q.latent.get i).value).sum = 0 :=
      list_sum16_zero_right
        (fun i => numerical32 ((st.transitions.get q.action).rewardWeights.get i).value)
        q.latent hZQ
    rwa [hS0, zero_add] at hRew
  have hVN : numerical32 vNextPrim.value = numerical32 st.stateValue.bias.value := by
    rw [hVNextEq]
    exact linearHead_eval16_zeroWeights st.stateValue primPred.nextLatent hInv.vZW
  have hPrimApprox : |numerical32 primTarget.value -
      (numerical32 (st.transitions.get q.action).rewardBias.value +
        (127 / 128) * numerical32 st.stateValue.bias.value)| ≤ 2 / 50000 := by
    have hId : numerical32 primTarget.value -
        (numerical32 (st.transitions.get q.action).rewardBias.value +
          (127 / 128) * numerical32 st.stateValue.bias.value) =
        (numerical32 primTarget.value -
          (numerical32 primPred.reward.value + (127 / 128) * numerical32 vNextPrim.value)) +
        (numerical32 primPred.reward.value -
          numerical32 (st.transitions.get q.action).rewardBias.value) := by
      rw [hVN, sub_add_eq_sub_sub, sub_add_eq_sub_sub,
        sub_right_comm _ (numerical32 (st.transitions.get q.action).rewardBias.value),
        sub_right_comm _ (numerical32 primPred.reward.value), sub_add_sub_cancel]
    rw [hId]
    exact (abs_add_le _ _).trans ((add_le_add hBell hRewZ).trans q_1_50k_add_1_50k)
  have hPrimAbs : |numerical32 primTarget.value| ≤ M + VAbs + 1 / 10000 := by
    have h127 : |(127 / 128 : ℚ) * numerical32 st.stateValue.bias.value| ≤ VAbs := by
      rw [abs_mul, abs_of_nonneg q_0_le_127_128]
      exact q_mul_le_of_nonneg q_0_le_127_128 q_127_128_le_1 hVAbsNN hInv.vAbs
    have hEx : |numerical32 (st.transitions.get q.action).rewardBias.value +
        (127 / 128) * numerical32 st.stateValue.bias.value| ≤ M + VAbs :=
      (abs_add_le _ _).trans (add_le_add ((hInv.tr q.action).rewB.trans hM2) h127)
    exact (plan_q_abs_le_of_sub hPrimApprox hEx).trans (add_le_add le_rfl q_2_50k_le_1_10k)
  have hJointAbs : |numerical32 jointTarget.value| ≤ M + VAbs + 1 / 10000 := by
    simp only [mul_zero, zero_add, add_zero] at hJAbs
    exact hJAbs.trans (max_le
      (add_le_add (add_le_add hM2 le_rfl) le_rfl)
      (add_le_add (add_le_add hM1 le_rfl) le_rfl))
  have hQBA : ∀ a : Fin 2, |numerical32 (st.actionValues.get a).bias.value| ≤ 1 := fun a => by
    rcases fin2_eq_or_eq_other a2 a with rfl | rfl
    · exact q_abs_of_sgn_bounds hS3 hInv.qA2Lo hInv.qA2Hi hQLoLe hQHiLe
    · exact q_abs_of_sgn_bounds hS3 hInv.qOthLo hInv.qOthHi hQLoLe hQHiLe
  have hMVLe : M + VAbs + 1 / 10000 ≤ 2 := by
    have h1 : M + 1 / 10000 + VAbs ≤ 6 / 10 + 1 / 10000 + 1 :=
      add_le_add (add_le_add hMLe le_rfl) hVAbsLe
    rw [add_right_comm M VAbs]
    exact h1.trans ((add_le_add q_6_10_1e4_le_1 le_rfl).trans q_2_le_2)
  have h38 : M + VAbs + 1 / 10000 + 16 * 0 + 1 ≤ 38 := by
    rw [mul_zero, add_zero]
    exact (add_le_add hMVLe le_rfl).trans q_3_le_38
  have h38V : M + VAbs + 1 / 10000 + 16 * 0 + VAbs ≤ 38 :=
    (add_le_add le_rfl hVAbsLe).trans h38
  have hQUpd := linearHead_update_bounds (st.actionValues.get q.action) q.latent primTarget
    0 1 (M + VAbs + 1 / 10000) (headZeroWeights_abs_zero (hInv.qZW q.action)) (hQBA q.action)
    hPrimAbs zero_le_two q_1_le_38 h38
  have hVUpd := linearHead_update_bounds st.stateValue q.latent jointTarget
    0 VAbs (M + VAbs + 1 / 10000) (headZeroWeights_abs_zero hInv.vZW) hInv.vAbs hJointAbs
    zero_le_two (hVAbsLe.trans q_1_le_38) h38V
  have hQPred : numerical32 ((st.actionValues.get q.action).eval q.latent).value =
      numerical32 (st.actionValues.get q.action).bias.value := hQUpd.2.2.2.2 (hInv.qZW q.action)
  have hVPred : numerical32 (st.stateValue.eval q.latent).value =
      numerical32 st.stateValue.bias.value := hVUpd.2.2.2.2 hInv.vZW
  have hVUpdA : |numerical32 st'.stateValue.bias.value -
      ((99 / 100) * numerical32 st.stateValue.bias.value +
        (1 / 100) * numerical32 jointTarget.value)| ≤ 1 / 30000 := by
    rw [hVUpdEq]
    have h1 : |numerical32 (st.stateValue.update defaultPlannerStepSize q.latent
        jointTarget).bias.value - (numerical32 st.stateValue.bias.value +
        (1 / 100) * (numerical32 jointTarget.value -
          numerical32 (st.stateValue.eval q.latent).value))| ≤ 1 / 30000 := hVUpd.1
    rw [hVPred, q_ema_eq] at h1
    exact h1
  have hQUpdA : |numerical32 (st'.actionValues.get q.action).bias.value -
      ((99 / 100) * numerical32 (st.actionValues.get q.action).bias.value +
        (1 / 100) * (numerical32 (st.transitions.get q.action).rewardBias.value +
          (127 / 128) * numerical32 st.stateValue.bias.value))| ≤ 1 / 20000 := by
    rw [hQActUpd]
    have h1 : |numerical32 ((st.actionValues.get q.action).update defaultPlannerStepSize q.latent
        primTarget).bias.value - (numerical32 (st.actionValues.get q.action).bias.value +
        (1 / 100) * (numerical32 primTarget.value -
          numerical32 ((st.actionValues.get q.action).eval q.latent).value))| ≤ 1 / 30000 :=
      hQUpd.1
    rw [hQPred, q_ema_eq] at h1
    exact q_prim_upd_approx h1 hPrimApprox
  have hVAbs' : |numerical32 st'.stateValue.bias.value| ≤ VAbs + (1 / 100) * M + 1 / 20000 :=
    q_ema_abs_le hVUpdA hInv.vAbs hJointAbs
  have hVNeg' : -(VNeg + (1 / 100) * (M + VAbs) + 1 / 20000) ≤
      s3 * numerical32 st'.stateValue.bias.value := by
    have hU := q_abs_sub_sgn hS3 hVUpdA
    rw [mul_add, mul_left_comm s3 (99 / 100), mul_left_comm s3 (1 / 100)] at hU
    exact q_vneg_step hU hInv.vNeg hVNegNN (by rw [q_abs_mul_sgn hS3]; exact hJointAbs)
  have hSV : s3 * numerical32 st.stateValue.bias.value ≤ VAbs :=
    (abs_le.mp (by rw [q_abs_mul_sgn hS3]; exact hInv.vAbs)).2
  have hQGoals : s3 * numerical32 (st'.actionValues.get a2).bias.value ≤
        QHi + (1 / 100) * (18 / 100 + VAbs) + 1 / 20000 ∧
      -(QLo + (1 / 100) * (15 / 1000 + VNeg) + 1 / 20000) ≤
        s3 * numerical32 (st'.actionValues.get a2).bias.value ∧
      s3 * numerical32 (st'.actionValues.get (otherFin2 a2)).bias.value ≤
        QHi + (1 / 100) * (18 / 100 + VAbs) + 1 / 20000 ∧
      -(QLo + (1 / 100) * (15 / 1000 + VNeg) + 1 / 20000) ≤
        s3 * numerical32 (st'.actionValues.get (otherFin2 a2)).bias.value ∧
      gap - ((1 / 100) * (15 / 1000 + VAbs + QLo) + 1 / 20000) ≤
        s3 * (numerical32 (st'.actionValues.get a2).bias.value -
          numerical32 (st'.actionValues.get (otherFin2 a2)).bias.value) := by
    rcases fin2_eq_or_eq_other a2 q.action with hAct | hAct
    · have hNE : st'.actionValues.get (otherFin2 a2) = st.actionValues.get (otherFin2 a2) :=
        hQOtherEq (otherFin2 a2) (by rw [hAct]; exact otherFin2_ne a2)
      rw [hAct] at hQUpdA
      rw [hNE]
      exact q_backup_goals_a2 hS3 hVAbsNN hVNegNN hQHiNN hQLoNN hDom hQUpdA
        (hRMin.trans hInv.trA2Lo) hInv.trA2Hi hSV hInv.vNeg
        hInv.qA2Hi hInv.qA2Lo hInv.qOthHi hInv.qOthLo hInv.gapH
    · have hNE : st'.actionValues.get a2 = st.actionValues.get a2 :=
        hQOtherEq a2 (by rw [hAct]; exact fun h => otherFin2_ne a2 h.symm)
      rw [hAct] at hQUpdA
      rw [hNE]
      exact q_backup_goals_oth hS3 hVAbsNN hVNegNN hQHiNN hQLoNN hQUpdA hInv.trOth
        hSV hInv.vNeg hInv.qA2Hi hInv.qA2Lo hInv.qOthHi hInv.qOthLo hInv.gapH
  exact ⟨hTrackEq, hPopEq', hEnt',
    hTrEq.symm ▸ hInv.tr,
    hTrEq.symm ▸ hInv.trA2Lo, hTrEq.symm ▸ hInv.trA2Hi,
    hTrEq.symm ▸ hInv.trOth, hOptEq.symm ▸ hInv.opt,
    fun i => by rw [hVUpdEq]; exact (hVUpd.2.2.1 hZQ i).trans (hInv.vZW i),
    hVTrEq.symm ▸ hInv.vTZ, hVAbs', hVNeg',
    hVTrEq.symm ▸ hInv.vTBLo, hVTrEq.symm ▸ hInv.vTBHi,
    fun a i => by
      by_cases hEq : a = q.action
      · subst hEq; rw [hQActUpd]; exact (hQUpd.2.2.1 hZQ i).trans (hInv.qZW _ i)
      · rw [hQOtherEq a hEq]; exact hInv.qZW a i,
    hQTrEq.symm ▸ hInv.qTZ,
    hQGoals.1, hQGoals.2.1, hQGoals.2.2.1, hQGoals.2.2.2.1, hQGoals.2.2.2.2,
    hQTrEq.symm ▸ hInv.qTBLo,
    hQTrEq.symm ▸ hInv.qTBHi,
    hQTrEq.symm ▸ hInv.qTBDiff⟩

private theorem regime_backup_step
    (st : SmdpPlannerState probeCfg.plannerConfig) (mask : ActionMask probeCfg.maxActions)
    (a2 : Fin 2) (s3 : ℚ) (hS3 : s3 = 1 ∨ s3 = -1) (pop : Nat) (hPopPos : 0 < pop)
    (hPopLe : pop ≤ 16)
    (TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo gap eVHi eQHi eQDiff M : ℚ)
    (hTBLe : TB ≤ 1 / 20) (hRMin : 14 / 100 ≤ RMin)
    (hOWNN : 0 ≤ OW) (hOWLe : OW ≤ 1 / 1000) (hOBLe : OB ≤ 6 / 10)
    (hM1 : 16 * OW + OB ≤ M) (hM2 : 2 / 10 ≤ M) (hMLe : M ≤ 6 / 10)
    (hVAbsLe : VAbs ≤ 1) (hVNegNN : 0 ≤ VNeg) (_hVNegLe : VNeg ≤ 1)
    (hQHiNN : 0 ≤ QHi) (hQHiLe : QHi ≤ 1) (hQLoNN : 0 ≤ QLo) (hQLoLe : QLo ≤ 1)
    (hDom : QHi + VNeg - 14 / 100 ≤ 15 / 1000 + VAbs + QLo)
    (hInv : RegimeInv a2 s3 pop TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo gap
      eVHi eQHi eQDiff st) :
    let st' := smdpDynaBackupStep st (v2OptionPolicy probeCfg mask)
    st'.track = st.track ∧
    RegimeInv a2 s3 pop TB RMin OW OB OTrW OTrB
      (VAbs + (1 / 100) * M + 1 / 20000)
      (VNeg + (1 / 100) * (M + VAbs) + 1 / 20000)
      (QHi + (1 / 100) * (18 / 100 + VAbs) + 1 / 20000)
      (QLo + (1 / 100) * (15 / 1000 + VNeg) + 1 / 20000)
      (gap - ((1 / 100) * (15 / 1000 + VAbs + QLo) + 1 / 20000))
      eVHi eQHi eQDiff st' := by
  intro st'
  have hPopS : 0 < st.queries.populatedCount := by rw [hInv.popEq]; exact hPopPos
  have hSlotLt : st.queries.readCursor.val % pop < pop := Nat.mod_lt _ hPopPos
  have hNxt := querySet_next_eq st.queries hPopS
    ⟨st.queries.readCursor.val % pop, Nat.lt_of_lt_of_le hSlotLt hPopLe⟩ (by rw [hInv.popEq])
  have hZQ : ZeroLatentVec (st.queries.nextPopulatedQuery hPopS).2.1.latent := by
    have h1 : (st.queries.nextPopulatedQuery hPopS).2.1 = st.queries.entries.get
        ⟨st.queries.readCursor.val % pop, Nat.lt_of_lt_of_le hSlotLt hPopLe⟩ := hNxt.1
    rw [h1]; exact hInv.ent _ hSlotLt
  have hF := smdpDynaBackupStep_fields st (v2OptionPolicy probeCfg mask) hPopS
  have h016 : (0 : ℚ) + (16 * (1 / 16) + 1 / 1000000) * 0 + TB ≤ 3 / 50 := by
    rw [mul_zero, add_zero, zero_add]
    exact hTBLe.trans q_1_20_le_3_50
  have hTB := smdpDynaBackupStep_target_bounds st mask hPopS 0 (1 / 16) 0 TB 0 (2 / 10)
    OW OB OTrW OTrB 0 VAbs (hInv.tr _) (hInv.opt _)
    (headZeroWeights_abs_zero hInv.vZW) hInv.vAbs h016
    q_1_16_le_1_8 zero_le_one q_2_10_le_5 hOWNN
    (hOWLe.trans q_1_1000_le_1) (hOBLe.trans q_6_10_le_5) zero_le_one (hVAbsLe.trans q_1_le_15)
  have hQSt : st'.queries = (st.queries.nextPopulatedQuery hPopS).2.2 := hF.2.2.2.2.2.1
  exact regime_backup_step_core st st' a2 s3 hS3 pop TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo
    gap eVHi eQHi eQDiff M hRMin hM1 hM2 hMLe hVAbsLe hVNegNN hQHiNN hQHiLe hQLoNN hQLoLe
    hDom hInv _ hZQ _ _ rfl _ _
    ((congrArg QuerySet.populatedCount hQSt).trans (hNxt.2.2.2.1.trans hInv.popEq))
    (fun k hk => by
      have hEq := (congrArg (fun qs => qs.entries.get k) hQSt).trans
        (congrArg (fun v => v.get k) hNxt.2.1)
      rw [hEq]; exact hInv.ent k hk)
    hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.1 hF.2.2.2.2.1
    hF.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2
    hTB.2.1 hTB.2.2.2.2.1 hTB.2.2.2.2.2.2

private theorem q_add_mul_step (a d k : ℚ) {x : ℚ} (hx : x ≤ d) :
    a + k * d + x ≤ a + (k + 1) * d := by
  rw [add_mul, one_mul, ← add_assoc]; exact add_le_add le_rfl hx

private theorem q_sub_mul_step (a d k : ℚ) {x : ℚ} (hx : x ≤ d) :
    a - (k + 1) * d ≤ a - k * d - x := by
  rw [add_mul, one_mul, sub_add_eq_sub_sub]; exact sub_le_sub_left hx _

theorem regime_backup_4
    (st : SmdpPlannerState probeCfg.plannerConfig) (mask : ActionMask probeCfg.maxActions)
    (a2 : Fin 2) (s3 : ℚ) (hS3 : s3 = 1 ∨ s3 = -1) (pop : Nat) (hPopPos : 0 < pop)
    (hPopLe : pop ≤ 16)
    (TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo gap eVHi eQHi eQDiff M dV dN dH dL dG : ℚ)
    (hTBLe : TB ≤ 1 / 20) (hRMin : 14 / 100 ≤ RMin)
    (hOWNN : 0 ≤ OW) (hOWLe : OW ≤ 1 / 1000) (hOBLe : OB ≤ 6 / 10)
    (hM1 : 16 * OW + OB ≤ M) (hM2 : 2 / 10 ≤ M) (hMLe : M ≤ 6 / 10)
    (hDV : 0 ≤ dV) (hDN : 0 ≤ dN) (hDH : 0 ≤ dH) (hDL : 0 ≤ dL) (_hDG : 0 ≤ dG)
    (hVAbs4 : VAbs + 3 * dV ≤ 1) (hVNegNN : 0 ≤ VNeg) (hVNeg4 : VNeg + 3 * dN ≤ 1)
    (hQHiNN : 0 ≤ QHi) (hQHi4 : QHi + 3 * dH ≤ 1)
    (hQLoNN : 0 ≤ QLo) (hQLo4 : QLo + 3 * dL ≤ 1)
    (hDom4 : (QHi + 3 * dH) + (VNeg + 3 * dN) - 14 / 100 ≤ 15 / 1000 + VAbs + QLo)
    (hdV : (1 / 100) * M + 1 / 20000 ≤ dV)
    (hdN : (1 / 100) * (M + (VAbs + 3 * dV)) + 1 / 20000 ≤ dN)
    (hdH : (1 / 100) * (18 / 100 + (VAbs + 3 * dV)) + 1 / 20000 ≤ dH)
    (hdL : (1 / 100) * (15 / 1000 + (VNeg + 3 * dN)) + 1 / 20000 ≤ dL)
    (hdG : (1 / 100) * (15 / 1000 + (VAbs + 3 * dV) + (QLo + 3 * dL)) + 1 / 20000 ≤ dG)
    (hInv : RegimeInv a2 s3 pop TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo gap
      eVHi eQHi eQDiff st) :
    RegimeInv a2 s3 pop TB RMin OW OB OTrW OTrB
      (VAbs + 4 * dV) (VNeg + 4 * dN) (QHi + 4 * dH) (QLo + 4 * dL) (gap - 4 * dG)
      eVHi eQHi eQDiff
      (smdpDynaBackupStep (smdpDynaBackupStep (smdpDynaBackupStep
        (smdpDynaBackupStep st (v2OptionPolicy probeCfg mask))
        (v2OptionPolicy probeCfg mask)) (v2OptionPolicy probeCfg mask))
        (v2OptionPolicy probeCfg mask)) := by
  have hOne : ∀ (k : Nat) (s : SmdpPlannerState probeCfg.plannerConfig),
      Nat.ble k 3 = true →
      RegimeInv a2 s3 pop TB RMin OW OB OTrW OTrB
        (VAbs + (k : ℚ) * dV) (VNeg + (k : ℚ) * dN) (QHi + (k : ℚ) * dH) (QLo + (k : ℚ) * dL)
        (gap - (k : ℚ) * dG) eVHi eQHi eQDiff s →
      RegimeInv a2 s3 pop TB RMin OW OB OTrW OTrB
        (VAbs + ((k + 1 : Nat) : ℚ) * dV) (VNeg + ((k + 1 : Nat) : ℚ) * dN)
        (QHi + ((k + 1 : Nat) : ℚ) * dH) (QLo + ((k + 1 : Nat) : ℚ) * dL)
        (gap - ((k + 1 : Nat) : ℚ) * dG) eVHi eQHi eQDiff
        (smdpDynaBackupStep s (v2OptionPolicy probeCfg mask)) := by
    intro k s hk3b hs
    have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    have hk3 : (k : ℚ) ≤ (3 : ℚ) := Nat.cast_le.mpr (Nat.le_of_ble_eq_true hk3b)
    have hV : (k : ℚ) * dV ≤ 3 * dV := mul_le_mul_of_nonneg_right hk3 hDV
    have hN : (k : ℚ) * dN ≤ 3 * dN := mul_le_mul_of_nonneg_right hk3 hDN
    have hH : (k : ℚ) * dH ≤ 3 * dH := mul_le_mul_of_nonneg_right hk3 hDH
    have hL : (k : ℚ) * dL ≤ 3 * dL := mul_le_mul_of_nonneg_right hk3 hDL
    have hV0 : 0 ≤ (k : ℚ) * dV := mul_nonneg hk0 hDV
    have hN0 : 0 ≤ (k : ℚ) * dN := mul_nonneg hk0 hDN
    have hH0 : 0 ≤ (k : ℚ) * dH := mul_nonneg hk0 hDH
    have hL0 : 0 ≤ (k : ℚ) * dL := mul_nonneg hk0 hDL
    have hDomK : (QHi + (k : ℚ) * dH) + (VNeg + (k : ℚ) * dN) - 14 / 100 ≤
        15 / 1000 + (VAbs + (k : ℚ) * dV) + (QLo + (k : ℚ) * dL) := by
      have h1 : (QHi + (k : ℚ) * dH) + (VNeg + (k : ℚ) * dN) - 14 / 100 ≤
          (QHi + 3 * dH) + (VNeg + 3 * dN) - 14 / 100 :=
        sub_le_sub_right (add_le_add (add_le_add le_rfl hH) (add_le_add le_rfl hN)) _
      have h2 : 15 / 1000 + VAbs + QLo ≤
          15 / 1000 + (VAbs + (k : ℚ) * dV) + (QLo + (k : ℚ) * dL) :=
        add_le_add (add_le_add le_rfl (le_add_of_nonneg_right hV0)) (le_add_of_nonneg_right hL0)
      exact h1.trans (hDom4.trans h2)
    have hB := regime_backup_step s mask a2 s3 hS3 pop hPopPos hPopLe
      TB RMin OW OB OTrW OTrB (VAbs + (k : ℚ) * dV) (VNeg + (k : ℚ) * dN)
      (QHi + (k : ℚ) * dH) (QLo + (k : ℚ) * dL) (gap - (k : ℚ) * dG) eVHi eQHi eQDiff M
      hTBLe hRMin hOWNN hOWLe hOBLe hM1 hM2 hMLe
      ((add_le_add le_rfl hV).trans hVAbs4) (add_nonneg hVNegNN hN0)
      ((add_le_add le_rfl hN).trans hVNeg4) (add_nonneg hQHiNN hH0)
      ((add_le_add le_rfl hH).trans hQHi4) (add_nonneg hQLoNN hL0)
      ((add_le_add le_rfl hL).trans hQLo4) hDomK hs
    have hVA' : VAbs + (k : ℚ) * dV + (1 / 100) * M + 1 / 20000 ≤
        VAbs + ((k + 1 : Nat) : ℚ) * dV := by
      rw [Nat.cast_add, Nat.cast_one, add_assoc]
      exact q_add_mul_step VAbs dV (k : ℚ) hdV
    have hVN' : VNeg + (k : ℚ) * dN + (1 / 100) * (M + (VAbs + (k : ℚ) * dV)) + 1 / 20000 ≤
        VNeg + ((k + 1 : Nat) : ℚ) * dN := by
      rw [Nat.cast_add, Nat.cast_one, add_assoc]
      exact q_add_mul_step VNeg dN (k : ℚ)
        ((add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (add_le_add le_rfl hV)) q_0_le_1_100) le_rfl).trans hdN)
    have hQH' : QHi + (k : ℚ) * dH + (1 / 100) * (18 / 100 + (VAbs + (k : ℚ) * dV)) +
        1 / 20000 ≤ QHi + ((k + 1 : Nat) : ℚ) * dH := by
      rw [Nat.cast_add, Nat.cast_one, add_assoc]
      exact q_add_mul_step QHi dH (k : ℚ)
        ((add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (add_le_add le_rfl hV)) q_0_le_1_100) le_rfl).trans hdH)
    have hQL' : QLo + (k : ℚ) * dL + (1 / 100) * (15 / 1000 + (VNeg + (k : ℚ) * dN)) +
        1 / 20000 ≤ QLo + ((k + 1 : Nat) : ℚ) * dL := by
      rw [Nat.cast_add, Nat.cast_one, add_assoc]
      exact q_add_mul_step QLo dL (k : ℚ)
        ((add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (add_le_add le_rfl hN)) q_0_le_1_100) le_rfl).trans hdL)
    have hG' : gap - ((k + 1 : Nat) : ℚ) * dG ≤
        gap - (k : ℚ) * dG - ((1 / 100) * (15 / 1000 + (VAbs + (k : ℚ) * dV) +
          (QLo + (k : ℚ) * dL)) + 1 / 20000) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact q_sub_mul_step gap dG (k : ℚ)
        ((add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add le_rfl (add_le_add le_rfl hV)) (add_le_add le_rfl hL))
          q_0_le_1_100) le_rfl).trans hdG)
    exact regimeInv_mono hB.2 hVA' hVN' hQH' hQL' hG'
  have h0 : RegimeInv a2 s3 pop TB RMin OW OB OTrW OTrB
      (VAbs + ((0 : Nat) : ℚ) * dV) (VNeg + ((0 : Nat) : ℚ) * dN)
      (QHi + ((0 : Nat) : ℚ) * dH) (QLo + ((0 : Nat) : ℚ) * dL)
      (gap - ((0 : Nat) : ℚ) * dG) eVHi eQHi eQDiff st := by
    simp only [Nat.cast_zero, zero_mul, add_zero, sub_zero]
    exact hInv
  have h1 := hOne 0 st rfl h0
  have h2 := hOne 1 _ rfl h1
  have h3 := hOne 2 _ rfl h2
  have h4 := hOne 3 _ rfl h3
  exact h4

end AcornVerif.V2.AgentV2RegimeShiftFrame2PlanBase
