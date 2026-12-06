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

private theorem q_99m1 : (99 : ℚ) / 100 - 1 = -(1 / 100) := by
  have h := eq_sub_of_add_eq' q_99p01
  rw [← neg_sub 1 (99 / 100), ← h]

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
  have h99 : (0 : ℚ) ≤ 99 / 100 := q_div_nn 99 100
  have h01 : (0 : ℚ) ≤ 1 / 100 := q_div_nn 1 100
  have hEx : |(99 / 100) * v + (1 / 100) * jt| ≤
      VAbs + (1 / 100) * M + (1 / 100) * (1 / 10000) := by
    have hT := abs_add_le ((99 / 100) * v) ((1 / 100) * jt)
    rw [abs_mul, abs_mul, abs_of_nonneg h99, abs_of_nonneg h01] at hT
    have h1 := add_le_add (mul_le_mul_of_nonneg_left hV h99) (mul_le_mul_of_nonneg_left hJ h01)
    have hEq : (99 / 100 : ℚ) * VAbs + (1 / 100) * (M + VAbs + 1 / 10000) =
        VAbs + (1 / 100) * M + (1 / 100) * (1 / 10000) := by
      rw [mul_add, mul_add, ← add_assoc, ← add_assoc, add_right_comm ((99 / 100 : ℚ) * VAbs),
        ← add_mul, q_99p01, one_mul]
    exact hT.trans (hEq ▸ h1)
  have hC : (1 / 100 : ℚ) * (1 / 10000) + 1 / 30000 ≤ 1 / 20000 :=
    q_div_mul_div_add_div_le 1 100 1 10000 1 30000 1 20000 rfl rfl rfl rfl rfl
  have hS := plan_q_abs_le_of_sub hU hEx
  rw [add_assoc] at hS
  exact hS.trans (add_le_add le_rfl hC)

private theorem q_vneg_step {sv' sv sjt VNeg M VAbs : ℚ}
    (hU : |sv' - ((99 / 100) * sv + (1 / 100) * sjt)| ≤ 1 / 30000)
    (hVNeg : -VNeg ≤ sv) (hVNegNN : 0 ≤ VNeg)
    (hJ : |sjt| ≤ M + VAbs + 1 / 10000) :
    -(VNeg + (1 / 100) * (M + VAbs) + 1 / 20000) ≤ sv' := by
  have h1 := neg_le_sub_iff_le_add.mp (abs_le.mp hU).1
  have h2 : (99 / 100) * sv + (1 / 100) * sjt - 1 / 30000 ≤ sv' := sub_le_iff_le_add.mpr h1
  have hSV : -VNeg ≤ (99 / 100) * sv :=
    q_mul_ge_neg_of_nonneg (q_div_nn 99 100) (q_div_le_nat 99 100 1 rfl rfl) hVNegNN hVNeg
  have hSJ : -(1 / 100) * (M + VAbs + 1 / 10000) ≤ (1 / 100) * sjt := by
    rw [neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (abs_le.mp hJ).1 (q_div_nn 1 100)
  have hC : (1 / 100 : ℚ) * (1 / 10000) + 1 / 30000 ≤ 1 / 20000 :=
    q_div_mul_div_add_div_le 1 100 1 10000 1 30000 1 20000 rfl rfl rfl rfl rfl
  have hLo : -(VNeg + (1 / 100) * (M + VAbs) + 1 / 20000) ≤
      -VNeg + -(1 / 100) * (M + VAbs + 1 / 10000) - 1 / 30000 := by
    have hEqR : -VNeg + -(1 / 100) * (M + VAbs + 1 / 10000) - 1 / 30000 =
        -(VNeg + (1 / 100) * (M + VAbs) + ((1 / 100) * (1 / 10000) + 1 / 30000)) := by
      rw [neg_mul, mul_add (1 / 100 : ℚ) (M + VAbs), neg_add, sub_eq_add_neg,
        neg_add, neg_add, neg_add, add_assoc (-VNeg), add_assoc (-(1 / 100 * (M + VAbs))),
        ← add_assoc (-VNeg)]
    rw [hEqR]
    exact neg_le_neg (add_le_add le_rfl hC)
  exact hLo.trans ((sub_le_sub_right (add_le_add hSV hSJ) _).trans h2)

private theorem q_step_upper {sq' sq sr sv QHi VAbs : ℚ}
    (hU : |sq' - ((99 / 100) * sq + (1 / 100) * (sr + (127 / 128) * sv))| ≤ 1 / 20000)
    (hQ : sq ≤ QHi) (hQNN : 0 ≤ QHi) (hR : sr ≤ 18 / 100)
    (hV : sv ≤ VAbs) (hVNN : 0 ≤ VAbs) :
    sq' ≤ QHi + (1 / 100) * (18 / 100 + VAbs) + 1 / 20000 := by
  have h1 : sq' ≤ (99 / 100) * sq + (1 / 100) * (sr + (127 / 128) * sv) + 1 / 20000 := by
    have h := sub_le_iff_le_add.mp (abs_le.mp hU).2
    rwa [add_comm] at h
  have h99 := q_mul_le_of_nonneg (q_div_nn 99 100) (q_div_le_nat 99 100 1 rfl rfl) hQNN hQ
  have h127 := q_mul_le_of_nonneg (q_div_nn 127 128) (q_div_le_nat 127 128 1 rfl rfl) hVNN hV
  have hRV := mul_le_mul_of_nonneg_left (add_le_add hR h127) (q_div_nn 1 100)
  exact h1.trans (add_le_add (add_le_add h99 hRV) le_rfl)

private theorem q_step_lower {sq' sq sr sv QLo VNeg : ℚ}
    (hU : |sq' - ((99 / 100) * sq + (1 / 100) * (sr + (127 / 128) * sv))| ≤ 1 / 20000)
    (hQ : -QLo ≤ sq) (hQNN : 0 ≤ QLo) (hR : -(15 / 1000) ≤ sr)
    (hV : -VNeg ≤ sv) (hVNN : 0 ≤ VNeg) :
    -(QLo + (1 / 100) * (15 / 1000 + VNeg) + 1 / 20000) ≤ sq' := by
  have h1 : (99 / 100) * sq + (1 / 100) * (sr + (127 / 128) * sv) - 1 / 20000 ≤ sq' :=
    sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp (abs_le.mp hU).1)
  have h99 := q_mul_ge_neg_of_nonneg (q_div_nn 99 100) (q_div_le_nat 99 100 1 rfl rfl) hQNN hQ
  have h127 := q_mul_ge_neg_of_nonneg (q_div_nn 127 128) (q_div_le_nat 127 128 1 rfl rfl) hVNN hV
  have hRV : -(1 / 100) * (15 / 1000 + VNeg) ≤ (1 / 100) * (sr + (127 / 128) * sv) := by
    rw [neg_mul, ← mul_neg, neg_add]
    exact mul_le_mul_of_nonneg_left (add_le_add hR h127) (q_div_nn 1 100)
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
  have h127 := q_mul_ge_neg_of_nonneg (q_div_nn 127 128) (q_div_le_nat 127 128 1 rfl rfl) hVNN hV
  have hIn : -(QHi + VNeg - 14 / 100) ≤ sr + (127 / 128) * sv - sq := by
    have hA := sub_le_sub (add_le_add hR h127) hQ
    have hRhs : (14 / 100 : ℚ) + -VNeg - QHi = -(QHi + VNeg - 14 / 100) := by
      rw [neg_sub, sub_eq_add_neg, sub_eq_add_neg, neg_add, add_comm (-QHi), add_assoc]
    rwa [hRhs] at hA
  have hM := mul_le_mul_of_nonneg_left hIn (q_div_nn 1 100)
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
  have h127 := q_mul_le_of_nonneg (q_div_nn 127 128) (q_div_le_nat 127 128 1 rfl rfl) hVNN hV
  have hIn : sr + (127 / 128) * sv - sq ≤ 15 / 1000 + VAbs + QLo := by
    have hA := sub_le_sub (add_le_add hR h127) hQ
    rwa [sub_neg_eq_add] at hA
  exact hSub.trans (add_le_add (mul_le_mul_of_nonneg_left hIn (q_div_nn 1 100)) le_rfl)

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
    hP2.qB0.trans (q_div_mul_div_add_div_le 5 100 1 100 1 1000 15 10000 rfl rfl rfl rfl rfl)
  have hB1 : |numerical32 (p2.actionValues.get a1).bias.value| ≤ 1 / 3000 := hP2.qB1
  refine ⟨?_, ?_⟩
  · rw [hEval t1, hEval (otherFin2 t1)]
    have hGapC : (8 / 1000 : ℚ) + (15 / 10000 + 1 / 3000) ≤ 1 / 100 := by
      have h1 : (15 / 10000 : ℚ) + 1 / 3000 ≤ 19 / 10000 :=
        q_div_add_div_le 15 10000 1 3000 19 10000 rfl rfl rfl rfl
      exact (add_le_add le_rfl h1).trans
        (q_div_add_div_le 8 1000 19 10000 1 100 rfl rfl rfl rfl)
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
        rw [q_abs_mul_sgn hSOr, abs_of_nonneg (show (0 : ℚ) ≤ 1 / 100 from q_div_nn 1 100)]
      exact (plan_q_abs_le_of_sub hB0 hSB).trans
        (q_div_add_div_le_nat 1 100 15 10000 1 rfl rfl rfl)
    · exact hB1.trans (q_div_le_nat 1 3000 1 rfl rfl)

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
  set q := (st.queries.nextPopulatedQuery hPopS).2.1
  have hZQ : ZeroLatentVec q.latent := by
    have h1 : q = st.queries.entries.get
        ⟨st.queries.readCursor.val % pop, Nat.lt_of_lt_of_le hSlotLt hPopLe⟩ := hNxt.1
    rw [h1]; exact hInv.ent _ hSlotLt
  have hF := smdpDynaBackupStep_fields st (v2OptionPolicy probeCfg mask) hPopS
  have h016 : (0 : ℚ) + (16 * (1 / 16) + 1 / 1000000) * 0 + TB ≤ 3 / 50 := by
    rw [mul_zero, add_zero, zero_add]
    exact hTBLe.trans (q_div_le_div 1 20 3 50 rfl rfl rfl)
  have hTB := smdpDynaBackupStep_target_bounds st mask hPopS 0 (1 / 16) 0 TB 0 (2 / 10)
    OW OB OTrW OTrB 0 VAbs (hInv.tr q.action) (hInv.opt _)
    (headZeroWeights_abs_zero hInv.vZW) hInv.vAbs h016
    (q_div_le_div 1 16 1 8 rfl rfl rfl) zero_le_one (q_div_le_nat 2 10 5 rfl rfl) hOWNN
    (hOWLe.trans (q_div_le_nat 1 1000 1 rfl rfl))
    (hOBLe.trans (q_div_le_nat 6 10 5 rfl rfl)) zero_le_one
    (hVAbsLe.trans (Nat.cast_le.mpr (Nat.le_of_ble_eq_true rfl)))
  dsimp only at hF hTB
  set primPred := ((st.transitions.get q.action).predictCosted q.latent).val
  set vNextPrim := st.stateValue.eval primPred.nextLatent
  set primTarget := bellmanTarget defaultPlannerGamma primPred.reward vNextPrim
  set opt : Fin 4 := ⟨st.totalBackups.toNat % 4, Nat.mod_lt _ (by decide)⟩
  set optPred := ((st.smdpOptions.get opt).expectedPredictCosted q.latent
    (v2OptionPolicy probeCfg mask opt q.latent)).val
  set optTarget := (smdpBellmanTargetCosted st.stateValue optPred).val
  set jointTarget := maxValueScalar primTarget optTarget
  have hVAbsNN : 0 ≤ VAbs := le_trans (abs_nonneg _) hInv.vAbs
  have hRewZ : |numerical32 primPred.reward.value -
      numerical32 (st.transitions.get q.action).rewardBias.value| ≤ 1 / 50000 := by
    have h2 : |numerical32 primPred.reward.value - (((List.finRange 16).map fun i =>
        numerical32 ((st.transitions.get q.action).rewardWeights.get i).value *
          numerical32 (q.latent.get i).value).sum +
        numerical32 (st.transitions.get q.action).rewardBias.value)| ≤ 1 / 50000 := hTB.2.1
    have hS0 : ((List.finRange 16).map fun i =>
        numerical32 ((st.transitions.get q.action).rewardWeights.get i).value *
          numerical32 (q.latent.get i).value).sum = 0 :=
      list_sum16_zero_right
        (fun i => numerical32 ((st.transitions.get q.action).rewardWeights.get i).value)
        q.latent hZQ
    rw [hS0, zero_add] at h2; exact h2
  have hVN : numerical32 vNextPrim.value = numerical32 st.stateValue.bias.value :=
    linearHead_eval16_zeroWeights st.stateValue primPred.nextLatent hInv.vZW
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
    have h25 : (1 : ℚ) / 50000 + 1 / 50000 ≤ 2 / 50000 :=
      q_div_add_div_le 1 50000 1 50000 2 50000 rfl rfl rfl rfl
    exact (abs_add_le _ _).trans ((add_le_add hTB.2.2.2.2.1 hRewZ).trans h25)
  have hPrimAbs : |numerical32 primTarget.value| ≤ M + VAbs + 1 / 10000 := by
    have h127 : |(127 / 128 : ℚ) * numerical32 st.stateValue.bias.value| ≤ VAbs := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℚ) ≤ 127 / 128 from q_div_nn 127 128)]
      exact q_mul_le_of_nonneg (q_div_nn 127 128) (q_div_le_nat 127 128 1 rfl rfl) hVAbsNN
        hInv.vAbs
    have hEx : |numerical32 (st.transitions.get q.action).rewardBias.value +
        (127 / 128) * numerical32 st.stateValue.bias.value| ≤ M + VAbs :=
      (abs_add_le _ _).trans (add_le_add ((hInv.tr q.action).rewB.trans hM2) h127)
    exact (plan_q_abs_le_of_sub hPrimApprox hEx).trans
      (add_le_add le_rfl (q_div_le_div 2 50000 1 10000 rfl rfl rfl))
  have hJointAbs : |numerical32 jointTarget.value| ≤ M + VAbs + 1 / 10000 := by
    have h1 := hTB.2.2.2.2.2.2
    simp only [mul_zero, zero_add, add_zero] at h1
    exact h1.trans (max_le
      (add_le_add (add_le_add hM2 le_rfl) le_rfl)
      (add_le_add (add_le_add hM1 le_rfl) le_rfl))
  have hQBA : ∀ a : Fin 2, |numerical32 (st.actionValues.get a).bias.value| ≤ 1 := fun a => by
    rcases fin2_eq_or_eq_other a2 a with rfl | rfl
    · exact q_abs_of_sgn_bounds hS3 hInv.qA2Lo hInv.qA2Hi hQLoLe hQHiLe
    · exact q_abs_of_sgn_bounds hS3 hInv.qOthLo hInv.qOthHi hQLoLe hQHiLe
  have hMVLe : M + VAbs + 1 / 10000 ≤ 2 := by
    have h1 : M + 1 / 10000 + VAbs ≤ 6 / 10 + 1 / 10000 + 1 :=
      add_le_add (add_le_add hMLe le_rfl) hVAbsLe
    have h2 : (6 : ℚ) / 10 + 1 / 10000 ≤ 1 :=
      q_div_add_div_le_nat 6 10 1 10000 1 rfl rfl rfl
    rw [add_right_comm M VAbs]
    exact h1.trans ((add_le_add h2 le_rfl).trans (by
      change ((1 : Nat) : ℚ) + ((1 : Nat) : ℚ) ≤ ((2 : Nat) : ℚ)
      rw [← Nat.cast_add]))
  have h38 : M + VAbs + 1 / 10000 + 16 * 0 + 1 ≤ 38 := by
    rw [mul_zero, add_zero]
    exact (add_le_add hMVLe le_rfl).trans (by
      change ((2 : Nat) : ℚ) + ((1 : Nat) : ℚ) ≤ ((38 : Nat) : ℚ)
      rw [← Nat.cast_add]; exact Nat.cast_le.mpr (Nat.le_of_ble_eq_true rfl))
  have h38V : M + VAbs + 1 / 10000 + 16 * 0 + VAbs ≤ 38 :=
    (add_le_add le_rfl hVAbsLe).trans h38
  have hQUpd := linearHead_update_bounds (st.actionValues.get q.action) q.latent primTarget
    0 1 (M + VAbs + 1 / 10000) (headZeroWeights_abs_zero (hInv.qZW q.action)) (hQBA q.action)
    hPrimAbs zero_le_two (Nat.cast_le.mpr (Nat.le_of_ble_eq_true rfl)) h38
  have hVUpd := linearHead_update_bounds st.stateValue q.latent jointTarget
    0 VAbs (M + VAbs + 1 / 10000) (headZeroWeights_abs_zero hInv.vZW) hInv.vAbs hJointAbs
    zero_le_two (hVAbsLe.trans (Nat.cast_le.mpr (Nat.le_of_ble_eq_true rfl))) h38V
  have hQPred : numerical32 ((st.actionValues.get q.action).eval q.latent).value =
      numerical32 (st.actionValues.get q.action).bias.value := hQUpd.2.2.2.2 (hInv.qZW q.action)
  have hVPred : numerical32 (st.stateValue.eval q.latent).value =
      numerical32 st.stateValue.bias.value := hVUpd.2.2.2.2 hInv.vZW
  have hVUpdA : |numerical32 st'.stateValue.bias.value -
      ((99 / 100) * numerical32 st.stateValue.bias.value +
        (1 / 100) * numerical32 jointTarget.value)| ≤ 1 / 30000 := by
    rw [hF.2.2.2.2.2.2.2.2]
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
    rw [hF.2.2.2.2.2.2.1]
    have h1 : |numerical32 ((st.actionValues.get q.action).update defaultPlannerStepSize q.latent
        primTarget).bias.value - (numerical32 (st.actionValues.get q.action).bias.value +
        (1 / 100) * (numerical32 primTarget.value -
          numerical32 ((st.actionValues.get q.action).eval q.latent).value))| ≤ 1 / 30000 :=
      hQUpd.1
    rw [hQPred, q_ema_eq] at h1
    have hId : numerical32 ((st.actionValues.get q.action).update defaultPlannerStepSize q.latent
          primTarget).bias.value -
        ((99 / 100) * numerical32 (st.actionValues.get q.action).bias.value +
          (1 / 100) * (numerical32 (st.transitions.get q.action).rewardBias.value +
            (127 / 128) * numerical32 st.stateValue.bias.value)) =
        (numerical32 ((st.actionValues.get q.action).update defaultPlannerStepSize q.latent
          primTarget).bias.value -
          ((99 / 100) * numerical32 (st.actionValues.get q.action).bias.value +
            (1 / 100) * numerical32 primTarget.value)) +
        (1 / 100) * (numerical32 primTarget.value -
          (numerical32 (st.transitions.get q.action).rewardBias.value +
            (127 / 128) * numerical32 st.stateValue.bias.value)) := by
      rw [mul_sub, sub_add_eq_sub_sub, sub_add_eq_sub_sub, sub_add_sub_cancel]
    rw [hId]
    have hP : |(1 / 100 : ℚ) * (numerical32 primTarget.value -
        (numerical32 (st.transitions.get q.action).rewardBias.value +
          (127 / 128) * numerical32 st.stateValue.bias.value))| ≤ (1 / 100) * (2 / 50000) := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℚ) ≤ 1 / 100 from q_div_nn 1 100)]
      exact mul_le_mul_of_nonneg_left hPrimApprox (q_div_nn 1 100)
    have hC : (1 / 100 : ℚ) * (2 / 50000) + 1 / 30000 ≤ 1 / 20000 :=
      q_div_mul_div_add_div_le 1 100 2 50000 1 30000 1 20000 rfl rfl rfl rfl rfl
    exact (abs_add_le _ _).trans ((add_le_add h1 hP).trans (by rw [add_comm]; exact hC))
  have hQSt : st'.queries = (st.queries.nextPopulatedQuery hPopS).2.2 := hF.2.2.2.2.2.1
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
    have hHInc : (0 : ℚ) ≤ (1 / 100) * (18 / 100 + VAbs) :=
      mul_nonneg (q_div_nn 1 100) (add_nonneg (q_div_nn 18 100) hVAbsNN)
    have hLInc : (0 : ℚ) ≤ (1 / 100) * (15 / 1000 + VNeg) :=
      mul_nonneg (q_div_nn 1 100) (add_nonneg (q_div_nn 15 1000) hVNegNN)
    have h20k : (0 : ℚ) ≤ 1 / 20000 := q_div_nn 1 20000
    rcases fin2_eq_or_eq_other a2 q.action with hAct | hAct
    · have hNE : st'.actionValues.get (otherFin2 a2) = st.actionValues.get (otherFin2 a2) :=
        hF.2.2.2.2.2.2.2.1 (otherFin2 a2) (by
          change otherFin2 a2 ≠ q.action; rw [hAct]; exact otherFin2_ne a2)
      have hQA := q_abs_sub_sgn hS3 hQUpdA
      rw [hAct, mul_add, mul_left_comm s3 (99 / 100), mul_left_comm s3 (1 / 100),
        mul_add, mul_left_comm s3 (127 / 128)] at hQA
      have hR14 : -(15 / 1000) ≤ s3 * numerical32 (st.transitions.get a2).rewardBias.value :=
        ((neg_nonpos.mpr (q_div_nn 15 1000)).trans (q_div_nn 14 100)).trans
          (hRMin.trans hInv.trA2Lo)
      have hStep1 := q_step_upper hQA hInv.qA2Hi hQHiNN hInv.trA2Hi hSV hVAbsNN
      have hStep2 := q_step_lower hQA hInv.qA2Lo hQLoNN hR14 hInv.vNeg hVNegNN
      have hDel := q_a2_delta hQA hInv.qA2Hi (hRMin.trans hInv.trA2Lo) hInv.vNeg hVNegNN
      have hDelDom : -((1 / 100) * (15 / 1000 + VAbs + QLo) + 1 / 20000) ≤
          s3 * numerical32 (st'.actionValues.get a2).bias.value -
            s3 * numerical32 (st.actionValues.get a2).bias.value :=
        (neg_le_neg (add_le_add (mul_le_mul_of_nonneg_left hDom (q_div_nn 1 100)) le_rfl)).trans
          hDel
      rw [hNE]
      have hGap : gap - ((1 / 100) * (15 / 1000 + VAbs + QLo) + 1 / 20000) ≤
          s3 * (numerical32 (st'.actionValues.get a2).bias.value -
            numerical32 (st.actionValues.get (otherFin2 a2)).bias.value) := by
        rw [mul_sub, sub_eq_add_neg gap]
        have hS := add_le_add hInv.gapH hDelDom
        rw [mul_sub, sub_add_sub_cancel'] at hS
        exact hS
      exact ⟨hStep1, hStep2,
        le_add_of_le_of_nonneg (le_add_of_le_of_nonneg hInv.qOthHi hHInc) h20k,
        (neg_le_neg (le_add_of_le_of_nonneg (le_add_of_nonneg_right hLInc) h20k)).trans
          hInv.qOthLo, hGap⟩
    · have hNE : st'.actionValues.get a2 = st.actionValues.get a2 :=
        hF.2.2.2.2.2.2.2.1 a2 (by
          change a2 ≠ q.action; rw [hAct]; exact fun h => otherFin2_ne a2 h.symm)
      have hQA := q_abs_sub_sgn hS3 hQUpdA
      rw [hAct, mul_add, mul_left_comm s3 (99 / 100), mul_left_comm s3 (1 / 100),
        mul_add, mul_left_comm s3 (127 / 128)] at hQA
      have hRO : |s3 * numerical32 (st.transitions.get (otherFin2 a2)).rewardBias.value| ≤
          15 / 1000 := by
        rw [q_abs_mul_sgn hS3]; exact hInv.trOth
      have hROHi : s3 * numerical32 (st.transitions.get (otherFin2 a2)).rewardBias.value ≤
          18 / 100 :=
        (abs_le.mp hRO).2.trans (q_div_le_div 15 1000 18 100 rfl rfl rfl)
      have hStep1 := q_step_upper hQA hInv.qOthHi hQHiNN hROHi hSV hVAbsNN
      have hStep2 := q_step_lower hQA hInv.qOthLo hQLoNN (abs_le.mp hRO).1 hInv.vNeg hVNegNN
      have hDel := q_oth_delta hQA hInv.qOthLo (abs_le.mp hRO).2 hSV hVAbsNN
      rw [hNE]
      have hGap : gap - ((1 / 100) * (15 / 1000 + VAbs + QLo) + 1 / 20000) ≤
          s3 * (numerical32 (st.actionValues.get a2).bias.value -
            numerical32 (st'.actionValues.get (otherFin2 a2)).bias.value) := by
        rw [mul_sub]
        have hS := sub_le_sub hInv.gapH hDel
        rw [mul_sub, sub_sub_sub_cancel_right] at hS
        exact hS
      exact ⟨le_add_of_le_of_nonneg (le_add_of_le_of_nonneg hInv.qA2Hi hHInc) h20k,
        (neg_le_neg (le_add_of_le_of_nonneg (le_add_of_nonneg_right hLInc) h20k)).trans
          hInv.qA2Lo,
        hStep1, hStep2, hGap⟩
  refine ⟨hF.2.2.2.2.1,
    (congrArg QuerySet.populatedCount hQSt).trans (hNxt.2.2.2.1.trans hInv.popEq),
    fun k hk => by
      have hEq := (congrArg (fun qs => qs.entries.get k) hQSt).trans
        (congrArg (fun v => v.get k) hNxt.2.1)
      rw [hEq]; exact hInv.ent k hk,
    fun a => by rw [hF.1]; exact hInv.tr a,
    by rw [hF.1]; exact hInv.trA2Lo, by rw [hF.1]; exact hInv.trA2Hi,
    by rw [hF.1]; exact hInv.trOth, fun o => by rw [hF.2.1]; exact hInv.opt o,
    fun i => by rw [hF.2.2.2.2.2.2.2.2]; exact (hVUpd.2.2.1 hZQ i).trans (hInv.vZW i),
    by rw [hF.2.2.1]; exact hInv.vTZ, hVAbs', hVNeg',
    by rw [hF.2.2.1]; exact hInv.vTBLo, by rw [hF.2.2.1]; exact hInv.vTBHi,
    fun a i => by
      by_cases hEq : a = q.action
      · subst hEq; rw [hF.2.2.2.2.2.2.1]; exact (hQUpd.2.2.1 hZQ i).trans (hInv.qZW _ i)
      · rw [hF.2.2.2.2.2.2.2.1 a hEq]; exact hInv.qZW a i,
    fun a => by rw [hF.2.2.2.1]; exact hInv.qTZ a,
    hQGoals.1, hQGoals.2.1, hQGoals.2.2.1, hQGoals.2.2.2.1, hQGoals.2.2.2.2,
    fun a => by rw [hF.2.2.2.1]; exact hInv.qTBLo a,
    fun a => by rw [hF.2.2.2.1]; exact hInv.qTBHi a,
    by rw [hF.2.2.2.1]; exact hInv.qTBDiff⟩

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
    have h01 : (0 : ℚ) ≤ 1 / 100 := q_div_nn 1 100
    have hVA' : VAbs + (k : ℚ) * dV + (1 / 100) * M + 1 / 20000 ≤
        VAbs + ((k + 1 : Nat) : ℚ) * dV := by
      rw [Nat.cast_add, Nat.cast_one, add_assoc]
      exact q_add_mul_step VAbs dV (k : ℚ) hdV
    have hVN' : VNeg + (k : ℚ) * dN + (1 / 100) * (M + (VAbs + (k : ℚ) * dV)) + 1 / 20000 ≤
        VNeg + ((k + 1 : Nat) : ℚ) * dN := by
      rw [Nat.cast_add, Nat.cast_one, add_assoc]
      exact q_add_mul_step VNeg dN (k : ℚ)
        ((add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (add_le_add le_rfl hV)) h01) le_rfl).trans hdN)
    have hQH' : QHi + (k : ℚ) * dH + (1 / 100) * (18 / 100 + (VAbs + (k : ℚ) * dV)) +
        1 / 20000 ≤ QHi + ((k + 1 : Nat) : ℚ) * dH := by
      rw [Nat.cast_add, Nat.cast_one, add_assoc]
      exact q_add_mul_step QHi dH (k : ℚ)
        ((add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (add_le_add le_rfl hV)) h01) le_rfl).trans hdH)
    have hQL' : QLo + (k : ℚ) * dL + (1 / 100) * (15 / 1000 + (VNeg + (k : ℚ) * dN)) +
        1 / 20000 ≤ QLo + ((k + 1 : Nat) : ℚ) * dL := by
      rw [Nat.cast_add, Nat.cast_one, add_assoc]
      exact q_add_mul_step QLo dL (k : ℚ)
        ((add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (add_le_add le_rfl hN)) h01) le_rfl).trans hdL)
    have hG' : gap - ((k + 1 : Nat) : ℚ) * dG ≤
        gap - (k : ℚ) * dG - ((1 / 100) * (15 / 1000 + (VAbs + (k : ℚ) * dV) +
          (QLo + (k : ℚ) * dL)) + 1 / 20000) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact q_sub_mul_step gap dG (k : ℚ)
        ((add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add le_rfl (add_le_add le_rfl hV)) (add_le_add le_rfl hL))
          h01) le_rfl).trans hdG)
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
