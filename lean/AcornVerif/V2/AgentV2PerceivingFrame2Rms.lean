module

public import AcornVerif.V2.AgentV2PerceivingFrame2Trunk
public import AcornVerif.V2.AgentV2Sensitivity

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2Rms

open Acorn Acorn.Poly Acorn.Wire
open Acorn.CompactTrunk Acorn.DiagonalRtu Acorn.RealSwiftTd
open Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner
open Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentDivision AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableActivationError AcornVerif.PortableExpError
open AcornVerif.V2.DiagonalRtu
open AcornVerif.V2.AgentV2SensitivityFloat AcornVerif.V2.AgentV2SensitivityTrunk
open AcornVerif.V2.AgentV2PerceivingFrame2Dyn AcornVerif.V2.AgentV2PerceivingFrame2Rtu
open AcornVerif.V2.AgentV2PerceivingFrame2Trunk
open Float.Model (Format)

private theorem q_le_to_r {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) :=
  (Rat.cast_le (K := ℝ)).mpr h

private theorem q_cast_50k : ((1 / 50000 : ℚ) : ℝ) = 1 / 50000 := by
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]

private theorem rmsK1 :
    ((((0 : ℚ) ≤ 7 / 10 ∧ (0 : ℚ) ≤ 2 * (1 / 50000)) ∧
      ((2 * (1 / 50000) * (7 / 10) + (1 / 50000) ^ 2 : ℚ) ≤ 3 / 100000 ∧
       (0 : ℚ) < 2 / 10)) ∧
     (((0 : ℚ) ≤ 2 / 10 - 1 / 100000 ∧ -(2 / 10 : ℚ) + 1 / 100000 ≤ 0) ∧
      ((240 / 100 : ℚ) + 1 / 100000 ≤ 241 / 100 ∧
       (241 / 100 : ℚ) + 240 / 100 ≤ 481 / 100))) ∧
    ((((0 : ℚ) ≤ 481 / 100 ∧ (481 / 100 : ℚ) * (1 / 100000) ≤ 1 / 10000) ∧
      ((1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = 1 ∧ (1 : ℚ) ≤ 4000)) ∧
     (((1 : ℚ) ≤ 16 ∧ (0 : ℚ) ≤ 1 / 2) ∧
      ((3 / 8 : ℚ) ≤ 1 / 2 - (1 / 2) ^ 3 / 3 ∧
       (3749 / 10000 : ℚ) ≤ 3 / 8 - (3 / 100000000 + 1 / 1048576)))) := by
  decide +kernel

private theorem rmsK2 :
    ((((762 / 1000 : ℚ) + 3 / 100000000 + 1 / 1048576 ≤ 77 / 100 ∧ (0 : ℚ) < 1 / 20) ∧
      ((5 : ℚ) ≤ 65536 ∧ (5 : ℚ) + 1 / 34359738368 ≤ 6)) ∧
     (((6 : ℚ) ≤ 30 ∧ (1 / 500000 : ℚ) + 1 / 34359738368 ≤ 1 / 100000) ∧
      ((0 : ℚ) ≤ 3749 / 10000 ∧
       (1 / 3 : ℚ) ≤ 16 * (201 / 500) ^ 2 * (3749 / 10000) ^ 2))) ∧
    ((((0 : ℚ) ≤ (3749 / 10000 : ℚ) ^ 2 ∧ (0 : ℚ) ≤ 16 * (201 / 500 : ℚ) ^ 2) ∧
      ((1 / 25 : ℚ) ≤ 16 * (1 / 2) ^ 2 * (3749 / 10000) ^ 2 ∧
       (0 : ℚ) ≤ 16 * (1 / 2 : ℚ) ^ 2)) ∧
     (((1 / 25 : ℚ) ≤ 1 / 3 ∧ (1 : ℚ) * (77 / 100) ≤ 2) ∧
      ((0 : ℚ) ≤ 2 ∧ (2 : ℚ) * (77 / 100) ≤ 2))) := by
  decide +kernel

private theorem rmsK3 :
    ((((0 : ℚ) ≤ 201 / 500 ∧ (0 : ℚ) ≤ 16) ∧
      ((16 : ℚ) ≠ 0 ∧ (0 : ℚ) ≤ 1 / 100000)) ∧
     (((1 / 50000 : ℚ) ≤ (1 / 1000) * (3749 / 10000) ∧ (0 : ℚ) ≤ 1 / 1000) ∧
      ((401 / 1000 : ℚ) + 1 / 1000 = 201 / 500 ∧ (0 : ℚ) ≤ 101 / 125))) ∧
    ((((1 / 100000 : ℚ) ≤ ((101 / 125) ^ 2 - 652 / 1000) * (3749 / 10000) ^ 2 ∧
       (0 : ℚ) ≤ (101 / 125 : ℚ) ^ 2 - 652 / 1000) ∧
      ((101 / 125 : ℚ) + 1 / 1000 = 809 / 1000 ∧ (0 : ℚ) ≤ 209 / 100)) ∧
     (((217 / 50 : ℚ) ≤ (209 / 100) ^ 2 ∧
       (1 / 100000 : ℚ) ≤ (209 / 100) ^ 2 * (1 / 100000)) ∧
      ((209 / 100 : ℚ) * (1 / 50000) + 1 / 50000 ≤ (1 / 100) * (1 / 20) ∧
       (0 : ℚ) ≤ 1 / 100))) := by
  decide +kernel

private theorem rmsK4 :
    ((((209 / 100 : ℚ) + 1 / 100 = 21 / 10 ∧ (499 / 1000 : ℚ) + 1 / 1000 = 1 / 2) ∧
      ((0 : ℚ) ≤ 652 / 1000 ∧
       (652 / 1000 : ℚ) * (77 / 100) ^ 2 + 1 / 100000 ≤ (7 / 10) ^ 2)) ∧
     (((0 : ℚ) ≤ 1 / 20 ∧ (0 : ℚ) ≤ 1 / 3) ∧
      ((1 / 100000 : ℚ) + 3 / 100000 ≤ 4 / 100000 ∧ (239 / 100 : ℚ) ≤ 5))) ∧
    ((((0 : ℚ) ≤ 76 / 25 - 1 / 100000 ∧ (76 / 25 : ℚ) - 1 / 100000 ≤ 5) ∧
      ((239 / 100 : ℚ) ≤ 240 / 100 ∧ (0 : ℚ) ≤ 1580 / 100)) ∧
     ((((1580 / 100 : ℚ) / 16 + 20 / 1600 = 1 ∧
        (1580 / 100 : ℚ) * (4 / 100000) ≤ (20 / 1600) * (1 / 3)) ∧
       ((0 : ℚ) ≤ 20 / 1600 ∧ (1578 / 100 : ℚ) ≤ 1580 / 100 - 16 / 10000)) ∧
      ((21 / 10 : ℚ) ≠ 0 ∧ (16 : ℚ) * (1 / 10000) = 16 / 10000))) := by
  decide +kernel

private theorem rmsTanh1 :
    (((0 : ℚ) ≤ 1 ∧ (0 : ℚ) ≤ 88248 / 100000) ∧
     ((0 : ℚ) ≤ 60648 / 100000 ∧ (0 : ℚ) ≤ 36781 / 100000)) ∧
    (((88248 / 100000 : ℚ) ≤ 1 - 1 / 8 + (1 / 8) ^ 2 / 2 - (1 / 8) ^ 3 / 6 ∧
      (60648 / 100000 : ℚ) ≤ (88248 / 100000) ^ 4) ∧
     ((36781 / 100000 : ℚ) ≤ (60648 / 100000) ^ 2 ∧
      1 - (36781 / 100000 : ℚ) ^ 2 ≤ (762 / 1000) * (1 + (36781 / 100000) ^ 2))) := by
  decide +kernel

private abbrev rmsUnitP (u : Fin 8) : Prop :=
  let sp := v2RtuUnitSpec u
  let ch := v2TanhUnitChain u
  let rat : ℚ := sp.mr / (21 / 10)
  (((0 ≤ sp.lo2 ∧ 0 ≤ sp.mr) ∧ (sp.hi2 ≤ 1 ∧ sp.hi4 ≤ 2)) ∧
   ((sp.hi2 ≤ ((ch.nbEnd : ℚ) / 1000 - 1 / 100000) * (401 / 1000) ∧
     (ch.nbEnd : ℚ) / 1000 ≤ 239 / 100) ∧
    (((ch.na0 : ℚ) / 1000 + 1 / 100000) * (809 / 1000) ≤ sp.lo2 ∧
     (0 : ℚ) ≤ (ch.na0 : ℚ) / 1000 + 1 / 100000))) ∧
  ((((0 : ℚ) ≤ (ch.nbEnd : ℚ) / 1000 - 1 / 100000 ∧
     sp.hi4 ≤ (76 / 25 - 1 / 100000) * (499 / 1000)) ∧
    (0 ≤ rat ∧ (ch.na0 : ℚ) / 1000 * (809 / 1000) ≤ sp.lo2)) ∧
   (((0 : ℚ) ≤ (ch.na0 : ℚ) / 1000 ∧ (2 / 10 : ℚ) ≤ (ch.na0 : ℚ) / 1000) ∧
    ((2 / 10 : ℚ) ≤ rat * ((ch.na0 : ℚ) / 1000) ∧
     (rat + 1) * (1 / 100000) ≤ (rat - (ch.rM : ℚ) / 1000) * ((ch.na0 : ℚ) / 1000) ∧
     0 ≤ rat - (ch.rM : ℚ) / 1000)))

private theorem rms_unit_ok : ∀ u : Fin 8, rmsUnitP u := by decide +kernel

private theorem rms_sums_ok :
    (((List.finRange 8).map fun u =>
        let sp := v2RtuUnitSpec u
        (sp.rot - 217 / 50) *
          (if sp.rot ≤ 217 / 50 then 2 * sp.lo2 ^ 2 else 2 * sp.hi2 ^ 2)).sum ≤ 0 ∧
      16 * (201 / 500 : ℚ) ^ 2 ≤
        2 * ((List.finRange 8).map fun u => (v2RtuUnitSpec u).lo2 ^ 2).sum) ∧
    (2 * ((List.finRange 8).map fun u => (v2RtuUnitSpec u).hi2 ^ 2).sum ≤
        16 * (652 / 1000 : ℚ) ∧
      16 * (1 / 2 : ℚ) ^ 2 ≤
        2 * ((List.finRange 8).map fun u =>
          ((v2RtuUnitSpec u).mr * (v2RtuUnitSpec u).lo2) ^ 2).sum) := by
  decide +kernel

private theorem list_sum_mul_right {α : Type*} (l : List α) (f : α → ℚ) (c : ℚ) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, zero_mul]
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

private theorem q_le_of_sqrt_lo {d t lo : ℚ} (mid : ℚ)
    (hErr : |(d : ℝ) - Real.sqrt (t : ℝ)| ≤ 1 / 50000)
    (hMidNN : 0 ≤ mid) (hSq : mid ^ 2 ≤ t) (hQ : lo + 1 / 50000 ≤ mid) : lo ≤ d := by
  have hMidR : (0 : ℝ) ≤ (mid : ℝ) := by simpa only [Rat.cast_zero] using q_le_to_r hMidNN
  have hRt : (mid : ℝ) ≤ Real.sqrt (t : ℝ) := by
    have h1 : (mid : ℝ) ^ 2 ≤ (t : ℝ) := by simpa only [Rat.cast_pow] using q_le_to_r hSq
    have h2 := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq hMidR] at h2
  have h1 : (lo : ℝ) + (1 / 50000 : ℝ) ≤ (mid : ℝ) := by
    simpa only [Rat.cast_add, q_cast_50k] using q_le_to_r hQ
  have h3 : -(1 / 50000 : ℝ) + Real.sqrt (t : ℝ) ≤ (d : ℝ) :=
    le_sub_iff_add_le.mp (abs_le.mp hErr).1
  rw [add_comm, ← sub_eq_add_neg] at h3
  exact (Rat.cast_le (K := ℝ)).mp (le_trans (le_sub_iff_add_le.mpr (le_trans h1 hRt)) h3)

private theorem q_le_of_sqrt_hi {d t hi : ℚ} (mid : ℚ)
    (hErr : |(d : ℝ) - Real.sqrt (t : ℝ)| ≤ 1 / 50000)
    (hMidNN : 0 ≤ mid) (hSq : t ≤ mid ^ 2) (hQ : mid + 1 / 50000 ≤ hi) : d ≤ hi := by
  have hMidR : (0 : ℝ) ≤ (mid : ℝ) := by simpa only [Rat.cast_zero] using q_le_to_r hMidNN
  have hRt : Real.sqrt (t : ℝ) ≤ (mid : ℝ) := by
    have h1 : (t : ℝ) ≤ (mid : ℝ) ^ 2 := by simpa only [Rat.cast_pow] using q_le_to_r hSq
    have h2 := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq hMidR] at h2
  have h1 : (mid : ℝ) + (1 / 50000 : ℝ) ≤ (hi : ℝ) := by
    simpa only [Rat.cast_add, q_cast_50k] using q_le_to_r hQ
  have h2 : (d : ℝ) ≤ Real.sqrt (t : ℝ) + (1 / 50000 : ℝ) :=
    sub_le_iff_le_add'.mp (abs_le.mp hErr).2
  exact (Rat.cast_le (K := ℝ)).mp (le_trans h2 (le_trans (add_le_add hRt le_rfl) h1))

private theorem q_sq_le_of_sqrt_err {d t : ℚ}
    (hErr : |(d : ℝ) - Real.sqrt (t : ℝ)| ≤ 1 / 50000)
    (hdNN : 0 ≤ d) (htNN : 0 ≤ t) (htHi : t ≤ (7 / 10) ^ 2) :
    d ^ 2 ≤ t + 3 / 100000 := by
  have h710NN : (0 : ℝ) ≤ ((7 / 10 : ℚ) : ℝ) := by
    simpa only [Rat.cast_zero] using q_le_to_r rmsK1.1.1.1.1
  have hRtLe : Real.sqrt (t : ℝ) ≤ ((7 / 10 : ℚ) : ℝ) := by
    have h1 : (t : ℝ) ≤ ((7 / 10 : ℚ) : ℝ) ^ 2 := by
      simpa only [Rat.cast_pow] using q_le_to_r htHi
    have h2 := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq h710NN] at h2
  have hdNNR : (0 : ℝ) ≤ (d : ℝ) := by simpa only [Rat.cast_zero] using q_le_to_r hdNN
  have htNNR : (0 : ℝ) ≤ (t : ℝ) := by simpa only [Rat.cast_zero] using q_le_to_r htNN
  have hSq := pow_le_pow_left₀ hdNNR (sub_le_iff_le_add'.mp (abs_le.mp hErr).2) 2
  rw [← q_cast_50k, add_sq, Real.sq_sqrt htNNR, add_assoc, mul_right_comm] at hSq
  have h2cNN : (0 : ℝ) ≤ (2 : ℝ) * ((1 / 50000 : ℚ) : ℝ) := by
    simpa only [Rat.cast_zero, Rat.cast_mul, Rat.cast_ofNat] using q_le_to_r rmsK1.1.1.1.2
  have hTail : (2 : ℝ) * ((1 / 50000 : ℚ) : ℝ) * ((7 / 10 : ℚ) : ℝ) +
      ((1 / 50000 : ℚ) : ℝ) ^ 2 ≤ ((3 / 100000 : ℚ) : ℝ) := by
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] using
      q_le_to_r rmsK1.1.1.2.1
  exact (Rat.cast_le (K := ℝ)).mp (by
    rw [Rat.cast_pow, Rat.cast_add]
    exact le_trans hSq (add_le_add le_rfl (le_trans
      (add_le_add (mul_le_mul_of_nonneg_left hRtLe h2cNN) le_rfl) hTail)))

private theorem q_same_sign_of_approx {x y rx ry : ℚ}
    (hProd : 0 ≤ rx * ry) (hRx : 2 / 10 ≤ |rx|) (hRy : 2 / 10 ≤ |ry|)
    (hEx : |x - rx| ≤ 1 / 100000) (hEy : |y - ry| ≤ 1 / 100000) :
    0 ≤ x * y := by
  have hE2 := abs_le.mp hEx; have hE4 := abs_le.mp hEy
  rcases le_or_gt 0 rx with hP | hN
  · rw [abs_of_nonneg hP] at hRx
    have hP4 : 0 ≤ ry := by
      by_contra hLt; push Not at hLt
      exact not_lt.mpr hProd (mul_neg_of_pos_of_neg (lt_of_lt_of_le rmsK1.1.1.2.2 hRx) hLt)
    rw [abs_of_nonneg hP4] at hRy
    have hxNN : 0 ≤ x := by
      have h1 : rx - 1 / 100000 ≤ x := by rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp hE2.1
      exact le_trans rmsK1.1.2.1.1 (le_trans (sub_le_sub_right hRx _) h1)
    have hyNN : 0 ≤ y := by
      have h1 : ry - 1 / 100000 ≤ y := by rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp hE4.1
      exact le_trans rmsK1.1.2.1.1 (le_trans (sub_le_sub_right hRy _) h1)
    exact mul_nonneg hxNN hyNN
  · rw [abs_of_neg hN] at hRx
    have hN4 : ry ≤ 0 := by
      by_contra hGt; push Not at hGt
      exact not_lt.mpr hProd (mul_neg_of_neg_of_pos hN hGt)
    rw [abs_of_nonpos hN4] at hRy
    have hxNP : x ≤ 0 :=
      le_trans (sub_le_iff_le_add'.mp hE2.2)
        (le_trans (add_le_add (le_neg.mp hRx) le_rfl) rmsK1.1.2.1.2)
    have hyNP : y ≤ 0 :=
      le_trans (sub_le_iff_le_add'.mp hE4.2)
        (le_trans (add_le_add (le_neg.mp hRy) le_rfl) rmsK1.1.2.1.2)
    exact mul_nonneg_of_nonpos_of_nonpos hxNP hyNP

private theorem q_sq_ge_of_approx {y r : ℚ}
    (hE : |y - r| ≤ 1 / 100000) (hY : |y| ≤ 240 / 100) : r ^ 2 - 1 / 10000 ≤ y ^ 2 := by
  have hE' : |r - y| ≤ 1 / 100000 := by rwa [abs_sub_comm]
  have hR : |r| ≤ 241 / 100 := le_trans (q_abs_le_of_sub hE' hY) rmsK1.1.2.2.1
  have hSum : |r + y| ≤ 481 / 100 :=
    le_trans (abs_add_le r y) (le_trans (add_le_add hR hY) rmsK1.1.2.2.2)
  have hP : |r ^ 2 - y ^ 2| ≤ 1 / 10000 := by
    rw [sq_sub_sq, abs_mul]
    exact le_trans (mul_le_mul hSum hE' (abs_nonneg _) rmsK1.2.1.1.1) rmsK1.2.1.1.2
  exact sub_le_comm.mp (abs_le.mp hP).2

private theorem roundNearestEven_b32_one :
    roundNearestEven Format.binary32 (1 : ℝ) = (1 : ℝ) := by
  have h := roundNearestEven_exact32 Binary32.one (by decide)
  have h1 : numerical32 Binary32.one = 1 := rmsK1.2.1.2.1
  simpa only [h1, Rat.cast_one] using h

theorem perceiving_obs32_bounds {maxTokens maxScalars : Nat}
    (cfg : AgentConfig) (hTok : 0 < maxTokens) (word : Features.SensorWord) :
    let obs := singleTokenObs (maxScalars := maxScalars) hTok word
    let bt := tokenBucket cfg.tokenBuckets cfg.tokenBucketsPos word
    let b : Fin cfg.obsDim := ⟨bt.val, by unfold AgentConfig.obsDim; omega⟩
    let obs32 := unitScalarVecToBinary32 (encodeObs cfg obs)
    ((3749 / 10000 : ℚ) ≤ |numerical32 (obs32.get b)| ∧
      |numerical32 (obs32.get b)| ≤ 77 / 100) ∧
    (obs32.get b).Finite ∧
    (∀ j : Fin cfg.obsDim, j ≠ b → obs32.get j = Binary32.zero) := by
  set obs := singleTokenObs (maxScalars := maxScalars) hTok word
  set bt := tokenBucket cfg.tokenBuckets cfg.tokenBucketsPos word
  set b : Fin cfg.obsDim := ⟨bt.val, by unfold AgentConfig.obsDim; omega⟩
  set obs32 := unitScalarVecToBinary32 (encodeObs cfg obs)
  have hSc : accumScalarsVal cfg.scalarBuckets cfg.scalarBucketsPos obs.scalars obs.scalarMask =
      (Vector.replicate cfg.scalarBuckets PortableTrig.zero64,
        Vector.replicate cfg.scalarBuckets PortableTrig.zero64) :=
    foldl_scalar_allFalse cfg.scalarBuckets cfg.scalarBucketsPos _ _ _
  have hTokAcc : accumTokensVal cfg.tokenBuckets cfg.tokenBucketsPos obs.tokens =
      (Vector.replicate cfg.tokenBuckets PortableTrig.zero64).set bt.val
        (PortableTrig.zero64.add (tokenContribution64 word)) bt.isLt := by
    unfold accumTokensVal obs singleTokenObs
    simp only [List.foldl_cons, List.foldl_nil]
    have hRep : (Vector.replicate cfg.tokenBuckets PortableTrig.zero64).get bt =
        PortableTrig.zero64 := Vector.getElem_replicate bt.isLt
    change (Vector.replicate cfg.tokenBuckets PortableTrig.zero64).set bt.val
      (((Vector.replicate cfg.tokenBuckets PortableTrig.zero64).get bt).add
        (tokenContribution64 word)) bt.isLt = _
    rw [hRep]
  have hGetB : obs32.get b =
      (narrowTanh64 (PortableTrig.zero64.add (tokenContribution64 word))).value := by
    unfold obs32 unitScalarVecToBinary32; rw [vec_get_ofFn]
    have h1 := encodeObs_get_token cfg obs bt
    have hIdx : (⟨bt.val, by unfold AgentConfig.obsDim; omega⟩ : Fin cfg.obsDim) = b := rfl
    rw [hIdx] at h1; rw [h1, hTokAcc]
    have hSet : ((Vector.replicate cfg.tokenBuckets PortableTrig.zero64).set bt.val
        (PortableTrig.zero64.add (tokenContribution64 word)) bt.isLt).get bt =
        PortableTrig.zero64.add (tokenContribution64 word) := Vector.getElem_set_self bt.isLt
    rw [hSet]
  obtain ⟨hcF, hcLo, hcHi⟩ := tokenContribution64_bounds word
  have hAdd := b64_add_zero_l _ _ b64_zero_fin hcF b64_zero_num (le_trans hcHi rmsK1.2.1.2.2)
  set x := PortableTrig.zero64.add (tokenContribution64 word)
  obtain ⟨hyF, hyLo, hyHi, hyErr⟩ := tanhWide64_finite_bounds_and_error x hAdd.1
  set y := PortableTrig.tanhWide64 x
  have hTanhLo : (3 / 8 : ℝ) ≤ |realTanh (numerical64 x : ℝ)| := by
    rw [realTanh_abs_eq]
    have hHalf : (1 / 2 : ℝ) ≤ |(numerical64 x : ℝ)| := by
      rw [hAdd.2, ← Rat.cast_abs]
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using q_le_to_r hcLo
    have h0Half : (0 : ℝ) ≤ 1 / 2 := by
      simpa only [Rat.cast_zero, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
        q_le_to_r rmsK1.2.2.1.2
    have h38 : (3 / 8 : ℝ) ≤ 1 / 2 - (1 / 2 : ℝ) ^ 3 / 3 := by
      simpa only [Rat.cast_sub, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
        q_le_to_r rmsK1.2.2.2.1
    exact le_trans (le_trans h38 (realTanh_ge_sub_cube h0Half)) (realTanh_mono hHalf)
  have hyAbsR : (3 / 8 : ℝ) - 3 / 100000000 ≤ |(numerical64 y : ℝ)| :=
    r_abs_ge_of_sub hyErr hTanhLo
  have hyBd : |numerical64 y| ≤ 1 := abs_le.mpr ⟨hyLo, hyHi⟩
  have hN := narrow_error_of_abs_le y hyF (le_trans hyBd rmsK1.2.2.1.1)
  have hNR := narrow_roundNearestEven y hyF hN.1
  have hNLo : (-1 : ℚ) ≤ numerical32 (Conversion.narrow y) := Rat.cast_le (K := ℝ).mp (by
    rw [hNR, Rat.cast_neg, Rat.cast_one, ← roundNearestEven_binary32_negOne]
    exact roundNearestEven_mono Format.binary32
      (by simpa only [Rat.cast_neg, Rat.cast_one] using q_le_to_r hyLo))
  have hNHi : numerical32 (Conversion.narrow y) ≤ 1 := Rat.cast_le (K := ℝ).mp (by
    rw [hNR, Rat.cast_one, ← roundNearestEven_b32_one]
    exact roundNearestEven_mono Format.binary32
      (by simpa only [Rat.cast_one] using q_le_to_r hyHi))
  have hCont := unitSigned_contains_of_bounds (Conversion.narrow y) hN.1 hNLo hNHi
  have hProj : (narrowTanh64 x).value = Conversion.narrow y :=
    unitSigned.saturate_identity _ hCont
  have hAbsQ : (3 / 8 : ℚ) - 3 / 100000000 ≤ |numerical64 y| := Rat.cast_le (K := ℝ).mp (by
    rw [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat,
      Rat.cast_ofNat]
    exact hyAbsR)
  have hTanhHi : |realTanh (numerical64 x : ℝ)| ≤ ((762 / 1000 : ℚ) : ℝ) := by
    rw [realTanh_abs_eq]
    have hLe1 : |(numerical64 x : ℝ)| ≤ ((1 : ℚ) : ℝ) := by
      rw [hAdd.2, ← Rat.cast_abs]; exact q_le_to_r hcHi
    have hT1 : realTanh ((1 : ℚ) : ℝ) ≤ ((762 / 1000 : ℚ) : ℝ) :=
      realTanh_val_le_cert (u := 1) (q1 := 88248 / 100000) (q4 := 60648 / 100000)
        (q8 := 36781 / 100000) (hi := 762 / 1000)
        rmsTanh1.1.1.1 rmsTanh1.1.1.2 rmsTanh1.1.2.1 rmsTanh1.1.2.2
        rmsTanh1.2.1.1 rmsTanh1.2.1.2 rmsTanh1.2.2.1 rmsTanh1.2.2.2
    exact le_trans (realTanh_mono hLe1) hT1
  have hyAbsHiR : |(numerical64 y : ℝ)| ≤ ((762 / 1000 : ℚ) : ℝ) + 3 / 100000000 :=
    r_abs_le_of_sub hyErr hTanhHi
  have hyAbsHiQ : |numerical64 y| ≤ 762 / 1000 + 3 / 100000000 := Rat.cast_le (K := ℝ).mp (by
    rw [Rat.cast_abs, Rat.cast_add,
      show ((3 / 100000000 : ℚ) : ℝ) = 3 / 100000000 by rw [Rat.cast_div, Rat.cast_ofNat,
        Rat.cast_ofNat]]
    exact hyAbsHiR)
  have hHi := q_abs_le_of_sub hN.2 hyAbsHiQ
  have hLo := q_abs_ge_of_sub hN.2 hAbsQ
  rw [sub_sub] at hLo
  refine ⟨⟨by rw [hGetB, hProj]; exact le_trans rmsK1.2.2.2.2 hLo,
      by rw [hGetB, hProj]; exact le_trans hHi rmsK2.1.1.1.1⟩,
    by rw [hGetB, hProj]; exact hN.1, fun j hNe => ?_⟩
  unfold unitScalarVecToBinary32; rw [vec_get_ofFn]
  by_cases hT : j.val < cfg.tokenBuckets
  · have h1 := encodeObs_get_token cfg obs ⟨j.val, hT⟩
    have hIdx : (⟨j.val, by unfold AgentConfig.obsDim; omega⟩ : Fin cfg.obsDim) = j := rfl
    rw [hIdx, hTokAcc] at h1
    have hNeVal : j.val ≠ bt.val := fun h => hNe (Fin.ext h)
    have hGet : ((Vector.replicate cfg.tokenBuckets PortableTrig.zero64).set bt.val
        (PortableTrig.zero64.add (tokenContribution64 word)) bt.isLt).get ⟨j.val, hT⟩ =
        PortableTrig.zero64 :=
      (Vector.getElem_set_ne bt.isLt hT (Ne.symm hNeVal)).trans (Vector.getElem_replicate hT)
    rw [h1, hGet, narrowTanh64_zero_eq]; rfl
  · by_cases hV : j.val < cfg.tokenBuckets + cfg.scalarBuckets
    · have hj : j.val - cfg.tokenBuckets < cfg.scalarBuckets := by omega
      have h1 := encodeObs_get_scalarVal cfg obs ⟨j.val - cfg.tokenBuckets, hj⟩
      have hIdx : (⟨cfg.tokenBuckets + (j.val - cfg.tokenBuckets),
          by unfold AgentConfig.obsDim; omega⟩ : Fin cfg.obsDim) = j := by
        ext; dsimp only; omega
      rw [hIdx, hSc] at h1
      have hRep : (Vector.replicate cfg.scalarBuckets PortableTrig.zero64).get
          ⟨j.val - cfg.tokenBuckets, hj⟩ = PortableTrig.zero64 := Vector.getElem_replicate hj
      rw [h1, hRep, narrowTanh64_zero_eq]; rfl
    · have hLt := j.isLt; unfold AgentConfig.obsDim at hLt
      have hj : j.val - (cfg.tokenBuckets + cfg.scalarBuckets) < cfg.scalarBuckets := by omega
      have h1 := encodeObs_get_scalarMask cfg obs
        ⟨j.val - (cfg.tokenBuckets + cfg.scalarBuckets), hj⟩
      have hIdx : (⟨cfg.tokenBuckets + cfg.scalarBuckets +
          (j.val - (cfg.tokenBuckets + cfg.scalarBuckets)),
          by unfold AgentConfig.obsDim; omega⟩ : Fin cfg.obsDim) = j := by
        ext; dsimp only; omega
      rw [hIdx, hSc] at h1
      have hRep : (Vector.replicate cfg.scalarBuckets PortableTrig.zero64).get
          ⟨j.val - (cfg.tokenBuckets + cfg.scalarBuckets), hj⟩ = PortableTrig.zero64 :=
        Vector.getElem_replicate hj
      rw [h1, hRep, narrowTanh64_zero_eq]; rfl

private theorem div_narrow_exact (v : Binary32) (den : Binary64) (hv : v.Finite) (hden : den.Finite)
    (hdLo : (1 / 20 : ℚ) ≤ numerical64 den) (hB : |numerical32 v / numerical64 den| ≤ 5) :
    let q := Conversion.narrow ((Conversion.widen v).div den)
    q.Finite ∧ |numerical32 q - numerical32 v / numerical64 den| ≤ 1 / 100000 := by
  have hD := binary64_div_finite_error (Conversion.widen v) den (Conversion.widen_finite _ hv) hden
    (ne_of_gt (lt_of_lt_of_le rmsK2.1.1.1.2 hdLo))
    (by rw [numerical_widen_exact _ hv]; exact le_trans hB rmsK2.1.1.2.1)
  have hDE := hD.2; rw [numerical_widen_exact _ hv] at hDE
  have hDB : |numerical64 ((Conversion.widen v).div den)| ≤ 6 :=
    le_trans (q_abs_le_of_sub hDE hB) rmsK2.1.1.2.2
  have hN := narrow_error_of_abs_le_30 _ hD.1 (le_trans hDB rmsK2.1.2.1.1)
  refine ⟨hN.1, ?_⟩
  have hTri := abs_add_le
    (numerical32 (Conversion.narrow ((Conversion.widen v).div den)) -
      numerical64 ((Conversion.widen v).div den))
    (numerical64 ((Conversion.widen v).div den) - numerical32 v / numerical64 den)
  rw [sub_add_sub_cancel] at hTri
  exact le_trans hTri (le_trans (add_le_add hN.2 hDE) rmsK2.1.2.1.2)

def unitOfFin16 (j : Fin 16) : Fin 8 := ⟨j.val % 8, Nat.mod_lt j.val (by decide)⟩

private theorem fin16_pair_split_rms (f : Fin 16 → ℚ) :
    ((List.finRange 16).map f).sum =
      ((List.finRange 8).map fun u : Fin 8 =>
        f ⟨u.val, Nat.lt_trans u.isLt (by decide)⟩ +
          f ⟨8 + u.val, Nat.add_lt_add_left u.isLt 8⟩).sum := by
  have hSplit : List.finRange 16 =
      (List.finRange 8).map (fun u : Fin 8 => ⟨u.val, Nat.lt_trans u.isLt (by decide)⟩) ++
      (List.finRange 8).map (fun u : Fin 8 => ⟨8 + u.val, Nat.add_lt_add_left u.isLt 8⟩) := by
    decide +kernel
  rw [hSplit, List.map_append, List.sum_append, List.map_map, List.map_map, ← list_sum_add]
  rfl

private theorem unitOfFin16_lo (u : Fin 8) :
    unitOfFin16 ⟨u.val, Nat.lt_trans u.isLt (by decide)⟩ = u :=
  Fin.ext (Nat.mod_eq_of_lt u.isLt)

private theorem unitOfFin16_hi (u : Fin 8) :
    unitOfFin16 ⟨8 + u.val, Nat.add_lt_add_left u.isLt 8⟩ = u := by
  apply Fin.ext
  change (8 + u.val) % 8 = u.val
  rw [Nat.add_mod_left]
  exact Nat.mod_eq_of_lt u.isLt

private theorem fin16_sum_unit (f : Fin 8 → ℚ) :
    ((List.finRange 16).map fun j => f (unitOfFin16 j)).sum =
      2 * ((List.finRange 8).map f).sum := by
  rw [fin16_pair_split_rms, ← list_sum_mul_left]
  congr 1; apply List.map_congr_left; intro u _
  rw [unitOfFin16_lo, unitOfFin16_hi, two_mul]

private theorem sum4_le_lam_sum2 (x2 x4 : Vector Binary32 16) (obsAbs : ℚ)
    (hObsNN : 0 ≤ obsAbs)
    (hx2Each : ∀ j : Fin 16,
      (v2RtuUnitSpec (unitOfFin16 j)).lo2 * obsAbs ≤ |numerical32 (x2.get j)| ∧
      |numerical32 (x2.get j)| ≤ (v2RtuUnitSpec (unitOfFin16 j)).hi2 * obsAbs)
    (hPairRot : ∀ u : Fin 8,
      numerical32 (x4.get ⟨u.val, Nat.lt_trans u.isLt (by decide)⟩) ^ 2 +
        numerical32 (x4.get ⟨8 + u.val, Nat.add_lt_add_left u.isLt 8⟩) ^ 2 ≤
        (v2RtuUnitSpec u).rot *
          (numerical32 (x2.get ⟨u.val, Nat.lt_trans u.isLt (by decide)⟩) ^ 2 +
            numerical32 (x2.get ⟨8 + u.val, Nat.add_lt_add_left u.isLt 8⟩) ^ 2)) :
    ((List.finRange 16).map fun j => numerical32 (x4.get j) ^ 2).sum ≤
      (217 / 50 : ℚ) * ((List.finRange 16).map fun j => numerical32 (x2.get j) ^ 2).sum := by
  let lam : ℚ := 217 / 50
  let p2 : Fin 8 → ℚ := fun u =>
    numerical32 (x2.get ⟨u.val, Nat.lt_trans u.isLt (by decide)⟩) ^ 2 +
      numerical32 (x2.get ⟨8 + u.val, Nat.add_lt_add_left u.isLt 8⟩) ^ 2
  let p4 : Fin 8 → ℚ := fun u =>
    numerical32 (x4.get ⟨u.val, Nat.lt_trans u.isLt (by decide)⟩) ^ 2 +
      numerical32 (x4.get ⟨8 + u.val, Nat.add_lt_add_left u.isLt 8⟩) ^ 2
  let dualCoef : Fin 8 → ℚ := fun u =>
    let sp := v2RtuUnitSpec u
    (sp.rot - lam) * (if sp.rot ≤ lam then 2 * sp.lo2 ^ 2 else 2 * sp.hi2 ^ 2)
  have hEach : ∀ u ∈ List.finRange 8, p4 u - lam * p2 u ≤ dualCoef u * obsAbs ^ 2 := by
    intro u _
    have hRot := hPairRot u
    have h1 := hx2Each ⟨u.val, Nat.lt_trans u.isLt (by decide)⟩
    have h2 := hx2Each ⟨8 + u.val, Nat.add_lt_add_left u.isLt 8⟩
    rw [unitOfFin16_lo] at h1
    rw [unitOfFin16_hi] at h2
    have hLo0 := (rms_unit_ok u).1.1.1.1
    have hP2Lo : 2 * (v2RtuUnitSpec u).lo2 ^ 2 * obsAbs ^ 2 ≤ p2 u := by
      have hs1 := pow_le_pow_left₀ (mul_nonneg hLo0 hObsNN) h1.1 2
      have hs2 := pow_le_pow_left₀ (mul_nonneg hLo0 hObsNN) h2.1 2
      rw [sq_abs, mul_pow] at hs1 hs2
      have hSum := add_le_add hs1 hs2
      rwa [← two_mul, ← mul_assoc] at hSum
    have hP2Hi : p2 u ≤ 2 * (v2RtuUnitSpec u).hi2 ^ 2 * obsAbs ^ 2 := by
      have hs1 := pow_le_pow_left₀ (abs_nonneg _) h1.2 2
      have hs2 := pow_le_pow_left₀ (abs_nonneg _) h2.2 2
      rw [sq_abs, mul_pow] at hs1 hs2
      have hSum := add_le_add hs1 hs2
      rwa [← two_mul, ← mul_assoc] at hSum
    have hSub : p4 u - lam * p2 u ≤ ((v2RtuUnitSpec u).rot - lam) * p2 u := by
      rw [sub_mul]; exact sub_le_sub_right hRot _
    dsimp only [dualCoef]
    by_cases hC : (v2RtuUnitSpec u).rot ≤ lam
    · rw [ite_eq_left hC, mul_assoc]
      exact le_trans hSub (mul_le_mul_of_nonpos_left hP2Lo (sub_nonpos.mpr hC))
    · rw [ite_eq_right hC, mul_assoc]
      exact le_trans hSub (mul_le_mul_of_nonneg_left hP2Hi (sub_nonneg.mpr (le_of_not_ge hC)))
  have hSumDiff := list_sum_le_sum (List.finRange 8) (fun u => p4 u - lam * p2 u)
    (fun u => dualCoef u * obsAbs ^ 2) hEach
  have hLhs : ((List.finRange 8).map fun u => p4 u - lam * p2 u).sum =
      ((List.finRange 8).map p4).sum - lam * ((List.finRange 8).map p2).sum := by
    have hS : ∀ l : List (Fin 8), (l.map fun u => p4 u - lam * p2 u).sum =
        (l.map p4).sum + (l.map fun u => (-lam) * p2 u).sum := fun l => by
      rw [← list_sum_add]; congr 1; apply List.map_congr_left; intro u _
      rw [sub_eq_add_neg, neg_mul]
    rw [hS, list_sum_mul_left, neg_mul, ← sub_eq_add_neg]
  rw [hLhs, list_sum_mul_right, mul_comm _ (obsAbs ^ 2)] at hSumDiff
  have hNonpos : ((List.finRange 8).map p4).sum - lam * ((List.finRange 8).map p2).sum ≤ 0 :=
    le_trans hSumDiff (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg obsAbs) rms_sums_ok.1.1)
  rw [fin16_pair_split_rms (fun j => numerical32 (x4.get j) ^ 2),
    fin16_pair_split_rms (fun j => numerical32 (x2.get j) ^ 2)]
  exact sub_nonpos.mp hNonpos

private theorem perceiving_rmsDenom_bounds (x2 x4 : Vector Binary32 16) (obsAbs : ℚ)
    (hObsLo : (3749 / 10000 : ℚ) ≤ obsAbs) (hObsHi : obsAbs ≤ 77 / 100)
    (hx2Each : ∀ j : Fin 16, (x2.get j).Finite ∧
      (v2RtuUnitSpec (unitOfFin16 j)).lo2 * obsAbs ≤ |numerical32 (x2.get j)| ∧
      |numerical32 (x2.get j)| ≤ (v2RtuUnitSpec (unitOfFin16 j)).hi2 * obsAbs)
    (hx4Each : ∀ j : Fin 16, (x4.get j).Finite ∧
      0 ≤ numerical32 (x2.get j) * numerical32 (x4.get j) ∧
      (v2RtuUnitSpec (unitOfFin16 j)).mr * |numerical32 (x2.get j)| ≤ |numerical32 (x4.get j)| ∧
      |numerical32 (x4.get j)| ≤ (v2RtuUnitSpec (unitOfFin16 j)).hi4 * obsAbs)
    (hPairRot : ∀ u : Fin 8,
      numerical32 (x4.get ⟨u.val, Nat.lt_trans u.isLt (by decide)⟩) ^ 2 +
        numerical32 (x4.get ⟨8 + u.val, Nat.add_lt_add_left u.isLt 8⟩) ^ 2 ≤
        (v2RtuUnitSpec u).rot *
          (numerical32 (x2.get ⟨u.val, Nat.lt_trans u.isLt (by decide)⟩) ^ 2 +
            numerical32 (x2.get ⟨8 + u.val, Nat.add_lt_add_left u.isLt 8⟩) ^ 2)) :
    let d2 := rmsDenom64 x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps
    let d4 := rmsDenom64 x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps
    let sum2 := ((List.finRange 16).map fun j => numerical32 (x2.get j) ^ 2).sum
    d2.Finite ∧ d4.Finite ∧ (1 / 20 : ℚ) ≤ numerical64 d2 ∧
    (1 / 20 : ℚ) ≤ numerical64 d4 ∧
    (401 / 1000 : ℚ) * obsAbs ≤ numerical64 d2 ∧
    numerical64 d2 ≤ (809 / 1000 : ℚ) * obsAbs ∧
    numerical64 d4 ≤ (21 / 10 : ℚ) * numerical64 d2 ∧
    (499 / 1000 : ℚ) * obsAbs ≤ numerical64 d4 ∧
    (1 / 3 : ℚ) ≤ sum2 ∧ numerical64 d2 ^ 2 ≤ sum2 / 16 + 4 / 100000 := by
  set sum2 : ℚ := ((List.finRange 16).map fun j => numerical32 (x2.get j) ^ 2).sum
  set sum4 : ℚ := ((List.finRange 16).map fun j => numerical32 (x4.get j) ^ 2).sum
  set t2Q : ℚ := sum2 / 16 + 1 / 100000
  set t4Q : ℚ := sum4 / 16 + 1 / 100000
  have hObsNN : (0 : ℚ) ≤ obsAbs := le_trans rmsK2.1.2.2.1 hObsLo
  have hObsSqLo : (3749 / 10000 : ℚ) ^ 2 ≤ obsAbs ^ 2 :=
    pow_le_pow_left₀ rmsK2.1.2.2.1 hObsLo 2
  have hObsSqHi : obsAbs ^ 2 ≤ (77 / 100 : ℚ) ^ 2 := pow_le_pow_left₀ hObsNN hObsHi 2
  have hSum4Le : sum4 ≤ (217 / 50 : ℚ) * sum2 :=
    sum4_le_lam_sum2 x2 x4 obsAbs hObsNN (fun j => ⟨(hx2Each j).2.1, (hx2Each j).2.2⟩) hPairRot
  have hSum2Lo : ((List.finRange 16).map fun j =>
      (v2RtuUnitSpec (unitOfFin16 j)).lo2 ^ 2).sum * obsAbs ^ 2 ≤ sum2 := by
    have h := list_sum_le_sum (List.finRange 16)
      (fun j => (v2RtuUnitSpec (unitOfFin16 j)).lo2 ^ 2 * obsAbs ^ 2)
      (fun j => numerical32 (x2.get j) ^ 2) (fun j _ => by
        have h1 := pow_le_pow_left₀
          (mul_nonneg (rms_unit_ok (unitOfFin16 j)).1.1.1.1 hObsNN) (hx2Each j).2.1 2
        rwa [mul_pow, sq_abs] at h1)
    rwa [list_sum_mul_right] at h
  have hSum2Hi : sum2 ≤ ((List.finRange 16).map fun j =>
      (v2RtuUnitSpec (unitOfFin16 j)).hi2 ^ 2).sum * obsAbs ^ 2 := by
    have h := list_sum_le_sum (List.finRange 16)
      (fun j => numerical32 (x2.get j) ^ 2)
      (fun j => (v2RtuUnitSpec (unitOfFin16 j)).hi2 ^ 2 * obsAbs ^ 2) (fun j _ => by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hx2Each j).2.2 2
        rwa [mul_pow, sq_abs] at h1)
    rwa [list_sum_mul_right] at h
  have hSum4LoC : ((List.finRange 16).map fun j =>
      ((v2RtuUnitSpec (unitOfFin16 j)).mr * (v2RtuUnitSpec (unitOfFin16 j)).lo2) ^ 2).sum *
      obsAbs ^ 2 ≤ sum4 := by
    have h := list_sum_le_sum (List.finRange 16)
      (fun j => ((v2RtuUnitSpec (unitOfFin16 j)).mr *
        (v2RtuUnitSpec (unitOfFin16 j)).lo2) ^ 2 * obsAbs ^ 2)
      (fun j => numerical32 (x4.get j) ^ 2) (fun j _ => by
        have hU := (rms_unit_ok (unitOfFin16 j)).1.1.1
        have h1 := le_trans (mul_le_mul_of_nonneg_left (hx2Each j).2.1 hU.2) (hx4Each j).2.2.1
        rw [← mul_assoc] at h1
        have h2 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg hU.2 hU.1) hObsNN) h1 2
        rwa [mul_pow, sq_abs] at h2)
    rwa [list_sum_mul_right] at h
  have hMeanLo2 : 16 * (201 / 500 : ℚ) ^ 2 ≤
      ((List.finRange 16).map fun j => (v2RtuUnitSpec (unitOfFin16 j)).lo2 ^ 2).sum := by
    rw [fin16_sum_unit (fun u => (v2RtuUnitSpec u).lo2 ^ 2)]; exact rms_sums_ok.1.2
  have hMeanHi2 : ((List.finRange 16).map fun j =>
      (v2RtuUnitSpec (unitOfFin16 j)).hi2 ^ 2).sum ≤ 16 * (652 / 1000 : ℚ) := by
    rw [fin16_sum_unit (fun u => (v2RtuUnitSpec u).hi2 ^ 2)]; exact rms_sums_ok.2.1
  have hMeanLo4 : 16 * (1 / 2 : ℚ) ^ 2 ≤
      ((List.finRange 16).map fun j =>
        ((v2RtuUnitSpec (unitOfFin16 j)).mr *
          (v2RtuUnitSpec (unitOfFin16 j)).lo2) ^ 2).sum := by
    rw [fin16_sum_unit (fun u => ((v2RtuUnitSpec u).mr * (v2RtuUnitSpec u).lo2) ^ 2)]
    exact rms_sums_ok.2.2
  have hSum2LoNum : (1 / 3 : ℚ) ≤ sum2 :=
    le_trans rmsK2.1.2.2.2
      (le_trans (mul_le_mul hMeanLo2 hObsSqLo rmsK2.2.1.1.1 (le_trans rmsK2.2.1.1.2 hMeanLo2))
        hSum2Lo)
  have hSum4LoNum : (1 / 25 : ℚ) ≤ sum4 :=
    le_trans rmsK2.2.1.2.1
      (le_trans (mul_le_mul hMeanLo4 hObsSqLo rmsK2.2.1.1.1 (le_trans rmsK2.2.1.2.2 hMeanLo4))
        hSum4LoC)
  have hDen2 := rmsDenom_exact_err x2
    (fun j => ⟨(hx2Each j).1,
      le_trans (hx2Each j).2.2
        (le_trans (mul_le_mul (rms_unit_ok (unitOfFin16 j)).1.1.2.1 hObsHi hObsNN zero_le_one)
          rmsK2.2.2.1.2)⟩)
    (le_trans rmsK2.2.2.1.1 hSum2LoNum)
  have hDen4 := rmsDenom_exact_err x4
    (fun j => ⟨(hx4Each j).1,
      le_trans (hx4Each j).2.2.2
        (le_trans (mul_le_mul (rms_unit_ok (unitOfFin16 j)).1.1.2.2 hObsHi hObsNN rmsK2.2.2.2.1)
          rmsK2.2.2.2.2)⟩)
    hSum4LoNum
  set d2 := rmsDenom64 x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps
  set d4 := rmsDenom64 x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps
  have hd2Err : |(numerical64 d2 : ℝ) - Real.sqrt (t2Q : ℝ)| ≤ 1 / 50000 := hDen2.2.1
  have hd4Err : |(numerical64 d4 : ℝ) - Real.sqrt (t4Q : ℝ)| ≤ 1 / 50000 := hDen4.2.1
  have hd2Lo : (401 / 1000 : ℚ) * obsAbs ≤ numerical64 d2 :=
    q_le_of_sqrt_lo ((201 / 500 : ℚ) * obsAbs) hd2Err (mul_nonneg rmsK3.1.1.1.1 hObsNN)
      (by
        dsimp only [t2Q]
        have h1 := le_trans (mul_le_mul_of_nonneg_right hMeanLo2 (sq_nonneg obsAbs)) hSum2Lo
        have hDiv := div_le_div_of_nonneg_right h1 rmsK3.1.1.1.2
        rw [mul_assoc, mul_div_cancel_left₀ _ rmsK3.1.1.2.1, ← mul_pow] at hDiv
        exact le_trans hDiv (le_add_of_nonneg_right rmsK3.1.1.2.2))
      (by
        have hEq : (401 / 1000 : ℚ) * obsAbs + (1 / 1000) * obsAbs = (201 / 500) * obsAbs := by
          rw [← add_mul, rmsK3.1.2.2.1]
        exact le_trans (add_le_add le_rfl (le_trans rmsK3.1.2.1.1
          (mul_le_mul_of_nonneg_left hObsLo rmsK3.1.2.1.2))) (le_of_eq hEq))
  have hd2Hi : numerical64 d2 ≤ (809 / 1000 : ℚ) * obsAbs :=
    q_le_of_sqrt_hi ((101 / 125 : ℚ) * obsAbs) hd2Err (mul_nonneg rmsK3.1.2.2.2 hObsNN)
      (by
        dsimp only [t2Q]
        have h1 := le_trans hSum2Hi (mul_le_mul_of_nonneg_right hMeanHi2 (sq_nonneg obsAbs))
        have hDiv := div_le_div_of_nonneg_right h1 rmsK3.1.1.1.2
        rw [mul_assoc, mul_div_cancel_left₀ _ rmsK3.1.1.2.1] at hDiv
        rw [mul_pow]
        have hDiff : (652 / 1000 : ℚ) * obsAbs ^ 2 +
            ((101 / 125) ^ 2 - 652 / 1000) * obsAbs ^ 2 = (101 / 125) ^ 2 * obsAbs ^ 2 := by
          rw [← add_mul, add_sub_cancel]
        exact le_trans (add_le_add hDiv (le_trans rmsK3.2.1.1.1
          (mul_le_mul_of_nonneg_left hObsSqLo rmsK3.2.1.1.2))) (le_of_eq hDiff))
      (by
        have hEq : (101 / 125 : ℚ) * obsAbs + (1 / 1000) * obsAbs = (809 / 1000) * obsAbs := by
          rw [← add_mul, rmsK3.2.1.2.1]
        exact le_trans (add_le_add le_rfl (le_trans rmsK3.1.2.1.1
          (mul_le_mul_of_nonneg_left hObsLo rmsK3.1.2.1.2))) (le_of_eq hEq))
  have hd4Ratio : numerical64 d4 ≤ (21 / 10 : ℚ) * numerical64 d2 := by
    have h209NN : (0 : ℝ) ≤ ((209 / 100 : ℚ) : ℝ) := by
      simpa only [Rat.cast_zero] using q_le_to_r rmsK3.2.1.2.2
    have hSq : Real.sqrt (t4Q : ℝ) ≤ ((209 / 100 : ℚ) : ℝ) * Real.sqrt (t2Q : ℝ) := by
      rw [← Real.sqrt_sq h209NN, ← Real.sqrt_mul (sq_nonneg _)]
      apply Real.sqrt_le_sqrt
      have hQ : t4Q ≤ (209 / 100 : ℚ) ^ 2 * t2Q := by
        dsimp only [t4Q, t2Q]
        have hDiv := div_le_div_of_nonneg_right hSum4Le rmsK3.1.1.1.2
        rw [mul_div_assoc] at hDiv
        have h1 := add_le_add hDiv (le_refl (1 / 100000 : ℚ))
        have h2 : (217 / 50 : ℚ) * (sum2 / 16) + 1 / 100000 ≤
            (209 / 100 : ℚ) ^ 2 * (sum2 / 16 + 1 / 100000) := by
          rw [mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_right rmsK3.2.2.1.1
            (div_nonneg (le_trans rmsK4.1.2.1.2 hSum2LoNum) rmsK3.1.1.1.2))
            rmsK3.2.2.1.2
        exact le_trans h1 h2
      have hR := q_le_to_r hQ
      rwa [Rat.cast_mul, Rat.cast_pow] at hR
    exact Rat.cast_le (K := ℝ).mp (by
      have hd2LoR : ((1 / 20 : ℚ) : ℝ) ≤ (numerical64 d2 : ℝ) := q_le_to_r hDen2.2.2.1
      have h100NN : (0 : ℝ) ≤ ((1 / 100 : ℚ) : ℝ) := by
        simpa only [Rat.cast_zero] using q_le_to_r rmsK3.2.2.2.2
      rw [Rat.cast_mul]
      have hRt2Le :
          Real.sqrt (t2Q : ℝ) ≤ (numerical64 d2 : ℝ) + ((1 / 50000 : ℚ) : ℝ) := by
        have h := le_sub_iff_add_le.mp (abs_le.mp hd2Err).1
        rw [← q_cast_50k, neg_add_eq_sub] at h; exact sub_le_iff_le_add.mp h
      have hD4Le : (numerical64 d4 : ℝ) ≤ ((209 / 100 : ℚ) : ℝ) * (numerical64 d2 : ℝ) +
          (((209 / 100 : ℚ) * (1 / 50000) + 1 / 50000 : ℚ) : ℝ) := by
        have h0 := sub_le_iff_le_add'.mp (abs_le.mp hd4Err).2
        rw [← q_cast_50k] at h0
        have h1 := le_trans h0 (add_le_add
          (le_trans hSq (mul_le_mul_of_nonneg_left hRt2Le h209NN)) le_rfl)
        rw [mul_add, add_assoc] at h1
        simpa only [Rat.cast_add, Rat.cast_mul] using h1
      have hTailR : (((209 / 100 : ℚ) * (1 / 50000) + 1 / 50000 : ℚ) : ℝ) ≤
          ((1 / 100 : ℚ) : ℝ) * ((1 / 20 : ℚ) : ℝ) := by
        simpa only [Rat.cast_mul] using q_le_to_r rmsK3.2.2.2.1
      have hEq : ((209 / 100 : ℚ) : ℝ) * (numerical64 d2 : ℝ) +
          ((1 / 100 : ℚ) : ℝ) * (numerical64 d2 : ℝ) =
          ((21 / 10 : ℚ) : ℝ) * (numerical64 d2 : ℝ) := by
        rw [← add_mul, ← Rat.cast_add, rmsK4.1.1.1.1]
      exact le_trans hD4Le (le_trans (add_le_add le_rfl (le_trans hTailR
        (mul_le_mul_of_nonneg_left hd2LoR h100NN))) (le_of_eq hEq)))
  have hd4Lo : (499 / 1000 : ℚ) * obsAbs ≤ numerical64 d4 :=
    q_le_of_sqrt_lo ((1 / 2 : ℚ) * obsAbs) hd4Err (mul_nonneg rmsK1.2.2.1.2 hObsNN)
      (by
        dsimp only [t4Q]
        have h1 := le_trans (mul_le_mul_of_nonneg_right hMeanLo4 (sq_nonneg obsAbs)) hSum4LoC
        have hDiv := div_le_div_of_nonneg_right h1 rmsK3.1.1.1.2
        rw [mul_assoc, mul_div_cancel_left₀ _ rmsK3.1.1.2.1, ← mul_pow] at hDiv
        exact le_trans hDiv (le_add_of_nonneg_right rmsK3.1.1.2.2))
      (by
        have hEq : (499 / 1000 : ℚ) * obsAbs + (1 / 1000) * obsAbs = (1 / 2) * obsAbs := by
          rw [← add_mul, rmsK4.1.1.1.2]
        exact le_trans (add_le_add le_rfl (le_trans rmsK3.1.2.1.1
          (mul_le_mul_of_nonneg_left hObsLo rmsK3.1.2.1.2))) (le_of_eq hEq))
  have hd2SqLe : numerical64 d2 ^ 2 ≤ sum2 / 16 + 4 / 100000 := by
    have htHi : t2Q ≤ (7 / 10 : ℚ) ^ 2 := by
      dsimp only [t2Q]
      have h1 := le_trans hSum2Hi (mul_le_mul_of_nonneg_right hMeanHi2 (sq_nonneg obsAbs))
      have hDiv := div_le_div_of_nonneg_right h1 rmsK3.1.1.1.2
      rw [mul_assoc, mul_div_cancel_left₀ _ rmsK3.1.1.2.1] at hDiv
      exact le_trans (add_le_add (le_trans hDiv
        (mul_le_mul_of_nonneg_left hObsSqHi rmsK4.1.1.2.1)) le_rfl) rmsK4.1.1.2.2
    have h := q_sq_le_of_sqrt_err hd2Err (le_trans rmsK4.1.2.1.1 hDen2.2.2.1)
      (add_nonneg (div_nonneg (le_trans rmsK4.1.2.1.2 hSum2LoNum) rmsK3.1.1.1.2)
        rmsK3.1.1.2.2) htHi
    dsimp only [t2Q] at h; rw [add_assoc] at h
    exact le_trans h (add_le_add le_rfl rmsK4.1.2.2.1)
  exact ⟨hDen2.1, hDen4.1, hDen2.2.2.1, hDen4.2.2.1, hd2Lo, hd2Hi, hd4Ratio, hd4Lo,
    hSum2LoNum, hd2SqLe⟩

private theorem perceiving_rmsNorm_x2_entry (u : Fin 8) (x2j xN2j : Binary32) (d2 : Binary64)
    (obsAbs : ℚ) (hObsLo : (3749 / 10000 : ℚ) ≤ obsAbs)
    (hx2F : x2j.Finite)
    (hx2Lo : (v2RtuUnitSpec u).lo2 * obsAbs ≤ |numerical32 x2j|)
    (hx2Hi : |numerical32 x2j| ≤ (v2RtuUnitSpec u).hi2 * obsAbs)
    (hxN2j : xN2j = Conversion.narrow ((Conversion.widen x2j).div d2))
    (hd2F : d2.Finite) (hd2Ge : (1 / 20 : ℚ) ≤ numerical64 d2)
    (hd2Lo : (401 / 1000 : ℚ) * obsAbs ≤ numerical64 d2)
    (hd2Hi : numerical64 d2 ≤ (809 / 1000 : ℚ) * obsAbs) :
    let ch := v2TanhUnitChain u
    xN2j.Finite ∧ |numerical32 xN2j - numerical32 x2j / numerical64 d2| ≤ 1 / 100000 ∧
    (ch.na0 : ℚ) / 1000 ≤ |numerical32 xN2j| ∧
    |numerical32 xN2j| ≤ (ch.nbEnd : ℚ) / 1000 ∧
    |numerical32 xN2j| ≤ 239 / 100 := by
  intro ch
  have hU := rms_unit_ok u
  have hObsNN : (0 : ℚ) ≤ obsAbs := le_trans rmsK2.1.2.2.1 hObsLo
  have hd2Pos : 0 < numerical64 d2 := lt_of_lt_of_le rmsK2.1.1.1.2 hd2Ge
  have hRatHi : |numerical32 x2j / numerical64 d2| ≤ (ch.nbEnd : ℚ) / 1000 - 1 / 100000 := by
    rw [abs_div, abs_of_pos hd2Pos, div_le_iff₀ hd2Pos]
    exact le_trans hx2Hi (le_trans (mul_le_mul_of_nonneg_right hU.1.2.1.1 hObsNN)
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hd2Lo hU.2.1.1.1))
  have hRatLo : (ch.na0 : ℚ) / 1000 + 1 / 100000 ≤ |numerical32 x2j / numerical64 d2| := by
    rw [abs_div, abs_of_pos hd2Pos, le_div_iff₀ hd2Pos]
    exact le_trans (mul_le_mul_of_nonneg_left hd2Hi hU.1.2.2.2)
      (by rw [← mul_assoc]; exact le_trans (mul_le_mul_of_nonneg_right hU.1.2.2.1 hObsNN) hx2Lo)
  have hD := div_narrow_exact x2j d2 hx2F hd2F hd2Ge
    (le_trans hRatHi (le_trans (sub_le_self _ rmsK3.1.1.2.2)
      (le_trans hU.1.2.1.2 rmsK4.1.2.2.2)))
  rw [hxN2j]
  have hLoFin : (ch.na0 : ℚ) / 1000 ≤
      |numerical32 (Conversion.narrow ((Conversion.widen x2j).div d2))| := by
    have h := q_abs_ge_of_sub hD.2 hRatLo; rwa [add_sub_cancel_right] at h
  have hHiFin : |numerical32 (Conversion.narrow ((Conversion.widen x2j).div d2))| ≤
      (ch.nbEnd : ℚ) / 1000 := by
    have h := q_abs_le_of_sub hD.2 hRatHi; rwa [sub_add_cancel] at h
  exact ⟨hD.1, hD.2, hLoFin, hHiFin, le_trans hHiFin hU.1.2.1.2⟩

private theorem perceiving_rmsNorm_x4_entry (u : Fin 8) (x2j x4j xN2j xN4j : Binary32)
    (d2 d4 : Binary64) (obsAbs : ℚ) (hObsLo : (3749 / 10000 : ℚ) ≤ obsAbs)
    (hx2Lo : (v2RtuUnitSpec u).lo2 * obsAbs ≤ |numerical32 x2j|)
    (hx4F : x4j.Finite) (hProd : 0 ≤ numerical32 x2j * numerical32 x4j)
    (hx4Ge : (v2RtuUnitSpec u).mr * |numerical32 x2j| ≤ |numerical32 x4j|)
    (hx4Hi : |numerical32 x4j| ≤ (v2RtuUnitSpec u).hi4 * obsAbs)
    (hxN4j : xN4j = Conversion.narrow ((Conversion.widen x4j).div d4))
    (hd2Ge : (1 / 20 : ℚ) ≤ numerical64 d2) (hd4F : d4.Finite)
    (hd4Ge : (1 / 20 : ℚ) ≤ numerical64 d4)
    (hd2Hi : numerical64 d2 ≤ (809 / 1000 : ℚ) * obsAbs)
    (hd4Ratio : numerical64 d4 ≤ (21 / 10 : ℚ) * numerical64 d2)
    (hd4Lo : (499 / 1000 : ℚ) * obsAbs ≤ numerical64 d4)
    (hxN2Err : |numerical32 xN2j - numerical32 x2j / numerical64 d2| ≤ 1 / 100000)
    (hxN2Lo : ((v2TanhUnitChain u).na0 : ℚ) / 1000 ≤ |numerical32 xN2j|) :
    let ch := v2TanhUnitChain u
    xN4j.Finite ∧ 0 ≤ numerical32 xN2j * numerical32 xN4j ∧
    (ch.rM : ℚ) / 1000 * |numerical32 xN2j| ≤ |numerical32 xN4j| ∧
    |numerical32 xN4j| ≤ 76 / 25 := by
  intro ch
  have hU := rms_unit_ok u
  have hObsNN : (0 : ℚ) ≤ obsAbs := le_trans rmsK2.1.2.2.1 hObsLo
  have hd2Pos : 0 < numerical64 d2 := lt_of_lt_of_le rmsK2.1.1.1.2 hd2Ge
  have hd4Pos : 0 < numerical64 d4 := lt_of_lt_of_le rmsK2.1.1.1.2 hd4Ge
  let rat : ℚ := (v2RtuUnitSpec u).mr / (21 / 10)
  have hRatHi : |numerical32 x4j / numerical64 d4| ≤ 76 / 25 - 1 / 100000 := by
    rw [abs_div, abs_of_pos hd4Pos, div_le_iff₀ hd4Pos]
    exact le_trans hx4Hi (le_trans (mul_le_mul_of_nonneg_right hU.2.1.1.2 hObsNN)
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hd4Lo rmsK4.2.1.1.1))
  have hD := div_narrow_exact x4j d4 hx4F hd4F hd4Ge (le_trans hRatHi rmsK4.2.1.1.2)
  have hRatNN : 0 ≤ rat := hU.2.1.2.1
  have hRatGe : rat * |numerical32 x2j / numerical64 d2| ≤ |numerical32 x4j / numerical64 d4| := by
    rw [abs_div, abs_of_pos hd2Pos, abs_div, abs_of_pos hd4Pos, mul_div_assoc',
      div_le_div_iff₀ hd2Pos hd4Pos]
    have h2 := mul_le_mul_of_nonneg_left hd4Ratio (abs_nonneg (numerical32 x2j))
    have h3 := mul_le_mul_of_nonneg_right hx4Ge (le_of_lt hd2Pos)
    have hStep := mul_le_mul_of_nonneg_left h2 hRatNN
    have hEq : rat * (|numerical32 x2j| * ((21 / 10) * numerical64 d2)) =
        (v2RtuUnitSpec u).mr * |numerical32 x2j| * numerical64 d2 := by
      dsimp only [rat]
      rw [mul_left_comm |numerical32 x2j| (21 / 10) (numerical64 d2), ← mul_assoc,
        div_mul_cancel₀ _ rmsK4.2.2.2.1, ← mul_assoc]
    rw [hEq] at hStep
    rw [mul_assoc]
    exact le_trans hStep h3
  have hD2 : |numerical32 xN4j - numerical32 x4j / numerical64 d4| ≤ 1 / 100000 := by
    rw [hxN4j]; exact hD.2
  have hSign : 0 ≤ numerical32 xN2j * numerical32 xN4j := by
    have hProdNN : 0 ≤ (numerical32 x2j / numerical64 d2) *
        (numerical32 x4j / numerical64 d4) := by
      rw [div_mul_div_comm]
      exact div_nonneg hProd (mul_nonneg (le_of_lt hd2Pos) (le_of_lt hd4Pos))
    have hR2Lo0 : (ch.na0 : ℚ) / 1000 ≤ |numerical32 x2j / numerical64 d2| := by
      rw [abs_div, abs_of_pos hd2Pos, le_div_iff₀ hd2Pos]
      exact le_trans (mul_le_mul_of_nonneg_left hd2Hi hU.2.2.1.1)
        (by rw [← mul_assoc]; exact le_trans (mul_le_mul_of_nonneg_right hU.2.1.2.2 hObsNN) hx2Lo)
    exact q_same_sign_of_approx hProdNN (le_trans hU.2.2.1.2 hR2Lo0)
      (le_trans hU.2.2.2.1 (le_trans (mul_le_mul_of_nonneg_left hR2Lo0 hRatNN) hRatGe))
      hxN2Err hD2
  refine ⟨hxN4j ▸ hD.1, hSign, ?_, by
    have h := q_abs_le_of_sub hD2 hRatHi; rwa [sub_add_cancel] at h⟩
  have h1 := q_abs_ge_of_sub hD2 hRatGe
  have h2 : |numerical32 xN2j| - 1 / 100000 ≤ |numerical32 x2j / numerical64 d2| :=
    sub_le_iff_le_add.mpr (q_abs_le_of_sub hxN2Err (le_refl |numerical32 x2j / numerical64 d2|))
  have h3 := le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left h2 hRatNN) _) h1
  have h3Eq : rat * (|numerical32 xN2j| - 1 / 100000) - 1 / 100000 =
      rat * |numerical32 xN2j| - (rat + 1) * (1 / 100000) := by
    rw [mul_sub, sub_sub, add_mul, one_mul]
  rw [h3Eq] at h3
  have h4 := le_trans hU.2.2.2.2.1 (mul_le_mul_of_nonneg_left hxN2Lo hU.2.2.2.2.2)
  rw [sub_mul] at h4
  exact le_trans (le_sub_comm.mp h4) h3

private theorem perceiving_rmsNorm_sum_x2 (x2 xN2 : Vector Binary32 16) (d2 : Binary64)
    (hd2Ge : (1 / 20 : ℚ) ≤ numerical64 d2)
    (hSum2LoNum : (1 / 3 : ℚ) ≤
      ((List.finRange 16).map fun j => numerical32 (x2.get j) ^ 2).sum)
    (hd2SqLe : numerical64 d2 ^ 2 ≤
      ((List.finRange 16).map fun j => numerical32 (x2.get j) ^ 2).sum / 16 + 4 / 100000)
    (hxN2Each : ∀ j : Fin 16,
      |numerical32 (xN2.get j) - numerical32 (x2.get j) / numerical64 d2| ≤ 1 / 100000 ∧
      |numerical32 (xN2.get j)| ≤ 239 / 100) :
    (1578 / 100 : ℚ) ≤ ((List.finRange 16).map fun j => numerical32 (xN2.get j) ^ 2).sum := by
  have hd2Pos : 0 < numerical64 d2 := lt_of_lt_of_le rmsK2.1.1.1.2 hd2Ge
  have hSumGe := list_sum_le_sum (List.finRange 16)
    (fun j => (numerical32 (x2.get j) / numerical64 d2) ^ 2 - 1 / 10000)
    (fun j => numerical32 (xN2.get j) ^ 2) (fun j _ =>
      q_sq_ge_of_approx (hxN2Each j).1 (le_trans (hxN2Each j).2 rmsK4.2.1.2.1))
  have hSplit : ((List.finRange 16).map fun j =>
      (numerical32 (x2.get j) / numerical64 d2) ^ 2 - 1 / 10000).sum =
      ((List.finRange 16).map fun j => numerical32 (x2.get j) ^ 2).sum / numerical64 d2 ^ 2 -
        16 / 10000 := by
    have hSub : ∀ (l : List (Fin 16)),
        (l.map fun j => (numerical32 (x2.get j) / numerical64 d2) ^ 2 - 1 / 10000).sum =
        (l.map fun j => (1 / numerical64 d2 ^ 2) * numerical32 (x2.get j) ^ 2).sum +
        (l.map fun _ => -(1 / 10000 : ℚ)).sum := fun l => by
      rw [← list_sum_add]; congr 1; apply List.map_congr_left; intro j _
      rw [div_pow, sub_eq_add_neg, div_eq_mul_inv, mul_comm, ← one_div]
    rw [hSub, list_sum_mul_left, list_sum_const, List.length_finRange, one_div,
      mul_comm _ (List.sum _), ← div_eq_mul_inv, mul_neg, ← sub_eq_add_neg,
      Nat.cast_ofNat, rmsK4.2.2.2.2]
  rw [hSplit] at hSumGe
  have hRat : (1580 / 100 : ℚ) ≤
      ((List.finRange 16).map fun j => numerical32 (x2.get j) ^ 2).sum / numerical64 d2 ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hd2Pos)]
    have h1 := mul_le_mul_of_nonneg_left hd2SqLe rmsK4.2.1.2.2
    rw [mul_add, ← mul_div_assoc, ← div_mul_eq_mul_div] at h1
    have h2 := le_trans rmsK4.2.2.1.1.2 (mul_le_mul_of_nonneg_left hSum2LoNum rmsK4.2.2.1.2.1)
    have h3 := le_trans h1 (add_le_add le_rfl h2)
    rwa [← add_mul, rmsK4.2.2.1.1.1, one_mul] at h3
  exact le_trans rmsK4.2.2.1.2.2 (le_trans (sub_le_sub_right hRat _) hSumGe)

private theorem perceiving_rmsNorm_core (x2 x4 xN2 xN4 : Vector Binary32 16)
    (d2 d4 : Binary64) (obsAbs : ℚ) (hObsLo : (3749 / 10000 : ℚ) ≤ obsAbs)
    (hx2Each : ∀ j : Fin 16, (x2.get j).Finite ∧
      (v2RtuUnitSpec (unitOfFin16 j)).lo2 * obsAbs ≤ |numerical32 (x2.get j)| ∧
      |numerical32 (x2.get j)| ≤ (v2RtuUnitSpec (unitOfFin16 j)).hi2 * obsAbs)
    (hx4Each : ∀ j : Fin 16, (x4.get j).Finite ∧
      0 ≤ numerical32 (x2.get j) * numerical32 (x4.get j) ∧
      (v2RtuUnitSpec (unitOfFin16 j)).mr * |numerical32 (x2.get j)| ≤ |numerical32 (x4.get j)| ∧
      |numerical32 (x4.get j)| ≤ (v2RtuUnitSpec (unitOfFin16 j)).hi4 * obsAbs)
    (hG2 : ∀ j : Fin 16, (xN2.get j) = Conversion.narrow ((Conversion.widen (x2.get j)).div d2))
    (hG4 : ∀ j : Fin 16, (xN4.get j) = Conversion.narrow ((Conversion.widen (x4.get j)).div d4))
    (hd2F : d2.Finite) (hd4F : d4.Finite)
    (hd2Ge : (1 / 20 : ℚ) ≤ numerical64 d2) (hd4Ge : (1 / 20 : ℚ) ≤ numerical64 d4)
    (hd2Lo : (401 / 1000 : ℚ) * obsAbs ≤ numerical64 d2)
    (hd2Hi : numerical64 d2 ≤ (809 / 1000 : ℚ) * obsAbs)
    (hd4Ratio : numerical64 d4 ≤ (21 / 10 : ℚ) * numerical64 d2)
    (hd4Lo : (499 / 1000 : ℚ) * obsAbs ≤ numerical64 d4)
    (hSum2LoNum : (1 / 3 : ℚ) ≤
      ((List.finRange 16).map fun j => numerical32 (x2.get j) ^ 2).sum)
    (hd2SqLe : numerical64 d2 ^ 2 ≤
      ((List.finRange 16).map fun j => numerical32 (x2.get j) ^ 2).sum / 16 + 4 / 100000) :
    (∀ j : Fin 16,
      let ch := v2TanhUnitChain (unitOfFin16 j)
      (xN2.get j).Finite ∧
      (ch.na0 : ℚ) / 1000 ≤ |numerical32 (xN2.get j)| ∧
      |numerical32 (xN2.get j)| ≤ (ch.nbEnd : ℚ) / 1000 ∧
      |numerical32 (xN2.get j)| ≤ 239 / 100) ∧
    (∀ j : Fin 16,
      let ch := v2TanhUnitChain (unitOfFin16 j)
      (xN4.get j).Finite ∧
      0 ≤ numerical32 (xN2.get j) * numerical32 (xN4.get j) ∧
      (ch.rM : ℚ) / 1000 * |numerical32 (xN2.get j)| ≤ |numerical32 (xN4.get j)| ∧
      |numerical32 (xN4.get j)| ≤ 76 / 25) ∧
    (1578 / 100 : ℚ) ≤ ((List.finRange 16).map fun j => numerical32 (xN2.get j) ^ 2).sum := by
  have hxN2Each : ∀ j : Fin 16,
      let ch := v2TanhUnitChain (unitOfFin16 j)
      (xN2.get j).Finite ∧
      |numerical32 (xN2.get j) - numerical32 (x2.get j) / numerical64 d2| ≤ 1 / 100000 ∧
      (ch.na0 : ℚ) / 1000 ≤ |numerical32 (xN2.get j)| ∧
      |numerical32 (xN2.get j)| ≤ (ch.nbEnd : ℚ) / 1000 ∧
      |numerical32 (xN2.get j)| ≤ 239 / 100 := fun j =>
    perceiving_rmsNorm_x2_entry (unitOfFin16 j) (x2.get j) (xN2.get j) d2 obsAbs hObsLo
      (hx2Each j).1 (hx2Each j).2.1 (hx2Each j).2.2 (hG2 j) hd2F hd2Ge hd2Lo hd2Hi
  have hxN4Each : ∀ j : Fin 16,
      let ch := v2TanhUnitChain (unitOfFin16 j)
      (xN4.get j).Finite ∧
      0 ≤ numerical32 (xN2.get j) * numerical32 (xN4.get j) ∧
      (ch.rM : ℚ) / 1000 * |numerical32 (xN2.get j)| ≤ |numerical32 (xN4.get j)| ∧
      |numerical32 (xN4.get j)| ≤ 76 / 25 := fun j =>
    perceiving_rmsNorm_x4_entry (unitOfFin16 j) (x2.get j) (x4.get j) (xN2.get j) (xN4.get j)
      d2 d4 obsAbs hObsLo (hx2Each j).2.1
      (hx4Each j).1 (hx4Each j).2.1 (hx4Each j).2.2.1 (hx4Each j).2.2.2 (hG4 j)
      hd2Ge hd4F hd4Ge hd2Hi hd4Ratio hd4Lo (hxN2Each j).2.1 (hxN2Each j).2.2.1
  have hSumXN2 := perceiving_rmsNorm_sum_x2 x2 xN2 d2 hd2Ge hSum2LoNum hd2SqLe
    (fun j => ⟨(hxN2Each j).2.1, (hxN2Each j).2.2.2.2⟩)
  exact ⟨fun j => ⟨(hxN2Each j).1, (hxN2Each j).2.2.1, (hxN2Each j).2.2.2.1, (hxN2Each j).2.2.2.2⟩,
    hxN4Each, hSumXN2⟩

private theorem rmsNorm_get_eq {n : Nat} (x : Vector Binary32 n) (hPos : 0 < n)
    (eps : RmsEps32) (j : Fin n) :
    (rmsNorm x hPos eps).get j =
      Conversion.narrow ((Conversion.widen (x.get j)).div (rmsDenom64 x hPos eps)) := by
  unfold rmsNorm; exact Vector.getElem_ofFn j.isLt

theorem perceiving_rmsNorm_pair_bounds (x2 x4 : Vector Binary32 16) (obsAbs : ℚ)
    (hObsLo : (3749 / 10000 : ℚ) ≤ obsAbs) (hObsHi : obsAbs ≤ 77 / 100)
    (hx2Each : ∀ j : Fin 16, (x2.get j).Finite ∧
      (v2RtuUnitSpec (unitOfFin16 j)).lo2 * obsAbs ≤ |numerical32 (x2.get j)| ∧
      |numerical32 (x2.get j)| ≤ (v2RtuUnitSpec (unitOfFin16 j)).hi2 * obsAbs)
    (hx4Each : ∀ j : Fin 16, (x4.get j).Finite ∧
      0 ≤ numerical32 (x2.get j) * numerical32 (x4.get j) ∧
      (v2RtuUnitSpec (unitOfFin16 j)).mr * |numerical32 (x2.get j)| ≤ |numerical32 (x4.get j)| ∧
      |numerical32 (x4.get j)| ≤ (v2RtuUnitSpec (unitOfFin16 j)).hi4 * obsAbs)
    (hPairRot : ∀ u : Fin 8,
      numerical32 (x4.get ⟨u.val, Nat.lt_trans u.isLt (by decide)⟩) ^ 2 +
        numerical32 (x4.get ⟨8 + u.val, Nat.add_lt_add_left u.isLt 8⟩) ^ 2 ≤
        (v2RtuUnitSpec u).rot *
          (numerical32 (x2.get ⟨u.val, Nat.lt_trans u.isLt (by decide)⟩) ^ 2 +
            numerical32 (x2.get ⟨8 + u.val, Nat.add_lt_add_left u.isLt 8⟩) ^ 2)) :
    let xN2 := rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps
    let xN4 := rmsNorm x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps
    (∀ j : Fin 16,
      let ch := v2TanhUnitChain (unitOfFin16 j)
      (xN2.get j).Finite ∧
      (ch.na0 : ℚ) / 1000 ≤ |numerical32 (xN2.get j)| ∧
      |numerical32 (xN2.get j)| ≤ (ch.nbEnd : ℚ) / 1000 ∧
      |numerical32 (xN2.get j)| ≤ 239 / 100) ∧
    (∀ j : Fin 16,
      let ch := v2TanhUnitChain (unitOfFin16 j)
      (xN4.get j).Finite ∧
      0 ≤ numerical32 (xN2.get j) * numerical32 (xN4.get j) ∧
      (ch.rM : ℚ) / 1000 * |numerical32 (xN2.get j)| ≤ |numerical32 (xN4.get j)| ∧
      |numerical32 (xN4.get j)| ≤ 76 / 25) ∧
    (1578 / 100 : ℚ) ≤ ((List.finRange 16).map fun j => numerical32 (xN2.get j) ^ 2).sum := by
  have hDens := perceiving_rmsDenom_bounds x2 x4 obsAbs hObsLo hObsHi hx2Each hx4Each hPairRot
  exact perceiving_rmsNorm_core x2 x4
    (rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps)
    (rmsNorm x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps)
    (rmsDenom64 x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps)
    (rmsDenom64 x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps)
    obsAbs hObsLo hx2Each hx4Each
    (fun j => rmsNorm_get_eq x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps j)
    (fun j => rmsNorm_get_eq x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps j)
    hDens.1 hDens.2.1 hDens.2.2.1 hDens.2.2.2.1 hDens.2.2.2.2.1
    hDens.2.2.2.2.2.1 hDens.2.2.2.2.2.2.1 hDens.2.2.2.2.2.2.2.1
    hDens.2.2.2.2.2.2.2.2.1 hDens.2.2.2.2.2.2.2.2.2

end AcornVerif.V2.AgentV2PerceivingFrame2Rms
