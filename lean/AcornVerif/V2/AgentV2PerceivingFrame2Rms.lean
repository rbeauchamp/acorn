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

private theorem q_cast_50k : ((1 / 50000 : ℚ) : ℝ) = 1 / 50000 := by norm_num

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
  have hRtLe : Real.sqrt (t : ℝ) ≤ 7 / 10 := by
    have h1 : (t : ℝ) ≤ (7 / 10 : ℝ) ^ 2 := le_trans (q_le_to_r htHi) (by norm_num)
    have h2 := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq (by norm_num)] at h2
  have hdNNR : (0 : ℝ) ≤ (d : ℝ) := by simpa only [Rat.cast_zero] using q_le_to_r hdNN
  have htNNR : (0 : ℝ) ≤ (t : ℝ) := by simpa only [Rat.cast_zero] using q_le_to_r htNN
  have hSq := pow_le_pow_left₀ hdNNR (sub_le_iff_le_add'.mp (abs_le.mp hErr).2) 2
  have hExp : (Real.sqrt (t : ℝ) + 1 / 50000) ^ 2 =
      Real.sqrt (t : ℝ) ^ 2 + ((1 / 25000) * Real.sqrt (t : ℝ) + 1 / 2500000000) := by ring
  rw [Real.sq_sqrt htNNR] at hExp
  rw [hExp] at hSq
  exact Rat.cast_le (K := ℝ).mp (by
    rw [Rat.cast_pow, Rat.cast_add]
    have hC : ((3 / 100000 : ℚ) : ℝ) = 3 / 100000 := by norm_num
    rw [hC]
    exact le_trans hSq (add_le_add le_rfl (le_trans
      (add_le_add (mul_le_mul_of_nonneg_left hRtLe (by norm_num)) le_rfl) (by norm_num))))

private theorem q_same_sign_of_approx {x y rx ry : ℚ}
    (hProd : 0 ≤ rx * ry) (hRx : 2 / 10 ≤ |rx|) (hRy : 2 / 10 ≤ |ry|)
    (hEx : |x - rx| ≤ 1 / 100000) (hEy : |y - ry| ≤ 1 / 100000) :
    0 ≤ x * y := by
  have hE2 := abs_le.mp hEx; have hE4 := abs_le.mp hEy
  rcases le_or_gt 0 rx with hP | hN
  · rw [abs_of_nonneg hP] at hRx
    have hP4 : 0 ≤ ry := by
      by_contra hLt; push Not at hLt
      exact not_lt.mpr hProd (mul_neg_of_pos_of_neg (lt_of_lt_of_le (by norm_num) hRx) hLt)
    rw [abs_of_nonneg hP4] at hRy
    have hxNN : 0 ≤ x := by
      have h1 : rx - 1 / 100000 ≤ x := by rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp hE2.1
      exact le_trans (by norm_num) (le_trans (sub_le_sub_right hRx _) h1)
    have hyNN : 0 ≤ y := by
      have h1 : ry - 1 / 100000 ≤ y := by rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp hE4.1
      exact le_trans (by norm_num) (le_trans (sub_le_sub_right hRy _) h1)
    exact mul_nonneg hxNN hyNN
  · rw [abs_of_neg hN] at hRx
    have hN4 : ry ≤ 0 := by
      by_contra hGt; push Not at hGt
      exact not_lt.mpr hProd (mul_neg_of_neg_of_pos hN hGt)
    rw [abs_of_nonpos hN4] at hRy
    have hxNP : x ≤ 0 :=
      le_trans (sub_le_iff_le_add'.mp hE2.2)
        (le_trans (add_le_add (le_neg.mp hRx) le_rfl) (by norm_num))
    have hyNP : y ≤ 0 :=
      le_trans (sub_le_iff_le_add'.mp hE4.2)
        (le_trans (add_le_add (le_neg.mp hRy) le_rfl) (by norm_num))
    exact mul_nonneg_of_nonpos_of_nonpos hxNP hyNP

private theorem q_sq_ge_of_approx {y r : ℚ}
    (hE : |y - r| ≤ 1 / 100000) (hY : |y| ≤ 240 / 100) : r ^ 2 - 1 / 10000 ≤ y ^ 2 := by
  have hE' : |r - y| ≤ 1 / 100000 := by rwa [abs_sub_comm]
  have hR : |r| ≤ 241 / 100 := le_trans (q_abs_le_of_sub hE' hY) (by norm_num)
  have hSum : |r + y| ≤ 481 / 100 :=
    le_trans (abs_add_le r y) (le_trans (add_le_add hR hY) (by norm_num))
  have hP : |r ^ 2 - y ^ 2| ≤ 1 / 10000 := by
    rw [sq_sub_sq, abs_mul]
    exact le_trans (mul_le_mul hSum hE' (abs_nonneg _) (by norm_num)) (by norm_num)
  exact sub_le_comm.mp (abs_le.mp hP).2

private theorem roundNearestEven_b32_one :
    roundNearestEven Format.binary32 (1 : ℝ) = (1 : ℝ) := by
  have h := roundNearestEven_exact32 Binary32.one (by decide)
  have h1 : numerical32 Binary32.one = 1 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = 1; norm_num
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
  have hAdd := b64_add_zero_l _ _ b64_zero_fin hcF b64_zero_num (le_trans hcHi (by norm_num))
  set x := PortableTrig.zero64.add (tokenContribution64 word)
  obtain ⟨hyF, hyLo, hyHi, hyErr⟩ := tanhWide64_finite_bounds_and_error x hAdd.1
  set y := PortableTrig.tanhWide64 x
  have hTanhLo : (3 / 8 : ℝ) ≤ |realTanh (numerical64 x : ℝ)| := by
    rw [realTanh_abs_eq]
    have hHalf : (1 / 2 : ℝ) ≤ |(numerical64 x : ℝ)| := by
      rw [hAdd.2, ← Rat.cast_abs]
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using q_le_to_r hcLo
    exact le_trans (le_trans (by norm_num) (realTanh_ge_sub_cube (by norm_num)) :
      (3 / 8 : ℝ) ≤ realTanh (1 / 2)) (realTanh_mono hHalf)
  have hyAbsR : (3 / 8 : ℝ) - 3 / 100000000 ≤ |(numerical64 y : ℝ)| :=
    r_abs_ge_of_sub hyErr hTanhLo
  have hyBd : |numerical64 y| ≤ 1 := abs_le.mpr ⟨hyLo, hyHi⟩
  have hN := narrow_error_of_abs_le y hyF (le_trans hyBd (by norm_num))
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
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact le_trans (realTanh_mono hLe1) hT1
  have hyAbsHiR : |(numerical64 y : ℝ)| ≤ ((762 / 1000 : ℚ) : ℝ) + 3 / 100000000 :=
    r_abs_le_of_sub hyErr hTanhHi
  have hyAbsHiQ : |numerical64 y| ≤ 762 / 1000 + 3 / 100000000 := Rat.cast_le (K := ℝ).mp (by
    rw [Rat.cast_abs, Rat.cast_add]
    have h3 : ((3 / 100000000 : ℚ) : ℝ) = 3 / 100000000 := by norm_num
    rw [h3]; exact hyAbsHiR)
  have hHi := q_abs_le_of_sub hN.2 hyAbsHiQ
  have hLo := q_abs_ge_of_sub hN.2 hAbsQ
  rw [sub_sub] at hLo
  refine ⟨⟨by rw [hGetB, hProj]; exact le_trans (by decide +kernel) hLo,
      by rw [hGetB, hProj]; exact le_trans hHi (by decide +kernel)⟩,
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
    (ne_of_gt (lt_of_lt_of_le (by norm_num) hdLo))
    (by rw [numerical_widen_exact _ hv]; exact le_trans hB (by norm_num))
  have hDE := hD.2; rw [numerical_widen_exact _ hv] at hDE
  have hDB : |numerical64 ((Conversion.widen v).div den)| ≤ 6 :=
    le_trans (q_abs_le_of_sub hDE hB) (by norm_num)
  have hN := narrow_error_of_abs_le_30 _ hD.1 (le_trans hDB (by norm_num))
  refine ⟨hN.1, ?_⟩
  have hTri := abs_add_le
    (numerical32 (Conversion.narrow ((Conversion.widen v).div den)) -
      numerical64 ((Conversion.widen v).div den))
    (numerical64 ((Conversion.widen v).div den) - numerical32 v / numerical64 den)
  rw [sub_add_sub_cancel] at hTri
  exact le_trans hTri (le_trans (add_le_add hN.2 hDE) (by norm_num))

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
  have hDualLe : ((List.finRange 8).map dualCoef).sum ≤ 0 := by decide +kernel
  have hEach : ∀ u ∈ List.finRange 8, p4 u - lam * p2 u ≤ dualCoef u * obsAbs ^ 2 := by
    intro u _
    have hRot := hPairRot u
    have h1 := hx2Each ⟨u.val, Nat.lt_trans u.isLt (by decide)⟩
    have h2 := hx2Each ⟨8 + u.val, Nat.add_lt_add_left u.isLt 8⟩
    rw [unitOfFin16_lo] at h1
    rw [unitOfFin16_hi] at h2
    have hLo0 : 0 ≤ (v2RtuUnitSpec u).lo2 := by fin_cases u <;> decide +kernel
    have hP2Lo : 2 * (v2RtuUnitSpec u).lo2 ^ 2 * obsAbs ^ 2 ≤ p2 u := by
      have hs1 := pow_le_pow_left₀ (mul_nonneg hLo0 hObsNN) h1.1 2
      have hs2 := pow_le_pow_left₀ (mul_nonneg hLo0 hObsNN) h2.1 2
      rw [sq_abs, mul_pow] at hs1 hs2
      dsimp only [p2]; linarith
    have hP2Hi : p2 u ≤ 2 * (v2RtuUnitSpec u).hi2 ^ 2 * obsAbs ^ 2 := by
      have hs1 := pow_le_pow_left₀ (abs_nonneg _) h1.2 2
      have hs2 := pow_le_pow_left₀ (abs_nonneg _) h2.2 2
      rw [sq_abs, mul_pow] at hs1 hs2
      dsimp only [p2]; linarith
    have hSub : p4 u - lam * p2 u ≤ ((v2RtuUnitSpec u).rot - lam) * p2 u := by
      dsimp only [p4, p2] at hRot ⊢; linarith
    dsimp only [dualCoef]
    by_cases hC : (v2RtuUnitSpec u).rot ≤ lam
    · rw [ite_eq_left hC]
      have hNeg : (v2RtuUnitSpec u).rot - lam ≤ 0 := sub_nonpos.mpr hC
      have hM := mul_le_mul_of_nonpos_left hP2Lo hNeg
      linarith
    · rw [ite_eq_right hC]
      have hPos : 0 ≤ (v2RtuUnitSpec u).rot - lam := sub_nonneg.mpr (le_of_not_ge hC)
      have hM := mul_le_mul_of_nonneg_left hP2Hi hPos
      linarith
  have hSumDiff := list_sum_le_sum (List.finRange 8) (fun u => p4 u - lam * p2 u)
    (fun u => dualCoef u * obsAbs ^ 2) hEach
  have hLhs : ((List.finRange 8).map fun u => p4 u - lam * p2 u).sum =
      ((List.finRange 8).map p4).sum - lam * ((List.finRange 8).map p2).sum := by
    have hS : ∀ l : List (Fin 8), (l.map fun u => p4 u - lam * p2 u).sum =
        (l.map p4).sum + (l.map fun u => (-lam) * p2 u).sum := fun l => by
      rw [← list_sum_add]; congr 1; apply List.map_congr_left; intro u _; ring
    rw [hS, list_sum_mul_left]; ring
  have hRhs : ((List.finRange 8).map fun u => dualCoef u * obsAbs ^ 2).sum =
      obsAbs ^ 2 * ((List.finRange 8).map dualCoef).sum := by
    rw [← list_sum_mul_left]; congr 1; apply List.map_congr_left; intro u _; ring
  rw [hLhs, hRhs] at hSumDiff
  have hNonpos : ((List.finRange 8).map p4).sum - lam * ((List.finRange 8).map p2).sum ≤ 0 :=
    le_trans hSumDiff (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg obsAbs) hDualLe)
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
  have hObsNN : (0 : ℚ) ≤ obsAbs := le_trans (by decide +kernel) hObsLo
  have hObsSqLo : (3749 / 10000 : ℚ) ^ 2 ≤ obsAbs ^ 2 :=
    pow_le_pow_left₀ (by decide +kernel) hObsLo 2
  have hObsSqHi : obsAbs ^ 2 ≤ (77 / 100 : ℚ) ^ 2 := pow_le_pow_left₀ hObsNN hObsHi 2
  have hSum4Le : sum4 ≤ (217 / 50 : ℚ) * sum2 :=
    sum4_le_lam_sum2 x2 x4 obsAbs hObsNN (fun j => ⟨(hx2Each j).2.1, (hx2Each j).2.2⟩) hPairRot
  have hSum2Lo : ((List.finRange 16).map fun j =>
      (v2RtuUnitSpec (unitOfFin16 j)).lo2 ^ 2).sum * obsAbs ^ 2 ≤ sum2 := by
    have h := list_sum_le_sum (List.finRange 16)
      (fun j => (v2RtuUnitSpec (unitOfFin16 j)).lo2 ^ 2 * obsAbs ^ 2)
      (fun j => numerical32 (x2.get j) ^ 2) (fun j _ => by
        have hLo0 : 0 ≤ (v2RtuUnitSpec (unitOfFin16 j)).lo2 := by
          generalize unitOfFin16 j = u; fin_cases u <;> decide +kernel
        have h1 := pow_le_pow_left₀ (mul_nonneg hLo0 hObsNN) (hx2Each j).2.1 2
        rwa [mul_pow, sq_abs] at h1)
    have hEq : ((List.finRange 16).map fun j =>
        (v2RtuUnitSpec (unitOfFin16 j)).lo2 ^ 2 * obsAbs ^ 2).sum =
        ((List.finRange 16).map fun j =>
          (v2RtuUnitSpec (unitOfFin16 j)).lo2 ^ 2).sum * obsAbs ^ 2 := by
      rw [mul_comm, ← list_sum_mul_left]; congr 1; apply List.map_congr_left; intro j _; ring
    rwa [hEq] at h
  have hSum2Hi : sum2 ≤ ((List.finRange 16).map fun j =>
      (v2RtuUnitSpec (unitOfFin16 j)).hi2 ^ 2).sum * obsAbs ^ 2 := by
    have h := list_sum_le_sum (List.finRange 16)
      (fun j => numerical32 (x2.get j) ^ 2)
      (fun j => (v2RtuUnitSpec (unitOfFin16 j)).hi2 ^ 2 * obsAbs ^ 2) (fun j _ => by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hx2Each j).2.2 2
        rwa [mul_pow, sq_abs] at h1)
    have hEq : ((List.finRange 16).map fun j =>
        (v2RtuUnitSpec (unitOfFin16 j)).hi2 ^ 2 * obsAbs ^ 2).sum =
        ((List.finRange 16).map fun j =>
          (v2RtuUnitSpec (unitOfFin16 j)).hi2 ^ 2).sum * obsAbs ^ 2 := by
      rw [mul_comm, ← list_sum_mul_left]; congr 1; apply List.map_congr_left; intro j _; ring
    rwa [hEq] at h
  have hSum4LoC : ((List.finRange 16).map fun j =>
      ((v2RtuUnitSpec (unitOfFin16 j)).mr * (v2RtuUnitSpec (unitOfFin16 j)).lo2) ^ 2).sum *
      obsAbs ^ 2 ≤ sum4 := by
    have h := list_sum_le_sum (List.finRange 16)
      (fun j => ((v2RtuUnitSpec (unitOfFin16 j)).mr *
        (v2RtuUnitSpec (unitOfFin16 j)).lo2) ^ 2 * obsAbs ^ 2)
      (fun j => numerical32 (x4.get j) ^ 2) (fun j _ => by
        have hMr0 : 0 ≤ (v2RtuUnitSpec (unitOfFin16 j)).mr := by
          generalize unitOfFin16 j = u; fin_cases u <;> decide +kernel
        have hLo0 : 0 ≤ (v2RtuUnitSpec (unitOfFin16 j)).lo2 := by
          generalize unitOfFin16 j = u; fin_cases u <;> decide +kernel
        have h1 := le_trans (mul_le_mul_of_nonneg_left (hx2Each j).2.1 hMr0) (hx4Each j).2.2.1
        rw [← mul_assoc] at h1
        have h2 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg hMr0 hLo0) hObsNN) h1 2
        rwa [mul_pow, sq_abs] at h2)
    have hEq : ((List.finRange 16).map fun j =>
        ((v2RtuUnitSpec (unitOfFin16 j)).mr *
          (v2RtuUnitSpec (unitOfFin16 j)).lo2) ^ 2 * obsAbs ^ 2).sum =
        ((List.finRange 16).map fun j =>
          ((v2RtuUnitSpec (unitOfFin16 j)).mr *
            (v2RtuUnitSpec (unitOfFin16 j)).lo2) ^ 2).sum * obsAbs ^ 2 := by
      rw [mul_comm, ← list_sum_mul_left]; congr 1; apply List.map_congr_left; intro j _; ring
    rwa [hEq] at h
  have hMeanLo2 : 16 * (201 / 500 : ℚ) ^ 2 ≤
      ((List.finRange 16).map fun j => (v2RtuUnitSpec (unitOfFin16 j)).lo2 ^ 2).sum := by
    decide +kernel
  have hMeanHi2 : ((List.finRange 16).map fun j =>
      (v2RtuUnitSpec (unitOfFin16 j)).hi2 ^ 2).sum ≤ 16 * (652 / 1000 : ℚ) := by decide +kernel
  have hMeanLo4 : 16 * (1 / 2 : ℚ) ^ 2 ≤
      ((List.finRange 16).map fun j =>
        ((v2RtuUnitSpec (unitOfFin16 j)).mr *
          (v2RtuUnitSpec (unitOfFin16 j)).lo2) ^ 2).sum := by decide +kernel
  have hSum2LoNum : (1 / 3 : ℚ) ≤ sum2 :=
    le_trans (by decide +kernel)
      (le_trans (mul_le_mul hMeanLo2 hObsSqLo (by decide +kernel) (by decide +kernel)) hSum2Lo)
  have hSum4LoNum : (1 / 25 : ℚ) ≤ sum4 :=
    le_trans (by decide +kernel)
      (le_trans (mul_le_mul hMeanLo4 hObsSqLo (by decide +kernel) (by decide +kernel)) hSum4LoC)
  have hDen2 := rmsDenom_exact_err x2
    (fun j => ⟨(hx2Each j).1, by
      change |numerical32 (x2.get j)| ≤ 2
      have hHi2Le : (v2RtuUnitSpec (unitOfFin16 j)).hi2 ≤ 1 := by
        generalize unitOfFin16 j = u; fin_cases u <;> decide +kernel
      exact le_trans (hx2Each j).2.2
        (le_trans (mul_le_mul hHi2Le hObsHi hObsNN zero_le_one) (by decide +kernel))⟩)
    (le_trans (by decide +kernel) hSum2LoNum)
  have hDen4 := rmsDenom_exact_err x4
    (fun j => ⟨(hx4Each j).1, by
      change |numerical32 (x4.get j)| ≤ 2
      have hHi4Le : (v2RtuUnitSpec (unitOfFin16 j)).hi4 ≤ 2 := by
        generalize unitOfFin16 j = u; fin_cases u <;> decide +kernel
      exact le_trans (hx4Each j).2.2.2
        (le_trans (mul_le_mul hHi4Le hObsHi hObsNN (by decide +kernel)) (by decide +kernel))⟩)
    hSum4LoNum
  set d2 := rmsDenom64 x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps
  set d4 := rmsDenom64 x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps
  have hd2Err : |(numerical64 d2 : ℝ) - Real.sqrt (t2Q : ℝ)| ≤ 1 / 50000 := hDen2.2.1
  have hd4Err : |(numerical64 d4 : ℝ) - Real.sqrt (t4Q : ℝ)| ≤ 1 / 50000 := hDen4.2.1
  have hd2Lo : (401 / 1000 : ℚ) * obsAbs ≤ numerical64 d2 :=
    q_le_of_sqrt_lo ((201 / 500 : ℚ) * obsAbs) hd2Err (mul_nonneg (by decide +kernel) hObsNN)
      (by
        dsimp only [t2Q]
        have h1 := le_trans (mul_le_mul_of_nonneg_right hMeanLo2 (sq_nonneg obsAbs)) hSum2Lo
        have hDiv := div_le_div_of_nonneg_right h1 (by decide +kernel : (0 : ℚ) ≤ 16)
        rw [mul_assoc, mul_div_cancel_left₀ _ (by decide +kernel), ← mul_pow] at hDiv
        exact le_trans hDiv (le_add_of_nonneg_right (by decide +kernel)))
      (by
        have hEq : (401 / 1000 : ℚ) * obsAbs + (1 / 1000) * obsAbs = (201 / 500) * obsAbs := by
          ring
        exact le_trans (add_le_add le_rfl (le_trans (by decide +kernel)
          (mul_le_mul_of_nonneg_left hObsLo (by decide +kernel)))) (le_of_eq hEq))
  have hd2Hi : numerical64 d2 ≤ (809 / 1000 : ℚ) * obsAbs :=
    q_le_of_sqrt_hi ((101 / 125 : ℚ) * obsAbs) hd2Err (mul_nonneg (by decide +kernel) hObsNN)
      (by
        dsimp only [t2Q]
        have h1 := le_trans hSum2Hi (mul_le_mul_of_nonneg_right hMeanHi2 (sq_nonneg obsAbs))
        have hDiv := div_le_div_of_nonneg_right h1 (by decide +kernel : (0 : ℚ) ≤ 16)
        rw [mul_assoc, mul_div_cancel_left₀ _ (by decide +kernel)] at hDiv
        rw [mul_pow]
        have hDiff : (652 / 1000 : ℚ) * obsAbs ^ 2 +
            ((101 / 125) ^ 2 - 652 / 1000) * obsAbs ^ 2 = (101 / 125) ^ 2 * obsAbs ^ 2 := by ring
        exact le_trans (add_le_add hDiv (le_trans (by decide +kernel)
          (mul_le_mul_of_nonneg_left hObsSqLo (by decide +kernel)))) (le_of_eq hDiff))
      (by
        have hEq : (101 / 125 : ℚ) * obsAbs + (1 / 1000) * obsAbs = (809 / 1000) * obsAbs := by
          ring
        exact le_trans (add_le_add le_rfl (le_trans (by decide +kernel)
          (mul_le_mul_of_nonneg_left hObsLo (by decide +kernel)))) (le_of_eq hEq))
  have hd4Ratio : numerical64 d4 ≤ (21 / 10 : ℚ) * numerical64 d2 := by
    have hSq : Real.sqrt (t4Q : ℝ) ≤ (209 / 100 : ℝ) * Real.sqrt (t2Q : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 209 / 100), ← Real.sqrt_mul (by norm_num)]
      apply Real.sqrt_le_sqrt
      have hQ : t4Q ≤ (209 / 100 : ℚ) ^ 2 * t2Q := by
        dsimp only [t4Q, t2Q]
        have hDiv := div_le_div_of_nonneg_right hSum4Le (by decide +kernel : (0 : ℚ) ≤ 16)
        rw [mul_div_assoc] at hDiv
        have h1 := add_le_add hDiv (le_refl (1 / 100000 : ℚ))
        have h2 : (217 / 50 : ℚ) * (sum2 / 16) + 1 / 100000 ≤
            (209 / 100 : ℚ) ^ 2 * (sum2 / 16 + 1 / 100000) := by
          rw [mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_right (by decide +kernel)
            (div_nonneg (le_trans (by decide +kernel) hSum2LoNum) (by decide +kernel)))
            (by decide +kernel)
        exact le_trans h1 h2
      have hR := q_le_to_r hQ
      rw [Rat.cast_mul, Rat.cast_pow] at hR; exact le_trans hR (by norm_num)
    exact Rat.cast_le (K := ℝ).mp (by
      have hd2LoR : (1 / 20 : ℝ) ≤ (numerical64 d2 : ℝ) := by
        simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using q_le_to_r hDen2.2.2.1
      rw [Rat.cast_mul, show ((21 / 10 : ℚ) : ℝ) = 21 / 10 by norm_num]
      have hRt2Le : Real.sqrt (t2Q : ℝ) ≤ (numerical64 d2 : ℝ) + 1 / 50000 := by
        have h := le_sub_iff_add_le.mp (abs_le.mp hd2Err).1
        rw [neg_add_eq_sub] at h; exact sub_le_iff_le_add.mp h
      have hD4Le : (numerical64 d4 : ℝ) ≤ (209 / 100) * (numerical64 d2 : ℝ) +
          ((209 / 100) * (1 / 50000) + 1 / 50000) := by
        have h1 := le_trans (sub_le_iff_le_add'.mp (abs_le.mp hd4Err).2)
          (add_le_add (le_trans hSq (mul_le_mul_of_nonneg_left hRt2Le (by norm_num))) le_rfl)
        rw [mul_add, add_assoc] at h1; exact h1
      have hEq : (209 / 100 : ℝ) * (numerical64 d2 : ℝ) + (1 / 100) * (numerical64 d2 : ℝ) =
          (21 / 10) * (numerical64 d2 : ℝ) := by ring
      exact le_trans hD4Le (le_trans (add_le_add le_rfl (le_trans (by norm_num)
        (mul_le_mul_of_nonneg_left hd2LoR (by norm_num)))) (le_of_eq hEq)))
  have hd4Lo : (499 / 1000 : ℚ) * obsAbs ≤ numerical64 d4 :=
    q_le_of_sqrt_lo ((1 / 2 : ℚ) * obsAbs) hd4Err (mul_nonneg (by decide +kernel) hObsNN)
      (by
        dsimp only [t4Q]
        have h1 := le_trans (mul_le_mul_of_nonneg_right hMeanLo4 (sq_nonneg obsAbs)) hSum4LoC
        have hDiv := div_le_div_of_nonneg_right h1 (by decide +kernel : (0 : ℚ) ≤ 16)
        rw [mul_assoc, mul_div_cancel_left₀ _ (by decide +kernel), ← mul_pow] at hDiv
        exact le_trans hDiv (le_add_of_nonneg_right (by decide +kernel)))
      (by
        have hEq : (499 / 1000 : ℚ) * obsAbs + (1 / 1000) * obsAbs = (1 / 2) * obsAbs := by ring
        exact le_trans (add_le_add le_rfl (le_trans (by decide +kernel)
          (mul_le_mul_of_nonneg_left hObsLo (by decide +kernel)))) (le_of_eq hEq))
  have hd2SqLe : numerical64 d2 ^ 2 ≤ sum2 / 16 + 4 / 100000 := by
    have htHi : t2Q ≤ (7 / 10 : ℚ) ^ 2 := by
      dsimp only [t2Q]
      have h1 := le_trans hSum2Hi (mul_le_mul_of_nonneg_right hMeanHi2 (sq_nonneg obsAbs))
      have hDiv := div_le_div_of_nonneg_right h1 (by decide +kernel : (0 : ℚ) ≤ 16)
      rw [mul_assoc, mul_div_cancel_left₀ _ (by decide +kernel)] at hDiv
      exact le_trans (add_le_add (le_trans hDiv
        (mul_le_mul_of_nonneg_left hObsSqHi (by decide +kernel))) le_rfl) (by decide +kernel)
    have h := q_sq_le_of_sqrt_err hd2Err (le_trans (by decide +kernel) hDen2.2.2.1)
      (add_nonneg (div_nonneg (le_trans (by decide +kernel) hSum2LoNum) (by decide +kernel))
        (by decide +kernel)) htHi
    dsimp only [t2Q] at h; rw [add_assoc] at h
    exact le_trans h (add_le_add le_rfl (by decide +kernel))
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
  have hObsNN : (0 : ℚ) ≤ obsAbs := le_trans (by decide +kernel) hObsLo
  have hd2Pos : 0 < numerical64 d2 := lt_of_lt_of_le (by decide +kernel) hd2Ge
  have hRatHiC : (v2RtuUnitSpec u).hi2 ≤ (((ch.nbEnd : ℚ) / 1000 - 1 / 100000) * (401 / 1000)) := by
    dsimp only [ch]; fin_cases u <;> decide +kernel
  have hRatHi239 : (ch.nbEnd : ℚ) / 1000 ≤ 239 / 100 := by
    dsimp only [ch]; fin_cases u <;> decide +kernel
  have hRatLoC : (((ch.na0 : ℚ) / 1000 + 1 / 100000) * (809 / 1000)) ≤ (v2RtuUnitSpec u).lo2 := by
    dsimp only [ch]; fin_cases u <;> decide +kernel
  have hLoPos : (0 : ℚ) ≤ (ch.na0 : ℚ) / 1000 + 1 / 100000 := by
    dsimp only [ch]; fin_cases u <;> decide +kernel
  have hHiPos : (0 : ℚ) ≤ (ch.nbEnd : ℚ) / 1000 - 1 / 100000 := by
    dsimp only [ch]; fin_cases u <;> decide +kernel
  have hRatHi : |numerical32 x2j / numerical64 d2| ≤ (ch.nbEnd : ℚ) / 1000 - 1 / 100000 := by
    rw [abs_div, abs_of_pos hd2Pos, div_le_iff₀ hd2Pos]
    exact le_trans hx2Hi (le_trans (mul_le_mul_of_nonneg_right hRatHiC hObsNN)
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hd2Lo hHiPos))
  have hRatLo : (ch.na0 : ℚ) / 1000 + 1 / 100000 ≤ |numerical32 x2j / numerical64 d2| := by
    rw [abs_div, abs_of_pos hd2Pos, le_div_iff₀ hd2Pos]
    exact le_trans (mul_le_mul_of_nonneg_left hd2Hi hLoPos)
      (by rw [← mul_assoc]; exact le_trans (mul_le_mul_of_nonneg_right hRatLoC hObsNN) hx2Lo)
  have hD := div_narrow_exact x2j d2 hx2F hd2F hd2Ge
    (le_trans hRatHi (le_trans (sub_le_self _ (by decide +kernel))
      (le_trans hRatHi239 (by decide +kernel))))
  rw [hxN2j]
  have hLoFin : (ch.na0 : ℚ) / 1000 ≤
      |numerical32 (Conversion.narrow ((Conversion.widen x2j).div d2))| := by
    have h := q_abs_ge_of_sub hD.2 hRatLo; linarith
  have hHiFin : |numerical32 (Conversion.narrow ((Conversion.widen x2j).div d2))| ≤
      (ch.nbEnd : ℚ) / 1000 := by
    have h := q_abs_le_of_sub hD.2 hRatHi; linarith
  exact ⟨hD.1, hD.2, hLoFin, hHiFin, le_trans hHiFin hRatHi239⟩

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
  have hObsNN : (0 : ℚ) ≤ obsAbs := le_trans (by decide +kernel) hObsLo
  have hd2Pos : 0 < numerical64 d2 := lt_of_lt_of_le (by decide +kernel) hd2Ge
  have hd4Pos : 0 < numerical64 d4 := lt_of_lt_of_le (by decide +kernel) hd4Ge
  let rat : ℚ := (v2RtuUnitSpec u).mr / (21 / 10)
  have hHi4C : (v2RtuUnitSpec u).hi4 ≤ (76 / 25 - 1 / 100000) * (499 / 1000) := by
    fin_cases u <;> decide +kernel
  have hRatHi : |numerical32 x4j / numerical64 d4| ≤ 76 / 25 - 1 / 100000 := by
    rw [abs_div, abs_of_pos hd4Pos, div_le_iff₀ hd4Pos]
    exact le_trans hx4Hi (le_trans (mul_le_mul_of_nonneg_right hHi4C hObsNN)
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hd4Lo (by decide +kernel)))
  have hD := div_narrow_exact x4j d4 hx4F hd4F hd4Ge (le_trans hRatHi (by decide +kernel))
  have hRatNN : 0 ≤ rat := by dsimp only [rat]; fin_cases u <;> decide +kernel
  have hRatGe : rat * |numerical32 x2j / numerical64 d2| ≤ |numerical32 x4j / numerical64 d4| := by
    rw [abs_div, abs_of_pos hd2Pos, abs_div, abs_of_pos hd4Pos, mul_div_assoc',
      div_le_div_iff₀ hd2Pos hd4Pos]
    have h2 := mul_le_mul_of_nonneg_left hd4Ratio (abs_nonneg (numerical32 x2j))
    have h3 := mul_le_mul_of_nonneg_right hx4Ge (le_of_lt hd2Pos)
    have hStep := mul_le_mul_of_nonneg_left h2 hRatNN
    have hEq : rat * (|numerical32 x2j| * ((21 / 10) * numerical64 d2)) =
        (v2RtuUnitSpec u).mr * |numerical32 x2j| * numerical64 d2 := by
      dsimp only [rat]; ring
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
    have hR2C : (ch.na0 : ℚ) / 1000 * (809 / 1000) ≤ (v2RtuUnitSpec u).lo2 := by
      dsimp only [ch]; fin_cases u <;> decide +kernel
    have hR2Lo0 : (ch.na0 : ℚ) / 1000 ≤ |numerical32 x2j / numerical64 d2| := by
      rw [abs_div, abs_of_pos hd2Pos, le_div_iff₀ hd2Pos]
      have hNa0NN : (0 : ℚ) ≤ (ch.na0 : ℚ) / 1000 := by
        dsimp only [ch]; fin_cases u <;> decide +kernel
      exact le_trans (mul_le_mul_of_nonneg_left hd2Hi hNa0NN)
        (by rw [← mul_assoc]; exact le_trans (mul_le_mul_of_nonneg_right hR2C hObsNN) hx2Lo)
    have hR2Ge2 : (2 / 10 : ℚ) ≤ (ch.na0 : ℚ) / 1000 := by
      dsimp only [ch]; fin_cases u <;> decide +kernel
    have hR4Ge2 : (2 / 10 : ℚ) ≤ rat * ((ch.na0 : ℚ) / 1000) := by
      dsimp only [rat, ch]; fin_cases u <;> decide +kernel
    exact q_same_sign_of_approx hProdNN (le_trans hR2Ge2 hR2Lo0)
      (le_trans hR4Ge2 (le_trans (mul_le_mul_of_nonneg_left hR2Lo0 hRatNN) hRatGe))
      hxN2Err hD2
  refine ⟨hxN4j ▸ hD.1, hSign, ?_, by have h := q_abs_le_of_sub hD2 hRatHi; linarith⟩
  have h1 := q_abs_ge_of_sub hD2 hRatGe
  have h2 : |numerical32 xN2j| - 1 / 100000 ≤ |numerical32 x2j / numerical64 d2| := by
    have hA := q_abs_le_of_sub hxN2Err (le_refl |numerical32 x2j / numerical64 d2|)
    exact sub_le_iff_le_add.mpr hA
  have h3 := le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left h2 hRatNN) _) h1
  have hDiffC : (rat + 1) * (1 / 100000) ≤ (rat - (ch.rM : ℚ) / 1000) * ((ch.na0 : ℚ) / 1000) := by
    dsimp only [rat, ch]; fin_cases u <;> decide +kernel
  have hDiffNN : 0 ≤ rat - (ch.rM : ℚ) / 1000 := by
    dsimp only [rat, ch]; fin_cases u <;> decide +kernel
  have h4 := le_trans hDiffC (mul_le_mul_of_nonneg_left hxN2Lo hDiffNN)
  linarith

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
  have hd2Pos : 0 < numerical64 d2 := lt_of_lt_of_le (by decide +kernel) hd2Ge
  have hSumGe := list_sum_le_sum (List.finRange 16)
    (fun j => (numerical32 (x2.get j) / numerical64 d2) ^ 2 - 1 / 10000)
    (fun j => numerical32 (xN2.get j) ^ 2) (fun j _ =>
      q_sq_ge_of_approx (hxN2Each j).1 (le_trans (hxN2Each j).2 (by decide +kernel)))
  have hSplit : ((List.finRange 16).map fun j =>
      (numerical32 (x2.get j) / numerical64 d2) ^ 2 - 1 / 10000).sum =
      ((List.finRange 16).map fun j => numerical32 (x2.get j) ^ 2).sum / numerical64 d2 ^ 2 -
        16 / 10000 := by
    have hSub : ∀ (l : List (Fin 16)),
        (l.map fun j => (numerical32 (x2.get j) / numerical64 d2) ^ 2 - 1 / 10000).sum =
        (l.map fun j => (1 / numerical64 d2 ^ 2) * numerical32 (x2.get j) ^ 2).sum +
        (l.map fun _ => -(1 / 10000 : ℚ)).sum := fun l => by
      rw [← list_sum_add]; congr 1; apply List.map_congr_left; intro j _; ring
    rw [hSub, list_sum_mul_left, list_sum_const, List.length_finRange]; ring
  rw [hSplit] at hSumGe
  have hRat : (1580 / 100 : ℚ) ≤
      ((List.finRange 16).map fun j => numerical32 (x2.get j) ^ 2).sum / numerical64 d2 ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hd2Pos)]
    have h1 := mul_le_mul_of_nonneg_left hd2SqLe (by decide +kernel : (0 : ℚ) ≤ 1580 / 100)
    have hRe : (1580 / 100 : ℚ) *
        (((List.finRange 16).map fun j => numerical32 (x2.get j) ^ 2).sum / 16 + 4 / 100000) =
        ((List.finRange 16).map fun j => numerical32 (x2.get j) ^ 2).sum -
        ((20 / 1600) * ((List.finRange 16).map fun j => numerical32 (x2.get j) ^ 2).sum -
          632 / 1000000) := by ring
    rw [hRe] at h1
    exact le_trans h1 (sub_le_self _ (sub_nonneg.mpr (le_trans (by decide +kernel)
      (mul_le_mul_of_nonneg_left hSum2LoNum (by decide +kernel)))))
  exact le_trans (by decide +kernel) (le_trans (sub_le_sub_right hRat _) hSumGe)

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
