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
    ((3 / 8 : ℚ) - 1 / 10000 ≤ |numerical32 (obs32.get b)| ∧
      |numerical32 (obs32.get b)| ≤ 1) ∧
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
    change (narrowTanh64
      (((Vector.replicate cfg.tokenBuckets PortableTrig.zero64).set bt.val
        (PortableTrig.zero64.add (tokenContribution64 word)) bt.isLt)[bt.val]'bt.isLt)).value = _
    rw [Vector.getElem_set_self bt.isLt]
  obtain ⟨hcF, hcLo, hcHi⟩ := tokenContribution64_bounds word
  have hAdd := b64_add_zero_l _ _ b64_zero_fin hcF b64_zero_num (le_trans hcHi (by norm_num))
  set x := PortableTrig.zero64.add (tokenContribution64 word)
  obtain ⟨hyF, hyLo, hyHi, hyErr⟩ := tanhWide64_finite_bounds_and_error x hAdd.1
  set y := PortableTrig.tanhWide64 x
  have hTanhLo : (3 / 8 : ℝ) ≤ |realTanh (numerical64 x : ℝ)| := by
    rw [realTanh_abs_eq]
    have hHalf : (1 / 2 : ℝ) ≤ |(numerical64 x : ℝ)| := by
      rw [hAdd.2]
      have hR := q_le_to_r hcLo; rw [Rat.cast_abs] at hR; push_cast at hR; exact hR
    exact le_trans (realTanh_val_ge (by norm_num) (by norm_num) (by norm_num) :
      (3 / 8 : ℝ) ≤ realTanh (1 / 2)) (realTanh_mono hHalf)
  have hyAbsR : (3 / 8 : ℝ) - 3 / 100000000 ≤ |(numerical64 y : ℝ)| :=
    r_abs_ge_of_sub hyErr hTanhLo
  have hyBd : |numerical64 y| ≤ 1 := abs_le.mpr ⟨hyLo, hyHi⟩
  have hN := narrow_error_of_abs_le y hyF (le_trans hyBd (by norm_num))
  have hNR := narrow_roundNearestEven y hyF hN.1
  have hNLo : (-1 : ℚ) ≤ numerical32 (Conversion.narrow y) := Rat.cast_le (K := ℝ).mp (by
    rw [hNR, Rat.cast_neg, Rat.cast_one, ← roundNearestEven_binary32_negOne]
    have hR := q_le_to_r hyLo; push_cast at hR
    exact roundNearestEven_mono Format.binary32 hR)
  have hNHi : numerical32 (Conversion.narrow y) ≤ 1 := Rat.cast_le (K := ℝ).mp (by
    rw [hNR, Rat.cast_one, ← roundNearestEven_b32_one]
    have hR := q_le_to_r hyHi; push_cast at hR
    exact roundNearestEven_mono Format.binary32 hR)
  have hCont := unitSigned_contains_of_bounds (Conversion.narrow y) hN.1 hNLo hNHi
  have hProj : (narrowTanh64 x).value = Conversion.narrow y :=
    unitSigned.saturate_identity _ hCont
  have hAbsQ : (3 / 8 : ℚ) - 3 / 100000000 ≤ |numerical64 y| := Rat.cast_le (K := ℝ).mp (by
    rw [Rat.cast_abs]; push_cast; exact hyAbsR)
  have hLo := q_abs_ge_of_sub hN.2 hAbsQ
  refine ⟨⟨by rw [hGetB, hProj]; linarith only [hLo],
      by rw [hGetB, hProj]; exact abs_le.mpr ⟨hNLo, hNHi⟩⟩,
    by rw [hGetB, hProj]; exact hN.1, fun j hNe => ?_⟩
  unfold unitScalarVecToBinary32; rw [vec_get_ofFn]
  by_cases hT : j.val < cfg.tokenBuckets
  · have h1 := encodeObs_get_token cfg obs ⟨j.val, hT⟩
    have hIdx : (⟨j.val, by unfold AgentConfig.obsDim; omega⟩ : Fin cfg.obsDim) = j := rfl
    rw [hIdx, hTokAcc] at h1
    have hNeVal : j.val ≠ bt.val := fun h => hNe (Fin.ext h)
    have hGet : ((Vector.replicate cfg.tokenBuckets PortableTrig.zero64).set bt.val
        (PortableTrig.zero64.add (tokenContribution64 word)) bt.isLt).get ⟨j.val, hT⟩ =
        PortableTrig.zero64 := by
      change ((Vector.replicate cfg.tokenBuckets PortableTrig.zero64).set bt.val _ bt.isLt)[
        j.val]'hT = _
      rw [Vector.getElem_set_ne bt.isLt hT (Ne.symm hNeVal), Vector.getElem_replicate hT]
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
    (by linarith only [hdLo]) (by rw [numerical_widen_exact _ hv]; linarith only [hB])
  have hDE := hD.2; rw [numerical_widen_exact _ hv] at hDE
  have hDB : |numerical64 ((Conversion.widen v).div den)| ≤ 6 := by
    have h1 := q_abs_le_of_sub hDE hB; linarith only [h1]
  have hN := narrow_error_of_abs_le_30 _ hD.1 (by linarith only [hDB])
  refine ⟨hN.1, ?_⟩
  have hTri := abs_add_le
    (numerical32 (Conversion.narrow ((Conversion.widen v).div den)) -
      numerical64 ((Conversion.widen v).div den))
    (numerical64 ((Conversion.widen v).div den) - numerical32 v / numerical64 den)
  rw [sub_add_sub_cancel] at hTri
  linarith only [hTri, hN.2, hDE]

private theorem perceiving_rmsDenom_bounds (x2 x4 : Vector Binary32 16) (cAbs : ℚ)
    (hcLo : (110 / 1000 : ℚ) ≤ cAbs) (hcHi : cAbs ≤ 321 / 1000)
    (hx2Each : ∀ j : Fin 16, (x2.get j).Finite ∧
      (480 / 1000 : ℚ) * cAbs ≤ |numerical32 (x2.get j)| ∧
      |numerical32 (x2.get j)| ≤ (1001 / 1000 : ℚ) * cAbs)
    (hx4Each : ∀ j : Fin 16, (x4.get j).Finite ∧
      0 ≤ numerical32 (x2.get j) * numerical32 (x4.get j) ∧
      (184 / 100 : ℚ) * |numerical32 (x2.get j)| ≤ |numerical32 (x4.get j)| ∧
      |numerical32 (x4.get j)| ≤ (33 / 10 : ℚ) * cAbs)
    (hSum4Le : ((List.finRange 16).map fun j => numerical32 (x4.get j) ^ 2).sum ≤
      (905 / 100 : ℚ) * ((List.finRange 16).map fun j => numerical32 (x2.get j) ^ 2).sum) :
    let d2 := rmsDenom64 x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps
    let d4 := rmsDenom64 x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps
    let sum2 := ((List.finRange 16).map fun j => numerical32 (x2.get j) ^ 2).sum
    d2.Finite ∧ d4.Finite ∧ (1 / 20 : ℚ) ≤ numerical64 d2 ∧
    (1 / 20 : ℚ) ≤ numerical64 d4 ∧
    (479 / 1000 : ℚ) * cAbs ≤ numerical64 d2 ∧
    numerical64 d2 ≤ (1005 / 1000 : ℚ) * cAbs ∧
    numerical64 d4 ≤ (302 / 100 : ℚ) * numerical64 d2 ∧
    (88 / 100 : ℚ) * cAbs ≤ numerical64 d4 ∧
    (1 / 25 : ℚ) ≤ sum2 ∧ numerical64 d2 ^ 2 ≤ sum2 / 16 + 3 / 100000 := by
  set sum2 : ℚ := ((List.finRange 16).map fun j => numerical32 (x2.get j) ^ 2).sum
  set sum4 : ℚ := ((List.finRange 16).map fun j => numerical32 (x4.get j) ^ 2).sum
  set t2Q : ℚ := sum2 / 16 + 1 / 100000
  set t4Q : ℚ := sum4 / 16 + 1 / 100000
  have hSum2Lo : 16 * ((480 / 1000 : ℚ) * cAbs) ^ 2 ≤ sum2 := by
    have h := list_sum_le_sum (List.finRange 16) (fun _ => ((480 / 1000 : ℚ) * cAbs) ^ 2)
      (fun j => numerical32 (x2.get j) ^ 2) (fun j _ => by
        have h1 := pow_le_pow_left₀ (by linarith only [hcLo]) (hx2Each j).2.1 2
        rwa [sq_abs] at h1)
    rw [list_sum_const, List.length_finRange] at h; exact h
  have hSum2Hi : sum2 ≤ 16 * ((1001 / 1000 : ℚ) * cAbs) ^ 2 := by
    have h := list_sum_le_sum (List.finRange 16) (fun j => numerical32 (x2.get j) ^ 2)
      (fun _ => ((1001 / 1000 : ℚ) * cAbs) ^ 2) (fun j _ => by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hx2Each j).2.2 2
        rwa [sq_abs] at h1)
    rw [list_sum_const, List.length_finRange] at h; exact h
  have hSum2LoNum : (1 / 25 : ℚ) ≤ sum2 := by nlinarith only [hSum2Lo, hcLo]
  have hSum4LoNum : (1 / 25 : ℚ) ≤ sum4 := by
    have h := list_sum_le_sum (List.finRange 16)
      (fun j => (184 / 100 : ℚ) ^ 2 * numerical32 (x2.get j) ^ 2)
      (fun j => numerical32 (x4.get j) ^ 2) (fun j _ => by
        have h1 := pow_le_pow_left₀ (mul_nonneg (by norm_num) (abs_nonneg _))
          (hx4Each j).2.2.1 2
        rwa [mul_pow, sq_abs, sq_abs] at h1)
    rw [list_sum_mul_left] at h; linarith only [h, hSum2LoNum]
  have hDen2 := rmsDenom_exact_err x2
    (fun j => ⟨(hx2Each j).1, by change |numerical32 (x2.get j)| ≤ 2
                                 linarith only [(hx2Each j).2.2, hcHi]⟩) hSum2LoNum
  have hDen4 := rmsDenom_exact_err x4
    (fun j => ⟨(hx4Each j).1, by change |numerical32 (x4.get j)| ≤ 2
                                 linarith only [(hx4Each j).2.2.2, hcHi]⟩) hSum4LoNum
  set d2 := rmsDenom64 x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps
  set d4 := rmsDenom64 x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps
  have hd2Err : |(numerical64 d2 : ℝ) - Real.sqrt (t2Q : ℝ)| ≤ 1 / 50000 := hDen2.2.1
  have hd4Err : |(numerical64 d4 : ℝ) - Real.sqrt (t4Q : ℝ)| ≤ 1 / 50000 := hDen4.2.1
  have hcR : (110 / 1000 : ℝ) ≤ (cAbs : ℝ) := by
    have h := q_le_to_r hcLo; push_cast at h; exact h
  have hd2Lo : (479 / 1000 : ℚ) * cAbs ≤ numerical64 d2 := by
    have hSq : (((480 / 1000 : ℚ) * cAbs : ℚ) : ℝ) ≤ Real.sqrt (t2Q : ℝ) := by
      have h1 : (((480 / 1000 : ℚ) * cAbs : ℚ) : ℝ) ^ 2 ≤ (t2Q : ℝ) := by
        have hQ : ((480 / 1000 : ℚ) * cAbs) ^ 2 ≤ t2Q := by
          dsimp only [t2Q]; linarith only [hSum2Lo]
        simpa only [Rat.cast_pow] using q_le_to_r hQ
      have h2 := Real.sqrt_le_sqrt h1
      have hNN : (0 : ℝ) ≤ (((480 / 1000 : ℚ) * cAbs : ℚ) : ℝ) := by
        push_cast; linarith only [hcR]
      rwa [Real.sqrt_sq hNN] at h2
    exact Rat.cast_le (K := ℝ).mp (by
      push_cast at hSq ⊢; linarith only [(abs_le.mp hd2Err).1, hSq, hcR])
  have hd2Hi : numerical64 d2 ≤ (1005 / 1000 : ℚ) * cAbs := by
    have hSq : Real.sqrt (t2Q : ℝ) ≤ (((1004 / 1000 : ℚ) * cAbs : ℚ) : ℝ) := by
      have h1 : (t2Q : ℝ) ≤ (((1004 / 1000 : ℚ) * cAbs : ℚ) : ℝ) ^ 2 := by
        have hQ : t2Q ≤ ((1004 / 1000 : ℚ) * cAbs) ^ 2 := by
          dsimp only [t2Q]; nlinarith only [hSum2Hi, hcLo]
        simpa only [Rat.cast_pow] using q_le_to_r hQ
      have h2 := Real.sqrt_le_sqrt h1
      have hNN : (0 : ℝ) ≤ (((1004 / 1000 : ℚ) * cAbs : ℚ) : ℝ) := by
        push_cast; linarith only [hcR]
      rwa [Real.sqrt_sq hNN] at h2
    exact Rat.cast_le (K := ℝ).mp (by
      push_cast at hSq ⊢; linarith only [(abs_le.mp hd2Err).2, hSq, hcR])
  have hd4Ratio : numerical64 d4 ≤ (302 / 100 : ℚ) * numerical64 d2 := by
    have hSq : Real.sqrt (t4Q : ℝ) ≤ (301 / 100 : ℝ) * Real.sqrt (t2Q : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 301 / 100), ← Real.sqrt_mul (by norm_num)]
      apply Real.sqrt_le_sqrt
      have hQ : t4Q ≤ (301 / 100 : ℚ) ^ 2 * t2Q := by
        dsimp only [t4Q, t2Q]; nlinarith only [hSum4Le, hSum2LoNum]
      have hR := q_le_to_r hQ
      rw [Rat.cast_mul, Rat.cast_pow] at hR; exact le_trans hR (by norm_num)
    exact Rat.cast_le (K := ℝ).mp (by
      have hd2LoR : (1 / 20 : ℝ) ≤ (numerical64 d2 : ℝ) := by
        have h := q_le_to_r hDen2.2.2.1; push_cast at h; exact h
      push_cast; linarith only [(abs_le.mp hd4Err).2, (abs_le.mp hd2Err).1, hSq, hd2LoR])
  have hd4Lo : (88 / 100 : ℚ) * cAbs ≤ numerical64 d4 := by
    have hSum4LoC : 16 * ((184 / 100 : ℚ) * ((480 / 1000 : ℚ) * cAbs)) ^ 2 ≤ sum4 := by
      have h := list_sum_le_sum (List.finRange 16)
        (fun _ => ((184 / 100 : ℚ) * ((480 / 1000 : ℚ) * cAbs)) ^ 2)
        (fun j => numerical32 (x4.get j) ^ 2) (fun j _ => by
          have h1 := le_trans (mul_le_mul_of_nonneg_left (hx2Each j).2.1 (by norm_num))
            (hx4Each j).2.2.1
          have h2 := pow_le_pow_left₀ (by linarith only [hcLo]) h1 2
          rwa [sq_abs] at h2)
      rw [list_sum_const, List.length_finRange] at h; exact h
    have hSq : (((883 / 1000 : ℚ) * cAbs : ℚ) : ℝ) ≤ Real.sqrt (t4Q : ℝ) := by
      have h1 : (((883 / 1000 : ℚ) * cAbs : ℚ) : ℝ) ^ 2 ≤ (t4Q : ℝ) := by
        have hQ : ((883 / 1000 : ℚ) * cAbs) ^ 2 ≤ t4Q := by
          dsimp only [t4Q]; nlinarith only [hSum4LoC, hcLo]
        simpa only [Rat.cast_pow] using q_le_to_r hQ
      have h2 := Real.sqrt_le_sqrt h1
      have hNN : (0 : ℝ) ≤ (((883 / 1000 : ℚ) * cAbs : ℚ) : ℝ) := by
        push_cast; linarith only [hcR]
      rwa [Real.sqrt_sq hNN] at h2
    exact Rat.cast_le (K := ℝ).mp (by
      push_cast at hSq ⊢; linarith only [(abs_le.mp hd4Err).1, hSq, hcR])
  have hd2SqLe : numerical64 d2 ^ 2 ≤ sum2 / 16 + 3 / 100000 := Rat.cast_le (K := ℝ).mp (by
    have hErr := (abs_le.mp hd2Err).2
    have hRtLe : Real.sqrt (t2Q : ℝ) ≤ 4 / 10 := by
      have h1 : (t2Q : ℝ) ≤ (4 / 10 : ℝ) ^ 2 := by
        have hQ : t2Q ≤ (4 / 10 : ℚ) ^ 2 := by
          dsimp only [t2Q]; nlinarith only [hSum2Hi, hcHi, hcLo]
        exact le_trans (q_le_to_r hQ) (by norm_num)
      have h2 := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq (by norm_num)] at h2
    have hd2NN : (0 : ℝ) ≤ (numerical64 d2 : ℝ) := by
      have hQ : (0 : ℚ) ≤ numerical64 d2 := by linarith only [hDen2.2.2.1]
      have h := q_le_to_r hQ; push_cast at h; exact h
    have hSq := pow_le_pow_left₀ hd2NN
      (by linarith only [hErr] : (numerical64 d2 : ℝ) ≤ Real.sqrt (t2Q : ℝ) + 1 / 50000) 2
    have hNonneg : (0 : ℝ) ≤ (t2Q : ℝ) := by
      have hQ : (0 : ℚ) ≤ t2Q := by dsimp only [t2Q]; linarith only [hSum2LoNum]
      have hR := q_le_to_r hQ; push_cast at hR; exact hR
    have hSqRt := Real.sq_sqrt hNonneg
    have hT2Eq : (t2Q : ℝ) = (sum2 : ℝ) / 16 + 1 / 100000 := by
      dsimp only [t2Q]; push_cast; ring
    have hExp : (Real.sqrt (t2Q : ℝ) + 1 / 50000) ^ 2 =
        Real.sqrt (t2Q : ℝ) ^ 2 + (1 / 25000) * Real.sqrt (t2Q : ℝ) + 1 / 2500000000 := by ring
    rw [hSqRt] at hExp; push_cast at hSq ⊢
    linarith only [hSq, hExp, hT2Eq, hRtLe])
  exact ⟨hDen2.1, hDen4.1, hDen2.2.2.1, hDen4.2.2.1, hd2Lo, hd2Hi, hd4Ratio, hd4Lo,
    hSum2LoNum, hd2SqLe⟩

private theorem perceiving_rmsNorm_x2_entry (x2j xN2j : Binary32) (d2 : Binary64)
    (cAbs : ℚ) (hcLo : (110 / 1000 : ℚ) ≤ cAbs)
    (hx2F : x2j.Finite) (hx2Lo : (480 / 1000 : ℚ) * cAbs ≤ |numerical32 x2j|)
    (hx2Hi : |numerical32 x2j| ≤ (1001 / 1000 : ℚ) * cAbs)
    (hxN2j : xN2j = Conversion.narrow ((Conversion.widen x2j).div d2))
    (hd2F : d2.Finite) (hd2Ge : (1 / 20 : ℚ) ≤ numerical64 d2)
    (hd2Lo : (479 / 1000 : ℚ) * cAbs ≤ numerical64 d2)
    (hd2Hi : numerical64 d2 ≤ (1005 / 1000 : ℚ) * cAbs) :
    xN2j.Finite ∧ |numerical32 xN2j - numerical32 x2j / numerical64 d2| ≤ 1 / 100000 ∧
    (475 / 1000 : ℚ) ≤ |numerical32 xN2j| ∧ |numerical32 xN2j| ≤ 210 / 100 := by
  have hd2Pos : 0 < numerical64 d2 := lt_of_lt_of_le (by norm_num) hd2Ge
  have hRatHi : |numerical32 x2j / numerical64 d2| ≤ 209 / 100 := by
    rw [abs_div, abs_of_pos hd2Pos, div_le_iff₀ hd2Pos]
    linarith only [hx2Hi, hd2Lo, hcLo]
  have hRatLo : (477 / 1000 : ℚ) ≤ |numerical32 x2j / numerical64 d2| := by
    rw [abs_div, abs_of_pos hd2Pos, le_div_iff₀ hd2Pos]
    linarith only [hx2Lo, hd2Hi, hcLo]
  have hD := div_narrow_exact x2j d2 hx2F hd2F hd2Ge (by linarith only [hRatHi])
  rw [hxN2j]
  exact ⟨hD.1, hD.2, le_trans (by norm_num) (q_abs_ge_of_sub hD.2 hRatLo),
    le_trans (q_abs_le_of_sub hD.2 hRatHi) (by norm_num)⟩

private theorem perceiving_rmsNorm_x4_entry (x2j x4j xN2j xN4j : Binary32) (d2 d4 : Binary64)
    (cAbs : ℚ) (hcLo : (110 / 1000 : ℚ) ≤ cAbs)
    (hx2Lo : (480 / 1000 : ℚ) * cAbs ≤ |numerical32 x2j|)
    (hx4F : x4j.Finite) (hProd : 0 ≤ numerical32 x2j * numerical32 x4j)
    (hx4Ge : (184 / 100 : ℚ) * |numerical32 x2j| ≤ |numerical32 x4j|)
    (hx4Hi : |numerical32 x4j| ≤ (33 / 10 : ℚ) * cAbs)
    (hxN4j : xN4j = Conversion.narrow ((Conversion.widen x4j).div d4))
    (hd2Ge : (1 / 20 : ℚ) ≤ numerical64 d2) (hd4F : d4.Finite)
    (hd4Ge : (1 / 20 : ℚ) ≤ numerical64 d4)
    (hd2Hi : numerical64 d2 ≤ (1005 / 1000 : ℚ) * cAbs)
    (hd4Ratio : numerical64 d4 ≤ (302 / 100 : ℚ) * numerical64 d2)
    (hd4Lo : (88 / 100 : ℚ) * cAbs ≤ numerical64 d4)
    (hxN2Err : |numerical32 xN2j - numerical32 x2j / numerical64 d2| ≤ 1 / 100000)
    (hxN2Lo : (475 / 1000 : ℚ) ≤ |numerical32 xN2j|) :
    xN4j.Finite ∧ 0 ≤ numerical32 xN2j * numerical32 xN4j ∧
    (60 / 100 : ℚ) * |numerical32 xN2j| ≤ |numerical32 xN4j| ∧
    |numerical32 xN4j| ≤ 380 / 100 := by
  have hd2Pos : 0 < numerical64 d2 := lt_of_lt_of_le (by norm_num) hd2Ge
  have hd4Pos : 0 < numerical64 d4 := lt_of_lt_of_le (by norm_num) hd4Ge
  have hRatHi : |numerical32 x4j / numerical64 d4| ≤ 376 / 100 := by
    rw [abs_div, abs_of_pos hd4Pos, div_le_iff₀ hd4Pos]
    nlinarith only [hx4Hi, hd4Lo, hcLo]
  have hD := div_narrow_exact x4j d4 hx4F hd4F hd4Ge (by linarith only [hRatHi])
  have hRatGe : (608 / 1000 : ℚ) * |numerical32 x2j / numerical64 d2| ≤
      |numerical32 x4j / numerical64 d4| := by
    rw [abs_div, abs_of_pos hd2Pos, abs_div, abs_of_pos hd4Pos, mul_div_assoc',
      div_le_div_iff₀ hd2Pos hd4Pos]
    have h2 := mul_le_mul_of_nonneg_left hd4Ratio (abs_nonneg (numerical32 x2j))
    have h3 := mul_le_mul_of_nonneg_right hx4Ge (le_of_lt hd2Pos)
    nlinarith only [h2, h3, hd2Pos, abs_nonneg (numerical32 x2j)]
  have hD2 : |numerical32 xN4j - numerical32 x4j / numerical64 d4| ≤ 1 / 100000 := by
    rw [hxN4j]; exact hD.2
  have hSign : 0 ≤ numerical32 xN2j * numerical32 xN4j := by
    have hProdNN : 0 ≤ (numerical32 x2j / numerical64 d2) *
        (numerical32 x4j / numerical64 d4) := by
      rw [div_mul_div_comm]
      exact div_nonneg hProd (mul_nonneg (le_of_lt hd2Pos) (le_of_lt hd4Pos))
    have hR2Lo : (477 / 1000 : ℚ) ≤ |numerical32 x2j / numerical64 d2| := by
      rw [abs_div, abs_of_pos hd2Pos, le_div_iff₀ hd2Pos]
      nlinarith only [hx2Lo, hd2Hi, hcLo]
    have hR4Lo : (2 / 10 : ℚ) ≤ |numerical32 x4j / numerical64 d4| := by
      linarith only [hRatGe, hR2Lo]
    have hE2 := abs_le.mp hxN2Err
    have hE4 := abs_le.mp hD2
    rcases le_or_gt 0 (numerical32 x2j / numerical64 d2) with hP | hN
    · rw [abs_of_nonneg hP] at hR2Lo
      have hP4 : 0 ≤ numerical32 x4j / numerical64 d4 := by
        by_contra hLt; push Not at hLt
        have hNeg : (numerical32 x2j / numerical64 d2) * (numerical32 x4j / numerical64 d4) < 0 :=
          mul_neg_of_pos_of_neg (by linarith only [hR2Lo]) hLt
        linarith only [hProdNN, hNeg]
      rw [abs_of_nonneg hP4] at hR4Lo
      exact mul_nonneg (by linarith only [hE2.1, hR2Lo]) (by linarith only [hE4.1, hR4Lo])
    · rw [abs_of_neg hN] at hR2Lo
      have hN4 : numerical32 x4j / numerical64 d4 ≤ 0 := by
        by_contra hGt; push Not at hGt
        have hNeg : (numerical32 x2j / numerical64 d2) * (numerical32 x4j / numerical64 d4) < 0 :=
          mul_neg_of_neg_of_pos hN hGt
        linarith only [hProdNN, hNeg]
      rw [abs_of_nonpos hN4] at hR4Lo
      exact mul_nonneg_of_nonpos_of_nonpos
        (by linarith only [hE2.2, hR2Lo]) (by linarith only [hE4.2, hR4Lo])
  refine ⟨hxN4j ▸ hD.1, hSign, ?_, le_trans (q_abs_le_of_sub hD2 hRatHi) (by norm_num)⟩
  have h1 := q_abs_ge_of_sub hD2 hRatGe
  have h2 := q_abs_le_of_sub hxN2Err (le_refl |numerical32 x2j / numerical64 d2|)
  linarith only [h1, h2, hxN2Lo]

private theorem perceiving_rmsNorm_sum_x2 (x2 xN2 : Vector Binary32 16) (d2 : Binary64)
    (hd2Ge : (1 / 20 : ℚ) ≤ numerical64 d2)
    (hSum2LoNum : (1 / 25 : ℚ) ≤
      ((List.finRange 16).map fun j => numerical32 (x2.get j) ^ 2).sum)
    (hd2SqLe : numerical64 d2 ^ 2 ≤
      ((List.finRange 16).map fun j => numerical32 (x2.get j) ^ 2).sum / 16 + 3 / 100000)
    (hxN2Each : ∀ j : Fin 16,
      |numerical32 (xN2.get j) - numerical32 (x2.get j) / numerical64 d2| ≤ 1 / 100000 ∧
      |numerical32 (xN2.get j)| ≤ 210 / 100) :
    (1578 / 100 : ℚ) ≤ ((List.finRange 16).map fun j => numerical32 (xN2.get j) ^ 2).sum := by
  have hd2Pos : 0 < numerical64 d2 := lt_of_lt_of_le (by norm_num) hd2Ge
  have hEachSq : ∀ j : Fin 16,
      (numerical32 (x2.get j) / numerical64 d2) ^ 2 - 1 / 10000 ≤
        numerical32 (xN2.get j) ^ 2 := fun j => by
    have hE := abs_le.mp (hxN2Each j).1
    have hB2 := abs_le.mp (hxN2Each j).2
    nlinarith only [hE.1, hE.2, hB2.1, hB2.2]
  have hSumGe := list_sum_le_sum (List.finRange 16)
    (fun j => (numerical32 (x2.get j) / numerical64 d2) ^ 2 - 1 / 10000)
    (fun j => numerical32 (xN2.get j) ^ 2) (fun j _ => hEachSq j)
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
    linarith only [hd2SqLe, hSum2LoNum]
  linarith only [hSumGe, hRat]

private theorem perceiving_rmsNorm_core (x2 x4 xN2 xN4 : Vector Binary32 16)
    (d2 d4 : Binary64) (cAbs : ℚ) (hcLo : (110 / 1000 : ℚ) ≤ cAbs)
    (hx2Each : ∀ j : Fin 16, (x2.get j).Finite ∧
      (480 / 1000 : ℚ) * cAbs ≤ |numerical32 (x2.get j)| ∧
      |numerical32 (x2.get j)| ≤ (1001 / 1000 : ℚ) * cAbs)
    (hx4Each : ∀ j : Fin 16, (x4.get j).Finite ∧
      0 ≤ numerical32 (x2.get j) * numerical32 (x4.get j) ∧
      (184 / 100 : ℚ) * |numerical32 (x2.get j)| ≤ |numerical32 (x4.get j)| ∧
      |numerical32 (x4.get j)| ≤ (33 / 10 : ℚ) * cAbs)
    (hG2 : ∀ j : Fin 16, (xN2.get j) = Conversion.narrow ((Conversion.widen (x2.get j)).div d2))
    (hG4 : ∀ j : Fin 16, (xN4.get j) = Conversion.narrow ((Conversion.widen (x4.get j)).div d4))
    (hd2F : d2.Finite) (hd4F : d4.Finite)
    (hd2Ge : (1 / 20 : ℚ) ≤ numerical64 d2) (hd4Ge : (1 / 20 : ℚ) ≤ numerical64 d4)
    (hd2Lo : (479 / 1000 : ℚ) * cAbs ≤ numerical64 d2)
    (hd2Hi : numerical64 d2 ≤ (1005 / 1000 : ℚ) * cAbs)
    (hd4Ratio : numerical64 d4 ≤ (302 / 100 : ℚ) * numerical64 d2)
    (hd4Lo : (88 / 100 : ℚ) * cAbs ≤ numerical64 d4)
    (hSum2LoNum : (1 / 25 : ℚ) ≤
      ((List.finRange 16).map fun j => numerical32 (x2.get j) ^ 2).sum)
    (hd2SqLe : numerical64 d2 ^ 2 ≤
      ((List.finRange 16).map fun j => numerical32 (x2.get j) ^ 2).sum / 16 + 3 / 100000) :
    (∀ j : Fin 16, (xN2.get j).Finite ∧
      (475 / 1000 : ℚ) ≤ |numerical32 (xN2.get j)| ∧
      |numerical32 (xN2.get j)| ≤ 210 / 100) ∧
    (∀ j : Fin 16, (xN4.get j).Finite ∧
      0 ≤ numerical32 (xN2.get j) * numerical32 (xN4.get j) ∧
      (60 / 100 : ℚ) * |numerical32 (xN2.get j)| ≤ |numerical32 (xN4.get j)| ∧
      |numerical32 (xN4.get j)| ≤ 380 / 100) ∧
    (1578 / 100 : ℚ) ≤ ((List.finRange 16).map fun j => numerical32 (xN2.get j) ^ 2).sum := by
  have hxN2Each : ∀ j : Fin 16, (xN2.get j).Finite ∧
      |numerical32 (xN2.get j) - numerical32 (x2.get j) / numerical64 d2| ≤ 1 / 100000 ∧
      (475 / 1000 : ℚ) ≤ |numerical32 (xN2.get j)| ∧
      |numerical32 (xN2.get j)| ≤ 210 / 100 := fun j =>
    perceiving_rmsNorm_x2_entry (x2.get j) (xN2.get j) d2 cAbs hcLo (hx2Each j).1 (hx2Each j).2.1
      (hx2Each j).2.2 (hG2 j) hd2F hd2Ge hd2Lo hd2Hi
  have hxN4Each : ∀ j : Fin 16, (xN4.get j).Finite ∧
      0 ≤ numerical32 (xN2.get j) * numerical32 (xN4.get j) ∧
      (60 / 100 : ℚ) * |numerical32 (xN2.get j)| ≤ |numerical32 (xN4.get j)| ∧
      |numerical32 (xN4.get j)| ≤ 380 / 100 := fun j =>
    perceiving_rmsNorm_x4_entry (x2.get j) (x4.get j) (xN2.get j) (xN4.get j) d2 d4 cAbs hcLo
      (hx2Each j).2.1
      (hx4Each j).1 (hx4Each j).2.1 (hx4Each j).2.2.1 (hx4Each j).2.2.2 (hG4 j)
      hd2Ge hd4F hd4Ge hd2Hi hd4Ratio hd4Lo (hxN2Each j).2.1 (hxN2Each j).2.2.1
  have hSumXN2 := perceiving_rmsNorm_sum_x2 x2 xN2 d2 hd2Ge hSum2LoNum hd2SqLe
    (fun j => ⟨(hxN2Each j).2.1, (hxN2Each j).2.2.2⟩)
  exact ⟨fun j => ⟨(hxN2Each j).1, (hxN2Each j).2.2.1, (hxN2Each j).2.2.2⟩,
    hxN4Each, hSumXN2⟩

private theorem rmsNorm_get_eq {n : Nat} (x : Vector Binary32 n) (hPos : 0 < n)
    (eps : RmsEps32) (j : Fin n) :
    (rmsNorm x hPos eps).get j =
      Conversion.narrow ((Conversion.widen (x.get j)).div (rmsDenom64 x hPos eps)) := by
  unfold rmsNorm; exact Vector.getElem_ofFn j.isLt

theorem perceiving_rmsNorm_pair_bounds (x2 x4 : Vector Binary32 16) (cAbs : ℚ)
    (hcLo : (110 / 1000 : ℚ) ≤ cAbs) (hcHi : cAbs ≤ 321 / 1000)
    (hx2Each : ∀ j : Fin 16, (x2.get j).Finite ∧
      (480 / 1000 : ℚ) * cAbs ≤ |numerical32 (x2.get j)| ∧
      |numerical32 (x2.get j)| ≤ (1001 / 1000 : ℚ) * cAbs)
    (hx4Each : ∀ j : Fin 16, (x4.get j).Finite ∧
      0 ≤ numerical32 (x2.get j) * numerical32 (x4.get j) ∧
      (184 / 100 : ℚ) * |numerical32 (x2.get j)| ≤ |numerical32 (x4.get j)| ∧
      |numerical32 (x4.get j)| ≤ (33 / 10 : ℚ) * cAbs)
    (hSum4Le : ((List.finRange 16).map fun j => numerical32 (x4.get j) ^ 2).sum ≤
      (905 / 100 : ℚ) * ((List.finRange 16).map fun j => numerical32 (x2.get j) ^ 2).sum) :
    let xN2 := rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps
    let xN4 := rmsNorm x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps
    (∀ j : Fin 16, (xN2.get j).Finite ∧
      (475 / 1000 : ℚ) ≤ |numerical32 (xN2.get j)| ∧
      |numerical32 (xN2.get j)| ≤ 210 / 100) ∧
    (∀ j : Fin 16, (xN4.get j).Finite ∧
      0 ≤ numerical32 (xN2.get j) * numerical32 (xN4.get j) ∧
      (60 / 100 : ℚ) * |numerical32 (xN2.get j)| ≤ |numerical32 (xN4.get j)| ∧
      |numerical32 (xN4.get j)| ≤ 380 / 100) ∧
    (1578 / 100 : ℚ) ≤ ((List.finRange 16).map fun j => numerical32 (xN2.get j) ^ 2).sum := by
  have hDens := perceiving_rmsDenom_bounds x2 x4 cAbs hcLo hcHi hx2Each hx4Each hSum4Le
  exact perceiving_rmsNorm_core x2 x4
    (rmsNorm x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps)
    (rmsNorm x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps)
    (rmsDenom64 x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps)
    (rmsDenom64 x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps)
    cAbs hcLo hx2Each hx4Each
    (fun j => rmsNorm_get_eq x2 (by decide) Acorn.CompactTrunk.Config.default.rmsEps j)
    (fun j => rmsNorm_get_eq x4 (by decide) Acorn.CompactTrunk.Config.default.rmsEps j)
    hDens.1 hDens.2.1 hDens.2.2.1 hDens.2.2.2.1 hDens.2.2.2.2.1
    hDens.2.2.2.2.2.1 hDens.2.2.2.2.2.2.1 hDens.2.2.2.2.2.2.2.1
    hDens.2.2.2.2.2.2.2.2.1 hDens.2.2.2.2.2.2.2.2.2

end AcornVerif.V2.AgentV2PerceivingFrame2Rms
