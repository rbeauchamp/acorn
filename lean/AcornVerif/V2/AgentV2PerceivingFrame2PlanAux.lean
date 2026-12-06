module

public import AcornVerif.PortableActivationError
public import AcornVerif.V2.AgentV2Frame2Float

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2PlanAux

open Acorn Acorn.Poly Acorn.Wire
open Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentDivision AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PortableActivationError AcornVerif.PortableErrorBase AcornVerif.V2.RealSwiftTd
open AcornVerif.V2.AgentV2Frame2Float
open Float.Model (Format UnpackedFloat)

theorem plan_vec_get_ofFn {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

theorem plan_vec_get_map {α β : Type} {n : Nat} (f : α → β) (v : Vector α n) (i : Fin n) :
    (v.map f).get i = f (v.get i) := Vector.getElem_map f i.isLt

theorem plan_vec_get_mapFinIdx {α β : Type} {n : Nat} (v : Vector α n)
    (f : (idx : Nat) → α → idx < n → β) (i : Fin n) :
    (v.mapFinIdx f).get i = f i.val (v.get i) i.isLt := Vector.getElem_mapFinIdx i.isLt

theorem plan_vec_get_replicate {α : Type} {n : Nat} (a : α) (i : Fin n) :
    (Vector.replicate n a).get i = a := Vector.getElem_replicate i.isLt

theorem plan_vec_get_set_eq {α : Type} {n : Nat} (v : Vector α n) (i j : Fin n) (x : α)
    (h : j.val = i.val) : (v.set i.val x i.isLt).get j = x := by
  have hF : j = i := Fin.ext h
  subst hF; exact Vector.getElem_set_self j.isLt

theorem plan_vec_get_set_ne {α : Type} {n : Nat} (v : Vector α n) (i j : Fin n) (x : α)
    (h : j.val ≠ i.val) : (v.set i.val x i.isLt).get j = v.get j :=
  Vector.getElem_set_ne i.isLt j.isLt (Ne.symm h)

theorem plan_q_abs_le_of_sub {x y c e : ℚ} (h : |x - y| ≤ e) (hy : |y| ≤ c) :
    |x| ≤ c + e := by
  have ht := abs_sub_abs_le_abs_sub x y; linarith only [ht, h, hy]

theorem plan_r_abs_le_of_q {q c : ℚ} (h : |q| ≤ c) : |(q : ℝ)| ≤ (c : ℝ) := by
  rw [← Rat.cast_abs]; exact (Rat.cast_le (K := ℝ)).mpr h

theorem defaultPlannerStepSize_approx :
    |numerical32 defaultPlannerStepSize.value - 1 / 100| ≤ 1 / 10000000 := by
  have hN : numerical32 defaultPlannerStepSize.value =
      (10737418 : ℚ) * (2 : ℚ) ^ (-30 : Int) := by
    change (1 : ℚ) * 10737418 * (2 : ℚ) ^ (-30 : Int) = _; rw [one_mul]
  rw [hN]; norm_num

theorem defaultPlannerGamma_num :
    numerical32 defaultPlannerGamma.value = 127 / 128 := by
  change (1 : ℚ) * 16646144 * (2 : ℚ) ^ (-24 : Int) = 127 / 128; norm_num

theorem defaultPlannerLambda_approx :
    |numerical32 defaultPlannerLambda.value - 4 / 5| ≤ 1 / 1000000 := by
  have hN : numerical32 defaultPlannerLambda.value =
      (13421773 : ℚ) * (2 : ℚ) ^ (-24 : Int) := by
    change (1 : ℚ) * 13421773 * (2 : ℚ) ^ (-24 : Int) = _; rw [one_mul]
  rw [hN]; norm_num

theorem defaultOptionTermProb_num :
    numerical32 defaultOptionTermProb.value = 1 / 4 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-25 : Int) = 1 / 4; norm_num

theorem traceRange_bounds :
    numerical32 traceRange.lower = -64 ∧ numerical32 traceRange.upper = 64 := by
  constructor
  · change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int) = -64; norm_num
  · change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int) = 64; norm_num

theorem modelTrace_abs_le (t : ModelTrace) : |numerical32 t.value| ≤ 64 := by
  rcases traceRange_bounds with ⟨hL, hU⟩
  have hLo := (numerical32_order _ _ traceRange.lowerFinite t.legal.1).mpr t.legal.2.1
  have hHi := (numerical32_order _ _ t.legal.1 traceRange.upperFinite).mpr t.legal.2.2
  rw [hL] at hLo; rw [hU] at hHi
  exact abs_le.mpr ⟨hLo, hHi⟩

theorem latentScalar_abs_le (z : LatentScalar) : |numerical32 z.value| ≤ 1 := by
  rcases unitSigned_bounds with ⟨hL, hU⟩
  have hLo := (numerical32_order _ _ unitSigned.lowerFinite z.legal.1).mpr z.legal.2.1
  have hHi := (numerical32_order _ _ z.legal.1 unitSigned.upperFinite).mpr z.legal.2.2
  rw [hL] at hLo; rw [hU] at hHi
  exact abs_le.mpr ⟨hLo, hHi⟩

private theorem ulp_bin32_pow6_le :
    ulp Format.binary32 ((2 : ℝ) ^ (6 : Int)) ≤ (2 : ℝ) ^ (-17 : Int) := by
  rw [ulp_zpow]
  have hExp : Format.binary32.targetExponent (6 + 1) = -17 := by decide
  rw [hExp]

theorem b64_narrow_err_64 (y : Binary64) (hy : y.Finite) (hB : |numerical64 y| ≤ 64) :
    (Conversion.narrow y).Finite ∧
      |numerical32 (Conversion.narrow y) - numerical64 y| ≤ 1 / 100000 := by
  have hF := narrow_finite_of_abs_le y hy (le_trans hB (by norm_num))
  have hR := narrow_roundNearestEven y hy hF
  have hUlp : ulp Format.binary32 (numerical64 y : ℝ) ≤ (2 : ℝ) ^ (-17 : Int) := by
    rw [← ulp_abs]
    have h64 : |(numerical64 y : ℝ)| ≤ (2 : ℝ) ^ (6 : Int) := by
      have h1 := plan_r_abs_le_of_q hB
      have hC : ((64 : ℚ) : ℝ) = (2 : ℝ) ^ (6 : Int) := by norm_num
      rwa [hC] at h1
    exact le_trans (ulp_mono Format.binary32 (abs_nonneg _) h64) ulp_bin32_pow6_le
  have hErrR : |(numerical32 (Conversion.narrow y) : ℝ) - (numerical64 y : ℝ)| ≤
      ((1 / 100000 : ℚ) : ℝ) := by
    rw [hR]
    exact le_trans (roundNearestEven_half_ulp Format.binary32 (numerical64 y : ℝ))
      (le_trans (div_le_div_of_nonneg_right hUlp (by norm_num)) (by norm_num))
  rw [← Rat.cast_sub, ← Rat.cast_abs] at hErrR
  exact ⟨hF, (Rat.cast_le (K := ℝ)).mp hErrR⟩

theorem project_eq_of_abs_le_range (r : Interval32) (B : ℚ)
    (hLo : numerical32 r.lower ≤ -B) (hHi : B ≤ numerical32 r.upper)
    (x : Binary32) (hx : x.Finite) (hxB : |numerical32 x| ≤ B) :
    (Bounded32.project r x).value = x := by
  have hA := abs_le.mp hxB
  exact project_eq_of_contains r x
    ⟨hx, (numerical32_order _ _ r.lowerFinite hx).mp (by linarith only [hLo, hA.1]),
      (numerical32_order _ _ hx r.upperFinite).mp (by linarith only [hHi, hA.2])⟩

theorem project_abs_le_of_zero_in (r : Interval32)
    (hLo : numerical32 r.lower ≤ 0) (hHi : 0 ≤ numerical32 r.upper)
    (x : Binary32) (hx : x.Finite) (B : ℚ) (hxB : |numerical32 x| ≤ B) :
    |numerical32 (Bounded32.project r x).value| ≤ B := by
  have hNN : x.isNaN = false := Binary32.finite_not_nan x hx
  change |numerical32 (r.saturate x)| ≤ B
  rw [Interval32.saturate, Binary32.saturate_eq_less, hNN, Bool.false_or]
  have hA := abs_le.mp hxB
  by_cases hL : x.less r.lower = true
  · simp only [hL, ↓reduceIte]
    have hLt : numerical32 x < numerical32 r.lower :=
      of_decide_eq_true ((numerical32_less x r.lower hx r.lowerFinite).symm.trans hL)
    exact abs_le.mpr ⟨by linarith only [hA.1, hLt], by linarith only [hLo, hA.1, hA.2]⟩
  · rw [Bool.eq_false_iff.mpr hL]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hU : r.upper.less x = true
    · simp only [hU, ↓reduceIte]
      have hGt : numerical32 r.upper < numerical32 x :=
        of_decide_eq_true ((numerical32_less r.upper x r.upperFinite hx).symm.trans hU)
      exact abs_le.mpr ⟨by linarith only [hHi, hA.1, hA.2], by linarith only [hA.2, hGt]⟩
    · rw [Bool.eq_false_iff.mpr hU]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hxB

theorem b64_sub32_approx (a b : Binary32) (ha : a.Finite) (hb : b.Finite)
    (hB : |numerical32 a - numerical32 b| ≤ 200) :
    let d := (Conversion.widen a).sub (Conversion.widen b)
    d.Finite ∧ |numerical64 d - (numerical32 a - numerical32 b)| ≤ 1 / 10000000 := by
  have hWA := Conversion.widen_finite a ha; have hWB := Conversion.widen_finite b hb
  have hAN := numerical_widen_exact a ha; have hBN := numerical_widen_exact b hb
  have hS := binary64_sub_finite_error _ _ hWA hWB
    (by rw [hAN, hBN]; exact le_trans hB (by norm_num))
  exact ⟨hS.1, by have hE := hS.2; rw [hAN, hBN] at hE; exact le_trans hE (by norm_num)⟩

private theorem plan_retrace_clipped_bounds (pi mu : UnitProb)
    (hMuL : Binary32.zero.less mu.value = true) (hPiL : Binary32.zero.less pi.value = true) :
    let ratio64 := (Conversion.widen pi.value).div (Conversion.widen mu.value)
    let clipped64 := if binary64One.less ratio64 then binary64One else ratio64
    clipped64.Finite ∧ 0 ≤ numerical64 clipped64 ∧ numerical64 clipped64 ≤ 1 := by
  intro ratio64 clipped64
  have hPi := AcornVerif.V2.AgentV2Frame2Float.unitProb_bounds pi
  have hMu := AcornVerif.V2.AgentV2Frame2Float.unitProb_bounds mu
  have hPiPos : 0 < numerical32 pi.value := by
    have h := of_decide_eq_true
      ((numerical32_less .zero _ binary32_zero_finite pi.legal.1).symm.trans hPiL)
    rwa [binary32_zero_numerical] at h
  have hMuPos : 0 < numerical32 mu.value := by
    have h := of_decide_eq_true
      ((numerical32_less .zero _ binary32_zero_finite mu.legal.1).symm.trans hMuL)
    rwa [binary32_zero_numerical] at h
  have hMuMin : (2 : ℚ) ^ (-149 : Int) ≤ numerical32 mu.value := by
    have hU := numerical32_abs_units mu.value mu.legal.1
    rw [abs_of_pos hMuPos] at hU
    have hFuPos : 0 < fieldUnits 23 mu.value.magnitude := by
      by_contra h0
      have hEq0 : fieldUnits 23 mu.value.magnitude = 0 := by omega
      rw [hEq0, Nat.cast_zero, zero_mul] at hU
      linarith only [hMuPos, hU]
    have hFuGe1 : (1 : ℚ) ≤ (fieldUnits 23 mu.value.magnitude : ℚ) := by exact_mod_cast hFuPos
    have hP : (0 : ℚ) ≤ (2 : ℚ) ^ (-149 : Int) := by norm_num
    rw [hU]; nlinarith only [hFuGe1, hP]
  have hL := Conversion.widen_finite pi.value pi.legal.1
  have hR := Conversion.widen_finite mu.value mu.legal.1
  have hLN := numerical_widen_exact pi.value pi.legal.1
  have hRN := numerical_widen_exact mu.value mu.legal.1
  have hRNe : numerical64 (Conversion.widen mu.value) ≠ 0 := by rw [hRN]; linarith only [hMuPos]
  have hLn := (canonical64 _ hL).2.1
  have hRn := (canonical64 _ hR).2.1
  have hNorm := model_div_normalized Format.binary64 _ _ hLn hRn hRNe
  have hRne := unpackedValue_div_roundNearestEven Format.binary64 _ _ hLn hRn hRNe
  have hQPos : 0 < numerical32 pi.value / numerical32 mu.value := div_pos hPiPos hMuPos
  have hQHi : numerical32 pi.value / numerical32 mu.value ≤ (2 : ℚ) ^ (149 : Int) := by
    have h1 := div_le_div₀ (by norm_num : (0 : ℚ) ≤ 1) hPi.2 (by norm_num) hMuMin
    have h2 : (1 : ℚ) / (2 : ℚ) ^ (-149 : Int) = (2 : ℚ) ^ (149 : Int) := by norm_num
    linarith only [h1, h2]
  have hXPos : (0 : ℝ) < (numerical64 (Conversion.widen pi.value) : ℝ) /
      (numerical64 (Conversion.widen mu.value) : ℝ) := by
    rw [hLN, hRN]; exact_mod_cast hQPos
  have hXHi : (numerical64 (Conversion.widen pi.value) : ℝ) /
      (numerical64 (Conversion.widen mu.value) : ℝ) ≤ (2 : ℝ) ^ (149 : Int) := by
    rw [hLN, hRN]; exact_mod_cast hQHi
  have hUnpNN : (0 : ℚ) ≤ unpackedValue (UnpackedFloat.div Format.binary64
      (decoded64 (Conversion.widen pi.value)) (decoded64 (Conversion.widen mu.value))) := by
    have hM := roundNearestEven_mono Format.binary64 (le_of_lt hXPos)
    rw [roundNearestEven_zero] at hM
    change (unpackedValue _ : ℝ) = roundNearestEven Format.binary64
      ((numerical64 (Conversion.widen pi.value) : ℝ) /
        (numerical64 (Conversion.widen mu.value) : ℝ)) at hRne
    rw [← hRne] at hM
    exact (Rat.cast_nonneg (K := ℝ)).mp hM
  have hUnpHi : unpackedValue (UnpackedFloat.div Format.binary64
      (decoded64 (Conversion.widen pi.value)) (decoded64 (Conversion.widen mu.value))) ≤
      (2 : ℚ) ^ (150 : Int) := by
    change (unpackedValue _ : ℝ) = roundNearestEven Format.binary64
      ((numerical64 (Conversion.widen pi.value) : ℝ) /
        (numerical64 (Conversion.widen mu.value) : ℝ)) at hRne
    have hHalf := roundNearestEven_half_ulp Format.binary64
      ((numerical64 (Conversion.widen pi.value) : ℝ) /
        (numerical64 (Conversion.widen mu.value) : ℝ))
    rw [← hRne] at hHalf
    have hUlp : ulp Format.binary64 ((numerical64 (Conversion.widen pi.value) : ℝ) /
        (numerical64 (Conversion.widen mu.value) : ℝ)) ≤ (2 : ℝ) ^ (97 : Int) := by
      have hZ := ulp_zpow Format.binary64 149
      have hE : Format.binary64.targetExponent (149 + 1) = 97 := by decide
      rw [hE] at hZ
      exact le_trans (ulp_mono Format.binary64 (le_of_lt hXPos) hXHi) (le_of_eq hZ)
    have hBoundR : (unpackedValue (UnpackedFloat.div Format.binary64
        (decoded64 (Conversion.widen pi.value))
        (decoded64 (Conversion.widen mu.value))) : ℝ) ≤ ((2 : ℚ) ^ (150 : Int) : ℚ) := by
      have hA := (abs_le.mp hHalf).2
      have h2 : (2 : ℝ) ^ (97 : Int) / 2 ≤ (2 : ℝ) ^ (149 : Int) := by norm_num
      have h3 : (2 : ℝ) ^ (149 : Int) + (2 : ℝ) ^ (149 : Int) =
          ((2 : ℚ) ^ (150 : Int) : ℚ) := by
        push_cast; norm_num
      linarith only [hA, hUlp, hXHi, h2, h3]
    exact (Rat.cast_le (K := ℝ)).mp hBoundR
  have hFits : ModelFits Format.binary64 (UnpackedFloat.div Format.binary64
      (decoded64 (Conversion.widen pi.value)) (decoded64 (Conversion.widen mu.value))) :=
    model_fits_of_value_bound Format.binary64 _ (model_normalized_finite _ _ hNorm) 150 (by decide)
      (by rw [abs_of_nonneg hUnpNN]; exact hUnpHi)
  have hDec := model_div64_decoded _ _ hL hR hNorm hFits
  have hFin : ratio64.Finite := (model_decoded64_finite _).mp (by
    rw [hDec]; exact model_normalized_finite _ _ hNorm)
  have hRatNN : 0 ≤ numerical64 ratio64 := by
    change 0 ≤ unpackedValue (decoded64 ratio64); rw [hDec]; exact hUnpNN
  dsimp only [clipped64]
  by_cases hGt : binary64One.less ratio64 = true
  · simp only [hGt, ↓reduceIte]
    exact ⟨b64_one_fin, by rw [b64_one_num]; norm_num, by rw [b64_one_num]⟩
  · have hGtF := Bool.eq_false_iff.mpr hGt
    simp only [hGtF, Bool.false_eq_true, ↓reduceIte]
    have hLe1 : numerical64 ratio64 ≤ 1 := by
      rw [numerical64_less _ _ b64_one_fin hFin, b64_one_num, decide_eq_false_iff_not] at hGtF
      linarith only [hGtF]
    exact ⟨hFin, hRatNN, hLe1⟩

theorem retraceWeight_default_bounds (pi mu : UnitProb) :
    0 ≤ numerical32 (retraceWeight defaultPlannerLambda pi mu).value ∧
      numerical32 (retraceWeight defaultPlannerLambda pi mu).value ≤ 801 / 1000 := by
  have hU := AcornVerif.V2.AgentV2Frame2Float.unitProb_bounds
    (retraceWeight defaultPlannerLambda pi mu)
  refine ⟨hU.1, ?_⟩
  unfold retraceWeight
  by_cases hG : (!(Binary32.zero.less mu.value) || !(Binary32.zero.less pi.value)) = true
  · simp only [hG, ↓reduceIte]
    change numerical32 Binary32.zero ≤ 801 / 1000
    rw [binary32_zero_numerical]; norm_num
  · have hGF := Bool.eq_false_iff.mpr hG
    simp only [hGF, Bool.false_eq_true, ↓reduceIte]
    have hMuL : Binary32.zero.less mu.value = true := by
      cases h : Binary32.zero.less mu.value <;> simp [h] at hGF; rfl
    have hPiL : Binary32.zero.less pi.value = true := by
      cases h : Binary32.zero.less pi.value <;> simp [h] at hGF; rfl
    have hClip := plan_retrace_clipped_bounds pi mu hMuL hPiL
    set clipped64 := if binary64One.less ((Conversion.widen pi.value).div
        (Conversion.widen mu.value)) then binary64One
      else (Conversion.widen pi.value).div (Conversion.widen mu.value)
    have hLamA := defaultPlannerLambda_approx
    have hLamHi : numerical32 defaultPlannerLambda.value ≤ 8001 / 10000 := by
      have h := (abs_le.mp hLamA).2; linarith only [h]
    have hLamNN : 0 ≤ numerical32 defaultPlannerLambda.value := by
      have h := (abs_le.mp hLamA).1; linarith only [h]
    have hWL := Conversion.widen_finite _ defaultPlannerLambda.legal.1
    have hWLN := numerical_widen_exact _ defaultPlannerLambda.legal.1
    have hProdNN : 0 ≤ numerical32 defaultPlannerLambda.value * numerical64 clipped64 :=
      mul_nonneg hLamNN hClip.2.1
    have hProdHi :
        numerical32 defaultPlannerLambda.value * numerical64 clipped64 ≤ 8001 / 10000 := by
      simpa only [mul_one] using mul_le_mul hLamHi hClip.2.2 hClip.2.1 (by norm_num)
    have hMul := binary64_mul_finite_error _ clipped64 hWL hClip.1 (by
      rw [hWLN, abs_of_nonneg hProdNN]; linarith only [hProdHi])
    set prod64 := (Conversion.widen defaultPlannerLambda.value).mul clipped64
    have hProd64Abs : |numerical64 prod64| ≤ 8002 / 10000 := by
      have hE := hMul.2; rw [hWLN] at hE
      have hP :
          |numerical32 defaultPlannerLambda.value * numerical64 clipped64| ≤ 8001 / 10000 := by
        rw [abs_of_nonneg hProdNN]; exact hProdHi
      linarith only [plan_q_abs_le_of_sub hE hP]
    have hNar := b64_narrow_err_64 prod64 hMul.1 (by linarith only [hProd64Abs])
    have hRawAbs : |numerical32 (Conversion.narrow prod64)| ≤ 801 / 1000 := by
      linarith only [plan_q_abs_le_of_sub hNar.2 hProd64Abs]
    have hProj := project_abs_le_of_zero_in unitInterval
      (by change numerical32 Binary32.zero ≤ 0; rw [binary32_zero_numerical])
      (by change 0 ≤ numerical32 Binary32.one; rw [binary32_one_numerical]; norm_num)
      (Conversion.narrow prod64) hNar.1 (801 / 1000) hRawAbs
    exact (abs_le.mp hProj).2

theorem retraceWeight_default_one_one :
    retraceWeight defaultPlannerLambda oneUnit oneUnit = defaultPlannerLambda := by
  decide

theorem realTransitionWeight_bounds (pi mu : UnitProb) :
    0 ≤ numerical32 (realTransitionWeight .retrace pi mu).value ∧
      numerical32 (realTransitionWeight .retrace pi mu).value ≤ 1 :=
  AcornVerif.V2.AgentV2Frame2Float.unitProb_bounds (realTransitionWeight .retrace pi mu)

private theorem plan_portableTanh_err_1e6 {x : Binary32} (hx : x.Finite) :
    (Portable.tanh x).Finite ∧
      |(numerical32 (Portable.tanh x) : ℝ) - realTanh (numerical32 x : ℝ)| ≤ 1 / 1000000 := by
  have hT := tanh_error x hx
  have hUlp : ulp Format.binary32 (realTanh (numerical32 x : ℝ)) ≤ (2 : ℝ) ^ (-23 : Int) := by
    rw [← ulp_abs]
    have hB : |realTanh (numerical32 x : ℝ)| ≤ 1 := by
      have h := realTanh_bounds (numerical32 x : ℝ)
      exact abs_le.mpr ⟨le_of_lt h.1, le_of_lt h.2⟩
    have hz := ulp_zpow Format.binary32 0; rw [zpow_zero] at hz
    exact le_trans (ulp_mono Format.binary32 (abs_nonneg _) hB) (le_of_eq hz)
  exact ⟨hT.1, le_trans hT.2.2.2.1
    (le_trans (mul_le_mul_of_nonneg_left hUlp (by norm_num)) (by norm_num))⟩

theorem portableTanh_small_abs_le {x : Binary32} (hx : x.Finite)
    (hB : |numerical32 x| ≤ 1 / 16) :
    (Portable.tanh x).Finite ∧ |numerical32 (Portable.tanh x)| ≤ 1 / 14 := by
  have hT := plan_portableTanh_err_1e6 hx
  have hR : |(numerical32 x : ℝ)| ≤ 1 / 16 := by
    have h1 := plan_r_abs_le_of_q hB; push_cast at h1; exact h1
  have hAbs : |realTanh (numerical32 x : ℝ)| ≤ 1 / 15 := by
    have hE1 : (15 / 16 : ℝ) ≤ Real.exp (-(1 / 16 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 16 : ℝ)); linarith only [this]
    have hE2 : Real.exp (1 / 16 : ℝ) ≤ 16 / 15 := by
      have hMul : Real.exp (-(1 / 16 : ℝ)) * Real.exp (1 / 16 : ℝ) = 1 := by
        rw [← Real.exp_add]; norm_num
      have hPos : (0 : ℝ) < Real.exp (1 / 16 : ℝ) := Real.exp_pos _
      nlinarith only [hE1, hMul, hPos]
    have hTVal : realTanh (1 / 16 : ℝ) ≤ 1 / 15 := by
      unfold realTanh
      have hDen : (0 : ℝ) < Real.exp (1 / 16 : ℝ) + Real.exp (-(1 / 16 : ℝ)) :=
        add_pos (Real.exp_pos _) (Real.exp_pos _)
      rw [div_le_iff₀ hDen]
      linarith only [hE1, hE2]
    have hNeg : realTanh (-(1 / 16 : ℝ)) = -realTanh (1 / 16 : ℝ) := by
      unfold realTanh; rw [neg_neg]; ring
    have hRx := abs_le.mp hR
    have hLo := realTanh_strictMono.monotone hRx.1; rw [hNeg] at hLo
    have hHi := realTanh_strictMono.monotone hRx.2
    exact abs_le.mpr ⟨by linarith only [hLo, hTVal], le_trans hHi hTVal⟩
  have hFinR : |(numerical32 (Portable.tanh x) : ℝ)| ≤ ((1 / 14 : ℚ) : ℝ) := by
    have hTri := abs_sub_abs_le_abs_sub (numerical32 (Portable.tanh x) : ℝ)
      (realTanh (numerical32 x : ℝ))
    push_cast; linarith only [hTri, hT.2, hAbs]
  rw [← Rat.cast_abs] at hFinR
  exact ⟨hT.1, (Rat.cast_le (K := ℝ)).mp hFinR⟩

theorem updateWeight64_approx (err64 : Binary64) (w : ModelWeight) (dir : Binary32)
    (hEF : err64.Finite) (hEB : |numerical64 err64| ≤ 40)
    (hWB : |numerical32 w.value| ≤ 10)
    (hDF : dir.Finite) (hDB : |numerical32 dir| ≤ 5) :
    |numerical32 (updateWeight64 defaultPlannerStepSize err64 w dir).value -
      (numerical32 w.value + (1 / 100) * numerical64 err64 * numerical32 dir)| ≤ 1 / 35000 := by
  rw [updateWeight64_eq]
  have hStA := defaultPlannerStepSize_approx
  have hStB : |numerical32 defaultPlannerStepSize.value| ≤ 11 / 1000 := by
    have h := abs_le.mp hStA; exact abs_le.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hWS := Conversion.widen_finite _ defaultPlannerStepSize.legal.1
  have hWSN := numerical_widen_exact _ defaultPlannerStepSize.legal.1
  have hWD := Conversion.widen_finite dir hDF; have hWDN := numerical_widen_exact dir hDF
  have hWW := Conversion.widen_finite w.value w.legal.1
  have hWWN := numerical_widen_exact w.value w.legal.1
  have hM1B : |numerical64 (Conversion.widen defaultPlannerStepSize.value) *
      numerical64 err64| ≤ 1 := by
    rw [hWSN, abs_mul]
    exact le_trans (mul_le_mul hStB hEB (abs_nonneg _) (by norm_num)) (by norm_num)
  have hM1 := binary64_mul_finite_error _ err64 hWS hEF (le_trans hM1B (by norm_num))
  set m1 := (Conversion.widen defaultPlannerStepSize.value).mul err64
  have hM1Abs : |numerical64 m1| ≤ 2 := le_trans (plan_q_abs_le_of_sub hM1.2 hM1B) (by norm_num)
  have hM1T : |numerical64 m1 - (1 / 100) * numerical64 err64| ≤ 1 / 240000 := by
    have hId1 : numerical64 m1 - (1 / 100) * numerical64 err64 =
        (numerical64 m1 - numerical64 (Conversion.widen defaultPlannerStepSize.value) *
          numerical64 err64) +
        (numerical32 defaultPlannerStepSize.value - 1 / 100) * numerical64 err64 := by
      rw [hWSN]; ring
    rw [hId1]
    have hT1 := abs_add_le
      (numerical64 m1 - numerical64 (Conversion.widen defaultPlannerStepSize.value) *
        numerical64 err64)
      ((numerical32 defaultPlannerStepSize.value - 1 / 100) * numerical64 err64)
    have hP1 : |(numerical32 defaultPlannerStepSize.value - 1 / 100) * numerical64 err64| ≤
        40 / 10000000 := by
      rw [abs_mul]; exact le_trans (mul_le_mul hStA hEB (abs_nonneg _) (by norm_num)) (by norm_num)
    have hE1 : |numerical64 m1 - numerical64 (Conversion.widen defaultPlannerStepSize.value) *
        numerical64 err64| ≤ 1 / 10000000 := le_trans hM1.2 (by norm_num)
    linarith only [hT1, hE1, hP1]
  have hM2B : |numerical64 m1 * numerical64 (Conversion.widen dir)| ≤ 10 := by
    rw [hWDN, abs_mul]
    exact le_trans (mul_le_mul hM1Abs hDB (abs_nonneg _) (by norm_num)) (by norm_num)
  have hM2 := binary64_mul_finite_error m1 _ hM1.1 hWD (le_trans hM2B (by norm_num))
  set delta64 := m1.mul (Conversion.widen dir)
  have hM2Tight : |numerical64 delta64 - (1 / 100) * numerical64 err64 * numerical32 dir| ≤
      1 / 45000 := by
    have hId2 : numerical64 delta64 - (1 / 100) * numerical64 err64 * numerical32 dir =
        (numerical64 delta64 - numerical64 m1 * numerical64 (Conversion.widen dir)) +
        (numerical64 m1 - (1 / 100) * numerical64 err64) * numerical32 dir := by
      rw [hWDN]; ring
    rw [hId2]
    have hT2 := abs_add_le
      (numerical64 delta64 - numerical64 m1 * numerical64 (Conversion.widen dir))
      ((numerical64 m1 - (1 / 100) * numerical64 err64) * numerical32 dir)
    have hP2 : |(numerical64 m1 - (1 / 100) * numerical64 err64) * numerical32 dir| ≤
        5 / 240000 := by
      rw [abs_mul]; exact le_trans (mul_le_mul hM1T hDB (abs_nonneg _) (by norm_num)) (by norm_num)
    have hE2 : |numerical64 delta64 - numerical64 m1 * numerical64 (Conversion.widen dir)| ≤
        1 / 10000000 := le_trans hM2.2 (by norm_num)
    linarith only [hT2, hE2, hP2]
  have hExP : |(1 / 100) * numerical64 err64 * numerical32 dir| ≤ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℚ) ≤ 1 / 100 by norm_num)]
    have h1 := mul_le_mul hEB hDB (abs_nonneg _) (by norm_num)
    nlinarith only [h1]
  have hDeltaAbs : |numerical64 delta64| ≤ 3 :=
    le_trans (plan_q_abs_le_of_sub hM2Tight hExP) (by norm_num)
  have hAddB : |numerical64 (Conversion.widen w.value) + numerical64 delta64| ≤ 14 := by
    rw [hWWN]; exact le_trans (abs_add_le _ _) (by linarith only [hWB, hDeltaAbs])
  have hAdd := binary64_add_finite_error _ delta64 hWW hM2.1 (le_trans hAddB (by norm_num))
  set next64 := (Conversion.widen w.value).add delta64
  have hNextAbs : |numerical64 next64| ≤ 15 :=
    le_trans (plan_q_abs_le_of_sub hAdd.2 hAddB) (by norm_num)
  have hNar := b64_narrow_err_64 next64 hAdd.1 (le_trans hNextAbs (by norm_num))
  have hNarAbs : |numerical32 (Conversion.narrow next64)| ≤ 16 :=
    le_trans (plan_q_abs_le_of_sub hNar.2 hNextAbs) (by norm_num)
  rw [project_eq_of_abs_le_range weightRange 16
    (by rw [weightRange_bounds.1]) (by rw [weightRange_bounds.2]) _ hNar.1 hNarAbs]
  have hNarTight : |numerical32 (Conversion.narrow next64) - numerical64 next64| ≤
      1 / 250000 := by
    have hR := narrow_roundNearestEven next64 hAdd.1 hNar.1
    have hUlp : ulp Format.binary32 (numerical64 next64 : ℝ) ≤ (2 : ℝ) ^ (-19 : Int) := by
      rw [← ulp_abs]
      have h16 : |(numerical64 next64 : ℝ)| ≤ (2 : ℝ) ^ (4 : Int) := by
        have h1 := plan_r_abs_le_of_q (le_trans hNextAbs (by norm_num : (15 : ℚ) ≤ 16))
        have hC : ((16 : ℚ) : ℝ) = (2 : ℝ) ^ (4 : Int) := by norm_num
        rwa [hC] at h1
      have hU4 : ulp Format.binary32 ((2 : ℝ) ^ (4 : Int)) ≤ (2 : ℝ) ^ (-19 : Int) := by
        rw [ulp_zpow]
        have hExp : Format.binary32.targetExponent (4 + 1) = -19 := by decide
        rw [hExp]
      exact le_trans (ulp_mono Format.binary32 (abs_nonneg _) h16) hU4
    have hErrR : |(numerical32 (Conversion.narrow next64) : ℝ) - (numerical64 next64 : ℝ)| ≤
        ((1 / 250000 : ℚ) : ℝ) := by
      rw [hR]
      exact le_trans (roundNearestEven_half_ulp Format.binary32 (numerical64 next64 : ℝ))
        (le_trans (div_le_div_of_nonneg_right hUlp (by norm_num)) (by norm_num))
    rw [← Rat.cast_sub, ← Rat.cast_abs] at hErrR
    exact (Rat.cast_le (K := ℝ)).mp hErrR
  have hAddTight : |numerical64 next64 -
      (numerical32 w.value + (1 / 100) * numerical64 err64 * numerical32 dir)| ≤
      1 / 45000 + 1 / 10000000 := by
    have hId3 : numerical64 next64 -
        (numerical32 w.value + (1 / 100) * numerical64 err64 * numerical32 dir) =
        (numerical64 next64 - (numerical64 (Conversion.widen w.value) + numerical64 delta64)) +
        (numerical64 delta64 - (1 / 100) * numerical64 err64 * numerical32 dir) := by
      rw [hWWN]; ring
    rw [hId3]
    have hT3 := abs_add_le
      (numerical64 next64 - (numerical64 (Conversion.widen w.value) + numerical64 delta64))
      (numerical64 delta64 - (1 / 100) * numerical64 err64 * numerical32 dir)
    have hE3 : |numerical64 next64 -
        (numerical64 (Conversion.widen w.value) + numerical64 delta64)| ≤ 1 / 10000000 :=
      le_trans hAdd.2 (by norm_num)
    linarith only [hT3, hE3, hM2Tight]
  have hId : numerical32 (Conversion.narrow next64) -
      (numerical32 w.value + (1 / 100) * numerical64 err64 * numerical32 dir) =
      (numerical32 (Conversion.narrow next64) - numerical64 next64) +
      (numerical64 next64 -
        (numerical32 w.value + (1 / 100) * numerical64 err64 * numerical32 dir)) := by ring
  rw [hId]
  have hTri := abs_add_le (numerical32 (Conversion.narrow next64) - numerical64 next64)
    (numerical64 next64 - (numerical32 w.value + (1 / 100) * numerical64 err64 * numerical32 dir))
  linarith only [hTri, hNarTight, hAddTight]

theorem safeUpdateWeight64_approx (err64 : Binary64) (w : ModelWeight) (dir : ModelTrace)
    (hEF : err64.Finite) (hEB : |numerical64 err64| ≤ 40)
    (hWB : |numerical32 w.value| ≤ 10) (hDB : |numerical32 dir.value| ≤ 5) :
    |numerical32 (safeUpdateWeight64 defaultPlannerStepSize err64 w dir).value -
      (numerical32 w.value + (1 / 100) * numerical64 err64 * numerical32 dir.value)| ≤
      1 / 35000 := by
  unfold safeUpdateWeight64
  split
  · rename_i hZ
    have hD0 : numerical32 dir.value = 0 := by
      have hMag : dir.value.magnitude = 0 := by
        unfold Binary32.magnitudeEq at hZ; exact beq_iff_eq.mp hZ
      have hK0 : dir.value.key = 0 := by rw [Binary32.key_eq_negative, hMag]; split <;> rfl
      have hLe := (numerical32_order dir.value .zero dir.legal.1 binary32_zero_finite).mpr
        (by rw [hK0]; decide)
      have hGe := (numerical32_order .zero dir.value binary32_zero_finite dir.legal.1).mpr
        (by rw [hK0]; decide)
      rw [binary32_zero_numerical] at hLe hGe; exact le_antisymm hLe hGe
    rw [hD0, mul_zero, add_zero, sub_self, abs_zero]; norm_num
  · exact updateWeight64_approx err64 w dir.value hEF hEB hWB dir.legal.1 hDB

theorem updateBias64_approx (err64 : Binary64) (b : ModelWeight)
    (hEF : err64.Finite) (hEB : |numerical64 err64| ≤ 40) (hBB : |numerical32 b.value| ≤ 10) :
    |numerical32 (updateBias64 defaultPlannerStepSize err64 b).value -
      (numerical32 b.value + (1 / 100) * numerical64 err64)| ≤ 1 / 40000 := by
  rw [updateBias64_eq]
  have hStA := defaultPlannerStepSize_approx
  have hStB : |numerical32 defaultPlannerStepSize.value| ≤ 11 / 1000 := by
    have h := abs_le.mp hStA; exact abs_le.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hWS := Conversion.widen_finite _ defaultPlannerStepSize.legal.1
  have hWSN := numerical_widen_exact _ defaultPlannerStepSize.legal.1
  have hWB := Conversion.widen_finite b.value b.legal.1
  have hWBN := numerical_widen_exact b.value b.legal.1
  have hM1B : |numerical64 (Conversion.widen defaultPlannerStepSize.value) *
      numerical64 err64| ≤ 1 := by
    rw [hWSN, abs_mul]
    exact le_trans (mul_le_mul hStB hEB (abs_nonneg _) (by norm_num)) (by norm_num)
  have hM1 := binary64_mul_finite_error _ err64 hWS hEF (le_trans hM1B (by norm_num))
  set m1 := (Conversion.widen defaultPlannerStepSize.value).mul err64
  have hM1Abs : |numerical64 m1| ≤ 2 := le_trans (plan_q_abs_le_of_sub hM1.2 hM1B) (by norm_num)
  have hM1Ex : |numerical64 m1 - (1 / 100) * numerical64 err64| ≤ 1 / 200000 := by
    have hId : numerical64 m1 - (1 / 100) * numerical64 err64 =
        (numerical64 m1 - numerical64 (Conversion.widen defaultPlannerStepSize.value) *
          numerical64 err64) +
        (numerical32 defaultPlannerStepSize.value - 1 / 100) * numerical64 err64 := by
      rw [hWSN]; ring
    rw [hId]
    have hTri := abs_add_le
      (numerical64 m1 - numerical64 (Conversion.widen defaultPlannerStepSize.value) *
        numerical64 err64)
      ((numerical32 defaultPlannerStepSize.value - 1 / 100) * numerical64 err64)
    have hP : |(numerical32 defaultPlannerStepSize.value - 1 / 100) * numerical64 err64| ≤
        40 / 10000000 := by
      rw [abs_mul]; exact le_trans (mul_le_mul hStA hEB (abs_nonneg _) (by norm_num)) (by norm_num)
    linarith only [hTri, hM1.2, hP]
  have hAddB : |numerical64 (Conversion.widen b.value) + numerical64 m1| ≤ 13 := by
    rw [hWBN]; exact le_trans (abs_add_le _ _) (by linarith only [hBB, hM1Abs])
  have hAdd := binary64_add_finite_error _ m1 hWB hM1.1 (le_trans hAddB (by norm_num))
  set next64 := (Conversion.widen b.value).add m1
  have hAddEx : |numerical64 next64 - (numerical32 b.value + (1 / 100) * numerical64 err64)| ≤
      1 / 100000 := by
    have hId : numerical64 next64 - (numerical32 b.value + (1 / 100) * numerical64 err64) =
        (numerical64 next64 - (numerical64 (Conversion.widen b.value) + numerical64 m1)) +
        (numerical64 m1 - (1 / 100) * numerical64 err64) := by rw [hWBN]; ring
    rw [hId]
    have hTri := abs_add_le
      (numerical64 next64 - (numerical64 (Conversion.widen b.value) + numerical64 m1))
      (numerical64 m1 - (1 / 100) * numerical64 err64)
    linarith only [hTri, hAdd.2, hM1Ex]
  have hNextAbs : |numerical64 next64| ≤ 14 :=
    le_trans (plan_q_abs_le_of_sub hAdd.2 hAddB) (by norm_num)
  have hNar := b64_narrow_err_64 next64 hAdd.1 (le_trans hNextAbs (by norm_num))
  have hNarAbs : |numerical32 (Conversion.narrow next64)| ≤ 16 :=
    le_trans (plan_q_abs_le_of_sub hNar.2 hNextAbs) (by norm_num)
  rw [project_eq_of_abs_le_range weightRange 16
    (by rw [weightRange_bounds.1]) (by rw [weightRange_bounds.2]) _ hNar.1 hNarAbs]
  have hId : numerical32 (Conversion.narrow next64) -
      (numerical32 b.value + (1 / 100) * numerical64 err64) =
      (numerical32 (Conversion.narrow next64) - numerical64 next64) +
      (numerical64 next64 - (numerical32 b.value + (1 / 100) * numerical64 err64)) := by ring
  rw [hId]
  have hTri := abs_add_le (numerical32 (Conversion.narrow next64) - numerical64 next64)
    (numerical64 next64 - (numerical32 b.value + (1 / 100) * numerical64 err64))
  linarith only [hTri, hNar.2, hAddEx]

theorem updateWeight64_zero_dir (err64 : Binary64) (w : ModelWeight) (dir : Binary32)
    (hEF : err64.Finite) (hEB : |numerical64 err64| ≤ 100)
    (hDF : dir.Finite) (hD0 : numerical32 dir = 0) :
    numerical32 (updateWeight64 defaultPlannerStepSize err64 w dir).value =
      numerical32 w.value := by
  rw [updateWeight64_eq]
  have hWS := Conversion.widen_finite _ defaultPlannerStepSize.legal.1
  have hWSN := numerical_widen_exact _ defaultPlannerStepSize.legal.1
  have hSt := defaultPlannerStepSize_bounds
  have hM1 := binary64_mul_finite_error _ err64 hWS hEF (by
    rw [hWSN, abs_mul, abs_of_pos hSt.1]
    exact le_trans (mul_le_mul hSt.2 hEB (abs_nonneg _) (by norm_num)) (by norm_num))
  have hWD := Conversion.widen_finite dir hDF
  have hWD0 : numerical64 (Conversion.widen dir) = 0 := by rw [numerical_widen_exact dir hDF, hD0]
  have hM2 := b64_mul_zero_r _ _ hM1.1 hWD hWD0
  have hWW := Conversion.widen_finite w.value w.legal.1
  have hWWN := numerical_widen_exact w.value w.legal.1
  have hW16 := modelWeight_abs_le w
  have hA := b64_add_zero_r _ _ hWW hM2.1 hM2.2 (by rw [hWWN]; exact le_trans hW16 (by norm_num))
  have hNarF := narrow_finite_of_abs_le _ hA.1
    (by rw [hA.2, hWWN]; exact le_trans hW16 (by norm_num))
  have hNarR := narrow_roundNearestEven _ hA.1 hNarF
  rw [hA.2, hWWN, roundNearestEven_exact32 w.value w.legal.1] at hNarR
  have hNarN : numerical32 (Conversion.narrow _) = numerical32 w.value := Rat.cast_inj.mp hNarR
  rw [project_eq_of_abs_le_range weightRange 16
    (by rw [weightRange_bounds.1]) (by rw [weightRange_bounds.2]) _ hNarF
    (by rw [hNarN]; exact hW16), hNarN]

theorem safeUpdateWeight64_zero_dir (err64 : Binary64) (w : ModelWeight) (dir : ModelTrace)
    (hEF : err64.Finite) (hEB : |numerical64 err64| ≤ 100) (hD0 : numerical32 dir.value = 0) :
    numerical32 (safeUpdateWeight64 defaultPlannerStepSize err64 w dir).value =
      numerical32 w.value := by
  unfold safeUpdateWeight64
  split
  · rfl
  · exact updateWeight64_zero_dir err64 w dir.value hEF hEB dir.legal.1 hD0

end AcornVerif.V2.AgentV2PerceivingFrame2PlanAux
