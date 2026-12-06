module

public import AcornPrimitives.CompactTrunk
public import AcornContractsVerif.CurrentDivision
public import AcornContractsVerif.CurrentRounding
public import AcornContractsVerif.ConversionWiden
public import AcornVerif.PortableActivationError

@[expose] public section

open Acorn
open Acorn.CompactTrunk
open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat
open AcornVerif.CurrentFloat AcornVerif.CurrentPower AcornVerif.CurrentArithmetic
open AcornVerif.CurrentOrder AcornVerif.CurrentOperations AcornVerif.CurrentDivision
open AcornVerif.CurrentRounding AcornVerif.PortableErrorBase AcornVerif.PortableActivationError

namespace AcornVerif.V2.CompactTrunk

private theorem maxDim_eq_pow13_rat : (maxDim : ℚ) = (2 : ℚ) ^ (13 : Int) := by
  unfold maxDim; norm_num
private theorem cast_le_pow13_rat {d : Nat} (hd : d ≤ maxDim) : (d : ℚ) ≤ (2 : ℚ) ^ (13 : Int) :=
  maxDim_eq_pow13_rat ▸ (Nat.cast_le.mpr hd)
private theorem cast_zpow_le {k : Int} {q : ℚ} (h : (2 : ℚ) ^ k ≤ q) :
    (2 : ℝ) ^ k ≤ (q : ℝ) := by simpa using Rat.cast_le (K := ℝ).mpr h
private theorem cast_le_zpow {k : Int} {q : ℚ} (h : q ≤ (2 : ℚ) ^ k) :
    (q : ℝ) ≤ (2 : ℝ) ^ k := by simpa using Rat.cast_le (K := ℝ).mpr h
private theorem one_le_zpow_rat {k : Int} (hk : 0 ≤ k) : (1 : ℚ) ≤ (2 : ℚ) ^ k := by
  rw [← zpow_zero (2 : ℚ)]; exact zpow_le_zpow_right₀ one_le_two hk
private theorem zpow_mul_zpow_rat (a b c : Int) (h : a + b = c) :
    (2 : ℚ) ^ a * (2 : ℚ) ^ b = (2 : ℚ) ^ c := by
  rw [← zpow_add₀ two_ne_zero, h]
private theorem zpow_succ_rat (k : Int) : (2 : ℚ) ^ (k + 1) = 2 * (2 : ℚ) ^ k := by
  rw [show k + 1 = 1 + k by omega, zpow_add₀ two_ne_zero, zpow_one]
private theorem zpow_le_binary32_thresh (k : Int) (hk : k ≤ 127) :
    (2 : ℝ) ^ k < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by
  have hp1 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (127 : Int) := zpow_le_zpow_right₀ one_le_two hk
  have hp2 : (0 : ℝ) < (2 : ℝ) ^ (127 : Int) := zpow_pos zero_lt_two _
  have h3 : (1 : ℝ) < 2 - (2 : ℝ) ^ (-24 : Int) := by
    have hLt : (2 : ℝ) ^ (-24 : Int) < (2 : ℝ) ^ (0 : Int) :=
      (zpow_lt_zpow_iff_right₀ one_lt_two).mpr (by decide)
    rw [zpow_zero] at hLt
    exact lt_sub_iff_add_lt.mpr (by
      have h1 := add_lt_add_right hLt 1
      rwa [one_add_one_eq_two] at h1)
  exact lt_of_le_of_lt hp1 (by
    conv_lhs => rw [← one_mul ((2 : ℝ) ^ (127 : Int))]
    exact mul_lt_mul_of_pos_right h3 hp2)
private theorem binary64_pos_zpow (w : Binary64) (e : Nat) (he : e ≠ 0) (hFin : w.Finite)
    (hSign : (w.bits &&& 9223372036854775808 != 0) = false)
    (hMag : w.magnitude = e * 2 ^ 52) :
    w.Finite ∧ numerical64 w = (2 : ℚ) ^ ((e : Int) - 1023) := by
  refine ⟨hFin, ?_⟩
  rw [numerical64_fieldUnits w hFin, model_word64_sign, hSign]
  simp only [Bool.false_eq_true, ↓reduceIte, signCoefficient, one_mul, hMag]
  have hFields := fieldUnits_fields 52 e 0 (by decide)
  rw [Nat.add_zero] at hFields
  rw [hFields, ite_eq_right he, Nat.add_zero]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← zpow_natCast (2 : ℚ) 52, ← zpow_natCast (2 : ℚ) (e - 1)]
  rw [← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
  congr 1; omega
private theorem zero64_finite : zero64.Finite := by decide
private theorem zero64_numerical : numerical64 zero64 = 0 := by
  rw [numerical64_fieldUnits zero64 zero64_finite,
    show zero64.magnitude = 0 by decide, fieldUnits_zero]
  simp only [Nat.cast_zero, zero_mul, mul_zero]
private theorem zero32_finite : Binary32.zero.Finite := by decide
private theorem zero32_numerical : numerical32 Binary32.zero = 0 := by
  rw [numerical32_fieldUnits Binary32.zero zero32_finite,
    show Binary32.zero.magnitude = 0 by decide, fieldUnits_zero]
  simp only [Nat.cast_zero, zero_mul, mul_zero]
private theorem one64_finite_val : one64.Finite ∧ numerical64 one64 = 1 := by
  have h := binary64_pos_zpow one64 1023 (by decide) (by decide) (by decide) (by decide)
  exact ⟨h.1, by rw [h.2, show ((1023 : Nat) : Int) - 1023 = 0 by decide, zpow_zero]⟩
private theorem rmsScaleThreshold64_finite_val :
    rmsScaleThreshold64.Finite ∧ numerical64 rmsScaleThreshold64 = (2 : ℚ) ^ (120 : Int) :=
  binary64_pos_zpow rmsScaleThreshold64 1143 (by decide) (by decide) (by decide) (by decide)
private theorem rmsDownScale64_finite_val :
    rmsDownScale64.Finite ∧ numerical64 rmsDownScale64 = (2 : ℚ) ^ (-160 : Int) :=
  binary64_pos_zpow rmsDownScale64 863 (by decide) (by decide) (by decide) (by decide)
private theorem rmsUpScale64_finite_val :
    rmsUpScale64.Finite ∧ numerical64 rmsUpScale64 = (2 : ℚ) ^ (80 : Int) :=
  binary64_pos_zpow rmsUpScale64 1103 (by decide) (by decide) (by decide) (by decide)
private theorem one32_finite_val : Binary32.one.Finite ∧ numerical32 Binary32.one = 1 := by
  have h := normal_pos_word32_numerical Binary32.one.bits (by decide) (by decide)
  rw [show Binary32.one.bits.toNat = 0x3f800000 by decide] at h
  exact ⟨h.1, by rw [h.2]; norm_num⟩
private theorem rmsEpsLower_val : numerical32 rmsEpsRange.lower = (2 : ℚ) ^ (-34 : Int) := by
  have h := (normal_pos_word32_numerical rmsEpsRange.lower.bits (by decide) (by decide)).2
  rw [show rmsEpsRange.lower.bits.toNat = 0x2e800000 by decide] at h; rw [h]; norm_num
private theorem kappaUpper_val : numerical32 kappaRange.upper = (2 : ℚ) ^ (10 : Int) := by
  have h := (normal_pos_word32_numerical kappaRange.upper.bits (by decide) (by decide)).2
  rw [show kappaRange.upper.bits.toNat = 0x44800000 by decide] at h; rw [h]; norm_num
private theorem weightUpper_val :
    numerical32 weightDomain.range.upper = (2 : ℚ) ^ (16 : Int) := by
  have h := (normal_pos_word32_numerical weightDomain.range.upper.bits (by decide) (by decide)).2
  rw [show weightDomain.range.upper.bits.toNat = 0x47800000 by decide] at h; rw [h]; norm_num
private theorem weightLower_val :
    numerical32 weightDomain.range.lower = -((2 : ℚ) ^ (16 : Int)) := by
  rw [numerical32_fieldUnits weightDomain.range.lower weightDomain.range.lowerFinite,
    model_word32_sign,
    show (weightDomain.range.lower.bits &&& 2147483648 != 0) = true by decide,
    show weightDomain.range.lower.magnitude = 143 * 2 ^ 23 by decide]
  simp only [↓reduceIte, signCoefficient]
  have hFields := fieldUnits_fields 23 143 0 (by decide)
  rw [Nat.add_zero] at hFields
  rw [hFields, ite_eq_right (by decide : (143 : Nat) ≠ 0), Nat.add_zero]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← zpow_natCast (2 : ℚ) 23, ← zpow_natCast (2 : ℚ) 142, neg_mul, one_mul, neg_mul,
    mul_assoc, ← zpow_add₀ two_ne_zero,
    ← zpow_add₀ two_ne_zero]
  norm_num
private theorem binary32_abs_lt_pow128 (x : Binary32) (hf : x.Finite) :
    |numerical32 x| < (2 : ℚ) ^ (128 : Int) := by
  rw [numerical32_abs_units x hf]
  have hMagLt : x.magnitude < 255 * 2 ^ 23 := hf
  let e := x.magnitude / 2 ^ 23; let f := x.magnitude % 2 ^ 23
  have he : e < 255 := by omega
  have hfLt : f < 2 ^ 23 := Nat.mod_lt _ (by decide)
  have hDecomp : x.magnitude = e * 2 ^ 23 + f := by
    have := Nat.div_add_mod x.magnitude (2 ^ 23); omega
  have hUnitsLt : fieldUnits 23 x.magnitude < 2 ^ 24 * 2 ^ 253 := by
    rw [hDecomp, fieldUnits_fields 23 e f hfLt]
    by_cases he0 : e = 0
    · rw [ite_eq_left he0]
      exact Nat.lt_of_lt_of_le hfLt (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos 253)))
    · rw [ite_eq_right he0]
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega : 2 ^ 23 + f < 2 ^ 24)
        (Nat.two_pow_pos _)) (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (Nat.le_of_lt Nat.one_lt_two) (by omega)))
  have hUnitsQ : (fieldUnits 23 x.magnitude : ℚ) < (2 : ℚ) ^ (277 : Int) := by
    have hNat : ((fieldUnits 23 x.magnitude : Nat) : ℚ) < ((2 ^ 24 * 2 ^ 253 : Nat) : ℚ) := by
      exact_mod_cast hUnitsLt
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero] at hNat
  calc
    (fieldUnits 23 x.magnitude : ℚ) * (2 : ℚ) ^ (-149 : Int)
      < (2 : ℚ) ^ (277 : Int) * (2 : ℚ) ^ (-149 : Int) :=
        mul_lt_mul_of_pos_right hUnitsQ (zpow_pos zero_lt_two _)
    _ = (2 : ℚ) ^ (128 : Int) := zpow_mul_zpow_rat 277 (-149) 128 (by omega)
private theorem binary32_nonzero_ge_pow_neg149 (x : Binary32) (hf : x.Finite)
    (hne : numerical32 x ≠ 0) : (2 : ℚ) ^ (-149 : Int) ≤ |numerical32 x| := by
  have hAbsNe : |numerical32 x| ≠ 0 := abs_ne_zero.mpr hne
  rw [numerical32_abs_units x hf] at hAbsNe ⊢
  have hNe0 : fieldUnits 23 x.magnitude ≠ 0 := by intro h0; apply hAbsNe; rw [h0]; simp
  have hGe1 : (1 : ℚ) ≤ (fieldUnits 23 x.magnitude : ℚ) := by
    exact_mod_cast Nat.pos_of_ne_zero hNe0
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hGe1 (le_of_lt (zpow_pos zero_lt_two (-149 : Int)))
private theorem abs32_mag (x : Binary32) : (abs32 x).magnitude = x.magnitude := by
  unfold Binary32.magnitude abs32
  have hAnd : (x.bits &&& 0x7fffffff) &&& 0x7fffffff = x.bits &&& 0x7fffffff := by
    apply UInt32.toBitVec_inj.mp; simp [BitVec.and_assoc]
  rw [hAnd]
private theorem abs32_finite (x : Binary32) (hf : x.Finite) : (abs32 x).Finite := by
  unfold Binary32.Finite at hf ⊢; rwa [abs32_mag]
private theorem abs32_numerical (x : Binary32) (hf : x.Finite) :
    numerical32 (abs32 x) = |numerical32 x| := by
  rw [numerical32_fieldUnits (abs32 x) (abs32_finite x hf), numerical32_abs_units x hf,
    model_word32_sign, abs32_mag]
  have hBit0 : (abs32 x).bits &&& 2147483648 = 0 := by
    apply UInt32.toBitVec_inj.mp; simp only [abs32, UInt32.toBitVec_and, BitVec.and_assoc]
    have hZ : (0x7fffffff : UInt32).toBitVec &&& (2147483648 : UInt32).toBitVec = 0#32 := by decide
    rw [hZ, BitVec.and_zero]; rfl
  rw [hBit0]; simp [signCoefficient]
private theorem binary64_fits_of_local (u : UnpackedFloat) (exact : ℚ) (limit : Int)
    (hLo : 0 ≤ limit) (hHi : limit ≤ 900) (hNorm : ModelNormalized Format.binary64 u)
    (hExact : |exact| ≤ (2 : ℚ) ^ limit)
    (hErr : |unpackedValue u - exact| ≤ (2 : ℚ) ^ limit) :
    ModelFits Format.binary64 u := by
  refine model_fits_of_value_bound Format.binary64 u (model_normalized_finite _ _ hNorm)
    (limit + 1) (by simp only [Format.exponentBias]; omega) ?_
  have hTri := abs_add_le (unpackedValue u - exact) exact
  rw [sub_add_cancel] at hTri
  rw [zpow_succ_rat limit, two_mul]
  exact le_trans hTri (add_le_add hErr hExact)
private theorem binary64_half_local_le {e limit : ℚ} {L : Int}
    (hL : e ≤ (2 : ℚ) ^ (max (L + 1 - Format.binary64.mantissaBits)
      Format.binary64.minExponent) / 2)
    (hLo : 0 ≤ L) (heq : limit = (2 : ℚ) ^ L) : e ≤ limit := by
  have hPow := zpow_le_zpow_right₀ (one_le_two (α := ℚ))
    (by simp only [Format.mantissaBits, Format.minExponent]; omega :
      max (L + 1 - Format.binary64.mantissaBits) Format.binary64.minExponent ≤ L)
  rw [heq]
  exact le_trans hL (le_trans (div_le_div_of_nonneg_right hPow zero_le_two)
    (half_le_self (le_of_lt (zpow_pos zero_lt_two L))))
private theorem binary64_add_finite_of_bound (left right : Binary64)
    (leftFinite : left.Finite) (rightFinite : right.Finite) (limit : Int)
    (hLo : 0 ≤ limit) (hHi : limit ≤ 900)
    (bound : |numerical64 left + numerical64 right| ≤ (2 : ℚ) ^ limit) :
    (left.add right).Finite := by
  have hLocal := model_add_dyadic_local Format.binary64 (decoded64 left) (decoded64 right)
    (canonical64 left leftFinite).2.1 (canonical64 right rightFinite).2.1 limit bound
  have hFits := binary64_fits_of_local _ _ limit hLo hHi hLocal.1 bound
    (binary64_half_local_le hLocal.2 hLo rfl)
  have hDec := model_add64_decoded left right leftFinite rightFinite hLocal.1 hFits
  exact (model_decoded64_finite _).mp (hDec ▸ model_normalized_finite _ _ hLocal.1)
private theorem binary64_mul_finite_of_bound (left right : Binary64)
    (leftFinite : left.Finite) (rightFinite : right.Finite) (limit : Int)
    (hLo : 0 ≤ limit) (hHi : limit ≤ 900)
    (bound : |numerical64 left * numerical64 right| ≤ (2 : ℚ) ^ limit) :
    (left.mul right).Finite := by
  have hLocal := model_mul_dyadic_local Format.binary64 (decoded64 left) (decoded64 right)
    (canonical64 left leftFinite).2.1 (canonical64 right rightFinite).2.1 limit bound
  have hFits := binary64_fits_of_local _ _ limit hLo hHi hLocal.1 bound
    (binary64_half_local_le hLocal.2 hLo rfl)
  have hDec := model_mul64_decoded left right leftFinite rightFinite hLocal.1 hFits
  exact (model_decoded64_finite _).mp (hDec ▸ model_normalized_finite _ _ hLocal.1)
private theorem binary64_div_finite_of_bound (left right : Binary64)
    (leftFinite : left.Finite) (rightFinite : right.Finite)
    (nonzero : numerical64 right ≠ 0) (limit : Int) (hLo : 0 ≤ limit) (hHi : limit ≤ 900)
    (bound : |numerical64 left / numerical64 right| ≤ (2 : ℚ) ^ limit) :
    (left.div right).Finite := by
  have hLocal := model_div_dyadic_local Format.binary64 (decoded64 left) (decoded64 right)
    (canonical64 left leftFinite).2.1 (canonical64 right rightFinite).2.1 nonzero limit bound
  have hErr : |unpackedValue (UnpackedFloat.div Format.binary64 (decoded64 left) (decoded64 right))
      - (numerical64 left / numerical64 right)| ≤ (2 : ℚ) ^ limit := by
    have hL2 : |unpackedValue (UnpackedFloat.div Format.binary64 (decoded64 left) (decoded64 right))
        - (numerical64 left / numerical64 right)| ≤
        2 * (2 : ℚ) ^ (max (limit + 1 - Format.binary64.mantissaBits)
          Format.binary64.minExponent) := hLocal.2
    have hPow := zpow_le_zpow_right₀ (one_le_two (α := ℚ))
      (by simp only [Format.mantissaBits, Format.minExponent]; omega :
        max (limit + 1 - Format.binary64.mantissaBits) Format.binary64.minExponent ≤ limit - 1)
    have hTwo : 2 * (2 : ℚ) ^ (limit - 1) = (2 : ℚ) ^ limit := by
      have := (zpow_succ_rat (limit - 1)).symm; rwa [show limit - 1 + 1 = limit by omega] at this
    exact le_trans hL2 (hTwo ▸ mul_le_mul_of_nonneg_left hPow zero_le_two)
  have hFits := binary64_fits_of_local _ _ limit hLo hHi hLocal.1 bound hErr
  have hDec := model_div64_decoded left right leftFinite rightFinite hLocal.1 hFits
  exact (model_decoded64_finite _).mp (hDec ▸ model_normalized_finite _ _ hLocal.1)
private theorem roundNearestEven_binary64_self (x : Binary64) (hf : x.Finite) :
    roundNearestEven Format.binary64 (numerical64 x : ℝ) = (numerical64 x : ℝ) :=
  roundNearestEven_exact Format.binary64 (decoded64 x) (canonical64 x hf).2.1
private theorem roundNearestEven_binary32_self (x : Binary32) (hf : x.Finite) :
    roundNearestEven Format.binary32 (numerical32 x : ℝ) = (numerical32 x : ℝ) :=
  roundNearestEven_exact Format.binary32 (decoded32 x) (canonical32 x hf).2.1
private theorem roundNearestEven_zpow64 (k : Int) (hk : -1074 ≤ k) :
    roundNearestEven Format.binary64 ((2 : ℝ) ^ k) = (2 : ℝ) ^ k :=
  roundNearestEven_zpow Format.binary64 k (by
    simp only [Format.minExponent, Format.mantissaBits]; omega)
private theorem roundNearestEven_zpow32 (k : Int) (hk : -149 ≤ k) :
    roundNearestEven Format.binary32 ((2 : ℝ) ^ k) = (2 : ℝ) ^ k :=
  roundNearestEven_zpow Format.binary32 k (by
    simp only [Format.minExponent, Format.mantissaBits]; omega)
private theorem binary64_add_nonneg_mono (a b : Binary64) (ha : a.Finite) (hb : b.Finite)
    (hab : (a.add b).Finite) (ha0 : 0 ≤ numerical64 a) (hb0 : 0 ≤ numerical64 b) :
    0 ≤ numerical64 (a.add b) ∧
      numerical64 a ≤ numerical64 (a.add b) ∧
      numerical64 b ≤ numerical64 (a.add b) := by
  have hr := binary64_add_roundNearestEven a b ha hb hab
  have ha0r : (0 : ℝ) ≤ (numerical64 a : ℝ) := Rat.cast_nonneg.mpr ha0
  have hb0r : (0 : ℝ) ≤ (numerical64 b : ℝ) := Rat.cast_nonneg.mpr hb0
  refine ⟨?_, ?_, ?_⟩
  · apply (Rat.cast_nonneg (K := ℝ)).mp; rw [hr]
    exact roundNearestEven_nonneg Format.binary64 (add_nonneg ha0r hb0r)
  · apply (Rat.cast_le (K := ℝ)).mp; rw [hr]
    conv_lhs => rw [← roundNearestEven_binary64_self a ha]
    exact roundNearestEven_mono Format.binary64 (le_add_of_nonneg_right hb0r)
  · apply (Rat.cast_le (K := ℝ)).mp; rw [hr]
    conv_lhs => rw [← roundNearestEven_binary64_self b hb]
    exact roundNearestEven_mono Format.binary64 (le_add_of_nonneg_left ha0r)
private theorem binary64_mul_nonneg (a b : Binary64) (ha : a.Finite) (hb : b.Finite)
    (hab : (a.mul b).Finite) (ha0 : 0 ≤ numerical64 a) (hb0 : 0 ≤ numerical64 b) :
    0 ≤ numerical64 (a.mul b) := by
  apply (Rat.cast_nonneg (K := ℝ)).mp; rw [binary64_mul_roundNearestEven a b ha hb hab]
  exact roundNearestEven_nonneg Format.binary64
    (mul_nonneg (Rat.cast_nonneg.mpr ha0) (Rat.cast_nonneg.mpr hb0))
private theorem binary64_div_nonneg (a b : Binary64) (ha : a.Finite) (hb : b.Finite)
    (hbPos : 0 < numerical64 b) (hab : (a.div b).Finite) (ha0 : 0 ≤ numerical64 a) :
    0 ≤ numerical64 (a.div b) := by
  apply (Rat.cast_nonneg (K := ℝ)).mp
  rw [binary64_div_roundNearestEven a b ha hb (ne_of_gt hbPos) hab]
  exact roundNearestEven_nonneg Format.binary64
    (div_nonneg (Rat.cast_nonneg.mpr ha0) (le_of_lt (Rat.cast_pos.mpr hbPos)))
private theorem round64_le_zpow {y : Binary64} {x : ℝ} (k : Int) (hk : -1074 ≤ k)
    (hEq : (numerical64 y : ℝ) = roundNearestEven Format.binary64 x) (hle : x ≤ (2 : ℝ) ^ k) :
    numerical64 y ≤ (2 : ℚ) ^ k := by
  apply (Rat.cast_le (K := ℝ)).mp; rw [hEq, Rat.cast_zpow, Rat.cast_ofNat]
  have hM := roundNearestEven_mono Format.binary64 hle
  rwa [roundNearestEven_zpow64 k hk] at hM
private theorem round64_ge_zpow {y : Binary64} {x : ℝ} (k : Int) (hk : -1074 ≤ k)
    (hEq : (numerical64 y : ℝ) = roundNearestEven Format.binary64 x) (hge : (2 : ℝ) ^ k ≤ x) :
    (2 : ℚ) ^ k ≤ numerical64 y := by
  apply (Rat.cast_le (K := ℝ)).mp; rw [hEq, Rat.cast_zpow, Rat.cast_ofNat]
  have hM := roundNearestEven_mono Format.binary64 hge
  rwa [roundNearestEven_zpow64 k hk] at hM
private theorem binary64_mul_nonneg_le_zpow (a b : Binary64) (ha : a.Finite) (hb : b.Finite)
    (ha0 : 0 ≤ numerical64 a) (hb0 : 0 ≤ numerical64 b) (k : Int)
    (hLo : 0 ≤ k) (hHi : k ≤ 900)
    (hle : numerical64 a * numerical64 b ≤ (2 : ℚ) ^ k) :
    (a.mul b).Finite ∧ 0 ≤ numerical64 (a.mul b) ∧
      numerical64 (a.mul b) ≤ (2 : ℚ) ^ k := by
  have hAbs : |numerical64 a * numerical64 b| ≤ (2 : ℚ) ^ k := by
    rwa [abs_of_nonneg (mul_nonneg ha0 hb0)]
  have hFin := binary64_mul_finite_of_bound a b ha hb k hLo hHi hAbs
  exact ⟨hFin, binary64_mul_nonneg a b ha hb hFin ha0 hb0,
    round64_le_zpow k (by omega) (binary64_mul_roundNearestEven a b ha hb hFin)
      (by rw [← Rat.cast_mul]; exact cast_le_zpow hle)⟩
private theorem round64_abs_le_zpow {y : Binary64} {x : ℝ} (k : Int) (hk : -1074 ≤ k)
    (hEq : (numerical64 y : ℝ) = roundNearestEven Format.binary64 x) (hle : |x| ≤ (2 : ℝ) ^ k) :
    |numerical64 y| ≤ (2 : ℚ) ^ k := by
  have hEx := roundNearestEven_zpow64 k hk
  rw [abs_le] at hle
  refine abs_le.mpr ⟨?_, ?_⟩
  · apply (Rat.cast_le (K := ℝ)).mp; rw [Rat.cast_neg, Rat.cast_zpow, Rat.cast_ofNat, hEq, ← hEx,
      ← roundNearestEven_neg]
    exact roundNearestEven_mono Format.binary64 hle.1
  · apply (Rat.cast_le (K := ℝ)).mp; rw [Rat.cast_zpow, Rat.cast_ofNat, hEq, ← hEx]
    exact roundNearestEven_mono Format.binary64 hle.2
private theorem round32_abs_le_zpow {y : Binary32} {x : ℝ} (k : Int) (hk : -149 ≤ k)
    (hEq : (numerical32 y : ℝ) = roundNearestEven Format.binary32 x) (hle : |x| ≤ (2 : ℝ) ^ k) :
    |numerical32 y| ≤ (2 : ℚ) ^ k := by
  have hEx := roundNearestEven_zpow32 k hk
  rw [abs_le] at hle
  refine abs_le.mpr ⟨?_, ?_⟩
  · apply (Rat.cast_le (K := ℝ)).mp; rw [Rat.cast_neg, Rat.cast_zpow, Rat.cast_ofNat, hEq, ← hEx,
      ← roundNearestEven_neg]
    exact roundNearestEven_mono Format.binary32 hle.1
  · apply (Rat.cast_le (K := ℝ)).mp; rw [Rat.cast_zpow, Rat.cast_ofNat, hEq, ← hEx]
    exact roundNearestEven_mono Format.binary32 hle.2
private theorem binary64_add_signed_linear_step (a b : Binary64) (ha : a.Finite) (hb : b.Finite)
    (k M : Nat) (E : Int) (hE : 1 ≤ E) (hM : M ≤ 51) (hTop : (M : Int) + E ≤ 900)
    (hk : k + 1 ≤ 2 ^ M) (hA : |numerical64 a| ≤ (k : ℚ) * (2 : ℚ) ^ E)
    (hB : |numerical64 b| ≤ (2 : ℚ) ^ (E - 1)) :
    (a.add b).Finite ∧ |numerical64 (a.add b)| ≤ ((k + 1 : Nat) : ℚ) * (2 : ℚ) ^ E := by
  have hE1 : (2 : ℚ) ^ E = 2 * (2 : ℚ) ^ (E - 1) := by
    have := zpow_succ_rat (E - 1); rwa [show E - 1 + 1 = E by omega] at this
  have hKLe : ((k + 1 : Nat) : ℚ) ≤ (2 : ℚ) ^ (M : Int) := by
    have hNat : ((k + 1 : Nat) : ℚ) ≤ ((2 ^ M : Nat) : ℚ) := by exact_mod_cast hk
    rwa [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast] at hNat
  have hSumQ : |numerical64 a + numerical64 b| ≤ (2 : ℚ) ^ ((M : Int) + E) := by
    have hBLeE : |numerical64 b| ≤ (2 : ℚ) ^ E :=
      le_trans hB (zpow_le_zpow_right₀ one_le_two (by omega))
    have h1 : |numerical64 a + numerical64 b| ≤ ((k + 1 : Nat) : ℚ) * (2 : ℚ) ^ E := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact le_trans (abs_add_le _ _) (add_le_add hA hBLeE)
    exact le_trans h1 (by
      rw [← zpow_mul_zpow_rat M E ((M : Int) + E) rfl]
      exact mul_le_mul_of_nonneg_right hKLe (le_of_lt (zpow_pos zero_lt_two E)))
  have hFin := binary64_add_finite_of_bound a b ha hb ((M : Int) + E) (by omega) hTop hSumQ
  refine ⟨hFin, ?_⟩
  have hr := binary64_add_roundNearestEven a b ha hb hFin
  have hLoc := roundAt64_local ((numerical64 a : ℝ) + (numerical64 b : ℝ)) ((M : Int) + E)
    (by rw [← Rat.cast_add, ← Rat.cast_abs]; exact cast_le_zpow hSumQ) (by omega)
  have hErrLe : (2 : ℝ) ^ ((M : Int) + E - 52) / 2 ≤ (2 : ℝ) ^ (E - 1) :=
    le_trans (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ one_le_two (by omega)) zero_le_two)
      (half_le_self (le_of_lt (zpow_pos zero_lt_two (E - 1))))
  have hAR : |(numerical64 a : ℝ)| ≤ (k : ℝ) * (2 : ℝ) ^ E := by
    have h := Rat.cast_le (K := ℝ).mpr hA
    rwa [Rat.cast_abs, Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat] at h
  have hBR : |(numerical64 b : ℝ)| ≤ (2 : ℝ) ^ (E - 1) := by
    rw [← Rat.cast_abs]; exact cast_le_zpow hB
  have hER : (2 : ℝ) ^ E = 2 * (2 : ℝ) ^ (E - 1) := by
    conv_lhs => rw [show E = 1 + (E - 1) by omega]
    rw [zpow_add₀ two_ne_zero, zpow_one]
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_abs, hr, Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat,
    Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hTri := abs_add_le
    (roundNearestEven Format.binary64 ((numerical64 a : ℝ) + (numerical64 b : ℝ)) -
      ((numerical64 a : ℝ) + (numerical64 b : ℝ)))
    ((numerical64 a : ℝ) + (numerical64 b : ℝ))
  rw [sub_add_cancel] at hTri
  have hSumR := le_trans (abs_add_le (numerical64 a : ℝ) (numerical64 b : ℝ))
    (add_le_add hAR hBR)
  have hComb := le_trans hTri (add_le_add (le_trans hLoc hErrLe) hSumR)
  rwa [add_comm ((2 : ℝ) ^ (E - 1)), add_assoc, ← two_mul, ← hER] at hComb
private theorem binary64_add_linear_step (a b : Binary64) (ha : a.Finite) (hb : b.Finite)
    (ha0 : 0 ≤ numerical64 a) (hb0 : 0 ≤ numerical64 b)
    (k M : Nat) (E : Int) (hE : 1 ≤ E) (hM : M ≤ 51) (hTop : (M : Int) + E ≤ 900)
    (hk : k + 1 ≤ 2 ^ M) (hA : numerical64 a ≤ (k : ℚ) * (2 : ℚ) ^ E)
    (hB : numerical64 b ≤ (2 : ℚ) ^ (E - 1)) :
    (a.add b).Finite ∧ 0 ≤ numerical64 (a.add b) ∧ numerical64 a ≤ numerical64 (a.add b) ∧
      numerical64 b ≤ numerical64 (a.add b) ∧
      numerical64 (a.add b) ≤ ((k + 1 : Nat) : ℚ) * (2 : ℚ) ^ E := by
  have hS := binary64_add_signed_linear_step a b ha hb k M E hE hM hTop hk
    (by rwa [abs_of_nonneg ha0]) (by rwa [abs_of_nonneg hb0])
  have hM := binary64_add_nonneg_mono a b ha hb hS.1 ha0 hb0
  exact ⟨hS.1, hM.1, hM.2.1, hM.2.2, (abs_of_nonneg hM.1) ▸ hS.2⟩
private theorem narrow_zpow_bounds (y : Binary64) (hyFin : y.Finite)
    (lo hi : Int) (hlo : -149 ≤ lo) (hloHi : lo ≤ hi) (hhi : hi ≤ 127)
    (hGe : (2 : ℚ) ^ lo ≤ numerical64 y) (hLe : numerical64 y ≤ (2 : ℚ) ^ hi) :
    (Conversion.narrow y).Finite ∧ (2 : ℚ) ^ lo ≤ numerical32 (Conversion.narrow y) ∧
      numerical32 (Conversion.narrow y) ≤ (2 : ℚ) ^ hi := by
  have hyPos : (0 : ℚ) < numerical64 y := lt_of_lt_of_le (zpow_pos zero_lt_two _) hGe
  have hNarrowFin : (Conversion.narrow y).Finite := narrow_finite_of_abs_lt y hyFin (by
    rw [abs_of_pos (Rat.cast_pos.mpr hyPos)]
    exact lt_of_le_of_lt (cast_le_zpow hLe) (zpow_le_binary32_thresh hi hhi))
  have hEq := narrow_roundNearestEven y hyFin hNarrowFin
  refine ⟨hNarrowFin, ?_, ?_⟩
  · apply (Rat.cast_le (K := ℝ)).mp; rw [hEq, Rat.cast_zpow, Rat.cast_ofNat]
    have hM := roundNearestEven_mono Format.binary32 (cast_zpow_le hGe)
    rwa [roundNearestEven_zpow32 lo hlo] at hM
  · apply (Rat.cast_le (K := ℝ)).mp; rw [hEq, Rat.cast_zpow, Rat.cast_ofNat]
    have hM := roundNearestEven_mono Format.binary32 (cast_le_zpow hLe)
    rwa [roundNearestEven_zpow32 hi (by omega)] at hM
private theorem sqrt_zpow_bounds (v : Binary32) (hvFin : v.Finite)
    (a b a2 b2 : Int) (ha : -70 ≤ a) (hab : a ≤ b) (ha2 : a2 = 2 * a) (hb2 : b2 = 2 * b)
    (hGe : (2 : ℚ) ^ a2 ≤ numerical32 v) (hLe : numerical32 v ≤ (2 : ℚ) ^ b2) :
    (Portable.sqrt v).Finite ∧ (2 : ℚ) ^ a ≤ numerical32 (Portable.sqrt v) ∧
      numerical32 (Portable.sqrt v) ≤ (2 : ℚ) ^ b := by
  have hSqrt := sqrt_exact_rounded v hvFin (le_trans (le_of_lt (zpow_pos zero_lt_two _)) hGe)
  refine ⟨hSqrt.1, ?_, ?_⟩
  · apply (Rat.cast_le (K := ℝ)).mp; rw [hSqrt.2, Rat.cast_zpow, Rat.cast_ofNat]
    have hPow : ((2 : ℝ) ^ a) ^ 2 = (2 : ℝ) ^ a2 := by
      rw [sq, ← zpow_add₀ two_ne_zero, ha2]; congr 1; omega
    have hLeR : (2 : ℝ) ^ a ≤ Real.sqrt (numerical32 v : ℝ) := by
      rw [← Real.sqrt_sq (le_of_lt (zpow_pos zero_lt_two a)), hPow]
      exact Real.sqrt_le_sqrt (cast_zpow_le hGe)
    have hM := roundNearestEven_mono Format.binary32 hLeR
    rwa [roundNearestEven_zpow32 a (by omega)] at hM
  · apply (Rat.cast_le (K := ℝ)).mp; rw [hSqrt.2, Rat.cast_zpow, Rat.cast_ofNat]
    have hPow : ((2 : ℝ) ^ b) ^ 2 = (2 : ℝ) ^ b2 := by
      rw [sq, ← zpow_add₀ two_ne_zero, hb2]; congr 1; omega
    have hLeR : Real.sqrt (numerical32 v : ℝ) ≤ (2 : ℝ) ^ b := by
      rw [← Real.sqrt_sq (le_of_lt (zpow_pos zero_lt_two b)), hPow]
      exact Real.sqrt_le_sqrt (cast_le_zpow hLe)
    have hM := roundNearestEven_mono Format.binary32 hLeR
    rwa [roundNearestEven_zpow32 b (by omega)] at hM
private theorem roundNearestEven32_le_two_mul (x : ℝ) (hx : 0 ≤ x) :
    roundNearestEven Format.binary32 x ≤ 2 * x := by
  by_cases hBig : (2 : ℝ) ^ (-126 : Int) ≤ x
  · have hRel := roundAt32_relative x; rw [abs_of_nonneg hx, abs_le] at hRel
    have hPow150 : (1 : ℝ) / 2 ^ 150 = (2 : ℝ) ^ (-150 : Int) := by
      rw [one_div, ← zpow_natCast, ← zpow_neg]; rfl
    have hSmall : (1 : ℝ) / 2 ^ 150 ≤ x / 2 := by
      rw [hPow150]
      have h1 : (2 : ℝ) ^ (-150 : Int) ≤ (2 : ℝ) ^ (-126 : Int) / 2 := by
        rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ two_ne_zero]
        exact zpow_le_zpow_right₀ one_le_two (by decide)
      exact le_trans h1 (div_le_div_of_nonneg_right hBig zero_le_two)
    have hSmall2 : x / 16777216 ≤ x / 2 :=
      div_le_div_of_nonneg_left hx zero_lt_two (by norm_num)
    have hErr : roundNearestEven Format.binary32 x - x ≤ x := by
      have hSum := add_le_add hSmall2 hSmall
      rw [add_halves] at hSum
      exact le_trans hRel.2 hSum
    exact sub_le_iff_le_add.mp hErr |>.trans_eq (two_mul x).symm
  · by_cases hTiny : x ≤ (2 : ℝ) ^ (-150 : Int)
    · have hMono := roundNearestEven_mono Format.binary32 hTiny
      have hHalfZero : roundNearestEven Format.binary32 ((2 : ℝ) ^ (-150 : Int)) = 0 := by
        have hCexp : cexp Format.binary32 ((2 : ℝ) ^ (-150 : Int)) = -149 := by
          simp only [cexp, ne_of_gt (zpow_pos (zero_lt_two (α := ℝ)) (-150 : Int)),
            ↓reduceIte, binade_zpow, Format.targetExponent, Format.minExponent,
            Format.mantissaBits]; omega
        unfold roundNearestEven; rw [hCexp]
        have hMul : (2 : ℝ) ^ (-150 : Int) * (2 : ℝ) ^ (-(-149 : Int)) = 1 / 2 := by
          rw [← zpow_add₀ two_ne_zero, show (-150 : Int) + -(-149) = -1 by decide, zpow_neg_one,
            one_div]
        have hFl : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
        have hTie : nearestEvenInt (1 / 2 : ℝ) = 0 := by
          unfold nearestEvenInt; rw [hFl]; norm_num
        rw [hMul, hTie, Int.cast_zero, zero_mul]
      exact le_trans (hHalfZero ▸ hMono) (mul_nonneg zero_le_two hx)
    · have hGt : (2 : ℝ) ^ (-150 : Int) < x := lt_of_not_ge hTiny
      have hLt : x < (2 : ℝ) ^ (-126 : Int) := lt_of_not_ge hBig
      have hxPos : 0 < x := lt_trans (zpow_pos zero_lt_two _) hGt
      have hBinLt : binade x < -126 := by
        have h1 := (binade_spec x (ne_of_gt hxPos)).1; rw [abs_of_pos hxPos] at h1
        exact (zpow_lt_zpow_iff_right₀ one_lt_two).mp (lt_of_le_of_lt h1 hLt)
      have hCexp : cexp Format.binary32 x = -149 := by
        simp only [cexp, ne_of_gt hxPos, ↓reduceIte, Format.targetExponent, Format.minExponent,
          Format.mantissaBits]; omega
      have hErr := roundNearestEven_half_ulp Format.binary32 x
      have hUlp : ulp Format.binary32 x / 2 = (2 : ℝ) ^ (-150 : Int) := by
        rw [ulp, hCexp, div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ two_ne_zero]; rfl
      rw [hUlp, abs_le] at hErr
      exact (sub_le_iff_le_add.mp (le_trans hErr.2 (le_of_lt hGt))).trans_eq (two_mul x).symm
private theorem dim64_finite_val (d : Nat) (hdBound : d ≤ maxDim) :
    (Binary64.ofUInt64 d.toUInt64).Finite ∧
      numerical64 (Binary64.ofUInt64 d.toUInt64) = (d : ℚ) := by
  have hdLt64 : d < 2 ^ 64 := by unfold maxDim at hdBound; omega
  have hdEq : d.toUInt64.toNat = d := by simp only [Nat.toUInt64, UInt64.toNat_ofNat_of_lt' hdLt64]
  have hdLt53 : d.toUInt64.toNat < 2 ^ 53 := by rw [hdEq]; unfold maxDim at hdBound; omega
  have hFin : (Binary64.ofUInt64 d.toUInt64).Finite := by
    unfold Binary64.Finite Binary64.magnitude; rw [UInt64.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_left (ofUInt64_word_bound d.toUInt64 hdLt53)
  exact ⟨hFin, by rw [numerical64_ofUInt64 d.toUInt64 hdLt53, hdEq]⟩
private theorem widen_sq_props (xi : Binary32) (hf : xi.Finite) :
    let sq := (Conversion.widen xi).mul (Conversion.widen xi)
    sq.Finite ∧ 0 ≤ numerical64 sq ∧ numerical64 sq ≤ (2 : ℚ) ^ (256 : Int) := by
  have hWFin := Conversion.widen_finite xi hf; have hWVal := numerical_widen_exact xi hf
  have hXAbs := binary32_abs_lt_pow128 xi hf
  have hSqExact : |numerical64 (Conversion.widen xi) * numerical64 (Conversion.widen xi)| ≤
      (2 : ℚ) ^ (256 : Int) := by
    rw [hWVal, abs_mul]
    have hSq := mul_le_mul (le_of_lt hXAbs) (le_of_lt hXAbs) (abs_nonneg _)
      (le_of_lt (zpow_pos zero_lt_two _))
    rwa [zpow_mul_zpow_rat 128 128 256 (by omega)] at hSq
  have hSqFin := binary64_mul_finite_of_bound _ _ hWFin hWFin 256 (by decide) (by decide) hSqExact
  have hSqEq := binary64_mul_roundNearestEven _ _ hWFin hWFin hSqFin
  refine ⟨hSqFin, ?_, round64_le_zpow 256 (by decide) hSqEq
    (by rw [← Rat.cast_mul]; exact cast_le_zpow (abs_le.mp hSqExact).2)⟩
  apply (Rat.cast_nonneg (K := ℝ)).mp; rw [hSqEq]
  exact roundNearestEven_nonneg Format.binary64 (mul_self_nonneg _)
private theorem rmsSumSq64_fold_aux {d : Nat} (x : Vector Binary32 d)
    (hFin : ∀ i : Fin d, (x[i]'i.isLt).Finite) :
    ∀ (indices : List (Fin d)) (acc : Binary64),
      acc.Finite → 0 ≤ numerical64 acc → indices.length ≤ maxDim →
      numerical64 acc ≤ ((maxDim - indices.length : Nat) : ℚ) * (2 : ℚ) ^ (257 : Int) →
      let res := indices.foldl (fun a i => rmsSumSq64Step a (x[i]'i.isLt)) acc
      res.Finite ∧ 0 ≤ numerical64 res ∧ numerical64 acc ≤ numerical64 res ∧
        numerical64 res ≤ (maxDim : ℚ) * (2 : ℚ) ^ (257 : Int) ∧
        ∀ i ∈ indices,
          numerical64 ((Conversion.widen (x[i]'i.isLt)).mul (Conversion.widen (x[i]'i.isLt))) ≤
            numerical64 res := by
  intro indices
  induction indices with
  | nil =>
    intro acc hF h0 _ hHi
    exact ⟨hF, h0, le_refl _,
      by simpa only [List.foldl_nil, List.length_nil, Nat.sub_zero] using hHi,
      fun _ hM => False.elim (List.not_mem_nil hM)⟩
  | cons idx rest ih =>
    intro acc hAccFin hAcc0 hLen hAccHi
    have hSq := widen_sq_props (x[idx]'idx.isLt) (hFin idx)
    have hLenSucc : rest.length + 1 ≤ maxDim := by simpa only [List.length_cons] using hLen
    have hStep := binary64_add_linear_step acc _ hAccFin hSq.1 hAcc0 hSq.2.1
      (maxDim - (rest.length + 1)) 13 257 (by decide) (by decide) (by decide)
      (by unfold maxDim at *; omega) (by simpa only [List.length_cons] using hAccHi) hSq.2.2
    have hRest := ih (rmsSumSq64Step acc (x[idx]'idx.isLt)) hStep.1 hStep.2.1 (by omega)
      (by rw [show maxDim - rest.length = maxDim - (rest.length + 1) + 1 by omega]
          exact hStep.2.2.2.2)
    exact ⟨hRest.1, hRest.2.1, le_trans hStep.2.2.1 hRest.2.2.1, hRest.2.2.2.1, fun j hj =>
      (List.mem_cons.mp hj).elim (fun h => by subst h; exact le_trans hStep.2.2.2.1 hRest.2.2.1)
        (hRest.2.2.2.2 j)⟩

theorem rmsSumSq64_finite_nonneg_and_dom {d : Nat} (hdBound : d ≤ maxDim)
    (x : Vector Binary32 d) (hFin : ∀ i : Fin d, (x[i]'i.isLt).Finite) :
    (rmsSumSq64 x).Finite ∧
      0 ≤ numerical64 (rmsSumSq64 x) ∧
      numerical64 (rmsSumSq64 x) ≤ (maxDim : ℚ) * (2 : ℚ) ^ (257 : Int) ∧
      ∀ i : Fin d,
        numerical64 ((Conversion.widen (x[i]'i.isLt)).mul (Conversion.widen (x[i]'i.isLt))) ≤
          numerical64 (rmsSumSq64 x) := by
  have hAux := rmsSumSq64_fold_aux x hFin (List.finRange d) zero64 zero64_finite
    (by rw [zero64_numerical]) (by rw [List.length_finRange]; exact hdBound) (by
      rw [zero64_numerical]
      exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (zpow_pos zero_lt_two _)))
  exact ⟨hAux.1, hAux.2.1, hAux.2.2.2.1, fun i => hAux.2.2.2.2 i (List.mem_finRange i)⟩

private theorem rmsMeanSq64_props {d : Nat} (hdPos : 0 < d) (hdBound : d ≤ maxDim)
    (x : Vector Binary32 d) (hFin : ∀ i : Fin d, (x[i]'i.isLt).Finite) :
    let meanSq := (rmsSumSq64 x).div (Binary64.ofUInt64 d.toUInt64)
    meanSq.Finite ∧ 0 ≤ numerical64 meanSq ∧
      numerical64 meanSq ≤ (2 : ℚ) ^ (270 : Int) := by
  have hSum := rmsSumSq64_finite_nonneg_and_dom hdBound x hFin
  have hDim := dim64_finite_val d hdBound
  have hdGe1 : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hdPos
  have hdPosQ : (0 : ℚ) < numerical64 (Binary64.ofUInt64 d.toUInt64) :=
    hDim.2.symm ▸ lt_of_lt_of_le zero_lt_one hdGe1
  have hDivBound : |numerical64 (rmsSumSq64 x) / numerical64 (Binary64.ofUInt64 d.toUInt64)| ≤
      (2 : ℚ) ^ (270 : Int) := by
    rw [abs_of_nonneg (div_nonneg hSum.2.1 (le_of_lt hdPosQ)), hDim.2]
    have hLeSum := div_le_self hSum.2.1 hdGe1
    have hMax : (maxDim : ℚ) * (2 : ℚ) ^ (257 : Int) = (2 : ℚ) ^ (270 : Int) := by
      rw [maxDim_eq_pow13_rat]; exact zpow_mul_zpow_rat 13 257 270 (by omega)
    exact le_trans hLeSum (hMax ▸ hSum.2.2.1)
  have hMeanFin := binary64_div_finite_of_bound _ _ hSum.1 hDim.1 (ne_of_gt hdPosQ) 270
    (by decide) (by decide) hDivBound
  have hMean0 := binary64_div_nonneg _ _ hSum.1 hDim.1 hdPosQ hMeanFin hSum.2.1
  have hMeanHi := round64_le_zpow 270 (by decide)
    (binary64_div_roundNearestEven _ _ hSum.1 hDim.1 (ne_of_gt hdPosQ) hMeanFin)
    (by rw [← Rat.cast_div]; exact cast_le_zpow (abs_le.mp hDivBound).2)
  exact ⟨hMeanFin, hMean0, hMeanHi⟩

theorem rmsMeanSqPlusEps64_finite_and_pos {d : Nat} (hdPos : 0 < d) (hdBound : d ≤ maxDim)
    (x : Vector Binary32 d) (hFin : ∀ i : Fin d, (x[i]'i.isLt).Finite) (eps : RmsEps32) :
    let rad := rmsMeanSqPlusEps64 x hdPos eps
    rad.Finite ∧ numerical32 eps.value ≤ numerical64 rad ∧
      (2 : ℚ) ^ (-34 : Int) ≤ numerical64 rad ∧
      0 < numerical64 rad ∧ numerical64 rad ≤ (2 : ℚ) ^ (272 : Int) ∧
      numerical64 ((rmsSumSq64 x).div (Binary64.ofUInt64 d.toUInt64)) ≤ numerical64 rad := by
  have hMean := rmsMeanSq64_props hdPos hdBound x hFin
  set meanSq := (rmsSumSq64 x).div (Binary64.ofUInt64 d.toUInt64)
  have hEpsFin := eps.legal.1
  have hEpsLo : (2 : ℚ) ^ (-34 : Int) ≤ numerical32 eps.value := by
    rw [← rmsEpsLower_val]
    exact (numerical32_order rmsEpsRange.lower eps.value rmsEpsRange.lowerFinite hEpsFin).mpr
      eps.legal.2.1
  have hEpsHi : numerical32 eps.value ≤ 1 := by
    rw [← one32_finite_val.2]
    exact (numerical32_order eps.value rmsEpsRange.upper hEpsFin rmsEpsRange.upperFinite).mpr
      eps.legal.2.2
  have hEpsPos : (0 : ℚ) < numerical32 eps.value :=
    lt_of_lt_of_le (zpow_pos zero_lt_two _) hEpsLo
  have hEpsWFin := Conversion.widen_finite eps.value hEpsFin
  have hEpsWVal := numerical_widen_exact eps.value hEpsFin
  have hAddBound : |numerical64 meanSq + numerical64 (Conversion.widen eps.value)| ≤
      (2 : ℚ) ^ (271 : Int) := by
    rw [hEpsWVal, abs_of_nonneg (add_nonneg hMean.2.1 (le_of_lt hEpsPos))]
    rw [show (2 : ℚ) ^ (271 : Int) = 2 * (2 : ℚ) ^ (270 : Int) from zpow_succ_rat 270, two_mul]
    exact add_le_add hMean.2.2 (le_trans hEpsHi (one_le_zpow_rat (k := 270) (by decide)))
  have hRadFin := binary64_add_finite_of_bound meanSq _ hMean.1 hEpsWFin 271 (by decide)
    (by decide) hAddBound
  have hRadMono := binary64_add_nonneg_mono meanSq _ hMean.1 hEpsWFin hRadFin hMean.2.1
    (by rw [hEpsWVal]; exact le_of_lt hEpsPos)
  have hRadHi : numerical64 (meanSq.add (Conversion.widen eps.value)) ≤ (2 : ℚ) ^ (272 : Int) :=
    round64_le_zpow 272 (by decide)
      (binary64_add_roundNearestEven meanSq _ hMean.1 hEpsWFin hRadFin)
      (by
        rw [← Rat.cast_add]
        exact le_trans (cast_le_zpow (abs_le.mp hAddBound).2)
          (zpow_le_zpow_right₀ one_le_two (by decide)))
  unfold rmsMeanSqPlusEps64; dsimp only
  have hEpsLe :
      numerical32 eps.value ≤ numerical64 (meanSq.add (Conversion.widen eps.value)) :=
    hEpsWVal ▸ hRadMono.2.2
  exact ⟨hRadFin, hEpsLe, le_trans hEpsLo hEpsLe,
    lt_of_lt_of_le (zpow_pos zero_lt_two _) (le_trans hEpsLo hEpsLe), hRadHi, hRadMono.2.1⟩
private theorem rad_less_thresh_lt (rad : Binary64) (hFin : rad.Finite)
    (hT : rad.less rmsScaleThreshold64 = true) : numerical64 rad < (2 : ℚ) ^ (120 : Int) := by
  have h := numerical64_less rad rmsScaleThreshold64 hFin rmsScaleThreshold64_finite_val.1
  rw [hT] at h; have := decide_eq_true_iff.mp h.symm; rwa [rmsScaleThreshold64_finite_val.2] at this
private theorem rad_less_thresh_ge (rad : Binary64) (hFin : rad.Finite)
    (hF : rad.less rmsScaleThreshold64 = false) : (2 : ℚ) ^ (120 : Int) ≤ numerical64 rad := by
  have h := numerical64_less rad rmsScaleThreshold64 hFin rmsScaleThreshold64_finite_val.1
  rw [hF] at h; have := decide_eq_false_iff_not.mp h.symm
  rw [rmsScaleThreshold64_finite_val.2] at this; exact le_of_not_gt this
private theorem rmsDenomOfRad64_large_bounds (rad : Binary64) (hRadFin : rad.Finite)
    (hGe120 : (2 : ℚ) ^ (120 : Int) ≤ numerical64 rad)
    (hHi : numerical64 rad ≤ (2 : ℚ) ^ (272 : Int))
    (hNotSmall : rad.less rmsScaleThreshold64 = false) :
    (rmsDenomOfRad64 rad).Finite ∧
      (2 : ℚ) ^ (60 : Int) ≤ numerical64 (rmsDenomOfRad64 rad) ∧
      numerical64 (rmsDenomOfRad64 rad) ≤ (2 : ℚ) ^ (136 : Int) := by
  have hScaleLo : (2 : ℚ) ^ (-40 : Int) ≤ numerical64 rad * numerical64 rmsDownScale64 := by
    rw [rmsDownScale64_finite_val.2, ← zpow_mul_zpow_rat 120 (-160) (-40) (by omega)]
    exact mul_le_mul_of_nonneg_right hGe120 (le_of_lt (zpow_pos zero_lt_two _))
  have hScaleHi : numerical64 rad * numerical64 rmsDownScale64 ≤ (2 : ℚ) ^ (112 : Int) := by
    rw [rmsDownScale64_finite_val.2, ← zpow_mul_zpow_rat 272 (-160) 112 (by omega)]
    exact mul_le_mul_of_nonneg_right hHi (le_of_lt (zpow_pos zero_lt_two _))
  have hScaled := binary64_mul_nonneg_le_zpow rad rmsDownScale64 hRadFin
    rmsDownScale64_finite_val.1 (le_trans (le_of_lt (zpow_pos zero_lt_two _)) hGe120)
    (by rw [rmsDownScale64_finite_val.2]; exact le_of_lt (zpow_pos zero_lt_two _))
    112 (by decide) (by decide) hScaleHi
  have hScaledEq := binary64_mul_roundNearestEven rad rmsDownScale64 hRadFin
    rmsDownScale64_finite_val.1 hScaled.1
  have hN := narrow_zpow_bounds (rad.mul rmsDownScale64) hScaled.1 (-40) 112
    (by decide) (by decide) (by decide)
    (round64_ge_zpow (-40) (by decide) hScaledEq
      (by rw [← Rat.cast_mul]; exact cast_zpow_le hScaleLo)) hScaled.2.2
  have hS := sqrt_zpow_bounds (Conversion.narrow (rad.mul rmsDownScale64)) hN.1 (-20) 56 (-40) 112
    (by decide) (by decide) (by omega) (by omega) hN.2.1 hN.2.2
  set s32 := Portable.sqrt (Conversion.narrow (rad.mul rmsDownScale64))
  have hWFin := Conversion.widen_finite s32 hS.1; have hWVal := numerical_widen_exact s32 hS.1
  have hUpLo : (2 : ℚ) ^ (60 : Int) ≤ numerical64 (Conversion.widen s32) *
      numerical64 rmsUpScale64 := by
    rw [hWVal, rmsUpScale64_finite_val.2, ← zpow_mul_zpow_rat (-20) 80 60 (by omega)]
    exact mul_le_mul_of_nonneg_right hS.2.1 (le_of_lt (zpow_pos zero_lt_two _))
  have hUpHi : numerical64 (Conversion.widen s32) * numerical64 rmsUpScale64 ≤
      (2 : ℚ) ^ (136 : Int) := by
    rw [hWVal, rmsUpScale64_finite_val.2, ← zpow_mul_zpow_rat 56 80 136 (by omega)]
    exact mul_le_mul_of_nonneg_right hS.2.2 (le_of_lt (zpow_pos zero_lt_two _))
  have hUp := binary64_mul_nonneg_le_zpow _ _ hWFin rmsUpScale64_finite_val.1
    (by rw [hWVal]; exact le_trans (le_of_lt (zpow_pos zero_lt_two _)) hS.2.1)
    (by rw [rmsUpScale64_finite_val.2]; exact le_of_lt (zpow_pos zero_lt_two _))
    136 (by decide) (by decide) hUpHi
  have hUpEq := binary64_mul_roundNearestEven _ _ hWFin rmsUpScale64_finite_val.1 hUp.1
  unfold rmsDenomOfRad64; rw [hNotSmall]; simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨hUp.1,
    round64_ge_zpow 60 (by decide) hUpEq
      (by rw [← Rat.cast_mul]; exact cast_zpow_le hUpLo), hUp.2.2⟩

theorem rmsDenom64_finite_and_pos {d : Nat} (hdPos : 0 < d) (hdBound : d ≤ maxDim)
    (x : Vector Binary32 d) (hFin : ∀ i : Fin d, (x[i]'i.isLt).Finite) (eps : RmsEps32) :
    let denom := rmsDenom64 x hdPos eps
    denom.Finite ∧ (2 : ℚ) ^ (-17 : Int) ≤ numerical64 denom ∧
      0 < numerical64 denom ∧ numerical64 denom ≤ (2 : ℚ) ^ (137 : Int) := by
  have hRad := rmsMeanSqPlusEps64_finite_and_pos hdPos hdBound x hFin eps
  set rad := rmsMeanSqPlusEps64 x hdPos eps
  change (rmsDenomOfRad64 rad).Finite ∧
    (2 : ℚ) ^ (-17 : Int) ≤ numerical64 (rmsDenomOfRad64 rad) ∧
    0 < numerical64 (rmsDenomOfRad64 rad) ∧
    numerical64 (rmsDenomOfRad64 rad) ≤ (2 : ℚ) ^ (137 : Int)
  by_cases hSmall : rad.less rmsScaleThreshold64 = true
  · have hN := narrow_zpow_bounds rad hRad.1 (-34) 120 (by decide) (by decide) (by decide)
      hRad.2.2.1 (le_of_lt (rad_less_thresh_lt rad hRad.1 hSmall))
    have hS := sqrt_zpow_bounds (Conversion.narrow rad) hN.1 (-17) 60 (-34) 120
      (by decide) (by decide) (by omega) (by omega) hN.2.1 hN.2.2
    unfold rmsDenomOfRad64; rw [hSmall]; simp only [↓reduceIte]
    have hW := numerical_widen_exact _ hS.1
    exact ⟨Conversion.widen_finite _ hS.1, by rw [hW]; exact hS.2.1,
      by rw [hW]; exact lt_of_lt_of_le (zpow_pos zero_lt_two _) hS.2.1,
      by rw [hW]; exact le_trans hS.2.2 (zpow_le_zpow_right₀ one_le_two (by decide))⟩
  · have hNotSmall := Bool.eq_false_iff.mpr hSmall
    have hL := rmsDenomOfRad64_large_bounds rad hRad.1
      (rad_less_thresh_ge rad hRad.1 hNotSmall) hRad.2.2.2.2.1 hNotSmall
    exact ⟨hL.1,
      le_trans (zpow_le_zpow_right₀ one_le_two (by decide : (-17 : Int) ≤ 60)) hL.2.1,
      lt_of_lt_of_le (zpow_pos zero_lt_two _) hL.2.1,
      le_trans hL.2.2 (zpow_le_zpow_right₀ one_le_two (by decide : (136 : Int) ≤ 137))⟩

private theorem rmsNorm_output_finite_bound {d : Nat} (hdPos : 0 < d) (hdBound : d ≤ maxDim)
    (x : Vector Binary32 d) (hFin : ∀ i : Fin d, (x[i]'i.isLt).Finite) (eps : RmsEps32)
    (i : Fin d) :
    ((rmsNorm x hdPos eps)[i]'i.isLt).Finite ∧
      |numerical32 ((rmsNorm x hdPos eps)[i]'i.isLt)| ≤ (2 : ℚ) ^ (90 : Int) := by
  have hDenom := rmsDenom64_finite_and_pos hdPos hdBound x hFin eps
  have hRad := rmsMeanSqPlusEps64_finite_and_pos hdPos hdBound x hFin eps
  have hMean := rmsMeanSq64_props hdPos hdBound x hFin
  have hSum := rmsSumSq64_finite_nonneg_and_dom hdBound x hFin
  set denom := rmsDenom64 x hdPos eps; set rad := rmsMeanSqPlusEps64 x hdPos eps
  set xi := x[i]'i.isLt
  have hWFin := Conversion.widen_finite xi (hFin i)
  have hWVal := numerical_widen_exact xi (hFin i)
  have hXAbs := binary32_abs_lt_pow128 xi (hFin i)
  have hRatioBound : |numerical64 (Conversion.widen xi) / numerical64 denom| ≤
      (2 : ℚ) ^ (90 : Int) := by
    rw [hWVal, abs_div, abs_of_pos hDenom.2.2.1]
    by_cases hSmall : rad.less rmsScaleThreshold64 = true
    · have hLt120 := rad_less_thresh_lt rad hRad.1 hSmall
      have hXLt70 : |numerical32 xi| < (2 : ℚ) ^ (70 : Int) := by
        by_contra hGe
        have hGe70 : (2 : ℚ) ^ (70 : Int) ≤ |numerical32 xi| := le_of_not_gt hGe
        have hSq := widen_sq_props xi (hFin i)
        have hSqGe140 : (2 : ℚ) ^ (140 : Int) ≤
            numerical64 ((Conversion.widen xi).mul (Conversion.widen xi)) := by
          apply round64_ge_zpow 140 (by decide)
            (binary64_mul_roundNearestEven _ _ hWFin hWFin hSq.1)
          rw [← Rat.cast_mul]; apply cast_zpow_le; rw [hWVal]
          have h1 := mul_le_mul hGe70 hGe70 (le_of_lt (zpow_pos zero_lt_two _)) (abs_nonneg _)
          rwa [← abs_mul, abs_of_nonneg (mul_self_nonneg _),
            zpow_mul_zpow_rat 70 70 140 (by omega)] at h1
        have hDim := dim64_finite_val d hdBound
        have hdPosQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hdPos
        have hdLe8192 : (d : ℚ) ≤ (2 : ℚ) ^ (13 : Int) := cast_le_pow13_rat hdBound
        have hDivGe127 : (2 : ℚ) ^ (127 : Int) ≤
            numerical64 (rmsSumSq64 x) / numerical64 (Binary64.ofUInt64 d.toUInt64) := by
          rw [hDim.2, le_div_iff₀ hdPosQ]
          exact le_trans (mul_le_mul_of_nonneg_left hdLe8192 (le_of_lt (zpow_pos zero_lt_two _)))
            (by rw [zpow_mul_zpow_rat 127 13 140 (by omega)]
                exact le_trans hSqGe140 (hSum.2.2.2 i))
        have hMeanGe127 := round64_ge_zpow 127 (by decide)
          (binary64_div_roundNearestEven _ _ hSum.1 hDim.1
            (by rw [hDim.2]; exact ne_of_gt hdPosQ) hMean.1)
          (by rw [← Rat.cast_div]; exact cast_zpow_le hDivGe127)
        have h120Lt127 : (2 : ℚ) ^ (120 : Int) < (2 : ℚ) ^ (127 : Int) :=
          (zpow_lt_zpow_iff_right₀ one_lt_two).mpr (by decide)
        exact not_lt_of_ge (le_trans hMeanGe127 hRad.2.2.2.2.2) (lt_trans hLt120 h120Lt127)
      rw [div_le_iff₀ hDenom.2.2.1]
      exact le_trans (le_of_lt hXLt70) (le_trans (by
          rw [zpow_mul_zpow_rat 90 (-17) 73 (by omega)]
          exact zpow_le_zpow_right₀ one_le_two (by decide) :
            (2 : ℚ) ^ (70 : Int) ≤ (2 : ℚ) ^ (90 : Int) * (2 : ℚ) ^ (-17 : Int))
        (mul_le_mul_of_nonneg_left hDenom.2.1 (le_of_lt (zpow_pos zero_lt_two _))))
    · have hNotSmall := Bool.eq_false_iff.mpr hSmall
      have hL := rmsDenomOfRad64_large_bounds rad hRad.1
        (rad_less_thresh_ge rad hRad.1 hNotSmall) hRad.2.2.2.2.1 hNotSmall
      rw [div_le_iff₀ hDenom.2.2.1]
      exact le_trans (le_of_lt hXAbs) (le_trans (by
          rw [zpow_mul_zpow_rat 90 60 150 (by omega)]
          exact zpow_le_zpow_right₀ one_le_two (by decide) :
            (2 : ℚ) ^ (128 : Int) ≤ (2 : ℚ) ^ (90 : Int) * (2 : ℚ) ^ (60 : Int))
        (mul_le_mul_of_nonneg_left hL.2.1 (le_of_lt (zpow_pos zero_lt_two _))))
  have hDivFin := binary64_div_finite_of_bound _ _ hWFin hDenom.1 (ne_of_gt hDenom.2.2.1) 90
    (by decide) (by decide) hRatioBound
  have hDivAbsQ := round64_abs_le_zpow 90 (by decide)
    (binary64_div_roundNearestEven _ _ hWFin hDenom.1 (ne_of_gt hDenom.2.2.1) hDivFin)
    (by rw [← Rat.cast_div, ← Rat.cast_abs]; exact cast_le_zpow hRatioBound)
  have hDivAbs : |(numerical64 ((Conversion.widen xi).div denom) : ℝ)| ≤
      (2 : ℝ) ^ (90 : Int) := by
    rw [← Rat.cast_abs]; exact cast_le_zpow hDivAbsQ
  have hNarrowFin := narrow_finite_of_abs_lt _ hDivFin
    (lt_of_le_of_lt hDivAbs (zpow_le_binary32_thresh 90 (by decide)))
  have hNarrowAbs := round32_abs_le_zpow 90 (by decide)
    (narrow_roundNearestEven _ hDivFin hNarrowFin) hDivAbs
  simp only [rmsNorm, Fin.getElem_fin, Vector.getElem_ofFn]; exact ⟨hNarrowFin, hNarrowAbs⟩

theorem rmsNorm_output_finite {d : Nat} (hdPos : 0 < d) (hdBound : d ≤ maxDim)
    (x : Vector Binary32 d) (hFin : ∀ i : Fin d, (x[i]'i.isLt).Finite) (eps : RmsEps32)
    (i : Fin d) :
    ((rmsNorm x hdPos eps)[i]'i.isLt).Finite :=
  (rmsNorm_output_finite_bound hdPos hdBound x hFin eps i).1

noncomputable def rmsDenomReal {d : Nat} (x : Fin d → ℝ) (_ : 0 < d) (eps : ℝ) : ℝ :=
  Real.sqrt ((((List.finRange d).map (fun i => (x i) ^ 2)).sum) / (d : ℝ) + eps)
noncomputable def rmsNormReal {d : Nat} (x : Fin d → ℝ) (hd : 0 < d) (eps : ℝ) (i : Fin d) :
    ℝ := x i / rmsDenomReal x hd eps
private theorem list_sum_nonneg_and_mem {α : Type} (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∀ l : List α, 0 ≤ (l.map f).sum ∧ ∀ a ∈ l, f a ≤ (l.map f).sum
  | [] => ⟨le_refl 0, fun _ h => False.elim (List.not_mem_nil h)⟩
  | a :: rest => by
    have ih := list_sum_nonneg_and_mem f hf rest
    refine ⟨by simp only [List.map_cons, List.sum_cons]; exact add_nonneg (hf a) ih.1,
      fun b hb => ?_⟩
    simp only [List.map_cons, List.sum_cons]
    exact (List.mem_cons.mp hb).elim (fun h => by subst h; exact le_add_of_nonneg_right ih.1)
      (fun h => le_add_of_nonneg_of_le (hf a) (ih.2 b h))

theorem rmsNormReal_denom_pos {d : Nat} (x : Fin d → ℝ) (hd : 0 < d) (eps : ℝ)
    (heps : 0 < eps) : 0 < rmsDenomReal x hd eps := by
  unfold rmsDenomReal; apply Real.sqrt_pos.mpr
  have hSum := (list_sum_nonneg_and_mem (fun i => (x i) ^ 2) (fun i => sq_nonneg (x i))
    (List.finRange d)).1
  exact add_pos_of_nonneg_of_pos
    (div_nonneg hSum (le_of_lt (show (0 : ℝ) < (d : ℝ) by exact_mod_cast hd))) heps

theorem rmsNormReal_abs_le_sqrt_d {d : Nat} (x : Fin d → ℝ) (hd : 0 < d) (eps : ℝ)
    (heps : 0 < eps) (i : Fin d) : |rmsNormReal x hd eps i| ≤ Real.sqrt (d : ℝ) := by
  have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hDenPos := rmsNormReal_denom_pos x hd eps heps
  have hList := list_sum_nonneg_and_mem (fun j => (x j) ^ 2) (fun j => sq_nonneg (x j))
    (List.finRange d)
  have hDenSq : (x i) ^ 2 / (d : ℝ) ≤ (rmsDenomReal x hd eps) ^ 2 := by
    unfold rmsDenomReal
    rw [Real.sq_sqrt (add_nonneg (div_nonneg hList.1 (le_of_lt hdPos)) (le_of_lt heps))]
    exact le_add_of_le_of_nonneg
      (div_le_div_of_nonneg_right (hList.2 i (List.mem_finRange i)) (le_of_lt hdPos))
      (le_of_lt heps)
  have hSq : |x i| ^ 2 ≤ (Real.sqrt (d : ℝ) * rmsDenomReal x hd eps) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (le_of_lt hdPos), mul_comm (d : ℝ)]
    exact (div_le_iff₀ hdPos).mp hDenSq
  have hRhs0 : 0 ≤ Real.sqrt (d : ℝ) * rmsDenomReal x hd eps :=
    mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hDenPos)
  unfold rmsNormReal; rw [abs_div, abs_of_pos hDenPos, div_le_iff₀ hDenPos]
  exact (sq_le_sq₀ (abs_nonneg (x i)) hRhs0).mp hSq

noncomputable def obgdEffectiveStepReal (alpha kappa delta traceL1 : ℝ) : ℝ :=
  alpha / max 1 (kappa * |delta| * (traceL1 + 1))

theorem obgdEffectiveStepReal_bounds (alpha kappa delta traceL1 : ℝ) (hAlpha : 0 ≤ alpha) :
    0 ≤ obgdEffectiveStepReal alpha kappa delta traceL1 ∧
      obgdEffectiveStepReal alpha kappa delta traceL1 ≤ alpha := by
  unfold obgdEffectiveStepReal
  have h1 : 1 ≤ max 1 (kappa * |delta| * (traceL1 + 1)) := le_max_left _ _
  exact ⟨div_nonneg hAlpha (le_trans zero_le_one h1), div_le_self hAlpha h1⟩

theorem obgdEffectiveStepReal_overshoot_plus_one (alpha kappa delta traceL1 : ℝ)
    (hAlpha : 0 ≤ alpha) :
    obgdEffectiveStepReal alpha kappa delta traceL1 * (kappa * |delta| * (traceL1 + 1)) ≤
      alpha := by
  unfold obgdEffectiveStepReal; set m := kappa * |delta| * (traceL1 + 1)
  rw [div_mul_eq_mul_div, div_le_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left 1 m))]
  exact mul_le_mul_of_nonneg_left (le_max_right 1 m) hAlpha

theorem obgdEffectiveStepReal_overshoot (alpha kappa delta traceL1 : ℝ)
    (hAlpha : 0 ≤ alpha) (hKappa : 0 ≤ kappa) :
    obgdEffectiveStepReal alpha kappa delta traceL1 * (kappa * |delta| * traceL1) ≤ alpha :=
  le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (mul_nonneg hKappa (abs_nonneg delta)))
    (obgdEffectiveStepReal_bounds alpha kappa delta traceL1 hAlpha).1)
    (obgdEffectiveStepReal_overshoot_plus_one alpha kappa delta traceL1 hAlpha)

theorem obgdEffectiveStepReal_l1_update_bound (alpha kappa delta traceL1 : ℝ)
    (hAlpha : 0 ≤ alpha) (hKappaPos : 0 < kappa) :
    obgdEffectiveStepReal alpha kappa delta traceL1 * |delta| * traceL1 ≤ alpha / kappa := by
  have hOver := obgdEffectiveStepReal_overshoot alpha kappa delta traceL1 hAlpha
    (le_of_lt hKappaPos)
  rw [le_div_iff₀ hKappaPos, mul_assoc (obgdEffectiveStepReal alpha kappa delta traceL1),
    mul_assoc (obgdEffectiveStepReal alpha kappa delta traceL1),
    mul_comm (|delta| * traceL1) kappa, ← mul_assoc kappa]
  exact hOver

private theorem weight32_abs_le_pow16 (w : Weight32) :
    |numerical32 w.value| ≤ (2 : ℚ) ^ (16 : Int) := by
  have hLo := (numerical32_order weightDomain.range.lower w.value weightDomain.range.lowerFinite
    w.legal.1).mpr w.legal.2.1
  have hHi := (numerical32_order w.value weightDomain.range.upper w.legal.1
    weightDomain.range.upperFinite).mpr w.legal.2.2
  rw [weightLower_val] at hLo; rw [weightUpper_val] at hHi; exact abs_le.mpr ⟨hLo, hHi⟩
private theorem vectorL1_fold_aux {n : Nat} (values : Vector Weight32 n) :
    ∀ (indices : List (Fin n)) (acc : Binary64) (budget : Nat),
      acc.Finite → 0 ≤ numerical64 acc →
      numerical64 acc ≤ (budget : ℚ) * (2 : ℚ) ^ (17 : Int) →
      budget + indices.length ≤ 2 ^ 30 →
      let res := indices.foldl (fun a i => l1Sum64Step a (values[i]'i.isLt)) acc
      res.Finite ∧ 0 ≤ numerical64 res ∧
        numerical64 res ≤ ((budget + indices.length : Nat) : ℚ) * (2 : ℚ) ^ (17 : Int) := by
  intro indices
  induction indices with
  | nil =>
    intro acc budget hF h0 hHi _
    exact ⟨hF, h0, by simpa only [List.foldl_nil, List.length_nil, Nat.add_zero] using hHi⟩
  | cons idx rest ih =>
    intro acc budget hAccFin hAcc0 hAccHi hBnd
    set v := values[idx]'idx.isLt
    have hVFin := abs32_finite v.value v.legal.1
    have hWFin := Conversion.widen_finite _ hVFin
    have hWVal : numerical64 (Conversion.widen (abs32 v.value)) = |numerical32 v.value| := by
      rw [numerical_widen_exact _ hVFin, abs32_numerical _ v.legal.1]
    have hStep := binary64_add_linear_step acc (Conversion.widen (abs32 v.value))
      hAccFin hWFin hAcc0 (by rw [hWVal]; exact abs_nonneg _)
      budget 30 17 (by decide) (by decide) (by decide)
      (by simp only [List.length_cons] at hBnd; omega) hAccHi
      (by rw [hWVal]; exact weight32_abs_le_pow16 v)
    have hRest := ih (l1Sum64Step acc v) (budget + 1) hStep.1 hStep.2.1 hStep.2.2.2.2
      (by simp only [List.length_cons] at hBnd; omega)
    have hLenEq : budget + 1 + rest.length = budget + (idx :: rest).length := by
      simp only [List.length_cons]; omega
    exact ⟨hRest.1, hRest.2.1, by simpa only [List.foldl_cons, hLenEq] using hRest.2.2⟩
private theorem matrixL1_fold_aux {rows cols : Nat} (mat : Vector (Vector Weight32 cols) rows) :
    ∀ (indices : List (Fin rows)) (acc : Binary64) (budget : Nat),
      acc.Finite → 0 ≤ numerical64 acc →
      numerical64 acc ≤ (budget : ℚ) * (2 : ℚ) ^ (17 : Int) →
      budget + indices.length * cols ≤ 2 ^ 30 →
      let res := indices.foldl (fun a r => vectorL1 a (mat[r]'r.isLt)) acc
      res.Finite ∧ 0 ≤ numerical64 res ∧
        numerical64 res ≤
          ((budget + indices.length * cols : Nat) : ℚ) * (2 : ℚ) ^ (17 : Int) := by
  intro indices
  induction indices with
  | nil =>
    intro acc budget hF h0 hHi _
    exact ⟨hF, h0,
      by simpa only [List.foldl_nil, List.length_nil, Nat.zero_mul, Nat.add_zero] using hHi⟩
  | cons r rest ih =>
    intro acc budget hAccFin hAcc0 hAccHi hBnd
    have hRow := vectorL1_fold_aux (mat[r]'r.isLt) (List.finRange cols) acc budget hAccFin hAcc0
      hAccHi (by
        rw [List.length_finRange]; simp only [List.length_cons, Nat.succ_mul] at hBnd; omega)
    rw [List.length_finRange] at hRow
    have hRest := ih (vectorL1 acc (mat[r]'r.isLt)) (budget + cols) hRow.1 hRow.2.1 hRow.2.2 (by
      simp only [List.length_cons, Nat.succ_mul] at hBnd; omega)
    have hLenEq : budget + cols + rest.length * cols = budget + (r :: rest).length * cols := by
      simp only [List.length_cons, Nat.succ_mul]; omega
    exact ⟨hRest.1, hRest.2.1, by simpa only [List.foldl_cons, hLenEq] using hRest.2.2⟩

theorem tracesL1_finite_and_nonneg {shape : Shape}
    (eIn : Vector (Vector Weight32 shape.inputDim) shape.hiddenDim)
    (eBias : Vector Weight32 shape.hiddenDim)
    (eOut : Vector (Vector Weight32 shape.hiddenDim) shape.outputDim)
    (eOutBias : Vector Weight32 shape.outputDim) :
    (tracesL1 eIn eBias eOut eOutBias).Finite ∧ 0 ≤ numerical64 (tracesL1 eIn eBias eOut eOutBias) ∧
      numerical64 (tracesL1 eIn eBias eOut eOutBias) ≤ (2 : ℚ) ^ (164 : Int) := by
  have hi := shape.inputBound; have hh := shape.hiddenBound; have ho := shape.outputBound
  unfold maxDim at hi hh ho
  have h1 := Nat.mul_le_mul hh hi; have h2 := Nat.mul_le_mul ho hh
  have hP : shape.paramCount ≤ 2 ^ 30 := by unfold Shape.paramCount; omega
  have hA := matrixL1_fold_aux eIn (List.finRange shape.hiddenDim) zero64 0 zero64_finite
    (by rw [zero64_numerical]) (by rw [zero64_numerical]; simp)
    (by rw [List.length_finRange]; unfold Shape.paramCount at hP; omega)
  rw [List.length_finRange, Nat.zero_add] at hA
  have hB := vectorL1_fold_aux eBias (List.finRange shape.hiddenDim) _
    (shape.hiddenDim * shape.inputDim) hA.1 hA.2.1 hA.2.2
    (by rw [List.length_finRange]; unfold Shape.paramCount at hP; omega)
  rw [List.length_finRange] at hB
  have hC := matrixL1_fold_aux eOut (List.finRange shape.outputDim) _
    (shape.hiddenDim * shape.inputDim + shape.hiddenDim) hB.1 hB.2.1 hB.2.2
    (by rw [List.length_finRange]; unfold Shape.paramCount at hP; omega)
  rw [List.length_finRange] at hC
  have hD := vectorL1_fold_aux eOutBias (List.finRange shape.outputDim) _
    (shape.hiddenDim * shape.inputDim + shape.hiddenDim + shape.outputDim * shape.hiddenDim)
    hC.1 hC.2.1 hC.2.2 (by rw [List.length_finRange]; unfold Shape.paramCount at hP; omega)
  rw [List.length_finRange] at hD
  refine ⟨hD.1, hD.2.1, ?_⟩
  have hP30 : (shape.paramCount : ℚ) ≤ (2 : ℚ) ^ (30 : Int) := by
    have hQ : (shape.paramCount : ℚ) ≤ ((2 ^ 30 : Nat) : ℚ) := by exact_mod_cast hP
    rwa [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast] at hQ
  calc
    numerical64 (tracesL1 eIn eBias eOut eOutBias) ≤
        (shape.paramCount : ℚ) * (2 : ℚ) ^ (17 : Int) := hD.2.2
    _ ≤ (2 : ℚ) ^ (30 : Int) * (2 : ℚ) ^ (17 : Int) :=
        mul_le_mul_of_nonneg_right hP30 (le_of_lt (zpow_pos zero_lt_two _))
    _ = (2 : ℚ) ^ (47 : Int) := zpow_mul_zpow_rat 30 17 47 (by omega)
    _ ≤ (2 : ℚ) ^ (164 : Int) := zpow_le_zpow_right₀ one_le_two (by decide)
theorem stateTraceL1_finite_and_nonneg {shape : Shape} (state : TrunkState shape) :
    (stateTraceL1 state).Finite ∧ 0 ≤ numerical64 (stateTraceL1 state) ∧
      numerical64 (stateTraceL1 state) ≤ (2 : ℚ) ^ (164 : Int) :=
  tracesL1_finite_and_nonneg state.eIn state.eBias state.eOut state.eOutBias
private theorem unitRate32_bounds (r : UnitRate32) :
    0 ≤ numerical32 r.value ∧ numerical32 r.value ≤ 1 := by
  have hLo := (numerical32_order unitRange.lower r.value unitRange.lowerFinite r.legal.1).mpr
    r.legal.2.1
  have hHi := (numerical32_order r.value unitRange.upper r.legal.1 unitRange.upperFinite).mpr
    r.legal.2.2
  rw [show unitRange.lower = .zero from rfl, zero32_numerical] at hLo
  rw [show unitRange.upper = .one from rfl, one32_finite_val.2] at hHi; exact ⟨hLo, hHi⟩
private theorem obgdKappa32_bounds (k : ObGDKappa32) :
    1 ≤ numerical32 k.value ∧ numerical32 k.value ≤ (2 : ℚ) ^ (10 : Int) := by
  have hLo := (numerical32_order kappaRange.lower k.value kappaRange.lowerFinite k.legal.1).mpr
    k.legal.2.1
  have hHi := (numerical32_order k.value kappaRange.upper k.legal.1 kappaRange.upperFinite).mpr
    k.legal.2.2
  rw [show kappaRange.lower = .one from rfl, one32_finite_val.2] at hLo
  rw [kappaUpper_val] at hHi; exact ⟨hLo, hHi⟩
private theorem round64_rel_lo {y : Binary64} {x : ℝ}
    (hEq : (numerical64 y : ℝ) = roundNearestEven Format.binary64 x)
    (hx : (2 : ℝ) ^ (-1022 : Int) ≤ x) :
    (1 - (2 : ℝ) ^ (-53 : Int)) * x ≤ (numerical64 y : ℝ) := by
  have hx0 : 0 ≤ x := le_trans (le_of_lt (zpow_pos zero_lt_two _)) hx
  have hErr := roundAt64_rel x (by rwa [abs_of_nonneg hx0])
  rw [abs_of_nonneg hx0, abs_le] at hErr
  rw [sub_mul, one_mul, hEq]
  exact sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp hErr.1)
private theorem round64_rel_hi {y : Binary64} {x : ℝ}
    (hEq : (numerical64 y : ℝ) = roundNearestEven Format.binary64 x)
    (hx : (2 : ℝ) ^ (-1022 : Int) ≤ x) :
    (numerical64 y : ℝ) ≤ (1 + (2 : ℝ) ^ (-53 : Int)) * x := by
  have hx0 : 0 ≤ x := le_trans (le_of_lt (zpow_pos zero_lt_two _)) hx
  have hErr := roundAt64_rel x (by rwa [abs_of_nonneg hx0])
  rw [abs_of_nonneg hx0, abs_le] at hErr
  rw [add_mul, one_mul, hEq, add_comm x]
  exact sub_le_iff_le_add.mp hErr.2
private theorem real_cube_mul3 (c a b d : ℝ) :
    c ^ 3 * (a * b * d) = (c * a) * ((c * b) * (c * d)) := by
  rw [pow_succ, pow_two, mul_mul_mul_comm (c * c) c (a * b) d, mul_mul_mul_comm c c a b, mul_assoc]
private theorem obgd_factor_bound :
    (1 + (2 : ℝ) ^ (-53 : Int)) / (1 - (2 : ℝ) ^ (-53 : Int)) ^ 3 ≤ 1 + (2 : ℝ) ^ (-49 : Int) := by
  set e : ℝ := (2 : ℝ) ^ (-53 : Int)
  have he0 : 0 ≤ e := le_of_lt (zpow_pos zero_lt_two _)
  have heQ : e ≤ 1 / 4 := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : Int) by
      rw [one_div, show (4 : ℝ) = (2 : ℝ) ^ (2 : Nat) by norm_num, ← zpow_natCast, ← zpow_neg]; rfl]
    exact zpow_le_zpow_right₀ one_le_two (by decide)
  have hcPos : 0 < 1 - e := sub_pos.mpr (lt_of_le_of_lt heQ (by norm_num))
  rw [div_le_iff₀ (pow_pos hcPos 3)]
  have h16e : (2 : ℝ) ^ (-49 : Int) = 16 * e := by
    rw [show (-49 : Int) = 4 + (-53) by decide, zpow_add₀ two_ne_zero]
    norm_num [e]
  rw [h16e]
  have hCube : 1 - 3 * e ≤ (1 - e) ^ 3 := by
    have hDiff : (1 - e) ^ 3 - (1 - 3 * e) = e ^ 2 * (3 - e) := by ring
    have h3e : (0 : ℝ) ≤ 3 - e := sub_nonneg.mpr (le_trans heQ (by norm_num))
    exact sub_nonneg.mp (hDiff ▸ mul_nonneg (sq_nonneg e) h3e)
  have h13 : 0 ≤ 1 + 16 * e := add_nonneg zero_le_one (mul_nonneg (by norm_num) he0)
  have hMul := mul_le_mul_of_nonneg_left hCube h13
  have hLow : 1 + e ≤ (1 + 16 * e) * (1 - 3 * e) := by
    have hDiff : (1 + 16 * e) * (1 - 3 * e) - (1 + e) = 12 * e * (1 - 4 * e) := by ring
    have h4e : 4 * e ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left heQ (by norm_num : (0 : ℝ) ≤ 4)
      rwa [show (4 : ℝ) * (1 / 4) = 1 by norm_num] at hm
    exact sub_nonneg.mp (hDiff ▸ mul_nonneg (mul_nonneg (by norm_num) he0) (sub_nonneg.mpr h4e))
  exact le_trans hLow hMul

private theorem obgdEffectiveStep64_core (alpha : UnitRate32) (kappa : ObGDKappa32)
    (delta : Binary32) (traceL1 : Binary64)
    (hDeltaFin : delta.Finite) (hTraceFin : traceL1.Finite)
    (hTrace0 : 0 ≤ numerical64 traceL1)
    (hTraceHi : numerical64 traceL1 ≤ (2 : ℚ) ^ (164 : Int)) :
    let step64 := obgdEffectiveStep64 alpha.value kappa.value delta traceL1
    step64.Finite ∧
      0 ≤ numerical64 step64 ∧
      numerical64 step64 ≤ numerical32 alpha.value ∧
      ((numerical64 step64 : ℚ) : ℝ) *
        ((numerical32 kappa.value : ℝ) * |(numerical32 delta : ℝ)| *
          ((numerical64 traceL1 : ℝ) + 1)) ≤
        (1 + (2 : ℝ) ^ (-49 : Int)) * (numerical32 alpha.value : ℝ) := by
  have hAlphaFin := alpha.legal.1; have hKappaFin := kappa.legal.1
  have hAlphaB := unitRate32_bounds alpha; have hKappaB := obgdKappa32_bounds kappa
  have hAlphaNotNeg : alpha.value.less .zero = false := by
    rw [numerical32_less alpha.value .zero hAlphaFin zero32_finite, zero32_numerical]
    exact decide_eq_false (not_lt.mpr hAlphaB.1)
  have hKappaNotLt1 : kappa.value.less .one = false := by
    rw [numerical32_less kappa.value .one hKappaFin one32_finite_val.1, one32_finite_val.2]
    exact decide_eq_false (not_lt.mpr hKappaB.1)
  have hTraceNotNeg : traceL1.less zero64 = false := by
    rw [numerical64_less traceL1 zero64 hTraceFin zero64_finite, zero64_numerical]
    exact decide_eq_false (not_lt.mpr hTrace0)
  have hUnfold :
      obgdEffectiveStep64 alpha.value kappa.value delta traceL1 =
        let absDelta := Conversion.widen (abs32 delta)
        let zPlusOne := traceL1.add one64
        let scaled := (Conversion.widen kappa.value).mul (absDelta.mul zPlusOne)
        let denom := if one64.less scaled then scaled else one64
        (Conversion.widen alpha.value).div denom := by
    simp only [obgdEffectiveStep64, hAlphaFin, hKappaFin, hDeltaFin, hTraceFin,
      hAlphaNotNeg, hKappaNotLt1, hTraceNotNeg, decide_true, Bool.not_true, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte]
  rw [hUnfold]; dsimp only
  set absDelta := Conversion.widen (abs32 delta)
  set zPlusOne := traceL1.add one64
  set prod1 := absDelta.mul zPlusOne
  set scaled := (Conversion.widen kappa.value).mul prod1
  set denom := if one64.less scaled then scaled else one64
  set res := (Conversion.widen alpha.value).div denom
  have hAbsDFin := Conversion.widen_finite _ (abs32_finite delta hDeltaFin)
  have hAbsDVal : numerical64 absDelta = |numerical32 delta| := by
    rw [numerical_widen_exact _ (abs32_finite delta hDeltaFin), abs32_numerical delta hDeltaFin]
  have hAbsD0 : 0 ≤ numerical64 absDelta := by rw [hAbsDVal]; exact abs_nonneg _
  have hAbsDHi : numerical64 absDelta < (2 : ℚ) ^ (128 : Int) := by
    rw [hAbsDVal]; exact binary32_abs_lt_pow128 delta hDeltaFin
  have hZ1Bound : |numerical64 traceL1 + numerical64 one64| ≤ (2 : ℚ) ^ (165 : Int) := by
    rw [one64_finite_val.2, abs_of_nonneg (add_nonneg hTrace0 zero_le_one),
      show (165 : Int) = 164 + 1 by decide, zpow_succ_rat 164, two_mul]
    exact add_le_add hTraceHi (one_le_zpow_rat (k := 164) (by decide))
  have hZ1Fin := binary64_add_finite_of_bound traceL1 one64 hTraceFin one64_finite_val.1 165
    (by decide) (by decide) hZ1Bound
  have hZ1Mono := binary64_add_nonneg_mono traceL1 one64 hTraceFin one64_finite_val.1 hZ1Fin
    hTrace0 (by rw [one64_finite_val.2]; exact zero_le_one)
  have hZ1Ge1 : 1 ≤ numerical64 zPlusOne := one64_finite_val.2 ▸ hZ1Mono.2.2
  have hZ1Hi := round64_le_zpow 165 (by decide)
    (binary64_add_roundNearestEven traceL1 one64 hTraceFin one64_finite_val.1 hZ1Fin)
    (by rw [← Rat.cast_add]; exact cast_le_zpow (abs_le.mp hZ1Bound).2)
  have hZ1Nonneg : 0 ≤ numerical64 zPlusOne := le_trans zero_le_one hZ1Ge1
  have hP1 := binary64_mul_nonneg_le_zpow absDelta zPlusOne hAbsDFin hZ1Fin hAbsD0 hZ1Nonneg
    293 (by decide) (by decide) (by
      rw [← zpow_mul_zpow_rat 128 165 293 (by omega)]
      exact mul_le_mul (le_of_lt hAbsDHi) hZ1Hi hZ1Nonneg (le_of_lt (zpow_pos zero_lt_two _)))
  have hKWFin := Conversion.widen_finite kappa.value hKappaFin
  have hKWVal := numerical_widen_exact kappa.value hKappaFin
  have hSc := binary64_mul_nonneg_le_zpow _ prod1 hKWFin hP1.1
    (by rw [hKWVal]; exact le_trans zero_le_one hKappaB.1) hP1.2.1
    303 (by decide) (by decide) (by
      rw [hKWVal, ← zpow_mul_zpow_rat 10 293 303 (by omega)]
      exact mul_le_mul hKappaB.2 hP1.2.2 hP1.2.1 (le_of_lt (zpow_pos zero_lt_two _)))
  have hDenInfo : denom.Finite ∧ 1 ≤ numerical64 denom ∧
      numerical64 scaled ≤ numerical64 denom ∧
      numerical64 denom ≤ (2 : ℚ) ^ (303 : Int) := by
    have hLess := numerical64_less one64 scaled one64_finite_val.1 hSc.1
    by_cases hGt : one64.less scaled = true
    · simp only [denom, hGt, ↓reduceIte]; rw [hGt] at hLess
      have h1Lt : 1 < numerical64 scaled := by
        have := decide_eq_true_iff.mp hLess.symm; rwa [one64_finite_val.2] at this
      exact ⟨hSc.1, le_of_lt h1Lt, le_refl _, hSc.2.2⟩
    · have hF := Bool.eq_false_iff.mpr hGt
      simp only [denom, hF, Bool.false_eq_true, ↓reduceIte]; rw [hF] at hLess
      have hLe1 : numerical64 scaled ≤ 1 := by
        have := decide_eq_false_iff_not.mp hLess.symm; rw [one64_finite_val.2] at this
        exact not_lt.mp this
      refine ⟨one64_finite_val.1, le_of_eq one64_finite_val.2.symm,
        by rwa [one64_finite_val.2], ?_⟩
      rw [one64_finite_val.2]; exact one_le_zpow_rat (by decide)
  have hDenPos : 0 < numerical64 denom := lt_of_lt_of_le zero_lt_one hDenInfo.2.1
  have hAWFin := Conversion.widen_finite alpha.value hAlphaFin
  have hAWVal := numerical_widen_exact alpha.value hAlphaFin
  have hDivBound : |numerical64 (Conversion.widen alpha.value) / numerical64 denom| ≤
      (2 : ℚ) ^ (0 : Int) := by
    rw [hAWVal, abs_of_nonneg (div_nonneg hAlphaB.1 (le_of_lt hDenPos)), zpow_zero]
    exact le_trans (div_le_self hAlphaB.1 hDenInfo.2.1) hAlphaB.2
  have hResFin := binary64_div_finite_of_bound _ _ hAWFin hDenInfo.1 (ne_of_gt hDenPos) 0
    (by decide) (by decide) hDivBound
  have hRes0 := binary64_div_nonneg _ _ hAWFin hDenInfo.1 hDenPos hResFin
    (by rw [hAWVal]; exact hAlphaB.1)
  have hResLeAlpha : numerical64 res ≤ numerical32 alpha.value := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [binary64_div_roundNearestEven _ _ hAWFin hDenInfo.1 (ne_of_gt hDenPos) hResFin, ← hAWVal]
    conv_rhs => rw [← roundNearestEven_binary64_self (Conversion.widen alpha.value) hAWFin]
    exact roundNearestEven_mono Format.binary64
      (div_le_self (by rw [hAWVal]; exact Rat.cast_nonneg.mpr hAlphaB.1)
        (by exact_mod_cast hDenInfo.2.1))
  refine ⟨hResFin, hRes0, hResLeAlpha, ?_⟩
  by_cases hZero : numerical32 alpha.value = 0 ∨ numerical32 delta = 0
  · rcases hZero with hA0 | hD0
    · rw [le_antisymm (hA0 ▸ hResLeAlpha) hRes0, hA0]
      simp only [Rat.cast_zero, zero_mul, mul_zero, le_refl]
    · rw [hD0]; simp only [Rat.cast_zero, abs_zero, mul_zero, zero_mul]
      exact mul_nonneg (add_nonneg zero_le_one (le_of_lt (zpow_pos zero_lt_two _)))
        (Rat.cast_nonneg.mpr hAlphaB.1)
  · have hAPos : (2 : ℚ) ^ (-149 : Int) ≤ numerical32 alpha.value := by
      have h1 := binary32_nonzero_ge_pow_neg149 alpha.value hAlphaFin (fun h => hZero (Or.inl h))
      rwa [abs_of_nonneg hAlphaB.1] at h1
    have hDPos := binary32_nonzero_ge_pow_neg149 delta hDeltaFin (fun h => hZero (Or.inr h))
    have hT0R : (0 : ℝ) ≤ (numerical64 traceL1 : ℝ) := Rat.cast_nonneg.mpr hTrace0
    have hZ1Ge1R : (1 : ℝ) ≤ (numerical64 zPlusOne : ℝ) := by exact_mod_cast hZ1Ge1
    have hKGe1R : (1 : ℝ) ≤ (numerical32 kappa.value : ℝ) := by exact_mod_cast hKappaB.1
    have hDPosR : (2 : ℝ) ^ (-149 : Int) ≤ |(numerical32 delta : ℝ)| := by
      rw [← Rat.cast_abs]; exact cast_zpow_le hDPos
    set c : ℝ := 1 - (2 : ℝ) ^ (-53 : Int)
    have hHalfLeC : (1 / 2 : ℝ) ≤ c := by
      have hLe : (2 : ℝ) ^ (-53 : Int) ≤ (2 : ℝ) ^ (-1 : Int) :=
        zpow_le_zpow_right₀ one_le_two (by decide)
      rw [zpow_neg_one, ← one_div] at hLe
      exact le_sub_iff_add_le.mpr (by
        have hs := add_le_add (le_refl (1 / 2 : ℝ)) hLe
        rwa [add_halves] at hs)
    have hcPos : 0 < c := lt_of_lt_of_le (div_pos zero_lt_one zero_lt_two) hHalfLeC
    have hZ1Err : c * ((numerical64 traceL1 : ℝ) + 1) ≤ (numerical64 zPlusOne : ℝ) := by
      have hr := binary64_add_roundNearestEven traceL1 one64 hTraceFin one64_finite_val.1 hZ1Fin
      rw [one64_finite_val.2, Rat.cast_one] at hr
      exact round64_rel_lo hr (le_trans (by
        rw [← zpow_zero (2 : ℝ)]; exact zpow_le_zpow_right₀ one_le_two (by decide))
        (le_add_of_nonneg_left hT0R))
    have hP1LoExact : (2 : ℝ) ^ (-149 : Int) ≤
        |(numerical32 delta : ℝ)| * (numerical64 zPlusOne : ℝ) := by
      simpa only [mul_one] using mul_le_mul hDPosR hZ1Ge1R zero_le_one (abs_nonneg _)
    have hP1Err :
        c * (|(numerical32 delta : ℝ)| * (numerical64 zPlusOne : ℝ)) ≤
          (numerical64 prod1 : ℝ) := by
      have hr := binary64_mul_roundNearestEven absDelta zPlusOne hAbsDFin hZ1Fin hP1.1
      rw [hAbsDVal, Rat.cast_abs] at hr
      exact round64_rel_lo hr
        (le_trans (zpow_le_zpow_right₀ one_le_two (by decide)) hP1LoExact)
    have hP1Lo : (2 : ℝ) ^ (-150 : Int) ≤ (numerical64 prod1 : ℝ) := by
      rw [show (2 : ℝ) ^ (-150 : Int) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-149 : Int) by
        rw [show (-150 : Int) = (-1) + (-149) by decide, zpow_add₀ two_ne_zero, zpow_neg_one,
          one_div]]
      exact le_trans (mul_le_mul hHalfLeC hP1LoExact
        (le_of_lt (zpow_pos zero_lt_two _)) (le_of_lt hcPos)) hP1Err
    have hScErr :
        c * ((numerical32 kappa.value : ℝ) * (numerical64 prod1 : ℝ)) ≤
          (numerical64 scaled : ℝ) := by
      have hr := binary64_mul_roundNearestEven _ _ hKWFin hP1.1 hSc.1; rw [hKWVal] at hr
      have hGe : (2 : ℝ) ^ (-150 : Int) ≤
          (numerical32 kappa.value : ℝ) * (numerical64 prod1 : ℝ) := by
        simpa only [one_mul] using mul_le_mul hKGe1R hP1Lo
          (le_of_lt (zpow_pos zero_lt_two _)) (le_trans zero_le_one hKGe1R)
      exact round64_rel_lo hr (le_trans (zpow_le_zpow_right₀ one_le_two (by decide)) hGe)
    have hDPosR : (0 : ℝ) < (numerical64 denom : ℝ) := Rat.cast_pos.mpr hDenPos
    have hResErr : (numerical64 res : ℝ) ≤ (1 + (2 : ℝ) ^ (-53 : Int)) *
        ((numerical32 alpha.value : ℝ) / (numerical64 denom : ℝ)) := by
      have hr := binary64_div_roundNearestEven _ _ hAWFin hDenInfo.1 (ne_of_gt hDenPos) hResFin
      rw [hAWVal] at hr
      have hQGe : (2 : ℝ) ^ (-452 : Int) ≤
          (numerical32 alpha.value : ℝ) / (numerical64 denom : ℝ) := by
        rw [le_div_iff₀ hDPosR]
        calc
          (2 : ℝ) ^ (-452 : Int) * (numerical64 denom : ℝ)
            ≤ (2 : ℝ) ^ (-452 : Int) * (2 : ℝ) ^ (303 : Int) :=
              mul_le_mul_of_nonneg_left (cast_le_zpow hDenInfo.2.2.2)
                (le_of_lt (zpow_pos zero_lt_two _))
          _ = (2 : ℝ) ^ (-149 : Int) := by
              rw [← zpow_add₀ two_ne_zero]; rfl
          _ ≤ (numerical32 alpha.value : ℝ) := cast_zpow_le hAPos
      exact round64_rel_hi hr (le_trans (zpow_le_zpow_right₀ one_le_two (by decide)) hQGe)
    set target : ℝ := (numerical32 kappa.value : ℝ) * |(numerical32 delta : ℝ)| *
      ((numerical64 traceL1 : ℝ) + 1)
    have hK0 : (0 : ℝ) ≤ (numerical32 kappa.value : ℝ) := le_trans zero_le_one hKGe1R
    have hTargetNonneg : 0 ≤ target :=
      mul_nonneg (mul_nonneg hK0 (abs_nonneg _)) (add_nonneg hT0R zero_le_one)
    have hDenGeTarget : c ^ 3 * target ≤ (numerical64 denom : ℝ) := by
      have h1 : (c * |(numerical32 delta : ℝ)|) * (c * ((numerical64 traceL1 : ℝ) + 1)) ≤
          (numerical64 prod1 : ℝ) := by
        refine le_trans (mul_le_mul_of_nonneg_left hZ1Err (mul_nonneg hcPos.le (abs_nonneg _))) ?_
        rw [mul_assoc]
        exact hP1Err
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hcPos.le hK0)
      have h3 : (c * (numerical32 kappa.value : ℝ)) * (numerical64 prod1 : ℝ) ≤
          (numerical64 denom : ℝ) := by
        rw [mul_assoc]
        exact le_trans hScErr (Rat.cast_le.mpr hDenInfo.2.2.1)
      rw [real_cube_mul3 c (numerical32 kappa.value : ℝ) |(numerical32 delta : ℝ)|
        ((numerical64 traceL1 : ℝ) + 1)]
      exact le_trans h2 h3
    have hRatio : target / (numerical64 denom : ℝ) ≤ 1 / c ^ 3 := by
      rw [div_le_div_iff₀ hDPosR (pow_pos hcPos 3), one_mul, mul_comm]
      exact hDenGeTarget
    have hA0R : (0 : ℝ) ≤ (numerical32 alpha.value : ℝ) := Rat.cast_nonneg.mpr hAlphaB.1
    have hStep1 := mul_le_mul_of_nonneg_right hResErr hTargetNonneg
    have hStep2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRatio
      (add_nonneg zero_le_one (le_of_lt (zpow_pos zero_lt_two (-53 : Int))))) hA0R
    have hStep3 := mul_le_mul_of_nonneg_right obgd_factor_bound hA0R
    have hEq1 : (1 + (2 : ℝ) ^ (-53 : Int)) *
        ((numerical32 alpha.value : ℝ) / (numerical64 denom : ℝ)) * target =
        (1 + (2 : ℝ) ^ (-53 : Int)) * (target / (numerical64 denom : ℝ)) *
          (numerical32 alpha.value : ℝ) := by
      rw [mul_assoc, div_mul_eq_mul_div, mul_comm (numerical32 alpha.value : ℝ) target,
        ← div_mul_eq_mul_div, ← mul_assoc]
    have hEq2 : (1 + (2 : ℝ) ^ (-53 : Int)) * (1 / c ^ 3) * (numerical32 alpha.value : ℝ) =
        (1 + (2 : ℝ) ^ (-53 : Int)) / c ^ 3 * (numerical32 alpha.value : ℝ) := by
      rw [mul_one_div]
    exact le_trans hStep1 (hEq1 ▸ le_trans hStep2 (hEq2 ▸ hStep3))

section ObGD
variable (alpha : UnitRate32) (kappa : ObGDKappa32) (delta : Binary32) (traceL1 : Binary64)

theorem obgdEffectiveStep64_finite_and_bounds
    (hTraceFin : traceL1.Finite) (hTrace0 : 0 ≤ numerical64 traceL1)
    (hTraceHi : numerical64 traceL1 ≤ (2 : ℚ) ^ (164 : Int)) :
    let step64 := obgdEffectiveStep64 alpha.value kappa.value delta traceL1
    step64.Finite ∧ 0 ≤ numerical64 step64 ∧
      numerical64 step64 ≤ numerical32 alpha.value := by
  by_cases hDF : delta.Finite
  · have h := obgdEffectiveStep64_core alpha kappa delta traceL1 hDF hTraceFin hTrace0 hTraceHi
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · rw [show obgdEffectiveStep64 alpha.value kappa.value delta traceL1 = zero64 by
      simp [obgdEffectiveStep64, hDF]]
    exact ⟨zero64_finite, by rw [zero64_numerical],
      by rw [zero64_numerical]; exact (unitRate32_bounds alpha).1⟩

theorem obgdEffectiveStep_finite_and_bounds
    (hTraceFin : traceL1.Finite) (hTrace0 : 0 ≤ numerical64 traceL1)
    (hTraceHi : numerical64 traceL1 ≤ (2 : ℚ) ^ (164 : Int)) :
    let step32 := obgdEffectiveStep alpha kappa delta traceL1
    step32.Finite ∧ 0 ≤ numerical32 step32 ∧
      numerical32 step32 ≤ numerical32 alpha.value := by
  have h64 := obgdEffectiveStep64_finite_and_bounds alpha kappa delta traceL1 hTraceFin hTrace0
    hTraceHi
  set step64 := obgdEffectiveStep64 alpha.value kappa.value delta traceL1
  have hNarrowFin : (Conversion.narrow step64).Finite := narrow_finite_of_abs_lt step64 h64.1 (by
    rw [abs_of_nonneg (Rat.cast_nonneg.mpr h64.2.1)]
    have h1 : (numerical64 step64 : ℝ) ≤ (2 : ℝ) ^ (0 : Int) := by
      simpa using Rat.cast_le (K := ℝ).mpr (le_trans h64.2.2 (unitRate32_bounds alpha).2)
    exact lt_of_le_of_lt h1 (zpow_le_binary32_thresh 0 (by decide)))
  have hEq := narrow_roundNearestEven step64 h64.1 hNarrowFin
  refine ⟨hNarrowFin, ?_, ?_⟩
  · apply (Rat.cast_nonneg (K := ℝ)).mp; rw [obgdEffectiveStep, hEq]
    exact roundNearestEven_nonneg Format.binary32 (Rat.cast_nonneg.mpr h64.2.1)
  · apply (Rat.cast_le (K := ℝ)).mp; rw [obgdEffectiveStep, hEq]
    conv_rhs => rw [← roundNearestEven_binary32_self alpha.value alpha.legal.1]
    exact roundNearestEven_mono Format.binary32 (Rat.cast_le.mpr h64.2.2)

theorem obgdEffectiveStep64_overshoot_plus_one
    (hTraceFin : traceL1.Finite) (hTrace0 : 0 ≤ numerical64 traceL1)
    (hTraceHi : numerical64 traceL1 ≤ (2 : ℚ) ^ (164 : Int)) (hDeltaFin : delta.Finite) :
    ((numerical64 (obgdEffectiveStep64 alpha.value kappa.value delta traceL1) : ℚ) : ℝ) *
      ((numerical32 kappa.value : ℝ) * |(numerical32 delta : ℝ)| *
        ((numerical64 traceL1 : ℝ) + 1)) ≤
      (1 + (2 : ℝ) ^ (-49 : Int)) * (numerical32 alpha.value : ℝ) :=
  (obgdEffectiveStep64_core alpha kappa delta traceL1 hDeltaFin hTraceFin hTrace0 hTraceHi).2.2.2

theorem obgdEffectiveStep64_overshoot
    (hTraceFin : traceL1.Finite) (hTrace0 : 0 ≤ numerical64 traceL1)
    (hTraceHi : numerical64 traceL1 ≤ (2 : ℚ) ^ (164 : Int)) (hDeltaFin : delta.Finite) :
    ((numerical64 (obgdEffectiveStep64 alpha.value kappa.value delta traceL1) : ℚ) : ℝ) *
      ((numerical32 kappa.value : ℝ) * |(numerical32 delta : ℝ)| *
        (numerical64 traceL1 : ℝ)) ≤
      (1 + (2 : ℝ) ^ (-49 : Int)) * (numerical32 alpha.value : ℝ) := by
  have h := obgdEffectiveStep64_core alpha kappa delta traceL1 hDeltaFin hTraceFin hTrace0 hTraceHi
  have hK0 : (0 : ℝ) ≤ (numerical32 kappa.value : ℝ) :=
    le_trans zero_le_one (by exact_mod_cast (obgdKappa32_bounds kappa).1)
  have hLe : (numerical32 kappa.value : ℝ) * |(numerical32 delta : ℝ)| *
      (numerical64 traceL1 : ℝ) ≤
      (numerical32 kappa.value : ℝ) * |(numerical32 delta : ℝ)| *
        ((numerical64 traceL1 : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (mul_nonneg hK0 (abs_nonneg (numerical32 delta : ℝ)))
  exact le_trans (mul_le_mul_of_nonneg_left hLe (Rat.cast_nonneg.mpr h.2.1)) h.2.2.2
private theorem obgd_scale_overshoot
    (hTraceFin : traceL1.Finite) (hTrace0 : 0 ≤ numerical64 traceL1)
    (hTraceHi : numerical64 traceL1 ≤ (2 : ℚ) ^ (164 : Int))
    (factor : ℝ) (hDeltaFin : delta.Finite) (hF0 : 0 ≤ factor)
    (hLe : (numerical32 (obgdEffectiveStep alpha kappa delta traceL1) : ℝ) ≤
      factor * (numerical64 (obgdEffectiveStep64 alpha.value kappa.value delta traceL1) : ℝ)) :
    ((numerical32 (obgdEffectiveStep alpha kappa delta traceL1) : ℚ) : ℝ) *
      ((numerical32 kappa.value : ℝ) * |(numerical32 delta : ℝ)| *
        (numerical64 traceL1 : ℝ)) ≤
      factor * (1 + (2 : ℝ) ^ (-49 : Int)) * (numerical32 alpha.value : ℝ) := by
  have hK0 : (0 : ℝ) ≤ (numerical32 kappa.value : ℝ) :=
    le_trans zero_le_one (by exact_mod_cast (obgdKappa32_bounds kappa).1)
  set p : ℝ := (numerical32 kappa.value : ℝ) * |(numerical32 delta : ℝ)| *
    (numerical64 traceL1 : ℝ)
  have hp0 : 0 ≤ p := mul_nonneg (mul_nonneg hK0 (abs_nonneg _)) (Rat.cast_nonneg.mpr hTrace0)
  have hOver := obgdEffectiveStep64_overshoot alpha kappa delta traceL1 hTraceFin hTrace0
    hTraceHi hDeltaFin
  have h1 := mul_le_mul_of_nonneg_right hLe hp0
  have h2 := mul_le_mul_of_nonneg_left hOver hF0
  rw [mul_assoc] at h1
  rw [← mul_assoc factor (1 + (2 : ℝ) ^ (-49 : Int))] at h2
  exact le_trans h1 h2

theorem obgdEffectiveStep_overshoot_unconditional
    (hTraceFin : traceL1.Finite) (hTrace0 : 0 ≤ numerical64 traceL1)
    (hTraceHi : numerical64 traceL1 ≤ (2 : ℚ) ^ (164 : Int)) (hDeltaFin : delta.Finite) :
    ((numerical32 (obgdEffectiveStep alpha kappa delta traceL1) : ℚ) : ℝ) *
      ((numerical32 kappa.value : ℝ) * |(numerical32 delta : ℝ)| *
        (numerical64 traceL1 : ℝ)) ≤
      2 * (1 + (2 : ℝ) ^ (-49 : Int)) * (numerical32 alpha.value : ℝ) := by
  have h64 := obgdEffectiveStep64_core alpha kappa delta traceL1 hDeltaFin hTraceFin
    hTrace0 hTraceHi
  have h32 := obgdEffectiveStep_finite_and_bounds alpha kappa delta traceL1 hTraceFin
    hTrace0 hTraceHi
  apply obgd_scale_overshoot alpha kappa delta traceL1 hTraceFin hTrace0 hTraceHi 2 hDeltaFin
    zero_le_two
  rw [obgdEffectiveStep, narrow_roundNearestEven _ h64.1 h32.1]
  exact roundNearestEven32_le_two_mul _ (Rat.cast_nonneg.mpr h64.2.1)

theorem obgdEffectiveStep_overshoot_normal
    (hTraceFin : traceL1.Finite) (hTrace0 : 0 ≤ numerical64 traceL1)
    (hTraceHi : numerical64 traceL1 ≤ (2 : ℚ) ^ (164 : Int)) (hDeltaFin : delta.Finite)
    (hNormal : (2 : ℝ) ^ (-126 : Int) ≤
      (numerical64 (obgdEffectiveStep64 alpha.value kappa.value delta traceL1) : ℝ)) :
    ((numerical32 (obgdEffectiveStep alpha kappa delta traceL1) : ℚ) : ℝ) *
      ((numerical32 kappa.value : ℝ) * |(numerical32 delta : ℝ)| *
        (numerical64 traceL1 : ℝ)) ≤
      (1 + (2 : ℝ) ^ (-22 : Int)) * (numerical32 alpha.value : ℝ) := by
  have h64 := obgdEffectiveStep64_core alpha kappa delta traceL1 hDeltaFin hTraceFin
    hTrace0 hTraceHi
  have h32 := obgdEffectiveStep_finite_and_bounds alpha kappa delta traceL1 hTraceFin
    hTrace0 hTraceHi
  set s64 : ℝ := (numerical64 (obgdEffectiveStep64 alpha.value kappa.value delta traceL1) : ℝ)
  have hRel := roundAt32_relative s64
  have hs64 : |s64| = s64 := abs_of_nonneg (Rat.cast_nonneg.mpr h64.2.1)
  rw [hs64, abs_le] at hRel
  have h24 : (16777216 : ℝ) = (2 : ℝ) ^ (24 : Int) := by norm_num
  have hSub : (1 : ℝ) / 2 ^ 150 ≤ s64 / 16777216 := by
    rw [one_div, ← zpow_natCast, ← zpow_neg, h24, le_div_iff₀ (zpow_pos zero_lt_two _),
      ← zpow_add₀ two_ne_zero]
    exact hNormal
  have hLe : (numerical32 (obgdEffectiveStep alpha kappa delta traceL1) : ℝ) ≤
      (1 + (2 : ℝ) ^ (-23 : Int)) * s64 := by
    rw [obgdEffectiveStep, narrow_roundNearestEven _ h64.1 h32.1]
    change roundNearestEven Format.binary32 s64 ≤ (1 + (2 : ℝ) ^ (-23 : Int)) * s64
    have hPow23 : (2 : ℝ) ^ (-23 : Int) * s64 = s64 / 16777216 + s64 / 16777216 := by
      rw [← two_mul, h24, div_eq_mul_inv, ← zpow_neg, mul_comm s64, ← mul_assoc,
        ← zpow_one_add₀ two_ne_zero]; rfl
    rw [add_mul, one_mul, hPow23]
    exact sub_le_iff_le_add'.mp (le_trans hRel.2 (add_le_add (le_refl _) hSub))
  have hScaled := obgd_scale_overshoot alpha kappa delta traceL1 hTraceFin hTrace0 hTraceHi
    (1 + (2 : ℝ) ^ (-23 : Int)) hDeltaFin
    (add_nonneg zero_le_one (le_of_lt (zpow_pos zero_lt_two _))) hLe
  have hFactor : (1 + (2 : ℝ) ^ (-23 : Int)) * (1 + (2 : ℝ) ^ (-49 : Int)) ≤
      1 + (2 : ℝ) ^ (-22 : Int) := by
    rw [add_mul, one_mul, mul_add, mul_one,
      show (2 : ℝ) ^ (-22 : Int) = (2 : ℝ) ^ (-23 : Int) + (2 : ℝ) ^ (-23 : Int) by
        rw [← two_mul, ← zpow_one_add₀ two_ne_zero]; rfl]
    have hSmall : (2 : ℝ) ^ (-49 : Int) + (2 : ℝ) ^ (-23 : Int) * (2 : ℝ) ^ (-49 : Int) ≤
        (2 : ℝ) ^ (-23 : Int) := by
      rw [← zpow_add₀ two_ne_zero,
        show (2 : ℝ) ^ (-23 : Int) = (2 : ℝ) ^ (-24 : Int) + (2 : ℝ) ^ (-24 : Int) by
          rw [← two_mul, ← zpow_one_add₀ two_ne_zero]; rfl]
      exact add_le_add (zpow_le_zpow_right₀ one_le_two (by decide))
        (zpow_le_zpow_right₀ one_le_two (by decide))
    rw [add_assoc, add_left_comm ((2 : ℝ) ^ (-49 : Int))]
    exact add_le_add (le_refl 1) (add_le_add (le_refl _) hSmall)
  exact le_trans hScaled
    (mul_le_mul_of_nonneg_right hFactor (Rat.cast_nonneg.mpr (unitRate32_bounds alpha).1))

theorem obgdSignedScale64_finite
    (hTraceFin : traceL1.Finite) (hTrace0 : 0 ≤ numerical64 traceL1)
    (hTraceHi : numerical64 traceL1 ≤ (2 : ℚ) ^ (164 : Int)) :
    (obgdSignedScale64 alpha kappa delta traceL1).Finite := by
  unfold obgdSignedScale64
  by_cases hDF : delta.Finite
  · simp only [hDF, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hCore := obgdEffectiveStep64_core alpha kappa delta traceL1 hDF hTraceFin hTrace0 hTraceHi
    apply binary64_mul_finite_of_bound _ _ hCore.1 (Conversion.widen_finite delta hDF) 1
      (by decide) (by decide)
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_abs, Rat.cast_mul, numerical_widen_exact delta hDF, abs_mul,
      abs_of_nonneg (Rat.cast_nonneg (K := ℝ).mpr hCore.2.1), Rat.cast_zpow, Rat.cast_ofNat]
    have hK1 : (1 : ℝ) ≤ (numerical32 kappa.value : ℝ) := by
      exact_mod_cast (obgdKappa32_bounds kappa).1
    have hZ1 : (1 : ℝ) ≤ (numerical64 traceL1 : ℝ) + 1 :=
      le_add_of_nonneg_left (Rat.cast_nonneg (K := ℝ).mpr hTrace0)
    have hA1 : (numerical32 alpha.value : ℝ) ≤ 1 := by
      exact_mod_cast (unitRate32_bounds alpha).2
    have h1 : |(numerical32 delta : ℝ)| ≤ (numerical32 kappa.value : ℝ) *
        |(numerical32 delta : ℝ)| * ((numerical64 traceL1 : ℝ) + 1) := by
      rw [mul_right_comm]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hK1 hZ1)
    have hProd := mul_le_mul_of_nonneg_left h1 (Rat.cast_nonneg (K := ℝ).mpr hCore.2.1)
    have hTwo : (1 + (2 : ℝ) ^ (-49 : Int)) * 1 ≤ (2 : ℝ) ^ (1 : Int) := by
      rw [mul_one, zpow_one]
      have h1 : (2 : ℝ) ^ (-49 : Int) ≤ 1 := by
        rw [← zpow_zero (2 : ℝ)]; exact zpow_le_zpow_right₀ one_le_two (by decide)
      have h2 := add_le_add (le_refl (1 : ℝ)) h1
      rwa [one_add_one_eq_two] at h2
    have hA := mul_le_mul_of_nonneg_left hA1
      (add_nonneg zero_le_one (zpow_nonneg zero_le_two (-49 : Int)))
    exact le_trans (le_trans hProd hCore.2.2.2) (le_trans hA hTwo)
  · simp only [hDF, decide_false, Bool.not_false, ↓reduceIte, zero64_finite]
end ObGD

theorem replaceUnit_outgoing_zero {shape : Shape} (state : TrunkState shape)
    (unit : Fin shape.hiddenDim) (scale : InitScale32) (k : Fin shape.outputDim) :
    (((replaceUnit state unit scale).wOut[k]'k.isLt)[unit]'unit.isLt).value = .zero := by
  simp only [replaceUnit, zeroWeight, Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_set_self]

theorem replaceUnit_traces_cleared {shape : Shape} (state : TrunkState shape)
    (unit : Fin shape.hiddenDim) (scale : InitScale32) :
    (∀ j : Fin shape.inputDim,
        (((replaceUnit state unit scale).eIn[unit]'unit.isLt)[j]'j.isLt).value = .zero) ∧
      ((replaceUnit state unit scale).eBias[unit]'unit.isLt).value = .zero ∧
      (∀ k : Fin shape.outputDim,
        (((replaceUnit state unit scale).eOut[k]'k.isLt)[unit]'unit.isLt).value = .zero) ∧
      ((replaceUnit state unit scale).utility[unit]'unit.isLt).value = .zero ∧
      (replaceUnit state unit scale).age[unit]'unit.isLt = 0 :=
  ⟨fun _ => by
      simp only [replaceUnit, zeroWeight, Fin.getElem_fin, Vector.getElem_set_self,
        Vector.getElem_replicate],
    by simp only [replaceUnit, zeroWeight, Fin.getElem_fin, Vector.getElem_set_self],
    fun _ => by
      simp only [replaceUnit, zeroWeight, Fin.getElem_fin, Vector.getElem_ofFn,
        Vector.getElem_set_self],
    by simp only [replaceUnit, zeroUtility, Fin.getElem_fin, Vector.getElem_set_self],
    by simp only [replaceUnit, Fin.getElem_fin, Vector.getElem_set_self]⟩

theorem replaceUnit_rng_deterministic {shape : Shape} (state : TrunkState shape)
    (unit : Fin shape.hiddenDim) (scale : InitScale32) :
    (replaceUnit state unit scale).rng = Rng.advance shape.inputDim state.rng := by
  simp only [replaceUnit, drawWeights_rng]

theorem replaceUnit_rng_nonzero {shape : Shape} (state : TrunkState shape)
    (unit : Fin shape.hiddenDim) (scale : InitScale32) (hNz : state.rng ≠ .zero) :
    (replaceUnit state unit scale).rng ≠ .zero := by
  rw [replaceUnit_rng_deterministic]
  exact Rng.advance_nonzero shape.inputDim state.rng hNz

private theorem dot64Step_eq_of_zero (acc : Binary64) (w : Weight32) (x : Binary32)
    (hz : w.value.magnitudeEq 0 = true) : dot64Step acc w x = acc := by
  unfold dot64Step; exact ite_eq_left hz
private theorem foldl_step_congr {α β γ : Type} {d : Nat}
    (f : γ → α → β → γ) (w1 w2 : Vector α d) (x1 x2 : Vector β d)
    (hStep : ∀ (a : γ) (i : Fin d), f a (w1[i]'i.isLt) (x1[i]'i.isLt) =
      f a (w2[i]'i.isLt) (x2[i]'i.isLt))
    (indices : List (Fin d)) (acc : γ) :
    indices.foldl (fun a i => f a (w1[i]'i.isLt) (x1[i]'i.isLt)) acc =
      indices.foldl (fun a i => f a (w2[i]'i.isLt) (x2[i]'i.isLt)) acc := by
  induction indices generalizing acc with
  | nil => rfl
  | cons idx rest ih => simp only [List.foldl_cons, hStep acc idx]; exact ih _
private theorem forward_eq_of_matches {shape : Shape} (config : Config)
    (s1 s2 : TrunkState shape) (x : Vector Binary32 shape.inputDim)
    (hbO : s1.bOut = s2.bOut)
    (hOut : ∀ (k : Fin shape.outputDim) (i : Fin shape.hiddenDim),
      ((s1.wOut[k]'k.isLt)[i]'i.isLt = (s2.wOut[k]'k.isLt)[i]'i.isLt ∧
          s1.wIn[i]'i.isLt = s2.wIn[i]'i.isLt ∧
          s1.bHidden[i]'i.isLt = s2.bHidden[i]'i.isLt) ∨
        (((s1.wOut[k]'k.isLt)[i]'i.isLt).value.magnitudeEq 0 = true ∧
          ((s2.wOut[k]'k.isLt)[i]'i.isLt).value.magnitudeEq 0 = true)) :
    forward config s1 x = forward config s2 x := by
  unfold forward forwardWithCache; dsimp only; apply Vector.ext; intro k hk
  simp only [Vector.getElem_ofFn, hbO]; congr 2; unfold dot64
  apply foldl_step_congr; intro acc i
  rcases hOut ⟨k, hk⟩ i with ⟨hwO, hwI, hbH⟩ | ⟨hz1, hz2⟩
  · simp only [Fin.getElem_fin] at hwO hwI hbH
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, hwO, hwI, hbH]
  · rw [dot64Step_eq_of_zero acc _ _ hz1, dot64Step_eq_of_zero acc _ _ hz2]

theorem replaceUnit_output_eq_zeroOutgoing {shape : Shape} (config : Config)
    (state : TrunkState shape) (unit : Fin shape.hiddenDim)
    (x : Vector Binary32 shape.inputDim) :
    forward config (replaceUnit state unit config.initScale) x =
      forward config (zeroOutgoing state unit) x := by
  apply forward_eq_of_matches config (replaceUnit state unit config.initScale)
    (zeroOutgoing state unit) x rfl
  intro k i
  by_cases hi : i = unit
  · subst hi; right
    have hMag : Binary32.zero.magnitudeEq 0 = true := by decide
    exact ⟨(replaceUnit_outgoing_zero state i config.initScale k) ▸ hMag,
      (show (((zeroOutgoing state i).wOut[k]'k.isLt)[i]'i.isLt).value = .zero by
        simp only [zeroOutgoing, zeroWeight, Fin.getElem_fin, Vector.getElem_ofFn,
          Vector.getElem_set_self]) ▸ hMag⟩
  · left; have hNe : unit.val ≠ i.val := fun h => hi (Fin.ext h.symm)
    exact ⟨rfl,
      by simp only [replaceUnit, zeroOutgoing, Fin.getElem_fin]
         exact Vector.getElem_set_ne unit.isLt i.isLt hNe,
      by simp only [replaceUnit, zeroOutgoing, Fin.getElem_fin]
         exact Vector.getElem_set_ne unit.isLt i.isLt hNe⟩

theorem replaceUnit_output_invariant_of_zero_outgoing {shape : Shape} (config : Config)
    (state : TrunkState shape) (unit : Fin shape.hiddenDim)
    (x : Vector Binary32 shape.inputDim)
    (hZeroOut : ∀ k : Fin shape.outputDim,
      ((state.wOut[k]'k.isLt)[unit]'unit.isLt).value.magnitudeEq 0 = true) :
    forward config (replaceUnit state unit config.initScale) x = forward config state x := by
  rw [replaceUnit_output_eq_zeroOutgoing]
  apply forward_eq_of_matches config (zeroOutgoing state unit) state x rfl
  intro k i
  by_cases hi : i = unit
  · subst hi; right
    have hMag : Binary32.zero.magnitudeEq 0 = true := by decide
    exact ⟨(show (((zeroOutgoing state i).wOut[k]'k.isLt)[i]'i.isLt).value = .zero by
      simp only [zeroOutgoing, zeroWeight, Fin.getElem_fin, Vector.getElem_ofFn,
        Vector.getElem_set_self]) ▸ hMag, hZeroOut k⟩
  · left; have hNe : unit.val ≠ i.val := fun h => hi (Fin.ext h.symm)
    refine ⟨?_, rfl, rfl⟩
    simp only [zeroOutgoing, Fin.getElem_fin, Vector.getElem_ofFn]
    exact Vector.getElem_set_ne unit.isLt i.isLt hNe

theorem cbpStep_output_invariant_of_none {shape : Shape} (config : Config)
    (state : TrunkState shape) (hidden : Vector Binary32 shape.hiddenDim)
    (x : Vector Binary32 shape.inputDim) (hNone : (cbpStep config state hidden).2 = none) :
    forward config (cbpStep config state hidden).1 x = forward config state x := by
  obtain ⟨hwIn, hbH, hwOut, hbO⟩ := cbpStep_weights_unchanged_of_none config state hidden hNone
  exact forward_eq_of_matches config _ state x hbO
    (fun k i => Or.inl ⟨by rw [hwOut], by rw [hwIn], by rw [hbH]⟩)

theorem cbpStep_output_invariant_of_selected_zero_outgoing {shape : Shape} (config : Config)
    (state : TrunkState shape) (hidden : Vector Binary32 shape.hiddenDim)
    (unit : Fin shape.hiddenDim) (x : Vector Binary32 shape.inputDim)
    (hSome : (cbpStep config state hidden).2 = some unit)
    (hZeroOut : ∀ k : Fin shape.outputDim,
      ((state.wOut[k]'k.isLt)[unit]'unit.isLt).value.magnitudeEq 0 = true) :
    forward config (cbpStep config state hidden).1 x = forward config state x := by
  obtain ⟨hwIn, hbH, hwOut, hbO⟩ :=
    cbpStep_weights_eq_replaceUnit_of_some config state hidden unit hSome
  rw [forward_eq_of_matches config _ (replaceUnit state unit config.initScale) x hbO
    (fun k i => Or.inl ⟨by rw [hwOut], by rw [hwIn], by rw [hbH]⟩)]
  exact replaceUnit_output_invariant_of_zero_outgoing config state unit x hZeroOut

private theorem betterMature_step_spec {n : Nat} (threshold : UInt64)
    (utility : Vector Utility32 n) (age : Vector UInt64 n)
    (init : Option (Fin n)) (idx : Fin n)
    (hInit : ∀ r, init = some r → threshold ≤ age[r]'r.isLt) :
    let next := betterMatureCandidate threshold utility age init idx
    (∀ r, next = some r → threshold ≤ age[r]'r.isLt) ∧
      (∀ r0, init = some r0 →
        ∃ r1, next = some r1 ∧ (utility[r1]'r1.isLt).value.key ≤ (utility[r0]'r0.isLt).value.key) ∧
      (threshold ≤ age[idx]'idx.isLt →
        ∃ r1, next = some r1 ∧
          (utility[r1]'r1.isLt).value.key ≤ (utility[idx]'idx.isLt).value.key) ∧
      (next = none ↔ init = none ∧ ¬ threshold ≤ age[idx]'idx.isLt) := by
  unfold betterMatureCandidate
  by_cases hMat : threshold ≤ age[idx]'idx.isLt
  · simp only [hMat, ↓reduceIte]
    cases init with
    | none =>
      exact ⟨fun r hr => (by cases hr; exact hMat), fun _ h => (by cases h),
        fun _ => ⟨idx, rfl, Int.le_refl _⟩,
        ⟨(fun h => nomatch h), (fun h => False.elim (h.2 trivial))⟩⟩
    | some prev =>
      have hKey := Binary32.less_finite (utility[idx]'idx.isLt).value
        (utility[prev]'prev.isLt).value
        (utility[idx]'idx.isLt).legal.1 (utility[prev]'prev.isLt).legal.1
      by_cases hLess : (utility[idx]'idx.isLt).value.less (utility[prev]'prev.isLt).value = true
      · simp only [hLess, ↓reduceIte]; rw [hLess] at hKey
        have hLt := decide_eq_true_iff.mp hKey.symm
        exact ⟨fun r hr => (by cases hr; exact hMat),
          fun r0 h0 => (by cases h0; exact ⟨idx, rfl, Int.le_of_lt hLt⟩),
          fun _ => ⟨idx, rfl, Int.le_refl _⟩,
          ⟨(fun h => nomatch h), (fun h => nomatch h.1)⟩⟩
      · have hF := Bool.eq_false_iff.mpr hLess
        simp only [hF, Bool.false_eq_true, ↓reduceIte]; rw [hF] at hKey
        have hGe := le_of_not_gt (decide_eq_false_iff_not.mp hKey.symm)
        exact ⟨fun r hr => (by cases hr; exact hInit prev rfl),
          fun r0 h0 => (by cases h0; exact ⟨prev, rfl, Int.le_refl _⟩),
          fun _ => ⟨prev, rfl, hGe⟩,
          ⟨(fun h => nomatch h), (fun h => nomatch h.1)⟩⟩
  · simp only [hMat, ↓reduceIte]
    exact ⟨hInit, fun r0 h0 => ⟨r0, h0, Int.le_refl _⟩, fun h => False.elim h,
      ⟨fun h => ⟨h, not_false⟩, fun h => h.1⟩⟩
private theorem selectMature_fold_spec {n : Nat} (threshold : UInt64)
    (utility : Vector Utility32 n) (age : Vector UInt64 n) :
    ∀ (indices : List (Fin n)) (init : Option (Fin n)),
      (∀ r, init = some r → threshold ≤ age[r]'r.isLt) →
      let res := indices.foldl (betterMatureCandidate threshold utility age) init
      (∀ r, res = some r → threshold ≤ age[r]'r.isLt ∧
          (∀ r0, init = some r0 →
            (utility[r]'r.isLt).value.key ≤ (utility[r0]'r0.isLt).value.key) ∧
          (∀ j ∈ indices, threshold ≤ age[j]'j.isLt →
            (utility[r]'r.isLt).value.key ≤ (utility[j]'j.isLt).value.key)) ∧
      (res = none ↔ init = none ∧ ∀ j ∈ indices, ¬ threshold ≤ age[j]'j.isLt) := by
  intro indices
  induction indices with
  | nil =>
    intro init hInit; simp only [List.foldl_nil]
    exact ⟨fun r hr => ⟨hInit r hr,
      fun r0 h0 => (by rw [hr] at h0; cases h0; exact Int.le_refl _),
      fun _ hMem => False.elim (List.not_mem_nil hMem)⟩,
      ⟨fun h => ⟨h, fun _ hM => False.elim (List.not_mem_nil hM)⟩, fun h => h.1⟩⟩
  | cons idx rest ih =>
    intro init hInit; simp only [List.foldl_cons]
    have hStep := betterMature_step_spec threshold utility age init idx hInit
    have hRest := ih (betterMatureCandidate threshold utility age init idx) hStep.1
    refine ⟨fun r hr => ?_, ?_⟩
    · obtain ⟨hMat, hLeNext, hLeRest⟩ := hRest.1 r hr
      refine ⟨hMat, fun r0 h0 => ?_, fun j hj hMatJ => ?_⟩
      · obtain ⟨r1, hEq1, hKey1⟩ := hStep.2.1 r0 h0; exact Int.le_trans (hLeNext r1 hEq1) hKey1
      · rcases List.mem_cons.mp hj with rfl | hjRest
        · obtain ⟨r1, hEq1, hKey1⟩ := hStep.2.2.1 hMatJ
          exact Int.le_trans (hLeNext r1 hEq1) hKey1
        · exact hLeRest j hjRest hMatJ
    · rw [hRest.2, hStep.2.2.2]
      exact ⟨fun ⟨⟨hN, hNI⟩, hR⟩ => ⟨hN, fun j hj =>
          (List.mem_cons.mp hj).elim (fun h => h ▸ hNI) (hR j)⟩,
        fun ⟨hN, hAll⟩ => ⟨⟨hN, hAll idx (List.mem_cons_self ..)⟩,
          fun j hj => hAll j (List.mem_cons_of_mem _ hj)⟩⟩

theorem selectLowestUtilityMature_spec {n : Nat} (threshold : UInt64)
    (utility : Vector Utility32 n) (age : Vector UInt64 n) (unit : Fin n)
    (hSel : selectLowestUtilityMature threshold utility age = some unit) :
    threshold ≤ age[unit]'unit.isLt ∧
      ∀ j : Fin n, threshold ≤ age[j]'j.isLt →
        (utility[unit]'unit.isLt).value.key ≤ (utility[j]'j.isLt).value.key := by
  have h := (selectMature_fold_spec threshold utility age (List.finRange n) none
    (fun _ h => by cases h)).1 unit hSel
  exact ⟨h.1, fun j hj => h.2.2 j (List.mem_finRange j) hj⟩

theorem selectLowestUtilityMature_none_iff {n : Nat} (threshold : UInt64)
    (utility : Vector Utility32 n) (age : Vector UInt64 n) :
    selectLowestUtilityMature threshold utility age = none ↔
      ∀ j : Fin n, ¬ threshold ≤ age[j]'j.isLt := by
  unfold selectLowestUtilityMature
  rw [(selectMature_fold_spec threshold utility age (List.finRange n) none
    (fun _ h => by cases h)).2]
  exact ⟨fun h j => h.2 j (List.mem_finRange j), fun h => ⟨rfl, fun j _ => h j⟩⟩

theorem trunkStateFormat_roundtrip (shape : Shape) (state : TrunkState shape)
    (suffix : List UInt8) :
    (trunkStateFormat shape).decode ((trunkStateFormat shape).encode state ++ suffix) =
      some (state, suffix) :=
  (trunkStateFormat_boundedExact shape).exact.lawful state suffix
theorem trunkStateFormat_canonical (shape : Shape) (bytes : List UInt8)
    (state : TrunkState shape) (rest : List UInt8)
    (decoded : (trunkStateFormat shape).decode bytes = some (state, rest)) :
    bytes = (trunkStateFormat shape).encode state ++ rest :=
  (trunkStateFormat_boundedExact shape).exact.canonical bytes state rest decoded
theorem trunkStateFormat_bounded_bytes (shape : Shape) (state : TrunkState shape) :
    ((trunkStateFormat shape).encode state).length ≤
      8 * shape.paramCount + 12 * shape.hiddenDim + 36 := by
  have hB := (trunkStateFormat_boundedExact shape).encodedBounded state
  rwa [trunkStateFormat_maxBytes_eq] at hB
theorem trunkEnvelope_roundtrip (shape : Shape) (state : TrunkState shape) :
    Checkpoint.decodeEnvelopeExact (trunkEnvelopeSpec shape) (trunkStateFormat shape)
      (Checkpoint.encodeEnvelope (trunkEnvelopeSpec shape) (trunkStateFormat shape) state) =
      .ok state :=
  Checkpoint.decodeEnvelopeExact_roundtrip (trunkEnvelopeSpec shape)
    (trunkStateFormat_boundedExact shape) (Nat.le_of_eq (trunkStateFormat_maxBytes_eq shape)) state
theorem trunkEnvelope_canonical (shape : Shape) (bytes : List UInt8) (state : TrunkState shape)
    (decoded : Checkpoint.decodeEnvelopeExact (trunkEnvelopeSpec shape)
      (trunkStateFormat shape) bytes = .ok state) :
    bytes = Checkpoint.encodeEnvelope (trunkEnvelopeSpec shape) (trunkStateFormat shape) state :=
  Checkpoint.decodeEnvelopeExact_canonical (trunkEnvelopeSpec shape)
    (trunkStateFormat_boundedExact shape)
    (Nat.le_of_eq (trunkStateFormat_maxBytes_eq shape)) bytes state decoded
theorem step_work_linear {shape : Shape} (config : Config) (state : TrunkState shape)
    (x : Vector Binary32 shape.inputDim) (outputGrad : Vector Binary32 shape.outputDim)
    (tdError : Binary32) :
    (stepCosted config state x outputGrad tdError).val = step config state x outputGrad tdError ∧
      (stepCosted config state x outputGrad tdError).Within (fun _ => 1)
        (42 * shape.paramCount + 36) :=
  ⟨(step_eq_stepCosted_val config state x outputGrad tdError).symm,
    (stepCosted_within config state x outputGrad tdError (fun _ => 1)).mono
      (stepWorkBound_linear shape)⟩
private theorem xoshiroRawFormat_encode_zero :
    xoshiroRawFormat.encode Rng.Xoshiro256.zero = List.replicate 32 0 := by decide
private theorem admitNonZeroXoshiro_zero : admitNonZeroXoshiro Rng.Xoshiro256.zero = none := by
  decide
theorem xoshiroFormat_refuses_allZero (suffix : List UInt8) :
    xoshiroFormat.decode (List.replicate 32 0 ++ suffix) = none ∧
      Checkpoint.decodeEnvelopePayloadExact xoshiroFormat (List.replicate 32 0) =
        .error .invalidPayload := by
  have hDec : ∀ s, xoshiroFormat.decode (List.replicate 32 0 ++ s) = none := by
    intro s; rw [← xoshiroRawFormat_encode_zero]
    unfold xoshiroFormat Checkpoint.Format.filterMap
    simp only [xoshiroRawFormat_boundedExact.exact.lawful Rng.Xoshiro256.zero s, bind,
      Option.bind, admitNonZeroXoshiro_zero]
  refine ⟨hDec suffix, ?_⟩
  unfold Checkpoint.decodeEnvelopePayloadExact
  have hNil := hDec []; rw [List.append_nil] at hNil; rw [hNil]
theorem trunkEnvelope_refuses_zeroRng {shape : Shape} (state : TrunkState shape) :
    let payload := (trunkStateBodyFormat shape).encode (trunkStateBody state) ++
      List.replicate 32 0
    let bytes := Checkpoint.envelopeHeaderFormat.encode
      ⟨(trunkEnvelopeSpec shape).version, (trunkEnvelopeSpec shape).schemaTag,
        payload.length.toUInt32⟩ ++ payload
    Checkpoint.decodeEnvelopeExact (trunkEnvelopeSpec shape) (trunkStateFormat shape) bytes =
      .error .invalidPayload := by
  dsimp only
  set bodyEnc := (trunkStateBodyFormat shape).encode (trunkStateBody state)
  set payload := bodyEnc ++ List.replicate 32 0
  have hXLen : (xoshiroFormat.encode ⟨state.rng, state.rngNonzero⟩).length = 32 := by
    simp only [xoshiroFormat, xoshiroRawFormat, Checkpoint.Format.filterMap, Checkpoint.Format.map,
      Checkpoint.Format.pair, Checkpoint.Codec.format, List.length_append,
      Checkpoint.Codec.u64Codec_length]
  have hPayEq : payload.length = ((trunkStateFormat shape).encode state).length := by
    change (bodyEnc ++ List.replicate 32 0).length =
      (bodyEnc ++ xoshiroFormat.encode ⟨state.rng, state.rngNonzero⟩).length
    simp only [List.length_append, List.length_replicate, hXLen]
  have hPayLe : payload.length ≤ (trunkEnvelopeSpec shape).maxPayloadBytes := by
    rw [hPayEq]; exact trunkStateFormat_bounded_bytes shape state
  let env : Checkpoint.Envelope (trunkEnvelopeSpec shape) := ⟨payload, hPayLe⟩
  have hBytes : Checkpoint.decodeEnvelopeBytes (trunkEnvelopeSpec shape)
      ((Checkpoint.envelopeFormat (trunkEnvelopeSpec shape)).encode env) = .ok (env, []) :=
    (Checkpoint.decodeEnvelopeBytes_ok_iff (trunkEnvelopeSpec shape) _ env []).mpr
      (by simpa using (Checkpoint.envelopeFormat_exact (trunkEnvelopeSpec shape)).lawful env [])
  have hBodyDec : (trunkStateBodyFormat shape).decode payload =
      some (trunkStateBody state, List.replicate 32 0) :=
    (trunkStateBodyFormat_boundedExact shape).exact.lawful (trunkStateBody state)
      (List.replicate 32 0)
  have hZeroDec : xoshiroFormat.decode (List.replicate 32 0) = none := by
    simpa using (xoshiroFormat_refuses_allZero []).1
  have hStateDec : (trunkStateFormat shape).decode payload = none := by
    unfold trunkStateFormat Checkpoint.Format.map Checkpoint.Format.filterMap Checkpoint.Format.pair
    simp only [hBodyDec, hZeroDec, bind, Option.bind]
  change Checkpoint.decodeEnvelopeExact (trunkEnvelopeSpec shape) (trunkStateFormat shape)
    ((Checkpoint.envelopeFormat (trunkEnvelopeSpec shape)).encode env) = .error .invalidPayload
  unfold Checkpoint.decodeEnvelopeExact Checkpoint.decodeEnvelopePayloadExact
  simp only [hBytes, bind, Except.bind, List.isEmpty_nil, ↓reduceIte, env, hStateDec]
private theorem dot64_fold_finite_bound {d : Nat}
    (weights : Vector Weight32 d) (x : Vector Binary32 d) (B : Int) (hB0 : 0 ≤ B) (hBHi : B ≤ 100)
    (hX : ∀ j : Fin d, (x[j]'j.isLt).Finite ∧ |numerical32 (x[j]'j.isLt)| ≤ (2 : ℚ) ^ B) :
    ∀ (indices : List (Fin d)) (acc : Binary64) (budget : Nat),
      acc.Finite → |numerical64 acc| ≤ (budget : ℚ) * (2 : ℚ) ^ (B + 17) →
      budget + indices.length ≤ maxDim →
      let res := indices.foldl (fun a i => dot64Step a (weights[i]'i.isLt) (x[i]'i.isLt)) acc
      res.Finite ∧
        |numerical64 res| ≤ ((budget + indices.length : Nat) : ℚ) * (2 : ℚ) ^ (B + 17) := by
  intro indices
  induction indices with
  | nil =>
    intro acc budget hF hA _
    exact ⟨hF, by simpa only [List.foldl_nil, List.length_nil, Nat.add_zero] using hA⟩
  | cons idx rest ih =>
    intro acc budget hAccFin hAccHi hBnd
    set w := weights[idx]'idx.isLt; set xi := x[idx]'idx.isLt
    have hBndS : budget + 1 ≤ 2 ^ 13 := by
      simp only [List.length_cons] at hBnd; unfold maxDim at hBnd; omega
    have hNext : (dot64Step acc w xi).Finite ∧
        |numerical64 (dot64Step acc w xi)| ≤
          ((budget + 1 : Nat) : ℚ) * (2 : ℚ) ^ (B + 17) := by
      unfold dot64Step
      by_cases hZ : w.value.magnitudeEq 0 = true
      · rw [ite_eq_left hZ]
        refine ⟨hAccFin, le_trans hAccHi ?_⟩
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        exact le_add_of_nonneg_right (le_of_lt (zpow_pos zero_lt_two (B + 17)))
      · rw [ite_eq_right hZ]
        have hWF := Conversion.widen_finite _ w.legal.1
        have hXF := Conversion.widen_finite _ (hX idx).1
        have hProd : |numerical64 (Conversion.widen w.value) *
            numerical64 (Conversion.widen xi)| ≤ (2 : ℚ) ^ (B + 16) := by
          rw [numerical_widen_exact _ w.legal.1, numerical_widen_exact _ (hX idx).1,
            abs_mul, ← zpow_mul_zpow_rat 16 B (B + 16) (by omega)]
          exact mul_le_mul (weight32_abs_le_pow16 w) (hX idx).2 (abs_nonneg _)
            (le_of_lt (zpow_pos zero_lt_two 16))
        have hMulFin := binary64_mul_finite_of_bound _ _ hWF hXF (B + 16) (by omega)
          (by omega) hProd
        have hMulAbs := round64_abs_le_zpow (B + 16) (by omega)
          (binary64_mul_roundNearestEven _ _ hWF hXF hMulFin)
          (by rw [← Rat.cast_mul, ← Rat.cast_abs]; exact cast_le_zpow hProd)
        exact binary64_add_signed_linear_step acc _ hAccFin hMulFin budget 13 (B + 17)
          (by omega) (by decide) (by omega) hBndS hAccHi
          (by rw [show B + 17 - 1 = B + 16 by omega]; exact hMulAbs)
    have hRest := ih (dot64Step acc w xi) (budget + 1) hNext.1 hNext.2
      (by simp only [List.length_cons] at hBnd; omega)
    have hLenEq : budget + 1 + rest.length = budget + (idx :: rest).length := by
      simp only [List.length_cons]; omega
    exact ⟨hRest.1, by simpa only [List.foldl_cons, hLenEq] using hRest.2⟩
private theorem dot64_finite_bound {d : Nat} (hdBound : d ≤ maxDim)
    (weights : Vector Weight32 d) (x : Vector Binary32 d) (B : Int) (hB0 : 0 ≤ B) (hBHi : B ≤ 100)
    (hX : ∀ j : Fin d, (x[j]'j.isLt).Finite ∧ |numerical32 (x[j]'j.isLt)| ≤ (2 : ℚ) ^ B) :
    (dot64 weights x).Finite ∧ |numerical64 (dot64 weights x)| ≤ (2 : ℚ) ^ (B + 30) := by
  have hF := dot64_fold_finite_bound weights x B hB0 hBHi hX (List.finRange d) zero64 0
    zero64_finite (by rw [zero64_numerical, abs_zero, Nat.cast_zero, zero_mul])
    (by rw [List.length_finRange]; omega)
  rw [List.length_finRange, Nat.zero_add] at hF
  refine ⟨hF.1, le_trans hF.2 ?_⟩
  have hd13 : (d : ℚ) ≤ (2 : ℚ) ^ (13 : Int) := cast_le_pow13_rat hdBound
  rw [← zpow_mul_zpow_rat 13 (B + 17) (B + 30) (by omega)]
  exact mul_le_mul_of_nonneg_right hd13 (le_of_lt (zpow_pos zero_lt_two _))
private theorem affine_narrow_finite (acc : Binary64) (bias : Weight32) (L : Int)
    (hLo : 16 ≤ L) (hHi : L ≤ 125) (hAccFin : acc.Finite)
    (hAccAbs : |numerical64 acc| ≤ (2 : ℚ) ^ L) :
    let res := Conversion.narrow (acc.add (Conversion.widen bias.value))
    res.Finite ∧ |numerical32 res| ≤ (2 : ℚ) ^ (L + 1) := by
  have hBF := Conversion.widen_finite bias.value bias.legal.1
  have hBV := numerical_widen_exact bias.value bias.legal.1
  have hSumB :
      |numerical64 acc + numerical64 (Conversion.widen bias.value)| ≤ (2 : ℚ) ^ (L + 1) := by
    rw [hBV, zpow_succ_rat L, two_mul]
    have hBL : |numerical32 bias.value| ≤ (2 : ℚ) ^ L :=
      le_trans (weight32_abs_le_pow16 bias) (zpow_le_zpow_right₀ one_le_two hLo)
    exact le_trans (abs_add_le _ _) (add_le_add hAccAbs hBL)
  have hAddFin := binary64_add_finite_of_bound acc _ hAccFin hBF (L + 1) (by omega) (by omega) hSumB
  have hAddAbsQ := round64_abs_le_zpow (L + 1) (by omega)
    (binary64_add_roundNearestEven acc _ hAccFin hBF hAddFin)
    (by rw [← Rat.cast_add, ← Rat.cast_abs]; exact cast_le_zpow hSumB)
  have hAddAbsR : |(numerical64 (acc.add (Conversion.widen bias.value)) : ℝ)| ≤
      (2 : ℝ) ^ (L + 1) := by rw [← Rat.cast_abs]; exact cast_le_zpow hAddAbsQ
  have hNarrowFin := narrow_finite_of_abs_lt _ hAddFin
    (lt_of_le_of_lt hAddAbsR (zpow_le_binary32_thresh (L + 1) (by omega)))
  exact ⟨hNarrowFin, round32_abs_le_zpow (L + 1) (by omega)
    (narrow_roundNearestEven _ hAddFin hNarrowFin) hAddAbsR⟩
private theorem activation_apply_finite_bound (act : Activation) (pre : Binary32)
    (hPre : pre.Finite) :
    (act.apply pre).Finite ∧ |numerical32 (act.apply pre)| ≤ (2 : ℚ) ^ (0 : Int) := by
  cases act with
  | tanh =>
    unfold Activation.apply
    exact ⟨tanh_finite pre hPre, by rw [zpow_zero]; exact abs_le.mpr (tanh_bounds pre hPre)⟩
  | sigmoid =>
    unfold Activation.apply
    have hB := sigmoid_bounds pre hPre
    exact ⟨sigmoid_finite pre hPre,
      by rw [zpow_zero]; exact abs_le.mpr ⟨le_trans (by decide) hB.1, hB.2⟩⟩
theorem compactTrunk_forwardWithCache_finite {shape : Shape} (config : Config)
    (state : TrunkState shape) (x : Vector Binary32 shape.inputDim)
    (hFin : ∀ j : Fin shape.inputDim, (x[j]'j.isLt).Finite) :
    let cache := forwardWithCache config state x
    (∀ j : Fin shape.inputDim, (cache.xNorm[j]'j.isLt).Finite) ∧
    (∀ i : Fin shape.hiddenDim,
      (cache.hidden[i]'i.isLt).Finite ∧ |numerical32 (cache.hidden[i]'i.isLt)| ≤ 1) ∧
    (∀ k : Fin shape.outputDim,
      (cache.output[k]'k.isLt).Finite ∧
        |numerical32 (cache.output[k]'k.isLt)| ≤ (2 : ℚ) ^ (31 : Int)) := by
  have hXNorm : ∀ j : Fin shape.inputDim,
      ((rmsNorm x shape.inputPos config.rmsEps)[j]'j.isLt).Finite ∧
      |numerical32 ((rmsNorm x shape.inputPos config.rmsEps)[j]'j.isLt)| ≤ (2 : ℚ) ^ (90 : Int) :=
    fun j => rmsNorm_output_finite_bound shape.inputPos shape.inputBound x hFin config.rmsEps j
  have hHid : ∀ i : Fin shape.hiddenDim,
      ((forwardWithCache config state x).hidden[i]'i.isLt).Finite ∧
        |numerical32 ((forwardWithCache config state x).hidden[i]'i.isLt)| ≤
          (2 : ℚ) ^ (0 : Int) := by
    intro i
    have hDot := dot64_finite_bound shape.inputBound (state.wIn[i]'i.isLt)
      (rmsNorm x shape.inputPos config.rmsEps) 90 (by decide) (by decide) hXNorm
    have hPre := (affine_narrow_finite _ (state.bHidden[i]'i.isLt) 120 (by decide) (by decide)
      hDot.1 hDot.2).1
    have hAct := activation_apply_finite_bound config.activation _ hPre
    unfold forwardWithCache; dsimp only
    simpa only [Fin.getElem_fin, Vector.getElem_ofFn] using hAct
  refine ⟨fun j => (hXNorm j).1, fun i => by simpa only [zpow_zero] using hHid i, fun k => ?_⟩
  have hDot := dot64_finite_bound shape.hiddenBound (state.wOut[k]'k.isLt)
    (forwardWithCache config state x).hidden 0 (by decide) (by decide) hHid
  have hOut := affine_narrow_finite _ (state.bOut[k]'k.isLt) 30 (by decide) (by decide)
    hDot.1 hDot.2
  rw [show (30 : Int) + 1 = 31 by decide] at hOut
  unfold forwardWithCache at hOut ⊢; dsimp only at hOut ⊢
  simpa only [Fin.getElem_fin, Vector.getElem_ofFn] using hOut
theorem compactTrunk_forward_finite {shape : Shape} (config : Config)
    (state : TrunkState shape) (x : Vector Binary32 shape.inputDim)
    (hFin : ∀ j : Fin shape.inputDim, (x[j]'j.isLt).Finite) (k : Fin shape.outputDim) :
    ((forward config state x)[k]'k.isLt).Finite :=
  ((compactTrunk_forwardWithCache_finite config state x hFin).2.2 k).1
def TrunkStateAllFinite {shape : Shape} (state : TrunkState shape) : Prop :=
  (∀ (i : Fin shape.hiddenDim) (j : Fin shape.inputDim),
    ((state.wIn[i]'i.isLt)[j]'j.isLt).value.Finite) ∧
  (∀ i : Fin shape.hiddenDim, (state.bHidden[i]'i.isLt).value.Finite) ∧
  (∀ (k : Fin shape.outputDim) (i : Fin shape.hiddenDim),
    ((state.wOut[k]'k.isLt)[i]'i.isLt).value.Finite) ∧
  (∀ k : Fin shape.outputDim, (state.bOut[k]'k.isLt).value.Finite) ∧
  (∀ (i : Fin shape.hiddenDim) (j : Fin shape.inputDim),
    ((state.eIn[i]'i.isLt)[j]'j.isLt).value.Finite) ∧
  (∀ i : Fin shape.hiddenDim, (state.eBias[i]'i.isLt).value.Finite) ∧
  (∀ (k : Fin shape.outputDim) (i : Fin shape.hiddenDim),
    ((state.eOut[k]'k.isLt)[i]'i.isLt).value.Finite) ∧
  (∀ k : Fin shape.outputDim, (state.eOutBias[k]'k.isLt).value.Finite) ∧
  (∀ i : Fin shape.hiddenDim, (state.utility[i]'i.isLt).value.Finite) ∧
  state.replacementAcc.value.Finite ∧ state.rng ≠ .zero
theorem trunkState_allFinite {shape : Shape} (state : TrunkState shape) :
    TrunkStateAllFinite state :=
  ⟨fun i j => ((state.wIn[i]'i.isLt)[j]'j.isLt).legal.1,
   fun i => (state.bHidden[i]'i.isLt).legal.1,
   fun k i => ((state.wOut[k]'k.isLt)[i]'i.isLt).legal.1,
   fun k => (state.bOut[k]'k.isLt).legal.1,
   fun i j => ((state.eIn[i]'i.isLt)[j]'j.isLt).legal.1,
   fun i => (state.eBias[i]'i.isLt).legal.1,
   fun k i => ((state.eOut[k]'k.isLt)[i]'i.isLt).legal.1,
   fun k => (state.eOutBias[k]'k.isLt).legal.1,
   fun i => (state.utility[i]'i.isLt).legal.1,
   state.replacementAcc.legal.1, state.rngNonzero⟩
theorem compactTrunk_step_finite {shape : Shape} (config : Config)
    (state : TrunkState shape) (x : Vector Binary32 shape.inputDim)
    (outputGrad : Vector Binary32 shape.outputDim) (tdError : Binary32)
    (hFin : ∀ j : Fin shape.inputDim, (x[j]'j.isLt).Finite) :
    let res := step config state x outputGrad tdError
    (∀ k : Fin shape.outputDim, (res.1.output[k]'k.isLt).Finite) ∧
    (∀ i : Fin shape.hiddenDim, (res.1.hidden[i]'i.isLt).Finite) ∧
    res.1.alphaEff.Finite ∧
    TrunkStateAllFinite res.2 := by
  dsimp only
  have hFwd := compactTrunk_forwardWithCache_finite config state x hFin
  obtain ⟨hOut, hHid, eIn1, eBias1, eOut1, eOutBias1, hAlphaEq⟩ :=
    step_output_eq config state x outputGrad tdError
  have hTr := tracesL1_finite_and_nonneg eIn1 eBias1 eOut1 eOutBias1
  refine ⟨fun k => by rw [hOut]; exact (hFwd.2.2 k).1,
    fun i => by rw [hHid]; exact (hFwd.2.1 i).1, ?_, trunkState_allFinite _⟩
  rw [hAlphaEq]
  exact (obgdEffectiveStep_finite_and_bounds config.stepSize config.obgdKappa tdError _
    hTr.1 hTr.2.1 hTr.2.2).1

end AcornVerif.V2.CompactTrunk
