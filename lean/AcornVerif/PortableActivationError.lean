module

public import AcornVerif.PortableErrorBase
public import AcornVerif.PortableExpError
public import AcornVerif.PortableLnError
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

open Acorn
open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat
open AcornVerif.CurrentFloat AcornVerif.CurrentPower AcornVerif.CurrentArithmetic
open AcornVerif.CurrentOrder AcornVerif.CurrentOperations AcornVerif.CurrentDivision
open AcornVerif.CurrentIntervals AcornVerif.CurrentExponential AcornVerif.CurrentLogarithm
open AcornVerif.CurrentReduction AcornVerif.CurrentSeries AcornVerif.CurrentRounding
open AcornVerif.CurrentPortable AcornVerif.PortableErrorBase
open AcornVerif.PortableExpError

namespace AcornVerif.PortableActivationError

noncomputable def realSigmoid (x : ℝ) : ℝ :=
  (1 + Real.exp (-x))⁻¹

theorem realSigmoid_eq_div (x : ℝ) : realSigmoid x = 1 / (1 + Real.exp (-x)) := by
  simp [realSigmoid]

theorem realSigmoid_eq_exp_div (x : ℝ) : realSigmoid x = Real.exp x / (1 + Real.exp x) := by
  rw [realSigmoid_eq_div, Real.exp_neg]
  have hpos : (0 : ℝ) < Real.exp x := Real.exp_pos x
  have hne : Real.exp x ≠ 0 := ne_of_gt hpos
  field_simp
  ring

theorem realSigmoid_pos (x : ℝ) : 0 < realSigmoid x := by
  rw [realSigmoid_eq_div]
  exact div_pos zero_lt_one (by linarith [Real.exp_pos (-x)])

theorem realSigmoid_lt_one (x : ℝ) : realSigmoid x < 1 := by
  rw [realSigmoid_eq_div, div_lt_one (by linarith [Real.exp_pos (-x)])]
  linarith [Real.exp_pos (-x)]

theorem realSigmoid_bounds (x : ℝ) : 0 < realSigmoid x ∧ realSigmoid x < 1 :=
  ⟨realSigmoid_pos x, realSigmoid_lt_one x⟩

theorem realSigmoid_strictMono : StrictMono realSigmoid := by
  intro a b hab
  rw [realSigmoid_eq_div, realSigmoid_eq_div]
  have h1 : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.mpr (by linarith)
  have hpos : (0 : ℝ) < 1 + Real.exp (-b) := by linarith [Real.exp_pos (-b)]
  exact one_div_lt_one_div_of_lt hpos (by linarith)

noncomputable def realTanh (x : ℝ) : ℝ :=
  (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x))

theorem realTanh_eq_neg_exp (x : ℝ) :
    realTanh x = (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))) := by
  unfold realTanh
  have h2 : Real.exp (-(2 * x)) = Real.exp (-x) * (Real.exp x)⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  have hpos : (0 : ℝ) < Real.exp x := Real.exp_pos x
  have hne : Real.exp x ≠ 0 := ne_of_gt hpos
  rw [h2]
  field_simp

theorem realTanh_eq_expm1 (x : ℝ) :
    realTanh x = (Real.exp (2 * x) - 1) / (2 + (Real.exp (2 * x) - 1)) := by
  unfold realTanh
  have h2 : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hneg : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  have hpos : (0 : ℝ) < Real.exp x := Real.exp_pos x
  have hne : Real.exp x ≠ 0 := ne_of_gt hpos
  have hden1 : Real.exp x + (Real.exp x)⁻¹ ≠ 0 := by positivity
  have hden2 : 2 + (Real.exp x * Real.exp x - 1) ≠ 0 := by nlinarith
  rw [h2, hneg, div_eq_div_iff hden1 hden2]
  field_simp
  ring

theorem realTanh_odd (x : ℝ) : realTanh (-x) = -realTanh x := by
  unfold realTanh
  rw [neg_neg]
  ring

theorem realTanh_bounds (x : ℝ) : -1 < realTanh x ∧ realTanh x < 1 := by
  unfold realTanh
  have hp1 : (0 : ℝ) < Real.exp x := Real.exp_pos x
  have hp2 : (0 : ℝ) < Real.exp (-x) := Real.exp_pos (-x)
  have hden : (0 : ℝ) < Real.exp x + Real.exp (-x) := by linarith
  constructor
  · rw [lt_div_iff₀ hden]
    linarith
  · rw [div_lt_one hden]
    linarith

theorem realTanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ realTanh x := by
  unfold realTanh
  have hden : (0 : ℝ) < Real.exp x + Real.exp (-x) := by
    linarith [Real.exp_pos x, Real.exp_pos (-x)]
  apply div_nonneg _ (le_of_lt hden)
  have hle : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith

theorem realTanh_strictMono : StrictMono realTanh := by
  intro a b hab
  rw [realTanh_eq_neg_exp a, realTanh_eq_neg_exp b]
  have he : Real.exp (-(2 * b)) < Real.exp (-(2 * a)) := Real.exp_lt_exp.mpr (by linarith)
  have hpa : (0 : ℝ) < 1 + Real.exp (-(2 * a)) := by linarith [Real.exp_pos (-(2 * a))]
  have hpb : (0 : ℝ) < 1 + Real.exp (-(2 * b)) := by linarith [Real.exp_pos (-(2 * b))]
  rw [div_lt_div_iff₀ hpa hpb]
  nlinarith

private theorem signOfBitVec0 : Sign.ofBitVec 0#1 = .positive := rfl

private theorem signOfBitVec1 : Sign.ofBitVec 1#1 = .negative := rfl

private theorem negate32_magnitude (x : Binary32) : x.negate.magnitude = x.magnitude := by
  unfold Binary32.negate Binary32.magnitude
  simp only [UInt32.toNat_and, UInt32.toNat_xor]
  change ((x.bits.toNat ^^^ 2 ^ 31) &&& (2 ^ 31 - 1)) = (x.bits.toNat &&& (2 ^ 31 - 1))
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.xor_mod_two_pow,
    Nat.mod_self, Nat.xor_zero]

private theorem negate32_finite (x : Binary32) (hx : x.Finite) : x.negate.Finite := by
  change x.negate.magnitude < 0x7f800000
  rw [negate32_magnitude]
  exact hx

private theorem negate32_sign_bit (x : Binary32) :
    unpackSign (spec := Format.binary32) x.negate.bits.toBitVec =
      unpackSign (spec := Format.binary32) x.bits.toBitVec ^^^ 1#1 := by
  have hlt := x.bits.toNat_lt
  apply BitVec.eq_of_toNat_eq
  change ((x.bits.toNat ^^^ 2 ^ 31) >>> 31) % 2 = ((x.bits.toNat >>> 31) % 2) ^^^ 1
  simp only [Nat.shiftRight_eq_div_pow, Nat.xor_div_two_pow, Nat.div_self (Nat.two_pow_pos 31)]
  have hcases : x.bits.toNat / 2 ^ 31 = 0 ∨ x.bits.toNat / 2 ^ 31 = 1 := by omega
  rcases hcases with h0 | h1
  · rw [h0]; rfl
  · rw [h1]; rfl

private theorem numerical32_negate (x : Binary32) (hx : x.Finite) :
    numerical32 x.negate = -numerical32 x := by
  have hnf : x.negate.Finite := negate32_finite x hx
  rw [numerical32_units x.negate hnf, numerical32_units x hx]
  have hmag : Conversion.magnitudeUnits32 x.negate = Conversion.magnitudeUnits32 x := by
    simp only [Conversion.magnitudeUnits32, negate32_magnitude]
  rw [hmag, negate32_sign_bit]
  cases h : unpackSign (spec := Format.binary32) x.bits.toBitVec using BitVec.casesOn with
  | ofFin s =>
    have hlt := s.isLt
    have hs : s.val = 0 ∨ s.val = 1 := by omega
    rcases hs with h0 | h1
    · have hs0 : BitVec.ofFin s = 0#1 := by apply BitVec.eq_of_toNat_eq; exact h0
      rw [hs0, show (0#1 ^^^ 1#1 : BitVec 1) = 1#1 by decide, signOfBitVec0, signOfBitVec1]
      simp [signCoefficient]
    · have hs1 : BitVec.ofFin s = 1#1 := by apply BitVec.eq_of_toNat_eq; exact h1
      rw [hs1, show (1#1 ^^^ 1#1 : BitVec 1) = 0#1 by decide, signOfBitVec0, signOfBitVec1]
      simp [signCoefficient]

private theorem absWord32_finite (x : Binary32) (hx : x.Finite) :
    (⟨x.bits &&& 0x7fffffff⟩ : Binary32).Finite := by
  change ((x.bits &&& 0x7fffffff) &&& 0x7fffffff).toNat < 0x7f800000
  rw [UInt32.and_assoc, show ((0x7fffffff : UInt32) &&& 0x7fffffff) = 0x7fffffff by decide]
  exact hx

private theorem absWord32_nonneg_sign (x : Binary32) :
    unpackSign (spec := Format.binary32) ((x.bits &&& 0x7fffffff) : UInt32).toBitVec = 0#1 := by
  apply BitVec.eq_of_toNat_eq
  change ((x.bits &&& 0x7fffffff).toNat >>> 31) % 2 = 0
  rw [Nat.shiftRight_eq_div_pow]
  have hm : (x.bits &&& 0x7fffffff).toNat < 2 ^ 31 := Binary32.magnitude_lt x
  rw [Nat.div_eq_of_lt hm]

private theorem numerical32_absWord (x : Binary32) (hx : x.Finite) :
    numerical32 ⟨x.bits &&& 0x7fffffff⟩ = |numerical32 x| := by
  have haf : (⟨x.bits &&& 0x7fffffff⟩ : Binary32).Finite := absWord32_finite x hx
  rw [numerical32_units ⟨x.bits &&& 0x7fffffff⟩ haf, numerical32_units x hx,
    absWord32_nonneg_sign, signOfBitVec0]
  have hmag : Conversion.magnitudeUnits32 ⟨x.bits &&& 0x7fffffff⟩ =
      Conversion.magnitudeUnits32 x := by
    unfold Conversion.magnitudeUnits32 Binary32.magnitude
    rw [UInt32.and_assoc, show ((0x7fffffff : UInt32) &&& 0x7fffffff) = 0x7fffffff by decide]
  rw [hmag]
  have hnn : (0 : ℚ) ≤ (Conversion.magnitudeUnits32 x : ℚ) * (2 : ℚ) ^ (-1074 : Int) :=
    mul_nonneg (Nat.cast_nonneg _) (le_of_lt (zpow_pos (by norm_num) _))
  cases Sign.ofBitVec (unpackSign (spec := Format.binary32) x.bits.toBitVec) with
  | positive =>
    simp only [signCoefficient, one_mul, abs_of_nonneg hnn]
  | negative =>
    simp only [signCoefficient, one_mul, neg_mul, abs_neg, abs_of_nonneg hnn]

private theorem negative_iff_neg_of_nonzero (x : Binary32) (hx : x.Finite)
    (hnz : x.magnitude ≠ 0) :
    (x.negative = true → numerical32 x < 0) ∧ (x.negative = false → 0 < numerical32 x) := by
  have hunits_pos : 0 < Conversion.magnitudeUnits32 x := by
    unfold Conversion.magnitudeUnits32
    dsimp only
    split_ifs with he0
    · have hfpos : 0 < x.magnitude % 2 ^ 23 := by omega
      exact Nat.mul_pos hfpos (Nat.two_pow_pos 925)
    · exact Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have hpos_q : (0 : ℚ) < (Conversion.magnitudeUnits32 x : ℚ) * (2 : ℚ) ^ (-1074 : Int) :=
    mul_pos (by exact_mod_cast hunits_pos) (zpow_pos (by norm_num) _)
  have hlt := x.bits.toNat_lt
  constructor
  · intro hneg
    have hge : 2 ^ 31 ≤ x.bits.toNat := (Binary32.negative_iff x).mp hneg
    have hsign : unpackSign (spec := Format.binary32) x.bits.toBitVec = 1#1 := by
      apply BitVec.eq_of_toNat_eq
      change (x.bits.toNat >>> 31) % 2 = 1
      rw [Nat.shiftRight_eq_div_pow]
      omega
    rw [numerical32_units x hx, hsign, signOfBitVec1]
    simp only [signCoefficient, neg_mul, one_mul]
    linarith
  · intro hpos
    have hnot : ¬ 2 ^ 31 ≤ x.bits.toNat := by
      intro hge
      have ht := (Binary32.negative_iff x).mpr hge
      rw [hpos] at ht
      contradiction
    have hsign : unpackSign (spec := Format.binary32) x.bits.toBitVec = 0#1 := by
      apply BitVec.eq_of_toNat_eq
      change (x.bits.toNat >>> 31) % 2 = 0
      rw [Nat.shiftRight_eq_div_pow]
      omega
    rw [numerical32_units x hx, hsign, signOfBitVec0]
    simp only [signCoefficient, one_mul]
    exact hpos_q

private theorem zero32_val : numerical32 Binary32.zero = 0 := by decide

private theorem one32_val : numerical32 Binary32.one = 1 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = 1
  norm_num

private theorem one64_fin : (⟨0x3ff0000000000000⟩ : Binary64).Finite := by decide

private theorem one64_val : numerical64 (⟨0x3ff0000000000000⟩ : Binary64) = 1 := by
  change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-52 : Int) = 1
  norm_num

private theorem half64_fin : (⟨0x3fe0000000000000⟩ : Binary64).Finite := by decide

private theorem half64_val : numerical64 (⟨0x3fe0000000000000⟩ : Binary64) = 1 / 2 := by
  change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-53 : Int) = 1 / 2
  norm_num

private theorem two64_fin : (⟨0x4000000000000000⟩ : Binary64).Finite := by decide

private theorem two64_val : numerical64 (⟨0x4000000000000000⟩ : Binary64) = 2 := by
  change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-51 : Int) = 2
  norm_num

private theorem threeHalves64_fin : (⟨0x3ff8000000000000⟩ : Binary64).Finite := by decide

private theorem threeHalves64_val : numerical64 (⟨0x3ff8000000000000⟩ : Binary64) = 3 / 2 := by
  change (1 : ℚ) * 6755399441055744 * (2 : ℚ) ^ (-52 : Int) = 3 / 2
  norm_num

private theorem eighteen32_val :
    (⟨0x41900000⟩ : Binary32).Finite ∧ numerical32 ⟨0x41900000⟩ = 18 := by
  refine ⟨by decide, ?_⟩
  change (1 : ℚ) * 9437184 * (2 : ℚ) ^ (-19 : Int) = 18
  norm_num

private theorem ten32_val :
    (⟨0x41200000⟩ : Binary32).Finite ∧ numerical32 ⟨0x41200000⟩ = 10 := by
  refine ⟨by decide, ?_⟩
  change (1 : ℚ) * 10485760 * (2 : ℚ) ^ (-20 : Int) = 10
  norm_num

private theorem eighth32_val :
    (⟨0x3e000000⟩ : Binary32).Finite ∧ numerical32 ⟨0x3e000000⟩ = 1 / 8 := by
  refine ⟨by decide, ?_⟩
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-26 : Int) = 1 / 8
  norm_num

private theorem two32_val :
    (⟨0x40000000⟩ : Binary32).Finite ∧ numerical32 ⟨0x40000000⟩ = 2 := by
  refine ⟨by decide, ?_⟩
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-22 : Int) = 2
  norm_num

private theorem expUnderflow_val :
    (⟨Acorn.Constants.expUnderflowBits⟩ : Binary32).Finite ∧
      numerical32 ⟨Acorn.Constants.expUnderflowBits⟩ = -104 := by
  refine ⟨by decide, ?_⟩
  change (-1 : ℚ) * 13631488 * (2 : ℚ) ^ (-17 : Int) = -104
  norm_num

private theorem expOverflow_val :
    (⟨Acorn.Constants.expOverflowBits⟩ : Binary32).Finite ∧
      numerical32 ⟨Acorn.Constants.expOverflowBits⟩ = 89 := by
  refine ⟨by decide, ?_⟩
  change (1 : ℚ) * 11665408 * (2 : ℚ) ^ (-17 : Int) = 89
  norm_num

private theorem expSaturation_none_of_bounds (value : Binary32) (finite : value.Finite)
    (lo : -104 < numerical32 value) (hi : numerical32 value < 89) :
    Portable.expSaturation value = none := by
  unfold Portable.expSaturation
  have hnan : value.isNaN = false := Binary32.finite_not_nan value finite
  have hovf : value.less ⟨Acorn.Constants.expOverflowBits⟩ = true := by
    rw [numerical32_less _ _ finite expOverflow_val.1, expOverflow_val.2, decide_eq_true_eq]
    exact hi
  have hund : (Binary32.mk Acorn.Constants.expUnderflowBits).less value = true := by
    rw [numerical32_less _ _ expUnderflow_val.1 finite, expUnderflow_val.2, decide_eq_true_eq]
    exact lo
  simp [hnan, hovf, hund]

private theorem expWide_rel_error (value : Binary32) (finite : value.Finite)
    (lo : -104 < numerical32 value) (hi : numerical32 value < 89) :
    (Portable.expWide value).Finite ∧
      |(numerical64 (Portable.expWide value) : ℝ) - Real.exp (numerical32 value : ℝ)| ≤
        (2 : ℝ) ^ (-41 : Int) * Real.exp (numerical32 value : ℝ) := by
  have hsat := expSaturation_none_of_bounds value finite lo hi
  have h := exp_admitted_wide_rel_error value hsat
  rw [Portable.expWide_eq_spec]
  exact ⟨h.1, h.2.2⟩

private theorem scale_normal64_band_exact (y : Binary64) (q : Int)
    (hyFin : y.Finite) (hyLo : (1 / 2 : ℝ) ≤ (numerical64 y : ℝ))
    (hyHi : (numerical64 y : ℝ) < 4) (hqLo : -75 ≤ q) (hqHi : q ≤ 63) :
    (y.mul (Portable.powerOfTwo q)).Finite ∧
      numerical64 (y.mul (Portable.powerOfTwo q)) = numerical64 y * (2 : ℚ) ^ q := by
  have hyPos_r : (0 : ℝ) < (numerical64 y : ℝ) := by linarith
  have hsign0 : y.bits.toNat / 2 ^ 63 = 0 := by
    have hlt := y.bits.toNat_lt
    by_contra hne
    have hdiv1 : y.bits.toNat / 2 ^ 63 = 1 := by omega
    have hu : unpackSign (spec := Format.binary64) y.bits.toBitVec = 1#1 := by
      apply BitVec.eq_of_toNat_eq
      change (y.bits.toNat >>> 63) % 2 = 1
      rw [Nat.shiftRight_eq_div_pow, hdiv1]
    have hq := numerical64_units y hyFin
    rw [hu, signOfBitVec1] at hq
    simp only [signCoefficient, neg_mul, one_mul] at hq
    have hnn : (0 : ℚ) ≤ (Conversion.magnitudeUnits64 y : ℚ) * (2 : ℚ) ^ (-1074 : Int) :=
      mul_nonneg (Nat.cast_nonneg _) (le_of_lt (zpow_pos (by norm_num) _))
    have hle0 : (numerical64 y : ℝ) ≤ 0 := by exact_mod_cast (by linarith : numerical64 y ≤ 0)
    linarith
  let ev : UInt64 := (y.bits >>> 52) &&& 0x7ff
  let fv : UInt64 := y.bits &&& 0xfffffffffffff
  have hmag : y.magnitude = y.bits.toNat := by
    change y.bits.toNat &&& (2 ^ 63 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have hd : y.bits.toNat = ev.toNat * 2 ^ 52 + fv.toNat := by
    have h := Conversion.fields64_decomposition y
    rw [hmag] at h
    exact h
  have hf : fv.toNat < 2 ^ 52 := Conversion.fraction64_bound y.bits
  have hev_lt2047 : ev.toNat < 2047 := by
    change y.magnitude < 0x7ff0000000000000 at hyFin
    omega
  have hu0 : unpackSign (spec := Format.binary64) y.bits.toBitVec = 0#1 := by
    apply BitVec.eq_of_toNat_eq
    change (y.bits.toNat >>> 63) % 2 = 0
    rw [Nat.shiftRight_eq_div_pow, hsign0]
  have hyUnits : numerical64 y = (fieldUnits 52 (ev.toNat * 2 ^ 52 + fv.toNat) : ℚ) *
      (2 : ℚ) ^ (-1074 : Int) := by
    rw [numerical64_fieldUnits y hyFin, hu0, signOfBitVec0, hmag, hd]
    simp only [signCoefficient, one_mul]
  have hev_ge : 1022 ≤ ev.toNat := by
    by_contra hlt
    have hlt' : ev.toNat ≤ 1021 := by omega
    rw [fieldUnits_fields 52 ev.toNat fv.toNat hf] at hyUnits
    split_ifs at hyUnits with he0
    · have hfv_r : (fv.toNat : ℝ) < (2 : ℝ) ^ (52 : Nat) := by exact_mod_cast hf
      have hyr := congrArg (fun q : ℚ => (q : ℝ)) hyUnits
      simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat] at hyr
      have hlt2 : (numerical64 y : ℝ) < (2 : ℝ) ^ (-1022 : Int) := by
        rw [hyr]
        calc
          (fv.toNat : ℝ) * (2 : ℝ) ^ (-1074 : Int) <
              (2 : ℝ) ^ (52 : Nat) * (2 : ℝ) ^ (-1074 : Int) :=
            mul_lt_mul_of_pos_right hfv_r (zpow_pos (by norm_num) _)
          _ = (2 : ℝ) ^ (-1022 : Int) := by
            rw [← zpow_natCast (2 : ℝ) 52, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; rfl
      have hnum : (2 : ℝ) ^ (-1022 : Int) < 1 / 2 := by
        have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr
          (by decide : (-1022 : Int) < -1)
        simpa using this
      linarith
    · have hfv_r : ((2 ^ 52 + fv.toNat : Nat) : ℝ) < (2 : ℝ) ^ (53 : Nat) := by
        exact_mod_cast (by omega : 2 ^ 52 + fv.toNat < 2 ^ 53)
      have hyr := congrArg (fun q : ℚ => (q : ℝ)) hyUnits
      simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat] at hyr
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hyr
      have hpow : (2 : ℝ) ^ (ev.toNat - 1) * (2 : ℝ) ^ (-1074 : Int) ≤ (2 : ℝ) ^ (-54 : Int) := by
        rw [← zpow_natCast (2 : ℝ) (ev.toNat - 1), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hlt2 : (numerical64 y : ℝ) < 1 / 2 := by
        rw [hyr, mul_assoc]
        calc
          _ < (2 : ℝ) ^ (53 : Nat) * ((2 : ℝ) ^ (ev.toNat - 1) * (2 : ℝ) ^ (-1074 : Int)) :=
            mul_lt_mul_of_pos_right hfv_r (mul_pos (by positivity) (zpow_pos (by norm_num) _))
          _ ≤ (2 : ℝ) ^ (53 : Nat) * (2 : ℝ) ^ (-54 : Int) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = 1 / 2 := by
            rw [← zpow_natCast (2 : ℝ) 53, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      linarith
  have hev_le : ev.toNat ≤ 1024 := by
    by_contra hgt
    have hge : 1025 ≤ ev.toNat := by omega
    rw [fieldUnits_fields 52 ev.toNat fv.toNat hf,
      ite_eq_right (by omega : ¬ ev.toNat = 0)] at hyUnits
    have hyr := congrArg (fun q : ℚ => (q : ℝ)) hyUnits
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat] at hyr
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hyr
    have hlo1 : (2 : ℝ) ^ (52 : Nat) ≤ ((2 ^ 52 + fv.toNat : Nat) : ℝ) := by
      exact_mod_cast Nat.le_add_right (2 ^ 52) fv.toNat
    have hlo2 : (2 : ℝ) ^ (-50 : Int) ≤ (2 : ℝ) ^ (ev.toNat - 1) * (2 : ℝ) ^ (-1074 : Int) := by
      rw [← zpow_natCast (2 : ℝ) (ev.toNat - 1), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hge4 : (4 : ℝ) ≤ (numerical64 y : ℝ) := by
      rw [hyr, mul_assoc]
      calc
        (4 : ℝ) = (2 : ℝ) ^ (52 : Nat) * (2 : ℝ) ^ (-50 : Int) := by
          rw [← zpow_natCast (2 : ℝ) 52, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        _ ≤ _ := mul_le_mul hlo1 hlo2 (by positivity) (by positivity)
    linarith
  have hpoly := model_positive_normal_word y (by omega)
    (by change 0 < ev.toNat; omega) (by change ev.toNat < 2047; omega)
  let m : Nat := 2 ^ 52 + fv.toNat
  let e : Int := (ev.toNat : Int) - 1075
  have hmul_eq : y.mul (Portable.powerOfTwo q) =
      ⟨(Float.Model.pack (.finite .positive m (e + q) (by omega))).toBits⟩ := by
    conv_lhs => rw [hpoly]
    exact binary64_scale_normal_model m e q (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  have hdec_y : decoded64 y = .finite .positive m e (by omega) := by
    conv_lhs => rw [hpoly]
    exact model_unpack_pack_normal .positive m e (by omega) (by omega) (by omega) (by omega)
  have hdec_mul : decoded64 (y.mul (Portable.powerOfTwo q)) =
      .finite .positive m (e + q) (by omega) := by
    rw [hmul_eq]
    exact model_unpack_pack_normal .positive m (e + q) (by omega) (by omega)
      (by omega) (by omega)
  have hmulFin : (y.mul (Portable.powerOfTwo q)).Finite := by
    apply (model_decoded64_finite _).mp
    rw [hdec_mul]
    rfl
  refine ⟨hmulFin, ?_⟩
  unfold numerical64
  rw [hdec_mul, hdec_y]
  simp only [unpackedValue, signCoefficient, one_mul, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  ring

private theorem half64_eq_powerOfTwo :
    (⟨0x3fe0000000000000⟩ : Binary64) = Portable.powerOfTwo (-1) := by decide

private theorem sqrtStep_contract (mantissa guess : Binary64) (m s ε : ℝ)
    (hmFin : mantissa.Finite) (hgFin : guess.Finite)
    (hmEq : (numerical64 mantissa : ℝ) = m)
    (hmLo : 1 ≤ m) (hmHi : m ≤ 4)
    (hs : s = Real.sqrt m)
    (hgLo : 9 / 10 ≤ (numerical64 guess : ℝ)) (hgHi : (numerical64 guess : ℝ) ≤ 5 / 2)
    (hε : |(numerical64 guess : ℝ) - s| ≤ ε) :
    (Portable.sqrtStep mantissa guess).Finite ∧
      |(numerical64 (Portable.sqrtStep mantissa guess) : ℝ) - s| ≤
        ε ^ 2 / (2 * (numerical64 guess : ℝ)) + (2 : ℝ) ^ (-49 : Int) := by
  set y : ℝ := (numerical64 guess : ℝ)
  have hyPos : 0 < y := by linarith
  have hyNe_q : numerical64 guess ≠ 0 := by
    intro h0
    have hr : y = 0 := by simp [y, h0]
    linarith
  have hdivBound_r : |m / y| ≤ 5 := by
    rw [abs_of_pos (div_pos (by linarith) hyPos), div_le_iff₀ hyPos]
    linarith
  have hdivBound_q : |numerical64 mantissa / numerical64 guess| ≤ 65536 := by
    exact (Rat.cast_le (K := ℝ)).mp (by
      push_cast; rw [hmEq]; exact le_trans hdivBound_r (by norm_num))
  have hdivFin : (mantissa.div guess).Finite :=
    (binary64_div_finite_error mantissa guess hmFin hgFin hyNe_q hdivBound_q).1
  have hdivRound := binary64_div_roundNearestEven mantissa guess hmFin hgFin hyNe_q hdivFin
  rw [hmEq] at hdivRound
  have hdivLe8 : |m / y| ≤ (2 : ℝ) ^ (3 : Int) := le_trans hdivBound_r (by norm_num)
  have hdivErr : |(numerical64 (mantissa.div guess) : ℝ) - m / y| ≤ (2 : ℝ) ^ (-50 : Int) := by
    rw [hdivRound]
    have h := roundAt64_local (m / y) 3 hdivLe8 (by decide)
    exact le_trans h (by norm_num)
  have hsumBound_r : |y + (numerical64 (mantissa.div guess) : ℝ)| ≤ (2 : ℝ) ^ (3 : Int) := by
    have ht1 := abs_add_le y (numerical64 (mantissa.div guess) : ℝ)
    have ht2 := abs_add_le ((numerical64 (mantissa.div guess) : ℝ) - m / y) (m / y)
    rw [sub_add_cancel] at ht2
    have h1 : |y| ≤ 5 / 2 := by rw [abs_of_pos hyPos]; exact hgHi
    have hstep1 := le_trans ht2 (add_le_add hdivErr hdivBound_r)
    have hstep2 := le_trans ht1 (add_le_add h1 hstep1)
    exact le_trans hstep2 (by norm_num)
  have hsumBound_q : |numerical64 guess + numerical64 (mantissa.div guess)| ≤ 65536 := by
    exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact le_trans hsumBound_r (by norm_num))
  have hsumFin : (guess.add (mantissa.div guess)).Finite :=
    (binary64_add_finite_error guess (mantissa.div guess) hgFin hdivFin hsumBound_q).1
  have hsumRound := binary64_add_roundNearestEven guess (mantissa.div guess) hgFin hdivFin hsumFin
  have hsumErr : |(numerical64 (guess.add (mantissa.div guess)) : ℝ) -
      (y + (numerical64 (mantissa.div guess) : ℝ))| ≤ (2 : ℝ) ^ (-50 : Int) := by
    rw [hsumRound]
    have h := roundAt64_local _ 3 hsumBound_r (by decide)
    exact le_trans h (by norm_num)
  have hsumAbs : |(numerical64 (guess.add (mantissa.div guess)) : ℝ)| ≤ 8 := by
    have ht := abs_add_le
      ((numerical64 (guess.add (mantissa.div guess)) : ℝ) -
        (y + (numerical64 (mantissa.div guess) : ℝ)))
      (y + (numerical64 (mantissa.div guess) : ℝ))
    rw [sub_add_cancel] at ht
    have ht2 := abs_add_le y (numerical64 (mantissa.div guess) : ℝ)
    have ht3 := abs_add_le ((numerical64 (mantissa.div guess) : ℝ) - m / y) (m / y)
    rw [sub_add_cancel] at ht3
    have hmy : |m / y| ≤ 40 / 9 := by
      rw [abs_of_pos (div_pos (by linarith) hyPos), div_le_iff₀ hyPos]
      linarith
    have h1y : |y| ≤ 5 / 2 := by rw [abs_of_pos hyPos]; exact hgHi
    have hstep1 := le_trans ht3 (add_le_add hdivErr hmy)
    have hstep2 := le_trans ht2 (add_le_add h1y hstep1)
    have hstep3 := le_trans ht (add_le_add hsumErr hstep2)
    exact le_trans hstep3 (by norm_num)
  have hprodBound_r : |(numerical64 (guess.add (mantissa.div guess)) : ℝ) * (1 / 2)| ≤
      (2 : ℝ) ^ (2 : Int) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact le_trans (mul_le_mul_of_nonneg_right hsumAbs (by norm_num)) (by norm_num)
  have hprodBound_q :
      |numerical64 (guess.add (mantissa.div guess)) *
        numerical64 (⟨0x3fe0000000000000⟩ : Binary64)| ≤ 65536 := by
    rw [half64_val]
    exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact le_trans hprodBound_r (by norm_num))
  have hstepFin : (Portable.sqrtStep mantissa guess).Finite :=
    (binary64_mul_finite_error (guess.add (mantissa.div guess)) ⟨0x3fe0000000000000⟩
      hsumFin half64_fin hprodBound_q).1
  have hstepRound := binary64_mul_roundNearestEven (guess.add (mantissa.div guess))
    ⟨0x3fe0000000000000⟩ hsumFin half64_fin hstepFin
  rw [half64_val] at hstepRound
  push_cast at hstepRound
  have hmulErr : |(numerical64 (Portable.sqrtStep mantissa guess) : ℝ) -
      (numerical64 (guess.add (mantissa.div guess)) : ℝ) * (1 / 2)| ≤ (2 : ℝ) ^ (-51 : Int) := by
    change |(numerical64 ((guess.add (mantissa.div guess)).mul ⟨0x3fe0000000000000⟩) : ℝ) - _| ≤ _
    rw [hstepRound]
    have h := roundAt64_local _ 2 hprodBound_r (by decide)
    exact le_trans h (by norm_num)
  have hsSq : s ^ 2 = m := by rw [hs]; exact Real.sq_sqrt (by linarith)
  have halg : (y + m / y) * (1 / 2) - s = (y - s) ^ 2 / (2 * y) := by
    have hyne : y ≠ 0 := ne_of_gt hyPos
    rw [← hsSq]
    field_simp
    ring
  have halgBound : |(y + m / y) * (1 / 2) - s| ≤ ε ^ 2 / (2 * y) := by
    rw [halg, abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith))]
    have hsq : (y - s) ^ 2 ≤ ε ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hε 2
    exact div_le_div_of_nonneg_right hsq (by linarith)
  refine ⟨hstepFin, ?_⟩
  have hdecomp :
      (numerical64 (Portable.sqrtStep mantissa guess) : ℝ) - s =
        ((numerical64 (Portable.sqrtStep mantissa guess) : ℝ) -
          (numerical64 (guess.add (mantissa.div guess)) : ℝ) * (1 / 2)) +
        (((numerical64 (guess.add (mantissa.div guess)) : ℝ) -
          (y + (numerical64 (mantissa.div guess) : ℝ))) * (1 / 2)) +
        (((numerical64 (mantissa.div guess) : ℝ) - m / y) * (1 / 2)) +
        ((y + m / y) * (1 / 2) - s) := by ring
  have ht1 := abs_add_le
    (((numerical64 (Portable.sqrtStep mantissa guess) : ℝ) -
        (numerical64 (guess.add (mantissa.div guess)) : ℝ) * (1 / 2)) +
      (((numerical64 (guess.add (mantissa.div guess)) : ℝ) -
        (y + (numerical64 (mantissa.div guess) : ℝ))) * (1 / 2)) +
      (((numerical64 (mantissa.div guess) : ℝ) - m / y) * (1 / 2)))
    ((y + m / y) * (1 / 2) - s)
  have ht2 := abs_add_le
    (((numerical64 (Portable.sqrtStep mantissa guess) : ℝ) -
        (numerical64 (guess.add (mantissa.div guess)) : ℝ) * (1 / 2)) +
      (((numerical64 (guess.add (mantissa.div guess)) : ℝ) -
        (y + (numerical64 (mantissa.div guess) : ℝ))) * (1 / 2)))
    (((numerical64 (mantissa.div guess) : ℝ) - m / y) * (1 / 2))
  have ht3 := abs_add_le
    ((numerical64 (Portable.sqrtStep mantissa guess) : ℝ) -
      (numerical64 (guess.add (mantissa.div guess)) : ℝ) * (1 / 2))
    (((numerical64 (guess.add (mantissa.div guess)) : ℝ) -
      (y + (numerical64 (mantissa.div guess) : ℝ))) * (1 / 2))
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  rw [abs_mul, abs_of_pos hhalf_pos] at ht2 ht3
  rw [hdecomp]
  have hdivErr' : |(numerical64 (mantissa.div guess) : ℝ) - m / y| * (1 / 2) ≤
      (2 : ℝ) ^ (-50 : Int) * (1 / 2) :=
    mul_le_mul_of_nonneg_right hdivErr (by norm_num)
  have hsumErr' : |(numerical64 (guess.add (mantissa.div guess)) : ℝ) -
      (y + (numerical64 (mantissa.div guess) : ℝ))| * (1 / 2) ≤
      (2 : ℝ) ^ (-50 : Int) * (1 / 2) :=
    mul_le_mul_of_nonneg_right hsumErr (by norm_num)
  have h12 := le_trans ht3 (add_le_add hmulErr hsumErr')
  have h123 := le_trans ht2 (add_le_add h12 hdivErr')
  have h123_bound : _ ≤ (2 : ℝ) ^ (-49 : Int) := le_trans h123 (by norm_num)
  have h1234 := le_trans ht1 (add_le_add h123_bound halgBound)
  linarith only [h1234]

private theorem sqrtStep_tight (mantissa guess : Binary64) (m s ε : ℝ)
    (hmFin : mantissa.Finite) (hgFin : guess.Finite)
    (hmEq : (numerical64 mantissa : ℝ) = m)
    (hmLo : 1 ≤ m) (hmHi : m ≤ 4 - (2 : ℝ) ^ (-22 : Int))
    (hs : s = Real.sqrt m)
    (hε_small : ε ≤ (2 : ℝ) ^ (-30 : Int))
    (hε : |(numerical64 guess : ℝ) - s| ≤ ε) :
    (Portable.sqrtStep mantissa guess).Finite ∧
      |(numerical64 (Portable.sqrtStep mantissa guess) : ℝ) - s| < (2 : ℝ) ^ (-51 : Int) := by
  set y : ℝ := (numerical64 guess : ℝ)
  have hsLo : 1 ≤ s := by
    rw [hs]
    simpa using Real.sqrt_le_sqrt hmLo
  have hsHi : s ≤ 2 - (2 : ℝ) ^ (-25 : Int) := by
    rw [hs]
    have hsq : m ≤ (2 - (2 : ℝ) ^ (-25 : Int)) ^ 2 := by
      have hnum : (4 : ℝ) - (2 : ℝ) ^ (-22 : Int) ≤ (2 - (2 : ℝ) ^ (-25 : Int)) ^ 2 := by norm_num
      linarith
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 - (2 : ℝ) ^ (-25 : Int))] at h
  obtain ⟨hyLoDiff, hyHiDiff⟩ := abs_le.mp hε
  have hyLo : 99 / 100 ≤ y := by
    have hε100 : ε ≤ 1 / 100 := le_trans hε_small (by norm_num)
    linarith only [hsLo, hyLoDiff, hε100]
  have hyHi : y ≤ 2 - (2 : ℝ) ^ (-26 : Int) := by
    have hε_gap : ε ≤ (2 : ℝ) ^ (-25 : Int) - (2 : ℝ) ^ (-26 : Int) :=
      le_trans hε_small (by norm_num)
    linarith only [hsHi, hyHiDiff, hε_gap]
  have hyPos : 0 < y := by linarith only [hyLo]
  have hyNe_q : numerical64 guess ≠ 0 := by
    intro h0
    have hr : y = 0 := by simp [y, h0]
    linarith only [hyPos, hr]
  have hmy_le2 : m / y ≤ 2 := by
    rw [div_le_iff₀ hyPos]
    have h1 : m = s ^ 2 := by rw [hs]; exact (Real.sq_sqrt (by linarith only [hmLo])).symm
    have hε_half : 2 * ε ≤ (2 : ℝ) ^ (-25 : Int) := by
      calc
        2 * ε ≤ 2 * (2 : ℝ) ^ (-30 : Int) := mul_le_mul_of_nonneg_left hε_small (by norm_num)
        _ ≤ (2 : ℝ) ^ (-25 : Int) := by norm_num
    have h2 : s ^ 2 ≤ 2 * y := by
      calc
        s ^ 2 = s * s := sq s
        _ ≤ s * (2 - (2 : ℝ) ^ (-25 : Int)) :=
          mul_le_mul_of_nonneg_left hsHi (by linarith only [hsLo])
        _ = 2 * s - s * (2 : ℝ) ^ (-25 : Int) := by ring
        _ ≤ 2 * s - 1 * (2 : ℝ) ^ (-25 : Int) := by
          have := mul_le_mul_of_nonneg_right hsLo (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-25 : Int))
          linarith only [this]
        _ ≤ 2 * y := by linarith only [hyLoDiff, hε_half]
    linarith only [h1, h2]
  have hdivBound_r : |m / y| ≤ (2 : ℝ) ^ (1 : Int) := by
    rw [abs_of_pos (div_pos (by linarith only [hmLo]) hyPos), zpow_one]
    exact hmy_le2
  have hdivBound_q : |numerical64 mantissa / numerical64 guess| ≤ 65536 := by
    exact (Rat.cast_le (K := ℝ)).mp (by
      push_cast; rw [hmEq]; exact le_trans hdivBound_r (by norm_num))
  have hdivFin : (mantissa.div guess).Finite :=
    (binary64_div_finite_error mantissa guess hmFin hgFin hyNe_q hdivBound_q).1
  have hdivRound := binary64_div_roundNearestEven mantissa guess hmFin hgFin hyNe_q hdivFin
  rw [hmEq] at hdivRound
  have hdivErr : |(numerical64 (mantissa.div guess) : ℝ) - m / y| ≤ (2 : ℝ) ^ (-52 : Int) := by
    rw [hdivRound]
    have h := roundAt64_local (m / y) 1 hdivBound_r (by decide)
    exact le_trans h (by norm_num)
  obtain ⟨hdivLoDiff, hdivHiDiff⟩ := abs_le.mp hdivErr
  have hdivPos : 1 / 2 - (2 : ℝ) ^ (-52 : Int) ≤ (numerical64 (mantissa.div guess) : ℝ) := by
    have hy2 : y ≤ 2 := le_trans hyHi (by norm_num)
    have hmy_lo : 1 / 2 ≤ m / y := by rw [le_div_iff₀ hyPos]; linarith only [hmLo, hy2]
    linarith only [hmy_lo, hdivLoDiff]
  have hsumExact_hi : y + (numerical64 (mantissa.div guess) : ℝ) ≤ 4 - (2 : ℝ) ^ (-27 : Int) := by
    have hdiv_ub : (numerical64 (mantissa.div guess) : ℝ) ≤ 2 + (2 : ℝ) ^ (-52 : Int) := by
      calc
        (numerical64 (mantissa.div guess) : ℝ) =
            ((numerical64 (mantissa.div guess) : ℝ) - m / y) + m / y := by ring
        _ ≤ (2 : ℝ) ^ (-52 : Int) + 2 := add_le_add hdivHiDiff hmy_le2
        _ = 2 + (2 : ℝ) ^ (-52 : Int) := add_comm _ _
    exact le_trans (add_le_add hyHi hdiv_ub) (by norm_num)
  have hsumExact_lo : 1 ≤ y + (numerical64 (mantissa.div guess) : ℝ) := by
    exact le_trans (by norm_num) (add_le_add hyLo hdivPos)
  have hsumBound_r : |y + (numerical64 (mantissa.div guess) : ℝ)| ≤ (2 : ℝ) ^ (2 : Int) := by
    rw [abs_of_pos (by linarith only [hsumExact_lo])]
    exact le_trans hsumExact_hi (by norm_num)
  have hsumBound_q : |numerical64 guess + numerical64 (mantissa.div guess)| ≤ 65536 := by
    exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact le_trans hsumBound_r (by norm_num))
  have hsumFin : (guess.add (mantissa.div guess)).Finite :=
    (binary64_add_finite_error guess (mantissa.div guess) hgFin hdivFin hsumBound_q).1
  have hsumRound := binary64_add_roundNearestEven guess (mantissa.div guess) hgFin hdivFin hsumFin
  have hsumErr : |(numerical64 (guess.add (mantissa.div guess)) : ℝ) -
      (y + (numerical64 (mantissa.div guess) : ℝ))| ≤ (2 : ℝ) ^ (-51 : Int) := by
    rw [hsumRound]
    have h := roundAt64_local _ 2 hsumBound_r (by decide)
    exact le_trans h (by norm_num)
  obtain ⟨hsumLoDiff, hsumHiDiff⟩ := abs_le.mp hsumErr
  have hsumLo : (1 / 2 : ℝ) ≤ (numerical64 (guess.add (mantissa.div guess)) : ℝ) := by
    have hlo : 1 - (2 : ℝ) ^ (-51 : Int) ≤ (numerical64 (guess.add (mantissa.div guess)) : ℝ) := by
      linarith only [hsumExact_lo, hsumLoDiff]
    exact le_trans (by norm_num) hlo
  have hsumHi : (numerical64 (guess.add (mantissa.div guess)) : ℝ) < 4 := by
    have hhi : (numerical64 (guess.add (mantissa.div guess)) : ℝ) ≤
        (4 - (2 : ℝ) ^ (-27 : Int)) + (2 : ℝ) ^ (-51 : Int) := by
      linarith only [hsumExact_hi, hsumHiDiff]
    exact lt_of_le_of_lt hhi (by norm_num)
  have hhalfExact := scale_normal64_band_exact (guess.add (mantissa.div guess)) (-1)
    hsumFin hsumLo hsumHi (by decide) (by decide)
  rw [← half64_eq_powerOfTwo] at hhalfExact
  have hstepFin : (Portable.sqrtStep mantissa guess).Finite := hhalfExact.1
  have hstepVal : (numerical64 (Portable.sqrtStep mantissa guess) : ℝ) =
      (numerical64 (guess.add (mantissa.div guess)) : ℝ) * (1 / 2) := by
    change (numerical64 ((guess.add (mantissa.div guess)).mul ⟨0x3fe0000000000000⟩) : ℝ) = _
    have hr := congrArg (fun q : ℚ => (q : ℝ)) hhalfExact.2
    simp only [Rat.cast_mul, Rat.cast_zpow, Rat.cast_ofNat] at hr
    rw [show (2 : ℝ) ^ (-1 : Int) = 1 / 2 by norm_num] at hr
    exact hr
  have hsSq : s ^ 2 = m := by rw [hs]; exact Real.sq_sqrt (by linarith only [hmLo])
  have halg : (y + m / y) * (1 / 2) - s = (y - s) ^ 2 / (2 * y) := by
    have hyne : y ≠ 0 := ne_of_gt hyPos
    rw [← hsSq]
    field_simp
    ring
  have halgBound : |(y + m / y) * (1 / 2) - s| ≤ (2 : ℝ) ^ (-60 : Int) := by
    rw [halg, abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith only [hyPos]))]
    have hsq : (y - s) ^ 2 ≤ ((2 : ℝ) ^ (-30 : Int)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_trans hε hε_small) 2
    have hden : (1 : ℝ) ≤ 2 * y := by linarith only [hyLo]
    have hdiv : (y - s) ^ 2 / (2 * y) ≤ ((2 : ℝ) ^ (-30 : Int)) ^ 2 / 1 := by
      calc
        (y - s) ^ 2 / (2 * y) ≤ ((2 : ℝ) ^ (-30 : Int)) ^ 2 / (2 * y) :=
          div_le_div_of_nonneg_right hsq (by linarith only [hyPos])
        _ ≤ ((2 : ℝ) ^ (-30 : Int)) ^ 2 / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hden
    exact le_trans hdiv (by norm_num)
  refine ⟨hstepFin, ?_⟩
  have hdecomp :
      (numerical64 (Portable.sqrtStep mantissa guess) : ℝ) - s =
        (((numerical64 (guess.add (mantissa.div guess)) : ℝ) -
          (y + (numerical64 (mantissa.div guess) : ℝ))) * (1 / 2)) +
        (((numerical64 (mantissa.div guess) : ℝ) - m / y) * (1 / 2)) +
        ((y + m / y) * (1 / 2) - s) := by rw [hstepVal]; ring
  have ht1 := abs_add_le
    ((((numerical64 (guess.add (mantissa.div guess)) : ℝ) -
        (y + (numerical64 (mantissa.div guess) : ℝ))) * (1 / 2)) +
      (((numerical64 (mantissa.div guess) : ℝ) - m / y) * (1 / 2)))
    ((y + m / y) * (1 / 2) - s)
  have ht2 := abs_add_le
    (((numerical64 (guess.add (mantissa.div guess)) : ℝ) -
      (y + (numerical64 (mantissa.div guess) : ℝ))) * (1 / 2))
    (((numerical64 (mantissa.div guess) : ℝ) - m / y) * (1 / 2))
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  rw [abs_mul, abs_mul, abs_of_pos hhalf_pos] at ht2
  rw [hdecomp]
  have h1 : |(numerical64 (guess.add (mantissa.div guess)) : ℝ) -
      (y + (numerical64 (mantissa.div guess) : ℝ))| * (1 / 2) ≤ (2 : ℝ) ^ (-51 : Int) * (1 / 2) :=
    mul_le_mul_of_nonneg_right hsumErr (by norm_num)
  have h2 : |(numerical64 (mantissa.div guess) : ℝ) - m / y| * (1 / 2) ≤
      (2 : ℝ) ^ (-52 : Int) * (1 / 2) :=
    mul_le_mul_of_nonneg_right hdivErr (by norm_num)
  have h12 := le_trans ht2 (add_le_add h1 h2)
  have h123 := le_trans ht1 (add_le_add h12 halgBound)
  exact lt_of_le_of_lt h123 (by norm_num)

private theorem sqrtHeron5_error (mantissa : Binary64) (m : ℝ)
    (hmFin : mantissa.Finite) (hmEq : (numerical64 mantissa : ℝ) = m)
    (hmLo : 1 ≤ m) (hmHi : m ≤ 4 - (2 : ℝ) ^ (-22 : Int)) :
    let y0 : Binary64 := ⟨0x3ff8000000000000⟩
    let y1 := Portable.sqrtStep mantissa y0
    let y2 := Portable.sqrtStep mantissa y1
    let y3 := Portable.sqrtStep mantissa y2
    let y4 := Portable.sqrtStep mantissa y3
    let y5 := Portable.sqrtStep mantissa y4
    y5.Finite ∧ |(numerical64 y5 : ℝ) - Real.sqrt m| < (2 : ℝ) ^ (-51 : Int) := by
  dsimp only
  set s : ℝ := Real.sqrt m
  have hsLo : 1 ≤ s := by simpa [s] using Real.sqrt_le_sqrt hmLo
  have hsHi : s ≤ 2 := by
    have h := Real.sqrt_le_sqrt (le_trans hmHi (by norm_num : 4 - (2 : ℝ) ^ (-22 : Int) ≤ 4))
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  set y0 : Binary64 := ⟨0x3ff8000000000000⟩
  set y1 := Portable.sqrtStep mantissa y0
  set y2 := Portable.sqrtStep mantissa y1
  set y3 := Portable.sqrtStep mantissa y2
  set y4 := Portable.sqrtStep mantissa y3
  set y5 := Portable.sqrtStep mantissa y4
  have hy0Val : (numerical64 y0 : ℝ) = 3 / 2 := by
    dsimp [y0]; rw [threeHalves64_val]; push_cast; norm_num
  have he0 : |(numerical64 y0 : ℝ) - s| ≤ 1 / 2 := by
    rw [hy0Val, abs_le]; constructor <;> linarith
  have h1 := sqrtStep_contract mantissa y0 m s (1 / 2) hmFin threeHalves64_fin hmEq
    hmLo (le_trans hmHi (by norm_num)) rfl (by rw [hy0Val]; norm_num) (by rw [hy0Val]; norm_num)
    he0
  have he1 : |(numerical64 y1 : ℝ) - s| ≤ 1 / 11 := by
    have h := h1.2
    rw [hy0Val] at h
    exact le_trans h (by norm_num)
  obtain ⟨hy1Lo, hy1Hi⟩ := abs_le.mp he1
  have h2 := sqrtStep_contract mantissa y1 m s (1 / 11) hmFin h1.1 hmEq
    hmLo (le_trans hmHi (by norm_num)) rfl (by linarith) (by linarith) he1
  have he2 : |(numerical64 y2 : ℝ) - s| ≤ 1 / 200 := by
    have h := h2.2
    have hden : (9 / 5 : ℝ) ≤ 2 * (numerical64 y1 : ℝ) := by linarith
    have hdiv : (1 / 11 : ℝ) ^ 2 / (2 * (numerical64 y1 : ℝ)) ≤ (1 / 11 : ℝ) ^ 2 / (9 / 5) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
    exact le_trans (le_trans h (add_le_add hdiv (le_refl ((2 : ℝ) ^ (-49 : Int))))) (by norm_num)
  obtain ⟨hy2Lo, hy2Hi⟩ := abs_le.mp he2
  have h3 := sqrtStep_contract mantissa y2 m s (1 / 200) hmFin h2.1 hmEq
    hmLo (le_trans hmHi (by norm_num)) rfl (by linarith) (by linarith) he2
  have he3 : |(numerical64 y3 : ℝ) - s| ≤ 1 / 70000 := by
    have h := h3.2
    have hden : (199 / 100 : ℝ) ≤ 2 * (numerical64 y2 : ℝ) := by linarith
    have hdiv : (1 / 200 : ℝ) ^ 2 / (2 * (numerical64 y2 : ℝ)) ≤
        (1 / 200 : ℝ) ^ 2 / (199 / 100) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
    exact le_trans (le_trans h (add_le_add hdiv (le_refl ((2 : ℝ) ^ (-49 : Int))))) (by norm_num)
  obtain ⟨hy3Lo, hy3Hi⟩ := abs_le.mp he3
  have h4 := sqrtStep_contract mantissa y3 m s (1 / 70000) hmFin h3.1 hmEq
    hmLo (le_trans hmHi (by norm_num)) rfl (by linarith) (by linarith) he3
  have he4 : |(numerical64 y4 : ℝ) - s| ≤ (2 : ℝ) ^ (-30 : Int) := by
    have h := h4.2
    have hden : (19 / 10 : ℝ) ≤ 2 * (numerical64 y3 : ℝ) := by linarith
    have hdiv : (1 / 70000 : ℝ) ^ 2 / (2 * (numerical64 y3 : ℝ)) ≤
        (1 / 70000 : ℝ) ^ 2 / (19 / 10) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
    exact le_trans (le_trans h (add_le_add hdiv (le_refl ((2 : ℝ) ^ (-49 : Int))))) (by norm_num)
  exact sqrtStep_tight mantissa y4 m s ((2 : ℝ) ^ (-30 : Int)) hmFin h4.1 hmEq
    hmLo hmHi rfl le_rfl he4

private theorem nearestEvenInt_eq_of_open_interval (x : ℝ) (n : Int)
    (hlo : (n : ℝ) - 1 / 2 < x) (hhi : x < (n : ℝ) + 1 / 2) :
    nearestEvenInt x = n := by
  by_cases hge : (n : ℝ) ≤ x
  · have hfl : ⌊x⌋ = n := Int.floor_eq_iff.mpr ⟨hge, by linarith⟩
    rw [← hfl]
    exact nearestEvenInt_eq_floor_of_frac_lt_half x (by rw [hfl]; linarith)
  · have hlt : x < (n : ℝ) := lt_of_not_ge hge
    have hfl : ⌊x⌋ = n - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hc := nearestEvenInt_eq_ceil_of_frac_gt_half x (by rw [hfl]; push_cast; linarith)
    rw [hfl] at hc
    omega

private theorem sqrt_mantissa_midpoint_gap (q₀ : Nat) (oddExp : Bool) (n : Int)
    (hqLo : 2 ^ 23 ≤ q₀) (hqHi : q₀ < 2 ^ 24)
    (hgt1 : oddExp = false → 2 ^ 23 < q₀) :
    let m : ℝ := if oddExp then (q₀ : ℝ) * (2 : ℝ) ^ (-22 : Int)
      else (q₀ : ℝ) * (2 : ℝ) ^ (-23 : Int)
    (2 : ℝ) ^ (-28 : Int) ≤ |Real.sqrt m * (2 : ℝ) ^ (23 : Nat) - ((n : ℝ) + 1 / 2)| := by
  dsimp only
  set m : ℝ := if oddExp then (q₀ : ℝ) * (2 : ℝ) ^ (-22 : Int)
    else (q₀ : ℝ) * (2 : ℝ) ^ (-23 : Int)
  have hmLo : 1 < m := by
    cases oddExp
    · simp only [Bool.false_eq_true, ↓reduceIte, m]
      have h1 : (2 : ℝ) ^ (23 : Nat) < (q₀ : ℝ) := by exact_mod_cast hgt1 rfl
      calc
        (1 : ℝ) = (2 : ℝ) ^ (23 : Nat) * (2 : ℝ) ^ (-23 : Int) := by
          rw [← zpow_natCast (2 : ℝ) 23, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
        _ < (q₀ : ℝ) * (2 : ℝ) ^ (-23 : Int) :=
          mul_lt_mul_of_pos_right h1 (zpow_pos (by norm_num) _)
    · simp only [↓reduceIte, m]
      have h1 : (2 : ℝ) ^ (23 : Nat) ≤ (q₀ : ℝ) := by exact_mod_cast hqLo
      calc
        (1 : ℝ) < (2 : ℝ) ^ (23 : Nat) * (2 : ℝ) ^ (-22 : Int) := by
          rw [← zpow_natCast (2 : ℝ) 23, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        _ ≤ (q₀ : ℝ) * (2 : ℝ) ^ (-22 : Int) :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt (zpow_pos (by norm_num) _))
  have hmHi : m < 4 := by
    cases oddExp
    · simp only [Bool.false_eq_true, ↓reduceIte, m]
      have h2 : (q₀ : ℝ) < (2 : ℝ) ^ (24 : Nat) := by exact_mod_cast hqHi
      calc
        (q₀ : ℝ) * (2 : ℝ) ^ (-23 : Int) < (2 : ℝ) ^ (24 : Nat) * (2 : ℝ) ^ (-23 : Int) :=
          mul_lt_mul_of_pos_right h2 (zpow_pos (by norm_num) _)
        _ < 4 := by
          rw [← zpow_natCast (2 : ℝ) 24, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    · simp only [↓reduceIte, m]
      have h2 : (q₀ : ℝ) < (2 : ℝ) ^ (24 : Nat) := by exact_mod_cast hqHi
      calc
        (q₀ : ℝ) * (2 : ℝ) ^ (-22 : Int) < (2 : ℝ) ^ (24 : Nat) * (2 : ℝ) ^ (-22 : Int) :=
          mul_lt_mul_of_pos_right h2 (zpow_pos (by norm_num) _)
        _ = 4 := by
          rw [← zpow_natCast (2 : ℝ) 24, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  set B : ℝ := Real.sqrt m * (2 : ℝ) ^ (23 : Nat)
  have hB_lo : (2 : ℝ) ^ (23 : Nat) < B := by
    have h1 : 1 < Real.sqrt m := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) hmLo
    dsimp [B]
    nlinarith
  have hB_hi : B < (2 : ℝ) ^ (24 : Nat) := by
    have h2 : Real.sqrt m < 2 := by
      have h4 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
      exact Real.sqrt_lt_sqrt (by linarith) hmHi
    dsimp [B]
    have h24 : (2 : ℝ) ^ (24 : Nat) = 2 * (2 : ℝ) ^ (23 : Nat) := by norm_num
    nlinarith
  by_cases hfar : |B - ((n : ℝ) + 1 / 2)| ≥ 1
  · exact le_trans (by norm_num : (2 : ℝ) ^ (-28 : Int) ≤ 1) hfar
  · have hnear : |B - ((n : ℝ) + 1 / 2)| < 1 := lt_of_not_ge hfar
    obtain ⟨hnear1, hnear2⟩ := abs_lt.mp hnear
    have hmid_pos : 0 < (n : ℝ) + 1 / 2 := by
      have hnum : (1 : ℝ) < (2 : ℝ) ^ (23 : Nat) := by norm_num
      linarith
    have hsum_lt : 2 * B + (2 * (n : ℝ) + 1) < (2 : ℝ) ^ (27 : Nat) := by
      have hnum : 4 * (2 : ℝ) ^ (24 : Nat) + 2 < (2 : ℝ) ^ (27 : Nat) := by norm_num
      linarith
    have hsum_pos : 0 < 2 * B + (2 * (n : ℝ) + 1) := by linarith
    have hdiff_sq : (2 * B) ^ 2 - (2 * (n : ℝ) + 1) ^ 2 =
        (2 * B - (2 * (n : ℝ) + 1)) * (2 * B + (2 * (n : ℝ) + 1)) := by ring
    have hB_sq : (2 * B) ^ 2 = m * (2 : ℝ) ^ (48 : Nat) := by
      dsimp [B]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
      ring
    have heven_int : ∃ E : Int, (2 * B) ^ 2 = (2 * E : Int) := by
      rw [hB_sq]
      cases oddExp
      · simp only [Bool.false_eq_true, ↓reduceIte, m]
        refine ⟨(q₀ : Int) * 2 ^ 24, ?_⟩
        push_cast
        rw [mul_assoc, ← zpow_natCast (2 : ℝ) 48, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
        ring
      · simp only [↓reduceIte, m]
        refine ⟨(q₀ : Int) * 2 ^ 25, ?_⟩
        push_cast
        rw [mul_assoc, ← zpow_natCast (2 : ℝ) 48, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
        ring
    obtain ⟨E, hE⟩ := heven_int
    have hodd_ne : (2 * E - (2 * n + 1) ^ 2 : Int) ≠ 0 := by
      intro h0
      have h1 : (2 * n + 1) ^ 2 % 2 = 1 := by
        have : (2 * n + 1) ^ 2 = 2 * (2 * n ^ 2 + 2 * n) + 1 := by ring
        omega
      omega
    have hint_ge1 : (1 : ℝ) ≤ |(2 * B) ^ 2 - (2 * (n : ℝ) + 1) ^ 2| := by
      rw [hE]
      have hcast : (((2 * E : Int) : ℝ) - (2 * (n : ℝ) + 1) ^ 2) =
          (((2 * E - (2 * n + 1) ^ 2 : Int) : ℝ)) := by push_cast; ring
      rw [hcast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hpos : 1 ≤ (2 * E - (2 * n + 1) ^ 2).natAbs :=
        Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hodd_ne)
      exact_mod_cast hpos
    rw [hdiff_sq, abs_mul, abs_of_pos hsum_pos] at hint_ge1
    have hfactor : |2 * B - (2 * (n : ℝ) + 1)| = 2 * |B - ((n : ℝ) + 1 / 2)| := by
      have h : 2 * B - (2 * (n : ℝ) + 1) = 2 * (B - ((n : ℝ) + 1 / 2)) := by ring
      rw [h, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hfactor] at hint_ge1
    have h1 : (1 : ℝ) ≤ 2 * |B - ((n : ℝ) + 1 / 2)| * (2 : ℝ) ^ (27 : Nat) := by
      have hmul := mul_le_mul_of_nonneg_left (le_of_lt hsum_lt)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg (B - ((n : ℝ) + 1 / 2))))
      linarith
    have hpow : (2 : ℝ) * (2 : ℝ) ^ (-28 : Int) * (2 : ℝ) ^ (27 : Nat) = 1 := by
      rw [mul_assoc, ← zpow_natCast (2 : ℝ) 27, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    have hpos28 : (0 : ℝ) < (2 : ℝ) * (2 : ℝ) ^ (27 : Nat) := by positivity
    nlinarith

theorem sqrt_zero : Portable.sqrt .zero = .zero := by decide

theorem sqrt_neg_nan (value : Binary32) (h : value.less .zero = true) :
    Portable.sqrt value = ⟨0x7fc00000⟩ := by
  unfold Portable.sqrt
  simp [h]

theorem sqrt_exact_rounded (value : Binary32) (finite : value.Finite)
    (nonneg : 0 ≤ numerical32 value) :
    (Portable.sqrt value).Finite ∧
      ((numerical32 (Portable.sqrt value) : ℚ) : ℝ) =
        roundNearestEven Format.binary32 (Real.sqrt (numerical32 value : ℝ)) := by
  by_cases hzero : numerical32 value = 0
  · have hmag0 : value.magnitude = 0 := by
      by_contra hnz
      have hsign := negative_iff_neg_of_nonzero value finite hnz
      cases hn : value.negative
      · linarith [hsign.2 hn]
      · linarith [hsign.1 hn]
    have hnan : value.isNaN = false := Binary32.finite_not_nan value finite
    have hless : value.less .zero = false := by
      rw [numerical32_less value .zero finite (by decide), zero32_val, hzero]
      decide
    have hmeq : value.magnitudeEq 0 = true := by
      rw [Binary32.magnitudeEq_exact, hmag0]
      rfl
    have hsq : Portable.sqrt value = .zero := by
      unfold Portable.sqrt
      simp [hnan, hless, hmeq]
    rw [hsq, hzero]
    refine ⟨by decide, ?_⟩
    rw [zero32_val]
    simp [roundNearestEven_zero]
  · have hpos_q : 0 < numerical32 value := lt_of_le_of_ne nonneg (Ne.symm hzero)
    have hnan : value.isNaN = false := Binary32.finite_not_nan value finite
    have hless : value.less .zero = false := by
      rw [numerical32_less value .zero finite (by decide), zero32_val]
      simp only [decide_eq_false_iff_not, not_lt]
      exact nonneg
    have hpnz := PortableLnError.positive_sign_and_nonzero value finite hpos_q
    have hmeq0 : value.magnitudeEq 0 = false := by
      rw [Binary32.magnitudeEq_exact]
      simp only [beq_eq_false_iff_ne, UInt32.toNat_ofNat]
      omega
    have hmeqInf : value.magnitudeEq 0x7f800000 = false := by
      rw [Binary32.magnitudeEq_exact]
      change value.magnitude < 0x7f800000 at finite
      simp only [beq_eq_false_iff_ne, UInt32.toNat_ofNat]
      omega
    have hdecomp := PortableLnError.widen_pos_decomp value finite hpos_q
    dsimp only at hdecomp
    obtain ⟨he_lo, he_hi, q₀, hq_lo, hq_hi, hmant0_val, hval_eq⟩ := hdecomp
    set bits := (Conversion.widen value).bits
    set expBiased : UInt64 := (bits >>> 52) &&& 0x7ff
    set e64 : Nat := expBiased.toNat
    set frac64 : Nat := (bits &&& (0xfffffffffffff : UInt64)).toNat
    set oddExp : Bool := (expBiased &&& 1) == 0
    set mantissaExp : UInt64 := if oddExp then 1024 else 1023
    set mantissa : Binary64 :=
      ⟨(bits &&& (0xfffffffffffff : UInt64)) ||| (mantissaExp <<< 52)⟩
    set scale : Binary64 := ⟨((expBiased + 1023) >>> 1) <<< 52⟩
    have hfrac64_lt : frac64 < 2 ^ 52 := Conversion.fraction64_bound bits
    have hodd_iff : oddExp = true ↔ e64 % 2 = 0 := by
      dsimp [oddExp, e64]
      simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_and]
      change (expBiased.toNat &&& 1) = 0 ↔ expBiased.toNat % 2 = 0
      rw [Nat.and_one_is_mod]
    have hmantExp_toNat : mantissaExp.toNat = if oddExp then 1024 else 1023 := by
      dsimp [mantissaExp]
      cases ho : oddExp <;> simp
    have hmantExp_bounds : 1023 ≤ mantissaExp.toNat ∧ mantissaExp.toNat ≤ 1024 := by
      rw [hmantExp_toNat]
      cases ho : oddExp <;> simp
    have hmantBits : mantissa.bits.toNat = mantissaExp.toNat * 2 ^ 52 + frac64 := by
      have hw := Conversion.wideFields_exact mantissaExp (bits &&& 0xfffffffffffff)
        (by omega) hfrac64_lt
      rw [UInt64.or_comm] at hw
      exact hw
    have hmantFin : mantissa.Finite := by
      change mantissa.bits.toNat &&& (2 ^ 63 - 1) < 0x7ff0000000000000
      have h1 : mantissa.bits.toNat < 0x7ff0000000000000 := by
        rw [hmantBits]; omega
      exact Nat.lt_of_le_of_lt Nat.and_le_left h1
    have hmantSign : unpackSign (spec := Format.binary64) mantissa.bits.toBitVec = 0#1 := by
      apply BitVec.eq_of_toNat_eq
      change (mantissa.bits.toNat >>> 63) % 2 = 0
      rw [Nat.shiftRight_eq_div_pow, hmantBits]
      omega
    have hmantMag : mantissa.magnitude = mantissaExp.toNat * 2 ^ 52 + frac64 := by
      change mantissa.bits.toNat &&& (2 ^ 63 - 1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod, hmantBits, Nat.mod_eq_of_lt (by omega)]
    have hmant0_bits :
        (⟨(bits &&& (0xfffffffffffff : UInt64)) ||| ((1023 : UInt64) <<< 52)⟩ :
          Binary64).bits.toNat = 1023 * 2 ^ 52 + frac64 := by
      have hw := Conversion.wideFields_exact 1023 (bits &&& 0xfffffffffffff) (by decide) hfrac64_lt
      rw [UInt64.or_comm] at hw
      exact hw
    have hmant_val_q : numerical64 mantissa =
        if oddExp then (q₀ : ℚ) * (2 : ℚ) ^ (-22 : Int)
        else (q₀ : ℚ) * (2 : ℚ) ^ (-23 : Int) := by
      have hmant0_f : (⟨(bits &&& (0xfffffffffffff : UInt64)) |||
          ((1023 : UInt64) <<< 52)⟩ : Binary64).Finite := (ln_mantissa_fields bits).1
      have hmant0_s : unpackSign (spec := Format.binary64)
          (⟨(bits &&& (0xfffffffffffff : UInt64)) |||
            ((1023 : UInt64) <<< 52)⟩ : Binary64).bits.toBitVec = 0#1 := by
        apply BitVec.eq_of_toNat_eq
        change ((⟨(bits &&& (0xfffffffffffff : UInt64)) |||
          ((1023 : UInt64) <<< 52)⟩ : Binary64).bits.toNat >>> 63) % 2 = 0
        rw [Nat.shiftRight_eq_div_pow, hmant0_bits]
        omega
      have hmant0_mag : (⟨(bits &&& (0xfffffffffffff : UInt64)) |||
          ((1023 : UInt64) <<< 52)⟩ : Binary64).magnitude = 1023 * 2 ^ 52 + frac64 := by
        change (⟨(bits &&& (0xfffffffffffff : UInt64)) |||
          ((1023 : UInt64) <<< 52)⟩ : Binary64).bits.toNat &&& (2 ^ 63 - 1) = _
        rw [Nat.and_two_pow_sub_one_eq_mod, hmant0_bits, Nat.mod_eq_of_lt (by omega)]
      have hmant0_fval :
          numerical64 ⟨(bits &&& (0xfffffffffffff : UInt64)) ||| ((1023 : UInt64) <<< 52)⟩ =
            ((2 ^ 52 + frac64 : Nat) : ℚ) * (2 : ℚ) ^ (-52 : Int) := by
        rw [numerical64_fieldUnits _ hmant0_f, hmant0_s, signOfBitVec0, hmant0_mag,
          fieldUnits_fields 52 1023 frac64 hfrac64_lt]
        simp only [signCoefficient, one_mul, OfNat.ofNat_ne_zero, ↓reduceIte]
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc,
          ← zpow_natCast (2 : ℚ) (1023 - 1), ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
        rfl
      have hmant_fval : numerical64 mantissa =
          ((2 ^ 52 + frac64 : Nat) : ℚ) * (2 : ℚ) ^ ((mantissaExp.toNat : Int) - 1075) := by
        rw [numerical64_fieldUnits mantissa hmantFin, hmantSign, signOfBitVec0, hmantMag,
          fieldUnits_fields 52 mantissaExp.toNat frac64 hfrac64_lt,
          ite_eq_right (by omega : ¬ mantissaExp.toNat = 0)]
        simp only [signCoefficient, one_mul]
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc,
          ← zpow_natCast (2 : ℚ) (mantissaExp.toNat - 1), ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
        congr 2
        omega
      cases ho : oddExp
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hmant_fval, hmantExp_toNat, ho]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hexp : ((1023 : Nat) : Int) - 1075 = (-52 : Int) := by decide
        rw [hexp, ← hmant0_fval, hmant0_val]
      · simp only [↓reduceIte]
        rw [hmant_fval, hmantExp_toNat, ho]
        simp only [↓reduceIte]
        have hexp : ((1024 : Nat) : Int) - 1075 = (-51 : Int) := by decide
        have hstep : ((2 ^ 52 + frac64 : Nat) : ℚ) * (2 : ℚ) ^ (-51 : Int) =
            2 * (((2 ^ 52 + frac64 : Nat) : ℚ) * (2 : ℚ) ^ (-52 : Int)) := by
          rw [mul_left_comm, show (2 : ℚ) * (2 : ℚ) ^ (-52 : Int) = (2 : ℚ) ^ (-51 : Int) by
            norm_num]
        rw [hexp, hstep, ← hmant0_fval, hmant0_val, mul_left_comm,
          show (2 : ℚ) * (2 : ℚ) ^ (-23 : Int) = (2 : ℚ) ^ (-22 : Int) by norm_num]
    set q : Int := (((e64 + 1023) / 2 : Nat) : Int) - 1023
    have hq_bounds : -75 ≤ q ∧ q ≤ 63 := by dsimp [q]; omega
    have hscale_eq : scale = Portable.powerOfTwo q := by
      have harg : ((expBiased + 1023) >>> 1).toNat = (e64 + 1023) / 2 := by
        rw [UInt64.toNat_shiftRight, UInt64.toNat_add]
        change ((e64 + 1023) % 2 ^ 64) / 2 ^ (1 % 64) = (e64 + 1023) / 2
        rw [Nat.mod_eq_of_lt (by omega)]
        rfl
      have hpow_arg : (((q + 1023) % (2 ^ 64)).toNat.toUInt64).toNat = (e64 + 1023) / 2 := by
        have hq1 : q + 1023 = (((e64 + 1023) / 2 : Nat) : Int) := by dsimp [q]; omega
        rw [hq1]
        have hmod : (((e64 + 1023) / 2 : Nat) : Int) % (2 ^ 64) =
            (((e64 + 1023) / 2 : Nat) : Int) :=
          Int.emod_eq_of_lt (by omega) (by omega)
        rw [hmod, Int.toNat_natCast]
        change ((e64 + 1023) / 2) % 2 ^ 64 = _
        exact Nat.mod_eq_of_lt (by omega)
      have hword : ((expBiased + 1023) >>> 1) = ((q + 1023) % (2 ^ 64)).toNat.toUInt64 :=
        UInt64.toNat.inj (harg.trans hpow_arg.symm)
      dsimp only [scale, Portable.powerOfTwo]
      rw [hword]
    have hval_decomp_r :
        (numerical32 value : ℝ) = (numerical64 mantissa : ℝ) * (2 : ℝ) ^ (2 * q) := by
      have hq_eq : numerical32 value = numerical64 mantissa * (2 : ℚ) ^ (2 * q) := by
        rw [hval_eq, hmant_val_q, hmant0_val]
        cases ho : oddExp
        · have heven : e64 % 2 = 1 := by
            have hne : ¬ e64 % 2 = 0 := by
              intro h; exact absurd (hodd_iff.mpr h) (by simp [ho])
            omega
          have hexp : (e64 : Int) - 1023 = 2 * q := by dsimp [q]; omega
          simp only [Bool.false_eq_true, ↓reduceIte, hexp]
        · have hodd : e64 % 2 = 0 := hodd_iff.mp ho
          have hexp : (e64 : Int) - 1023 = 2 * q + 1 := by dsimp [q]; omega
          simp only [↓reduceIte, hexp, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
          congr 2
          omega
      have hr := congrArg (fun x : ℚ => (x : ℝ)) hq_eq
      simpa only [Rat.cast_mul, Rat.cast_zpow, Rat.cast_ofNat] using hr
    let m : ℝ := (numerical64 mantissa : ℝ)
    have hm_eq_if : m =
        if oddExp then (q₀ : ℝ) * (2 : ℝ) ^ (-22 : Int) else (q₀ : ℝ) * (2 : ℝ) ^ (-23 : Int) := by
      dsimp only [m]
      rw [hmant_val_q]
      cases ho : oddExp <;> simp
    have hmLo : 1 ≤ m := by
      rw [hm_eq_if]
      have h1 : (2 : ℝ) ^ (23 : Nat) ≤ (q₀ : ℝ) := by exact_mod_cast hq_lo
      cases ho : oddExp
      · simp only [Bool.false_eq_true, ↓reduceIte]
        calc
          (1 : ℝ) = (2 : ℝ) ^ (23 : Nat) * (2 : ℝ) ^ (-23 : Int) := by
            rw [← zpow_natCast (2 : ℝ) 23, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
          _ ≤ _ := mul_le_mul_of_nonneg_right h1 (le_of_lt (zpow_pos (by norm_num) _))
      · simp only [↓reduceIte]
        calc
          (1 : ℝ) ≤ (2 : ℝ) ^ (23 : Nat) * (2 : ℝ) ^ (-22 : Int) := by
            rw [← zpow_natCast (2 : ℝ) 23, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_right h1 (le_of_lt (zpow_pos (by norm_num) _))
    have hmHi : m ≤ 4 - (2 : ℝ) ^ (-22 : Int) := by
      rw [hm_eq_if]
      have h2 : (q₀ : ℝ) ≤ (2 : ℝ) ^ (24 : Nat) - 1 := by
        have : q₀ ≤ 2 ^ 24 - 1 := by omega
        have hcast : (q₀ : ℝ) ≤ ((2 ^ 24 - 1 : Nat) : ℝ) := by exact_mod_cast this
        rw [Nat.cast_sub (by decide : 1 ≤ 2 ^ 24), Nat.cast_pow, Nat.cast_ofNat,
          Nat.cast_one] at hcast
        exact hcast
      cases ho : oddExp
      · simp only [Bool.false_eq_true, ↓reduceIte]
        calc
          (q₀ : ℝ) * (2 : ℝ) ^ (-23 : Int) ≤
              ((2 : ℝ) ^ (24 : Nat) - 1) * (2 : ℝ) ^ (-23 : Int) :=
            mul_le_mul_of_nonneg_right h2 (le_of_lt (zpow_pos (by norm_num) _))
          _ ≤ 4 - (2 : ℝ) ^ (-22 : Int) := by norm_num
      · simp only [↓reduceIte]
        calc
          (q₀ : ℝ) * (2 : ℝ) ^ (-22 : Int) ≤
              ((2 : ℝ) ^ (24 : Nat) - 1) * (2 : ℝ) ^ (-22 : Int) :=
            mul_le_mul_of_nonneg_right h2 (le_of_lt (zpow_pos (by norm_num) _))
          _ = 4 - (2 : ℝ) ^ (-22 : Int) := by norm_num
    let y0 : Binary64 := ⟨0x3ff8000000000000⟩
    let y1 := Portable.sqrtStep mantissa y0
    let y2 := Portable.sqrtStep mantissa y1
    let y3 := Portable.sqrtStep mantissa y2
    let y4 := Portable.sqrtStep mantissa y3
    let y5 := Portable.sqrtStep mantissa y4
    have hsqrt_eq : Portable.sqrt value = Conversion.narrow (y5.mul scale) := by
      unfold Portable.sqrt
      simp only [hnan, hless, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hmeq0, hmeqInf]
      rfl
    have hheron := sqrtHeron5_error mantissa m hmantFin rfl hmLo hmHi
    have hy5Fin : y5.Finite := hheron.1
    have hy5Err : |(numerical64 y5 : ℝ) - Real.sqrt m| < (2 : ℝ) ^ (-51 : Int) := hheron.2
    have hsLo : 1 ≤ Real.sqrt m := by simpa using Real.sqrt_le_sqrt hmLo
    have hsHi : Real.sqrt m ≤ 2 - (2 : ℝ) ^ (-25 : Int) := by
      have hsq : m ≤ (2 - (2 : ℝ) ^ (-25 : Int)) ^ 2 := by
        have hnum : (4 : ℝ) - (2 : ℝ) ^ (-22 : Int) ≤ (2 - (2 : ℝ) ^ (-25 : Int)) ^ 2 := by
          norm_num
        linarith
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 - (2 : ℝ) ^ (-25 : Int))] at h
    obtain ⟨hy5LoDiff, hy5HiDiff⟩ := abs_lt.mp hy5Err
    have hy5Lo : (1 / 2 : ℝ) ≤ (numerical64 y5 : ℝ) := by
      have hlb : 1 - (2 : ℝ) ^ (-51 : Int) < (numerical64 y5 : ℝ) := by
        linarith only [hsLo, hy5LoDiff]
      exact le_of_lt (lt_of_le_of_lt (by norm_num) hlb)
    have hy5Hi : (numerical64 y5 : ℝ) < 2 := by
      have hub : (numerical64 y5 : ℝ) < (2 - (2 : ℝ) ^ (-25 : Int)) + (2 : ℝ) ^ (-51 : Int) := by
        linarith only [hsHi, hy5HiDiff]
      exact lt_of_lt_of_le hub (by norm_num)
    have hscaled := scale_normal64_band_exact y5 q hy5Fin hy5Lo (by linarith only [hy5Hi])
      hq_bounds.1 hq_bounds.2
    rw [← hscale_eq] at hscaled
    have hwideFin : (y5.mul scale).Finite := hscaled.1
    have hwideVal_r : (numerical64 (y5.mul scale) : ℝ) = (numerical64 y5 : ℝ) * (2 : ℝ) ^ q := by
      have hr := congrArg (fun x : ℚ => (x : ℝ)) hscaled.2
      simpa only [Rat.cast_mul, Rat.cast_zpow, Rat.cast_ofNat] using hr
    have hwideAbs_lt : |(numerical64 (y5.mul scale) : ℝ)| <
        (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by
      rw [hwideVal_r, abs_of_pos (mul_pos (by linarith only [hy5Lo]) (zpow_pos (by norm_num) _))]
      have hqpow : (2 : ℝ) ^ q ≤ (2 : ℝ) ^ (63 : Int) :=
        zpow_le_zpow_right₀ (by norm_num) hq_bounds.2
      have h1 : (numerical64 y5 : ℝ) * (2 : ℝ) ^ q < 2 * (2 : ℝ) ^ (63 : Int) := by
        calc
          (numerical64 y5 : ℝ) * (2 : ℝ) ^ q < 2 * (2 : ℝ) ^ q :=
            mul_lt_mul_of_pos_right hy5Hi (zpow_pos (by norm_num) _)
          _ ≤ 2 * (2 : ℝ) ^ (63 : Int) := mul_le_mul_of_nonneg_left hqpow (by norm_num)
      exact lt_trans h1 (by norm_num)
    have hnFin : (Conversion.narrow (y5.mul scale)).Finite :=
      narrow_finite_of_abs_lt (y5.mul scale) hwideFin hwideAbs_lt
    have hround := narrow_roundNearestEven (y5.mul scale) hwideFin hnFin
    have hsqrt_decomp : Real.sqrt (numerical32 value : ℝ) = Real.sqrt m * (2 : ℝ) ^ q := by
      rw [hval_decomp_r, Real.sqrt_mul (by linarith only [hmLo])]
      congr 1
      have h2q : (2 : ℝ) ^ (2 * q) = ((2 : ℝ) ^ q) ^ 2 := by
        rw [← zpow_natCast ((2 : ℝ) ^ q) 2, ← zpow_mul]
        congr 1
        push_cast
        ring
      rw [h2q, Real.sqrt_sq (le_of_lt (zpow_pos (by norm_num) q))]
    rw [hsqrt_eq]
    refine ⟨hnFin, ?_⟩
    rw [hround, hwideVal_r, hsqrt_decomp]
    by_cases hm1 : oddExp = false ∧ q₀ = 2 ^ 23
    · have hm_eq1 : m = 1 := by
        rw [hm_eq_if, hm1.1, hm1.2]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat,
          ← zpow_natCast (2 : ℝ) 23, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        simp
      rw [hm_eq1, Real.sqrt_one] at hy5LoDiff hy5HiDiff
      rw [hm_eq1, Real.sqrt_one, one_mul,
        roundNearestEven_zpow Format.binary32 q (by change -149 ≤ q; omega)]
      by_cases hge : (2 : ℝ) ^ q ≤ (numerical64 y5 : ℝ) * (2 : ℝ) ^ q
      · apply roundNearestEven_just_above_zpow Format.binary32 q _
          (by change -149 + 24 ≤ q; omega) hge
        have hy5_lt : (numerical64 y5 : ℝ) < 1 + (2 : ℝ) ^ (-24 : Int) := by
          calc
            (numerical64 y5 : ℝ) < 1 + (2 : ℝ) ^ (-51 : Int) := by linarith only [hy5HiDiff]
            _ ≤ 1 + (2 : ℝ) ^ (-24 : Int) := by norm_num
        calc
          (numerical64 y5 : ℝ) * (2 : ℝ) ^ q < (1 + (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ q :=
            mul_lt_mul_of_pos_right hy5_lt (zpow_pos (by norm_num) q)
          _ = (2 : ℝ) ^ q + (2 : ℝ) ^ (q - (Format.binary32.mantissaBits : Int)) := by
            rw [add_mul, one_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 2
            change (-24 : Int) + q = q - 24
            omega
      · apply roundNearestEven_just_below_zpow Format.binary32 q _
          (by change -149 + 24 ≤ q; omega) _ (lt_of_not_ge hge)
        have hy5_gt : 1 - (2 : ℝ) ^ (-25 : Int) < (numerical64 y5 : ℝ) := by
          calc
            1 - (2 : ℝ) ^ (-25 : Int) ≤ 1 - (2 : ℝ) ^ (-51 : Int) := by norm_num
            _ < (numerical64 y5 : ℝ) := by linarith only [hy5LoDiff]
        calc
          (2 : ℝ) ^ q - (2 : ℝ) ^ (q - (Format.binary32.mantissaBits : Int)) / 2 =
              (1 - (2 : ℝ) ^ (-25 : Int)) * (2 : ℝ) ^ q := by
            rw [sub_mul, one_mul]
            congr 1
            have hexp : (-25 : Int) + q = (q - (Format.binary32.mantissaBits : Int)) - 1 := by
              change (-25 : Int) + q = q - 24 - 1
              omega
            conv_rhs =>
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hexp,
                zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
          _ < (numerical64 y5 : ℝ) * (2 : ℝ) ^ q :=
            mul_lt_mul_of_pos_right hy5_gt (zpow_pos (by norm_num) q)
    · have hgt1 : oddExp = false → 2 ^ 23 < q₀ := by
        intro ho
        have hne : q₀ ≠ 2 ^ 23 := fun hq => hm1 ⟨ho, hq⟩
        omega
      have hm_gt1 : 1 + (2 : ℝ) ^ (-23 : Int) ≤ m := by
        rw [hm_eq_if]
        cases ho : oddExp
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have h1 : (2 : ℝ) ^ (23 : Nat) + 1 ≤ (q₀ : ℝ) := by
            have : 2 ^ 23 + 1 ≤ q₀ := hgt1 ho
            exact_mod_cast this
          calc
            1 + (2 : ℝ) ^ (-23 : Int) = ((2 : ℝ) ^ (23 : Nat) + 1) * (2 : ℝ) ^ (-23 : Int) := by
              rw [add_mul, ← zpow_natCast (2 : ℝ) 23, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              simp
            _ ≤ _ := mul_le_mul_of_nonneg_right h1 (le_of_lt (zpow_pos (by norm_num) _))
        · simp only [↓reduceIte]
          have h1 : (2 : ℝ) ^ (23 : Nat) ≤ (q₀ : ℝ) := by exact_mod_cast hq_lo
          calc
            1 + (2 : ℝ) ^ (-23 : Int) ≤ (2 : ℝ) ^ (23 : Nat) * (2 : ℝ) ^ (-22 : Int) := by
              rw [← zpow_natCast (2 : ℝ) 23, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
            _ ≤ _ := mul_le_mul_of_nonneg_right h1 (le_of_lt (zpow_pos (by norm_num) _))
      have hs_gt1 : 1 + (2 : ℝ) ^ (-25 : Int) ≤ Real.sqrt m := by
        have hsq : (1 + (2 : ℝ) ^ (-25 : Int)) ^ 2 ≤ m := by
          have hnum : (1 + (2 : ℝ) ^ (-25 : Int)) ^ 2 ≤ 1 + (2 : ℝ) ^ (-23 : Int) := by norm_num
          linarith
        have h := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-25 : Int))] at h
      have hy5_ge1 : 1 ≤ (numerical64 y5 : ℝ) := by
        have hlb : (1 + (2 : ℝ) ^ (-25 : Int)) - (2 : ℝ) ^ (-51 : Int) < (numerical64 y5 : ℝ) := by
          linarith only [hs_gt1, hy5LoDiff]
        exact le_of_lt (lt_of_le_of_lt (by norm_num) hlb)
      have hce_a : cexp Format.binary32 ((numerical64 y5 : ℝ) * (2 : ℝ) ^ q) = q - 23 := by
        have ha_pos : 0 < (numerical64 y5 : ℝ) * (2 : ℝ) ^ q :=
          mul_pos (by linarith only [hy5_ge1]) (zpow_pos (by norm_num) _)
        have hbin : binade ((numerical64 y5 : ℝ) * (2 : ℝ) ^ q) = q := by
          apply binade_eq_of_bounds _ q
          · rw [abs_of_pos ha_pos]
            calc (2 : ℝ) ^ q = 1 * (2 : ℝ) ^ q := (one_mul _).symm
              _ ≤ _ := mul_le_mul_of_nonneg_right hy5_ge1 (le_of_lt (zpow_pos (by norm_num) _))
          · rw [abs_of_pos ha_pos, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one,
              mul_comm ((2 : ℝ) ^ q) 2]
            exact mul_lt_mul_of_pos_right hy5Hi (zpow_pos (by norm_num) _)
        simp only [cexp, ne_of_gt ha_pos, ↓reduceIte, hbin, Format.targetExponent,
          Format.mantissaBits, Format.minExponent]
        change max (q + 1 - (23 + 1)) (-149) = q - 23
        omega
      have hce_b : cexp Format.binary32 (Real.sqrt m * (2 : ℝ) ^ q) = q - 23 := by
        have hb_pos : 0 < Real.sqrt m * (2 : ℝ) ^ q :=
          mul_pos (by linarith only [hsLo]) (zpow_pos (by norm_num) _)
        have hs_lt2 : Real.sqrt m < 2 := by
          have hnum : (0 : ℝ) < (2 : ℝ) ^ (-25 : Int) := by positivity
          linarith only [hsHi, hnum]
        have hbin : binade (Real.sqrt m * (2 : ℝ) ^ q) = q := by
          apply binade_eq_of_bounds _ q
          · rw [abs_of_pos hb_pos]
            calc (2 : ℝ) ^ q = 1 * (2 : ℝ) ^ q := (one_mul _).symm
              _ ≤ _ := mul_le_mul_of_nonneg_right hsLo (le_of_lt (zpow_pos (by norm_num) _))
          · rw [abs_of_pos hb_pos, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one,
              mul_comm ((2 : ℝ) ^ q) 2]
            exact mul_lt_mul_of_pos_right hs_lt2 (zpow_pos (by norm_num) _)
        simp only [cexp, ne_of_gt hb_pos, ↓reduceIte, hbin, Format.targetExponent,
          Format.mantissaBits, Format.minExponent]
        change max (q + 1 - (23 + 1)) (-149) = q - 23
        omega
      unfold roundNearestEven
      rw [hce_a, hce_b]
      congr 2
      have hpow_cancel : (2 : ℝ) ^ q * (2 : ℝ) ^ (-(q - 23)) = (2 : ℝ) ^ (23 : Nat) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show q + -(q - 23) = (23 : Int) by omega,
          zpow_ofNat]
      rw [mul_assoc, mul_assoc, hpow_cancel]
      set A : ℝ := (numerical64 y5 : ℝ) * (2 : ℝ) ^ (23 : Nat)
      set B : ℝ := Real.sqrt m * (2 : ℝ) ^ (23 : Nat)
      set n : Int := ⌊B + 1 / 2⌋
      have hn_lo : (n : ℝ) ≤ B + 1 / 2 := Int.floor_le (B + 1 / 2)
      have hn_hi : B + 1 / 2 < (n : ℝ) + 1 := Int.lt_floor_add_one (B + 1 / 2)
      have hgap_lo := sqrt_mantissa_midpoint_gap q₀ oddExp (n - 1) hq_lo hq_hi hgt1
      have hgap_hi := sqrt_mantissa_midpoint_gap q₀ oddExp n hq_lo hq_hi hgt1
      dsimp only at hgap_lo hgap_hi
      rw [← hm_eq_if] at hgap_lo hgap_hi
      have hB_minus_lo : (2 : ℝ) ^ (-28 : Int) ≤ B - ((n : ℝ) - 1 / 2) := by
        have hsub : ((n - 1 : Int) : ℝ) + 1 / 2 = (n : ℝ) - 1 / 2 := by push_cast; ring
        rw [hsub] at hgap_lo
        rwa [abs_of_nonneg (by linarith only [hn_lo])] at hgap_lo
      have hB_minus_hi : (2 : ℝ) ^ (-28 : Int) ≤ ((n : ℝ) + 1 / 2) - B := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith only [hn_hi])] at hgap_hi
        exact hgap_hi
      have hAB : |A - B| < (2 : ℝ) ^ (-28 : Int) := by
        dsimp [A, B]
        rw [← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (23 : Nat))]
        have hmul := mul_lt_mul_of_pos_right hy5Err
          (by positivity : (0 : ℝ) < (2 : ℝ) ^ (23 : Nat))
        have h2 : (2 : ℝ) ^ (-51 : Int) * (2 : ℝ) ^ (23 : Nat) = (2 : ℝ) ^ (-28 : Int) := by
          rw [← zpow_natCast (2 : ℝ) 23, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          rfl
        rwa [h2] at hmul
      obtain ⟨hAB1, hAB2⟩ := abs_lt.mp hAB
      have hA_eq := nearestEvenInt_eq_of_open_interval A n
        (by linarith only [add_lt_add_of_le_of_lt hB_minus_lo hAB1])
        (by linarith only [add_lt_add_of_le_of_lt hB_minus_hi hAB2])
      have hB_eq := nearestEvenInt_eq_of_open_interval B n
        (by linarith only [hB_minus_lo, zpow_pos (by norm_num : (0 : ℝ) < 2) (-28 : Int)])
        (by linarith only [hB_minus_hi, zpow_pos (by norm_num : (0 : ℝ) < 2) (-28 : Int)])
      rw [hA_eq, hB_eq]

theorem sqrt_finite (value : Binary32) (finite : value.Finite)
    (nonneg : 0 ≤ numerical32 value) :
    (Portable.sqrt value).Finite :=
  (sqrt_exact_rounded value finite nonneg).1

theorem sqrt_nonneg (value : Binary32) (finite : value.Finite)
    (nonneg : 0 ≤ numerical32 value) :
    0 ≤ numerical32 (Portable.sqrt value) := by
  have h := (sqrt_exact_rounded value finite nonneg).2
  have hnn : (0 : ℝ) ≤ (numerical32 (Portable.sqrt value) : ℝ) := by
    rw [h]
    exact roundNearestEven_nonneg Format.binary32 (Real.sqrt_nonneg _)
  exact (Rat.cast_nonneg (K := ℝ)).mp hnn

theorem sqrt_mono (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hx0 : 0 ≤ numerical32 x) (hxy : numerical32 x ≤ numerical32 y) :
    numerical32 (Portable.sqrt x) ≤ numerical32 (Portable.sqrt y) := by
  have hy0 : 0 ≤ numerical32 y := le_trans hx0 hxy
  have h1 := (sqrt_exact_rounded x hx hx0).2
  have h2 := (sqrt_exact_rounded y hy hy0).2
  have hxy_r : (numerical32 x : ℝ) ≤ (numerical32 y : ℝ) := Rat.cast_le.mpr hxy
  have hle_r : (numerical32 (Portable.sqrt x) : ℝ) ≤ (numerical32 (Portable.sqrt y) : ℝ) := by
    rw [h1, h2]
    exact roundNearestEven_mono Format.binary32 (Real.sqrt_le_sqrt hxy_r)
  exact (Rat.cast_le (K := ℝ)).mp hle_r

theorem sqrt_error (value : Binary32) (finite : value.Finite)
    (nonneg : 0 ≤ numerical32 value) :
    (Portable.sqrt value).Finite ∧
      0 ≤ numerical32 (Portable.sqrt value) ∧
      |(numerical32 (Portable.sqrt value) : ℝ) - Real.sqrt (numerical32 value : ℝ)| ≤
        ulp Format.binary32 (Real.sqrt (numerical32 value : ℝ)) / 2 := by
  have h := sqrt_exact_rounded value finite nonneg
  refine ⟨h.1, sqrt_nonneg value finite nonneg, ?_⟩
  rw [h.2]
  exact roundNearestEven_half_ulp Format.binary32 (Real.sqrt (numerical32 value : ℝ))

private theorem unit_ratio_bounds (num den : Binary64) (a b : ℝ)
    (hnumFin : num.Finite) (hdenFin : den.Finite)
    (ha : (numerical64 num : ℝ) = a) (hb : (numerical64 den : ℝ) = b)
    (hlo : 0 ≤ a) (hle : a ≤ b) (hbLo : (1 / 2 : ℝ) ≤ b) (hbHi : b ≤ 4)
    (haNorm : a = 0 ∨ (2 : ℝ) ^ (-200 : Int) ≤ a) :
    (num.div den).Finite ∧
      0 ≤ (numerical64 (num.div den) : ℝ) ∧
      (numerical64 (num.div den) : ℝ) ≤ 1 ∧
      |(numerical64 (num.div den) : ℝ) - a / b| ≤ (2 : ℝ) ^ (-53 : Int) * (a / b) := by
  have hbPos : 0 < b := by linarith
  have hbNe_q : numerical64 den ≠ 0 := by
    intro h0
    have hr : b = 0 := by rw [← hb, h0]; simp
    linarith
  have hqBound_r : |a / b| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hlo (le_of_lt hbPos)), div_le_one hbPos]
    exact hle
  have hqBound_q : |numerical64 num / numerical64 den| ≤ 65536 := by
    exact (Rat.cast_le (K := ℝ)).mp (by
      push_cast; rw [ha, hb]; exact le_trans hqBound_r (by norm_num))
  have hqFin : (num.div den).Finite :=
    (binary64_div_finite_error num den hnumFin hdenFin hbNe_q hqBound_q).1
  have hqRound := binary64_div_roundNearestEven num den hnumFin hdenFin hbNe_q hqFin
  rw [ha, hb] at hqRound
  have hqNonneg : 0 ≤ (numerical64 (num.div den) : ℝ) := by
    rw [hqRound]
    exact roundNearestEven_nonneg Format.binary64 (div_nonneg hlo (le_of_lt hbPos))
  have hqLe1 : (numerical64 (num.div den) : ℝ) ≤ 1 := by
    rw [hqRound]
    have h1 : roundNearestEven Format.binary64 (1 : ℝ) = 1 := by
      simpa using roundNearestEven_zpow Format.binary64 0 (by decide)
    rw [← h1]
    exact roundNearestEven_mono Format.binary64 ((div_le_one hbPos).mpr hle)
  refine ⟨hqFin, hqNonneg, hqLe1, ?_⟩
  rw [hqRound]
  rcases haNorm with ha0 | haGe
  · simp [ha0, roundNearestEven_zero]
  · have hge_min : (2 : ℝ) ^ (-1022 : Int) ≤ |a / b| := by
      rw [abs_of_nonneg (div_nonneg hlo (le_of_lt hbPos))]
      have h1 : (2 : ℝ) ^ (-200 : Int) / 4 ≤ a / b := by
        calc
          (2 : ℝ) ^ (-200 : Int) / 4 ≤ a / 4 := div_le_div_of_nonneg_right haGe (by norm_num)
          _ ≤ a / b := div_le_div_of_nonneg_left hlo hbPos hbHi
      have h2 : (2 : ℝ) ^ (-1022 : Int) ≤ (2 : ℝ) ^ (-200 : Int) / 4 := by
        have hpow : (2 : ℝ) ^ (-200 : Int) / 4 = (2 : ℝ) ^ (-202 : Int) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : Int) by norm_num,
            ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
          rfl
        rw [hpow]
        exact zpow_le_zpow_right₀ (by norm_num) (by decide)
      exact le_trans h2 h1
    have hrel := roundAt64_rel (a / b) hge_min
    rwa [abs_of_nonneg (div_nonneg hlo (le_of_lt hbPos))] at hrel

private theorem narrow_unit_bounds (y : Binary64) (hyFin : y.Finite)
    (hlo : 0 ≤ (numerical64 y : ℝ)) (hhi : (numerical64 y : ℝ) ≤ 1) :
    (Conversion.narrow y).Finite ∧
      0 ≤ numerical32 (Conversion.narrow y) ∧
      numerical32 (Conversion.narrow y) ≤ 1 := by
  have habs_lt : |(numerical64 y : ℝ)| < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by
    rw [abs_of_nonneg hlo]
    have hnum : (1 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by norm_num
    linarith
  have hnFin := narrow_finite_of_abs_lt y hyFin habs_lt
  have hround := narrow_roundNearestEven y hyFin hnFin
  have h0 : (0 : ℝ) ≤ (numerical32 (Conversion.narrow y) : ℝ) := by
    rw [hround]
    exact roundNearestEven_nonneg Format.binary32 hlo
  have h1 : (numerical32 (Conversion.narrow y) : ℝ) ≤ 1 := by
    rw [hround]
    have hr1 : roundNearestEven Format.binary32 (1 : ℝ) = 1 := by
      simpa using roundNearestEven_zpow Format.binary32 0 (by decide)
    rw [← hr1]
    exact roundNearestEven_mono Format.binary32 hhi
  exact ⟨hnFin, (Rat.cast_nonneg (K := ℝ)).mp h0, (Rat.cast_le (K := ℝ)).mp (by simpa using h1)⟩

private theorem ulp32_one : ulp Format.binary32 (1 : ℝ) = (2 : ℝ) ^ (-23 : Int) := by
  have h := ulp_zpow Format.binary32 0
  rw [zpow_zero] at h
  exact h

private theorem ulp32_zero : ulp Format.binary32 (0 : ℝ) = (2 : ℝ) ^ (-149 : Int) := by
  unfold ulp
  rw [cexp_zero]
  rfl

theorem sigmoid_error (value : Binary32) (finite : value.Finite) :
    (Portable.sigmoid value).Finite ∧
      0 ≤ numerical32 (Portable.sigmoid value) ∧
      numerical32 (Portable.sigmoid value) ≤ 1 ∧
      |(numerical32 (Portable.sigmoid value) : ℝ) - realSigmoid (numerical32 value : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-15 : Int)) *
          ulp Format.binary32 (realSigmoid (numerical32 value : ℝ)) ∧
      ulp Format.binary32 (realSigmoid (numerical32 value : ℝ)) ≤
        ulp Format.binary32 (numerical32 (Portable.sigmoid value) : ℝ) ∧
      |(numerical32 (Portable.sigmoid value) : ℝ) - realSigmoid (numerical32 value : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-15 : Int)) *
          ulp Format.binary32 (numerical32 (Portable.sigmoid value) : ℝ) := by
  set x : ℝ := (numerical32 value : ℝ)
  have hnan : value.isNaN = false := Binary32.finite_not_nan value finite
  have hsig_pos : 0 < realSigmoid x := realSigmoid_pos x
  have hsig_lt1 : realSigmoid x < 1 := realSigmoid_lt_one x
  unfold Portable.sigmoid
  simp only [hnan, Bool.false_eq_true, ↓reduceIte]
  by_cases hhi18 : (!value.less ⟨0x41900000⟩) = true
  · rw [ite_eq_left hhi18]
    have hx_ge18_q : 18 ≤ numerical32 value := by
      have hf : value.less ⟨0x41900000⟩ = false := by
        revert hhi18; cases value.less ⟨0x41900000⟩ <;> simp
      rw [numerical32_less value ⟨0x41900000⟩ finite eighteen32_val.1,
        eighteen32_val.2, decide_eq_false_iff_not] at hf
      linarith
    have hx_ge18 : (18 : ℝ) ≤ x := by simpa [x] using (Rat.cast_le (K := ℝ)).mpr hx_ge18_q
    have hexp_lt : Real.exp (-x) < (2 : ℝ) ^ (-25 : Int) := by
      have hlog2 := log2_bounds.2
      have harg : -x < ((-25 : Int) : ℝ) * Real.log 2 := by push_cast; linarith
      calc
        Real.exp (-x) < Real.exp (((-25 : Int) : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr harg
        _ = (2 : ℝ) ^ (-25 : Int) := exp_zpow_log2 (-25)
    have hdiff_lt : 1 - realSigmoid x < (2 : ℝ) ^ (-25 : Int) := by
      rw [realSigmoid_eq_div]
      have hden : (1 : ℝ) < 1 + Real.exp (-x) := by linarith [Real.exp_pos (-x)]
      have hsub : 1 - 1 / (1 + Real.exp (-x)) = Real.exp (-x) / (1 + Real.exp (-x)) := by
        field_simp
        ring
      rw [hsub]
      calc
        Real.exp (-x) / (1 + Real.exp (-x)) < Real.exp (-x) / 1 :=
          div_lt_div_of_pos_left (Real.exp_pos (-x)) zero_lt_one hden
        _ = Real.exp (-x) := div_one _
        _ < (2 : ℝ) ^ (-25 : Int) := hexp_lt
    have hsig_ge_half : (2 : ℝ) ^ (-1 : Int) ≤ realSigmoid x := by
      have hnum : (2 : ℝ) ^ (-1 : Int) ≤ 1 - (2 : ℝ) ^ (-25 : Int) := by norm_num
      linarith
    have hbin : binade (realSigmoid x) = -1 := by
      apply binade_eq_of_bounds _ (-1)
      · rw [abs_of_pos hsig_pos]; exact hsig_ge_half
      · rw [abs_of_pos hsig_pos, show (-1 : Int) + 1 = 0 by omega, zpow_zero]; exact hsig_lt1
    have hulp_sig : ulp Format.binary32 (realSigmoid x) = (2 : ℝ) ^ (-24 : Int) := by
      simp only [ulp, cexp, ne_of_gt hsig_pos, ↓reduceIte, hbin, Format.targetExponent,
        Format.mantissaBits, Format.minExponent]
      rfl
    have hulp_le : ulp Format.binary32 (realSigmoid x) ≤ ulp Format.binary32 (1 : ℝ) := by
      rw [hulp_sig, ulp32_one]
      exact zpow_le_zpow_right₀ (by norm_num) (by decide)
    have herr_sig : |1 - realSigmoid x| ≤
        (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * ulp Format.binary32 (realSigmoid x) := by
      rw [abs_of_pos (by linarith), hulp_sig]
      have hnum : (2 : ℝ) ^ (-25 : Int) ≤
          (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * (2 : ℝ) ^ (-24 : Int) := by norm_num
      exact le_trans (le_of_lt hdiff_lt) hnum
    refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
    · rw [one32_val]; norm_num
    · rw [one32_val]
    · rw [one32_val, Rat.cast_one]; exact herr_sig
    · rw [one32_val, Rat.cast_one]; exact hulp_le
    · rw [one32_val, Rat.cast_one]
      exact le_trans herr_sig (mul_le_mul_of_nonneg_left hulp_le (by positivity))
  · rw [ite_eq_right hhi18]
    have hx_lt18_q : numerical32 value < 18 := by
      have ht : value.less ⟨0x41900000⟩ = true := by
        revert hhi18; cases value.less ⟨0x41900000⟩ <;> simp
      rw [numerical32_less value ⟨0x41900000⟩ finite eighteen32_val.1, eighteen32_val.2,
        decide_eq_true_eq] at ht
      exact ht
    by_cases hlo104 : (!(Binary32.mk Acorn.Constants.expUnderflowBits).less value) = true
    · rw [ite_eq_left hlo104]
      have hx_le104_q : numerical32 value ≤ -104 := by
        have hf : (Binary32.mk Acorn.Constants.expUnderflowBits).less value = false := by
          revert hlo104; cases (Binary32.mk Acorn.Constants.expUnderflowBits).less value <;> simp
        rw [numerical32_less _ value expUnderflow_val.1 finite,
          expUnderflow_val.2, decide_eq_false_iff_not] at hf
        linarith
      have hx_le104 : x ≤ -104 := by simpa [x] using (Rat.cast_le (K := ℝ)).mpr hx_le104_q
      have hexp_lt : Real.exp x < (2 : ℝ) ^ (-150 : Int) := by
        have hlog2 := log2_bounds.2
        have harg : x < ((-150 : Int) : ℝ) * Real.log 2 := by push_cast; linarith
        calc
          Real.exp x < Real.exp (((-150 : Int) : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr harg
          _ = (2 : ℝ) ^ (-150 : Int) := exp_zpow_log2 (-150)
      have hsig_lt : realSigmoid x < (2 : ℝ) ^ (-150 : Int) := by
        rw [realSigmoid_eq_exp_div]
        have hden : (1 : ℝ) < 1 + Real.exp x := by linarith [Real.exp_pos x]
        calc
          Real.exp x / (1 + Real.exp x) < Real.exp x / 1 :=
            div_lt_div_of_pos_left (Real.exp_pos x) zero_lt_one hden
          _ = Real.exp x := div_one _
          _ < (2 : ℝ) ^ (-150 : Int) := hexp_lt
      have hce_sig : cexp Format.binary32 (realSigmoid x) = -149 := by
        have hbin_lt : binade (realSigmoid x) < -150 := by
          have hlo := (binade_spec (realSigmoid x) (ne_of_gt hsig_pos)).1
          rw [abs_of_pos hsig_pos] at hlo
          exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
            (lt_of_le_of_lt hlo hsig_lt)
        simp only [cexp, ne_of_gt hsig_pos, ↓reduceIte, Format.targetExponent,
          Format.mantissaBits, Format.minExponent]
        change max (binade (realSigmoid x) + 1 - (23 + 1)) (-149) = -149
        omega
      have hulp_sig : ulp Format.binary32 (realSigmoid x) = (2 : ℝ) ^ (-149 : Int) := by
        simp [ulp, hce_sig]
      have herr_zero : |(0 : ℝ) - realSigmoid x| ≤
          (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * (2 : ℝ) ^ (-149 : Int) := by
        rw [zero_sub, abs_neg, abs_of_pos hsig_pos, add_mul]
        have hhalf : (2 : ℝ) ^ (-150 : Int) = (1 / 2) * (2 : ℝ) ^ (-149 : Int) := by
          rw [show (-150 : Int) = (-1 : Int) + (-149 : Int) by omega,
            zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          norm_num
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-15 : Int) * (2 : ℝ) ^ (-149 : Int) := by positivity
        rw [hhalf] at hsig_lt
        exact le_of_lt (lt_add_of_lt_of_pos hsig_lt hpos2)
      refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
      · rw [zero32_val]
      · rw [zero32_val]; norm_num
      · rw [zero32_val, Rat.cast_zero, hulp_sig]; exact herr_zero
      · rw [zero32_val, Rat.cast_zero, hulp_sig, ulp32_zero]
      · rw [zero32_val, Rat.cast_zero, ulp32_zero]; exact herr_zero
    · rw [ite_eq_right hlo104]
      have hx_gt104_q : -104 < numerical32 value := by
        have ht : (Binary32.mk Acorn.Constants.expUnderflowBits).less value = true := by
          revert hlo104; cases (Binary32.mk Acorn.Constants.expUnderflowBits).less value <;> simp
        rw [numerical32_less _ value expUnderflow_val.1 finite, expUnderflow_val.2,
          decide_eq_true_eq] at ht
        exact ht
      by_cases hneg : value.less .zero = true
      · rw [ite_eq_left hneg]
        have hx_neg_q : numerical32 value < 0 := by
          rw [numerical32_less value .zero finite (by decide), zero32_val,
            decide_eq_true_eq] at hneg
          exact hneg
        have hx_neg : x < 0 := by simpa [x] using (Rat.cast_lt (K := ℝ)).mpr hx_neg_q
        have hexp_lt1 : Real.exp x < 1 := Real.exp_lt_one_iff.mpr hx_neg
        have hexp_lo : (2 : ℝ) ^ (-151 : Int) < Real.exp x := by
          have hlog2 := log2_bounds.1
          have hx_gt : (-104 : ℝ) < x := by simpa [x] using (Rat.cast_lt (K := ℝ)).mpr hx_gt104_q
          have harg : ((-151 : Int) : ℝ) * Real.log 2 < x := by push_cast; linarith
          calc
            (2 : ℝ) ^ (-151 : Int) = Real.exp (((-151 : Int) : ℝ) * Real.log 2) :=
              (exp_zpow_log2 (-151)).symm
            _ < Real.exp x := Real.exp_lt_exp.mpr harg
        have he := expWide_rel_error value finite hx_gt104_q (by linarith)
        set eWord := Portable.expWide value
        set e : ℝ := (numerical64 eWord : ℝ)
        obtain ⟨heLoDiff, heHiDiff⟩ := abs_le.mp he.2
        have hePos : (2 : ℝ) ^ (-152 : Int) ≤ e := by
          have h1 : (1 - (2 : ℝ) ^ (-41 : Int)) * Real.exp x ≤ e := by linarith only [heLoDiff]
          calc
            (2 : ℝ) ^ (-152 : Int) = (1 / 2) * (2 : ℝ) ^ (-151 : Int) := by
              rw [show (-152 : Int) = (-1 : Int) + (-151 : Int) by omega,
                zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              norm_num
            _ ≤ (1 - (2 : ℝ) ^ (-41 : Int)) * Real.exp x :=
              mul_le_mul (by norm_num) (le_of_lt hexp_lo) (by positivity) (by norm_num)
            _ ≤ e := h1
        have heUb : e ≤ 1 + (2 : ℝ) ^ (-41 : Int) := by
          have h1 : e ≤ (1 + (2 : ℝ) ^ (-41 : Int)) * Real.exp x := by linarith only [heHiDiff]
          calc
            e ≤ (1 + (2 : ℝ) ^ (-41 : Int)) * Real.exp x := h1
            _ ≤ (1 + (2 : ℝ) ^ (-41 : Int)) * 1 :=
              mul_le_mul_of_nonneg_left (le_of_lt hexp_lt1) (by positivity)
            _ = 1 + (2 : ℝ) ^ (-41 : Int) := mul_one _
        have haddBound_r : |(1 : ℝ) + e| ≤ 4 := by
          rw [abs_of_pos
            (by linarith only [hePos, zpow_pos (by norm_num : (0 : ℝ) < 2) (-152 : Int)])]
          exact le_trans (add_le_add (le_refl (1 : ℝ)) heUb) (by norm_num)
        have haddBound_q : |numerical64 (⟨0x3ff0000000000000⟩ : Binary64) + numerical64 eWord| ≤
            65536 := by
          rw [one64_val]
          exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact le_trans haddBound_r (by norm_num))
        set denWord := (Binary64.mk 0x3ff0000000000000).add eWord
        have hdenFin : denWord.Finite :=
          (binary64_add_finite_error ⟨0x3ff0000000000000⟩ eWord one64_fin he.1 haddBound_q).1
        have hdenRound := binary64_add_roundNearestEven ⟨0x3ff0000000000000⟩ eWord
          one64_fin he.1 hdenFin
        rw [one64_val, Rat.cast_one] at hdenRound
        change (numerical64 denWord : ℝ) = roundNearestEven Format.binary64 (1 + e) at hdenRound
        have hdenErr : |(numerical64 denWord : ℝ) - (1 + e)| ≤ (2 : ℝ) ^ (-53 : Int) * (1 + e) := by
          rw [hdenRound]
          have hpos1e : 0 < 1 + e := by
            linarith only [hePos, zpow_pos (by norm_num : (0 : ℝ) < 2) (-152 : Int)]
          have hge_min : (2 : ℝ) ^ (-1022 : Int) ≤ |1 + e| := by
            rw [abs_of_pos hpos1e]
            have h1 : (2 : ℝ) ^ (-1022 : Int) ≤ 1 := by
              simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
                (by decide : (-1022 : Int) ≤ 0)
            linarith only [h1, hePos, zpow_pos (by norm_num : (0 : ℝ) < 2) (-152 : Int)]
          have hrel := roundAt64_rel (1 + e) hge_min
          rw [abs_of_pos hpos1e] at hrel
          exact hrel
        have hdenLo : (1 : ℝ) ≤ (numerical64 denWord : ℝ) := by
          rw [hdenRound]
          have h1 : roundNearestEven Format.binary64 (1 : ℝ) = 1 := by
            simpa using roundNearestEven_zpow Format.binary64 0 (by decide)
          calc
            (1 : ℝ) = roundNearestEven Format.binary64 (1 : ℝ) := h1.symm
            _ ≤ roundNearestEven Format.binary64 (1 + e) :=
              roundNearestEven_mono Format.binary64
                (by linarith only [hePos, zpow_pos (by norm_num : (0 : ℝ) < 2) (-152 : Int)])
        have hdenHi : (numerical64 denWord : ℝ) ≤ 4 := by
          have h1 := (abs_le.mp hdenErr).2
          have h1e : 1 + e ≤ 1 + (1 + (2 : ℝ) ^ (-41 : Int)) := add_le_add (le_refl (1 : ℝ)) heUb
          have hmul : (1 + (2 : ℝ) ^ (-53 : Int)) * (1 + e) ≤
              (1 + (2 : ℝ) ^ (-53 : Int)) * (1 + (1 + (2 : ℝ) ^ (-41 : Int))) :=
            mul_le_mul_of_nonneg_left h1e (by positivity)
          have hbound : (numerical64 denWord : ℝ) ≤ (1 + (2 : ℝ) ^ (-53 : Int)) * (1 + e) := by
            linarith only [h1]
          exact le_trans (le_trans hbound hmul) (by norm_num)
        have heLeDen : e ≤ (numerical64 denWord : ℝ) := by
          have h1 := (abs_le.mp hdenErr).1
          have h1e : 1 + e ≤ 3 := le_trans (add_le_add (le_refl (1 : ℝ)) heUb) (by norm_num)
          have herr_lt : (2 : ℝ) ^ (-53 : Int) * (1 + e) ≤ 1 :=
            le_trans (mul_le_mul_of_nonneg_left h1e (by positivity)) (by norm_num)
          linarith only [h1, herr_lt]
        have heNorm : (2 : ℝ) ^ (-200 : Int) ≤ e :=
          le_trans (zpow_le_zpow_right₀ (by norm_num) (by decide)) hePos
        have hratio := unit_ratio_bounds eWord denWord e (numerical64 denWord : ℝ)
          he.1 hdenFin rfl rfl
          (by linarith only [hePos, zpow_pos (by norm_num : (0 : ℝ) < 2) (-152 : Int)])
          heLeDen (le_trans (by norm_num) hdenLo) hdenHi (Or.inr heNorm)
        set qWord := eWord.div denWord
        have hnarrow := narrow_unit_bounds qWord hratio.1 hratio.2.1 hratio.2.2.1
        have hround := narrow_roundNearestEven qWord hratio.1 hnarrow.1
        have hrel_q : |(numerical64 qWord : ℝ) - realSigmoid x| ≤
            (2 : ℝ) ^ (-40 : Int) * realSigmoid x := by
          set E := Real.exp x
          set d := (numerical64 denWord : ℝ)
          have he_gt0 : 0 < e := lt_of_lt_of_le (zpow_pos (by norm_num) (-152 : Int)) hePos
          have h1e_pos : 0 < 1 + e := by linarith only [he_gt0]
          have h1E_pos : 0 < 1 + E := by linarith only [Real.exp_pos x]
          have hd_pos : 0 < d := by linarith only [hdenLo]
          have hsig_eq : realSigmoid x = E / (1 + E) := realSigmoid_eq_exp_div x
          have h1 : |e / (1 + e) - E / (1 + E)| ≤ (2 : ℝ) ^ (-41 : Int) * realSigmoid x := by
            have hdiff : e / (1 + e) - E / (1 + E) = (e - E) / ((1 + e) * (1 + E)) := by
              have hne1 : 1 + e ≠ 0 := ne_of_gt h1e_pos
              have hne2 : 1 + E ≠ 0 := ne_of_gt h1E_pos
              field_simp
              ring
            rw [hdiff, abs_div, abs_of_pos (mul_pos h1e_pos h1E_pos), hsig_eq]
            have hden_ge : 1 + E ≤ (1 + e) * (1 + E) := by nlinarith only [he_gt0, Real.exp_pos x]
            calc
              |e - E| / ((1 + e) * (1 + E)) ≤ ((2 : ℝ) ^ (-41 : Int) * E) / ((1 + e) * (1 + E)) :=
                div_le_div_of_nonneg_right he.2 (by positivity)
              _ ≤ ((2 : ℝ) ^ (-41 : Int) * E) / (1 + E) :=
                div_le_div_of_nonneg_left (by positivity) h1E_pos hden_ge
              _ = (2 : ℝ) ^ (-41 : Int) * (E / (1 + E)) := by ring
          have h2 : |e / d - e / (1 + e)| ≤ (2 : ℝ) ^ (-52 : Int) * (e / (1 + e)) := by
            have hdiff : e / d - e / (1 + e) = e * ((1 + e) - d) / (d * (1 + e)) := by
              have hne1 : d ≠ 0 := ne_of_gt hd_pos
              have hne2 : 1 + e ≠ 0 := ne_of_gt h1e_pos
              field_simp
            rw [hdiff, abs_div, abs_mul, abs_of_pos he_gt0, abs_of_pos (mul_pos hd_pos h1e_pos),
              abs_sub_comm]
            have hd_ge : (1 / 2 : ℝ) * (1 + e) ≤ d := by
              have hlow := (abs_le.mp hdenErr).1
              calc
                (1 / 2 : ℝ) * (1 + e) ≤ (1 - (2 : ℝ) ^ (-53 : Int)) * (1 + e) :=
                  mul_le_mul_of_nonneg_right (by norm_num) (le_of_lt h1e_pos)
                _ = (1 + e) + -((2 : ℝ) ^ (-53 : Int) * (1 + e)) := by ring
                _ ≤ (1 + e) + (d - (1 + e)) := add_le_add (le_refl _) hlow
                _ = d := by ring
            calc
              e * |d - (1 + e)| / (d * (1 + e)) ≤
                  e * ((2 : ℝ) ^ (-53 : Int) * (1 + e)) / (d * (1 + e)) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hdenErr (le_of_lt he_gt0)) (by positivity)
              _ = (2 : ℝ) ^ (-53 : Int) * (e / d) := by
                have hne : 1 + e ≠ 0 := by linarith only [he_gt0]
                field_simp
              _ ≤ (2 : ℝ) ^ (-53 : Int) * (2 * (e / (1 + e))) := by
                have hle : e / d ≤ e / ((1 / 2) * (1 + e)) :=
                  div_le_div_of_nonneg_left (le_of_lt he_gt0) (by linarith only [he_gt0]) hd_ge
                have heq : e / ((1 / 2) * (1 + e)) = 2 * (e / (1 + e)) := by
                  have hne : 1 + e ≠ 0 := by linarith only [he_gt0]
                  field_simp
                rw [heq] at hle
                exact mul_le_mul_of_nonneg_left hle (by positivity)
              _ = (2 : ℝ) ^ (-52 : Int) * (e / (1 + e)) := by norm_num; ring
          have he_div_ub : e / (1 + e) ≤ (1 + (2 : ℝ) ^ (-41 : Int)) * realSigmoid x := by
            have ht := abs_add_le (e / (1 + e) - E / (1 + E)) (E / (1 + E))
            rw [sub_add_cancel, ← hsig_eq, abs_of_pos hsig_pos,
              abs_of_pos (div_pos he_gt0 (by linarith only [he_gt0]))] at ht
            rw [← hsig_eq] at h1
            linarith only [ht, h1]
          have hed_ub : e / d ≤ (1 + (2 : ℝ) ^ (-52 : Int)) * (e / (1 + e)) := by
            have ht := abs_add_le (e / d - e / (1 + e)) (e / (1 + e))
            rw [sub_add_cancel, abs_of_pos (div_pos he_gt0 (by linarith only [hdenLo])),
              abs_of_pos (div_pos he_gt0 (by linarith only [he_gt0]))] at ht
            linarith only [ht, h2]
          have hdecomp : (numerical64 qWord : ℝ) - realSigmoid x =
              ((numerical64 qWord : ℝ) - e / d) + (e / d - e / (1 + e)) +
              (e / (1 + e) - E / (1 + E)) := by rw [hsig_eq]; ring
          have ht1 := abs_add_le (((numerical64 qWord : ℝ) - e / d) + (e / d - e / (1 + e)))
            (e / (1 + e) - E / (1 + E))
          have ht2 := abs_add_le ((numerical64 qWord : ℝ) - e / d) (e / d - e / (1 + e))
          rw [hdecomp]
          have hqerr := hratio.2.2.2
          have hed_S : e / d ≤
              (1 + (2 : ℝ) ^ (-52 : Int)) * ((1 + (2 : ℝ) ^ (-41 : Int)) * realSigmoid x) :=
            le_trans hed_ub (mul_le_mul_of_nonneg_left he_div_ub (by positivity))
          have hq_S : |(numerical64 qWord : ℝ) - e / d| ≤
              ((2 : ℝ) ^ (-53 : Int) * ((1 + (2 : ℝ) ^ (-52 : Int)) *
                (1 + (2 : ℝ) ^ (-41 : Int)))) * realSigmoid x := by
            calc
              |(numerical64 qWord : ℝ) - e / d| ≤ (2 : ℝ) ^ (-53 : Int) * (e / d) := hqerr
              _ ≤ (2 : ℝ) ^ (-53 : Int) * ((1 + (2 : ℝ) ^ (-52 : Int)) *
                    ((1 + (2 : ℝ) ^ (-41 : Int)) * realSigmoid x)) :=
                mul_le_mul_of_nonneg_left hed_S (by positivity)
              _ = ((2 : ℝ) ^ (-53 : Int) * ((1 + (2 : ℝ) ^ (-52 : Int)) *
                    (1 + (2 : ℝ) ^ (-41 : Int)))) * realSigmoid x := by ring
          have h2_S : |e / d - e / (1 + e)| ≤
              ((2 : ℝ) ^ (-52 : Int) * (1 + (2 : ℝ) ^ (-41 : Int))) * realSigmoid x := by
            calc
              |e / d - e / (1 + e)| ≤ (2 : ℝ) ^ (-52 : Int) * (e / (1 + e)) := h2
              _ ≤ (2 : ℝ) ^ (-52 : Int) * ((1 + (2 : ℝ) ^ (-41 : Int)) * realSigmoid x) :=
                mul_le_mul_of_nonneg_left he_div_ub (by positivity)
              _ = ((2 : ℝ) ^ (-52 : Int) * (1 + (2 : ℝ) ^ (-41 : Int))) * realSigmoid x := by ring
          have hsum12 := le_trans ht2 (add_le_add hq_S h2_S)
          have hsum123 := le_trans ht1 (add_le_add hsum12 h1)
          have hcomb :
              ((2 : ℝ) ^ (-53 : Int) * ((1 + (2 : ℝ) ^ (-52 : Int)) *
                (1 + (2 : ℝ) ^ (-41 : Int)))) * realSigmoid x +
              ((2 : ℝ) ^ (-52 : Int) * (1 + (2 : ℝ) ^ (-41 : Int))) * realSigmoid x +
              (2 : ℝ) ^ (-41 : Int) * realSigmoid x =
              ((2 : ℝ) ^ (-53 : Int) * ((1 + (2 : ℝ) ^ (-52 : Int)) *
                (1 + (2 : ℝ) ^ (-41 : Int))) +
                (2 : ℝ) ^ (-52 : Int) * (1 + (2 : ℝ) ^ (-41 : Int)) +
                (2 : ℝ) ^ (-41 : Int)) * realSigmoid x := by ring
          rw [hcomb] at hsum123
          exact le_trans hsum123 (mul_le_mul_of_nonneg_right (by norm_num) (le_of_lt hsig_pos))
        have hulp_pert : |(numerical64 qWord : ℝ) - realSigmoid x| ≤
            (2 : ℝ) ^ (-15 : Int) * ulp Format.binary32 (realSigmoid x) := by
          have habs := abs_le_two_pow_24_mul_ulp32 (realSigmoid x)
          rw [abs_of_pos hsig_pos] at habs
          calc
            |(numerical64 qWord : ℝ) - realSigmoid x| ≤
                (2 : ℝ) ^ (-40 : Int) * realSigmoid x := hrel_q
            _ ≤ (2 : ℝ) ^ (-40 : Int) *
                  ((2 : ℝ) ^ (24 : Nat) * ulp Format.binary32 (realSigmoid x)) :=
              mul_le_mul_of_nonneg_left habs (by positivity)
            _ = (2 : ℝ) ^ (-16 : Int) * ulp Format.binary32 (realSigmoid x) := by
              rw [← mul_assoc, ← zpow_natCast (2 : ℝ) 24, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              rfl
            _ ≤ (2 : ℝ) ^ (-15 : Int) * ulp Format.binary32 (realSigmoid x) := by
              exact mul_le_mul_of_nonneg_right
                (zpow_le_zpow_right₀ (by norm_num) (by omega)) (le_of_lt (ulp_pos _ _))
        have hpert := roundNearestEven_perturbed_ulp Format.binary32
          (numerical64 qWord : ℝ) (realSigmoid x) ((2 : ℝ) ^ (-15 : Int))
          (by positivity) (by norm_num) hulp_pert
        refine ⟨hnarrow.1, hnarrow.2.1, hnarrow.2.2, ?_, ?_, ?_⟩ <;> rw [hround]
        · exact hpert.1
        · exact hpert.2.1
        · exact hpert.2.2
      · rw [ite_eq_right hneg]
        have hx_nn_q : 0 ≤ numerical32 value := by
          have hf : value.less .zero = false := by
            revert hneg; cases value.less .zero <;> simp
          rw [numerical32_less value .zero finite (by decide), zero32_val,
            decide_eq_false_iff_not] at hf
          linarith
        have hx_nn : 0 ≤ x := by simpa [x] using (Rat.cast_nonneg (K := ℝ)).mpr hx_nn_q
        have hnegFin : value.negate.Finite := negate32_finite value finite
        have hnegVal : numerical32 value.negate = -numerical32 value :=
          numerical32_negate value finite
        have hnegVal_r : (numerical32 value.negate : ℝ) = -x := by
          rw [hnegVal]; push_cast; rfl
        have he := expWide_rel_error value.negate hnegFin (by rw [hnegVal]; linarith)
          (by rw [hnegVal]; linarith)
        rw [hnegVal_r] at he
        set eWord := Portable.expWide value.negate
        set e : ℝ := (numerical64 eWord : ℝ)
        have hexp_le1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
        obtain ⟨heLoDiff, heHiDiff⟩ := abs_le.mp he.2
        have hePos : 0 < e := by
          have h1 : (1 - (2 : ℝ) ^ (-41 : Int)) * Real.exp (-x) ≤ e := by linarith only [heLoDiff]
          have h2 : (0 : ℝ) < (1 - (2 : ℝ) ^ (-41 : Int)) * Real.exp (-x) :=
            mul_pos (by norm_num) hexp_pos
          linarith only [h1, h2]
        have heUb : e ≤ 1 + (2 : ℝ) ^ (-41 : Int) := by
          have h1 : e ≤ (1 + (2 : ℝ) ^ (-41 : Int)) * Real.exp (-x) := by linarith only [heHiDiff]
          calc
            e ≤ (1 + (2 : ℝ) ^ (-41 : Int)) * Real.exp (-x) := h1
            _ ≤ (1 + (2 : ℝ) ^ (-41 : Int)) * 1 :=
              mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
            _ = 1 + (2 : ℝ) ^ (-41 : Int) := mul_one _
        have haddBound_r : |(1 : ℝ) + e| ≤ 4 := by
          rw [abs_of_pos (by linarith only [hePos])]
          exact le_trans (add_le_add (le_refl (1 : ℝ)) heUb) (by norm_num)
        have haddBound_q : |numerical64 (⟨0x3ff0000000000000⟩ : Binary64) + numerical64 eWord| ≤
            65536 := by
          rw [one64_val]
          exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact le_trans haddBound_r (by norm_num))
        set denWord := (Binary64.mk 0x3ff0000000000000).add eWord
        have hdenFin : denWord.Finite :=
          (binary64_add_finite_error ⟨0x3ff0000000000000⟩ eWord one64_fin he.1 haddBound_q).1
        have hdenRound := binary64_add_roundNearestEven ⟨0x3ff0000000000000⟩ eWord
          one64_fin he.1 hdenFin
        rw [one64_val, Rat.cast_one] at hdenRound
        change (numerical64 denWord : ℝ) = roundNearestEven Format.binary64 (1 + e) at hdenRound
        have hdenErr : |(numerical64 denWord : ℝ) - (1 + e)| ≤ (2 : ℝ) ^ (-53 : Int) * (1 + e) := by
          rw [hdenRound]
          have hpos1e : 0 < 1 + e := by linarith only [hePos]
          have hge_min : (2 : ℝ) ^ (-1022 : Int) ≤ |1 + e| := by
            rw [abs_of_pos hpos1e]
            have h1 : (2 : ℝ) ^ (-1022 : Int) ≤ 1 := by
              simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
                (by decide : (-1022 : Int) ≤ 0)
            linarith only [h1, hePos]
          have hrel := roundAt64_rel (1 + e) hge_min
          rw [abs_of_pos hpos1e] at hrel
          exact hrel
        have hdenLo : (1 : ℝ) ≤ (numerical64 denWord : ℝ) := by
          rw [hdenRound]
          have h1 : roundNearestEven Format.binary64 (1 : ℝ) = 1 := by
            simpa using roundNearestEven_zpow Format.binary64 0 (by decide)
          calc
            (1 : ℝ) = roundNearestEven Format.binary64 (1 : ℝ) := h1.symm
            _ ≤ roundNearestEven Format.binary64 (1 + e) :=
              roundNearestEven_mono Format.binary64 (by linarith only [hePos])
        have hdenHi : (numerical64 denWord : ℝ) ≤ 4 := by
          have h1 := (abs_le.mp hdenErr).2
          have h1e : 1 + e ≤ 1 + (1 + (2 : ℝ) ^ (-41 : Int)) := add_le_add (le_refl (1 : ℝ)) heUb
          have hmul : (1 + (2 : ℝ) ^ (-53 : Int)) * (1 + e) ≤
              (1 + (2 : ℝ) ^ (-53 : Int)) * (1 + (1 + (2 : ℝ) ^ (-41 : Int))) :=
            mul_le_mul_of_nonneg_left h1e (by positivity)
          have hbound : (numerical64 denWord : ℝ) ≤ (1 + (2 : ℝ) ^ (-53 : Int)) * (1 + e) := by
            linarith only [h1]
          exact le_trans (le_trans hbound hmul) (by norm_num)
        have honeNorm : (2 : ℝ) ^ (-200 : Int) ≤ (1 : ℝ) := by
          simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
            (by decide : (-200 : Int) ≤ 0)
        have hratio := unit_ratio_bounds ⟨0x3ff0000000000000⟩ denWord 1 (numerical64 denWord : ℝ)
          one64_fin hdenFin (by rw [one64_val]; simp) rfl (by norm_num) hdenLo
          (le_trans (by norm_num) hdenLo) hdenHi (Or.inr honeNorm)
        set qWord := (Binary64.mk 0x3ff0000000000000).div denWord
        have hnarrow := narrow_unit_bounds qWord hratio.1 hratio.2.1 hratio.2.2.1
        have hround := narrow_roundNearestEven qWord hratio.1 hnarrow.1
        have hrel_q : |(numerical64 qWord : ℝ) - realSigmoid x| ≤
            (2 : ℝ) ^ (-40 : Int) * realSigmoid x := by
          set E := Real.exp (-x)
          set d := (numerical64 denWord : ℝ)
          have h1e_pos : 0 < 1 + e := by linarith only [hePos]
          have h1E_pos : 0 < 1 + E := by linarith only [hexp_pos]
          have hd_pos : 0 < d := by linarith only [hdenLo]
          have hsig_eq : realSigmoid x = 1 / (1 + E) := realSigmoid_eq_div x
          have h1 : |1 / (1 + e) - 1 / (1 + E)| ≤ (2 : ℝ) ^ (-41 : Int) * realSigmoid x := by
            have hdiff : 1 / (1 + e) - 1 / (1 + E) = (E - e) / ((1 + e) * (1 + E)) := by
              have hne1 : 1 + e ≠ 0 := ne_of_gt h1e_pos
              have hne2 : 1 + E ≠ 0 := ne_of_gt h1E_pos
              field_simp
              ring
            rw [hdiff, abs_div, abs_sub_comm, abs_of_pos (mul_pos h1e_pos h1E_pos), hsig_eq]
            have hE_le : E ≤ 1 + e := by
              linarith only [hexp_le1, hePos]
            calc
              |e - E| / ((1 + e) * (1 + E)) ≤ ((2 : ℝ) ^ (-41 : Int) * E) / ((1 + e) * (1 + E)) :=
                div_le_div_of_nonneg_right he.2 (by positivity)
              _ ≤ ((2 : ℝ) ^ (-41 : Int) * (1 + e)) / ((1 + e) * (1 + E)) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hE_le (by positivity)) (by positivity)
              _ = (2 : ℝ) ^ (-41 : Int) * (1 / (1 + E)) := by
                have hne : 1 + e ≠ 0 := ne_of_gt h1e_pos
                field_simp
          have h2 : |1 / d - 1 / (1 + e)| ≤ (2 : ℝ) ^ (-52 : Int) * (1 / (1 + e)) := by
            have hdiff : 1 / d - 1 / (1 + e) = ((1 + e) - d) / (d * (1 + e)) := by
              have hne1 : d ≠ 0 := ne_of_gt hd_pos
              have hne2 : 1 + e ≠ 0 := ne_of_gt h1e_pos
              field_simp
            rw [hdiff, abs_div, abs_sub_comm, abs_of_pos (mul_pos hd_pos h1e_pos)]
            have hd_ge : (1 / 2 : ℝ) * (1 + e) ≤ d := by
              have hlow := (abs_le.mp hdenErr).1
              calc
                (1 / 2 : ℝ) * (1 + e) ≤ (1 - (2 : ℝ) ^ (-53 : Int)) * (1 + e) :=
                  mul_le_mul_of_nonneg_right (by norm_num) (le_of_lt h1e_pos)
                _ = (1 + e) + -((2 : ℝ) ^ (-53 : Int) * (1 + e)) := by ring
                _ ≤ (1 + e) + (d - (1 + e)) := add_le_add (le_refl _) hlow
                _ = d := by ring
            calc
              |d - (1 + e)| / (d * (1 + e)) ≤
                  ((2 : ℝ) ^ (-53 : Int) * (1 + e)) / (d * (1 + e)) :=
                div_le_div_of_nonneg_right hdenErr (by positivity)
              _ = (2 : ℝ) ^ (-53 : Int) * (1 / d) := by
                have hne : 1 + e ≠ 0 := ne_of_gt h1e_pos
                field_simp
              _ ≤ (2 : ℝ) ^ (-53 : Int) * (2 * (1 / (1 + e))) := by
                have hle : 1 / d ≤ 1 / ((1 / 2) * (1 + e)) :=
                  div_le_div_of_nonneg_left (by norm_num) (by linarith only [h1e_pos]) hd_ge
                have heq : 1 / ((1 / 2) * (1 + e)) = 2 * (1 / (1 + e)) := by
                  have hne : 1 + e ≠ 0 := ne_of_gt h1e_pos
                  field_simp
                rw [heq] at hle
                exact mul_le_mul_of_nonneg_left hle (by positivity)
              _ = (2 : ℝ) ^ (-52 : Int) * (1 / (1 + e)) := by norm_num; ring
          have h1e_ub : 1 / (1 + e) ≤ (1 + (2 : ℝ) ^ (-41 : Int)) * realSigmoid x := by
            have ht := abs_add_le (1 / (1 + e) - 1 / (1 + E)) (1 / (1 + E))
            rw [sub_add_cancel, ← hsig_eq, abs_of_pos hsig_pos,
              abs_of_pos (div_pos zero_lt_one h1e_pos)] at ht
            rw [← hsig_eq] at h1
            linarith only [ht, h1]
          have h1d_ub : 1 / d ≤ (1 + (2 : ℝ) ^ (-52 : Int)) * (1 / (1 + e)) := by
            have ht := abs_add_le (1 / d - 1 / (1 + e)) (1 / (1 + e))
            rw [sub_add_cancel, abs_of_pos (div_pos zero_lt_one hd_pos),
              abs_of_pos (div_pos zero_lt_one h1e_pos)] at ht
            linarith only [ht, h2]
          have hdecomp : (numerical64 qWord : ℝ) - realSigmoid x =
              ((numerical64 qWord : ℝ) - 1 / d) + (1 / d - 1 / (1 + e)) +
              (1 / (1 + e) - 1 / (1 + E)) := by rw [hsig_eq]; ring
          have ht1 := abs_add_le (((numerical64 qWord : ℝ) - 1 / d) + (1 / d - 1 / (1 + e)))
            (1 / (1 + e) - 1 / (1 + E))
          have ht2 := abs_add_le ((numerical64 qWord : ℝ) - 1 / d) (1 / d - 1 / (1 + e))
          rw [hdecomp]
          have hqerr := hratio.2.2.2
          have h1d_S : 1 / d ≤
              (1 + (2 : ℝ) ^ (-52 : Int)) * ((1 + (2 : ℝ) ^ (-41 : Int)) * realSigmoid x) :=
            le_trans h1d_ub (mul_le_mul_of_nonneg_left h1e_ub (by positivity))
          have hq_S : |(numerical64 qWord : ℝ) - 1 / d| ≤
              ((2 : ℝ) ^ (-53 : Int) * ((1 + (2 : ℝ) ^ (-52 : Int)) *
                (1 + (2 : ℝ) ^ (-41 : Int)))) * realSigmoid x := by
            calc
              |(numerical64 qWord : ℝ) - 1 / d| ≤ (2 : ℝ) ^ (-53 : Int) * (1 / d) := hqerr
              _ ≤ (2 : ℝ) ^ (-53 : Int) * ((1 + (2 : ℝ) ^ (-52 : Int)) *
                    ((1 + (2 : ℝ) ^ (-41 : Int)) * realSigmoid x)) :=
                mul_le_mul_of_nonneg_left h1d_S (by positivity)
              _ = ((2 : ℝ) ^ (-53 : Int) * ((1 + (2 : ℝ) ^ (-52 : Int)) *
                    (1 + (2 : ℝ) ^ (-41 : Int)))) * realSigmoid x := by ring
          have h2_S : |1 / d - 1 / (1 + e)| ≤
              ((2 : ℝ) ^ (-52 : Int) * (1 + (2 : ℝ) ^ (-41 : Int))) * realSigmoid x := by
            calc
              |1 / d - 1 / (1 + e)| ≤ (2 : ℝ) ^ (-52 : Int) * (1 / (1 + e)) := h2
              _ ≤ (2 : ℝ) ^ (-52 : Int) * ((1 + (2 : ℝ) ^ (-41 : Int)) * realSigmoid x) :=
                mul_le_mul_of_nonneg_left h1e_ub (by positivity)
              _ = ((2 : ℝ) ^ (-52 : Int) * (1 + (2 : ℝ) ^ (-41 : Int))) * realSigmoid x := by ring
          have hsum12 := le_trans ht2 (add_le_add hq_S h2_S)
          have hsum123 := le_trans ht1 (add_le_add hsum12 h1)
          have hcomb :
              ((2 : ℝ) ^ (-53 : Int) * ((1 + (2 : ℝ) ^ (-52 : Int)) *
                (1 + (2 : ℝ) ^ (-41 : Int)))) * realSigmoid x +
              ((2 : ℝ) ^ (-52 : Int) * (1 + (2 : ℝ) ^ (-41 : Int))) * realSigmoid x +
              (2 : ℝ) ^ (-41 : Int) * realSigmoid x =
              ((2 : ℝ) ^ (-53 : Int) * ((1 + (2 : ℝ) ^ (-52 : Int)) *
                (1 + (2 : ℝ) ^ (-41 : Int))) +
                (2 : ℝ) ^ (-52 : Int) * (1 + (2 : ℝ) ^ (-41 : Int)) +
                (2 : ℝ) ^ (-41 : Int)) * realSigmoid x := by ring
          rw [hcomb] at hsum123
          exact le_trans hsum123 (mul_le_mul_of_nonneg_right (by norm_num) (le_of_lt hsig_pos))
        have hulp_pert : |(numerical64 qWord : ℝ) - realSigmoid x| ≤
            (2 : ℝ) ^ (-15 : Int) * ulp Format.binary32 (realSigmoid x) := by
          have habs := abs_le_two_pow_24_mul_ulp32 (realSigmoid x)
          rw [abs_of_pos hsig_pos] at habs
          calc
            |(numerical64 qWord : ℝ) - realSigmoid x| ≤
                (2 : ℝ) ^ (-40 : Int) * realSigmoid x := hrel_q
            _ ≤ (2 : ℝ) ^ (-40 : Int) *
                  ((2 : ℝ) ^ (24 : Nat) * ulp Format.binary32 (realSigmoid x)) :=
              mul_le_mul_of_nonneg_left habs (by positivity)
            _ = (2 : ℝ) ^ (-16 : Int) * ulp Format.binary32 (realSigmoid x) := by
              rw [← mul_assoc, ← zpow_natCast (2 : ℝ) 24, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              rfl
            _ ≤ (2 : ℝ) ^ (-15 : Int) * ulp Format.binary32 (realSigmoid x) := by
              exact mul_le_mul_of_nonneg_right
                (zpow_le_zpow_right₀ (by norm_num) (by omega)) (le_of_lt (ulp_pos _ _))
        have hpert := roundNearestEven_perturbed_ulp Format.binary32
          (numerical64 qWord : ℝ) (realSigmoid x) ((2 : ℝ) ^ (-15 : Int))
          (by positivity) (by norm_num) hulp_pert
        refine ⟨hnarrow.1, hnarrow.2.1, hnarrow.2.2, ?_, ?_, ?_⟩ <;> rw [hround]
        · exact hpert.1
        · exact hpert.2.1
        · exact hpert.2.2

theorem sigmoid_finite (value : Binary32) (finite : value.Finite) :
    (Portable.sigmoid value).Finite :=
  (sigmoid_error value finite).1

theorem sigmoid_bounds (value : Binary32) (finite : value.Finite) :
    0 ≤ numerical32 (Portable.sigmoid value) ∧ numerical32 (Portable.sigmoid value) ≤ 1 :=
  ⟨(sigmoid_error value finite).2.1, (sigmoid_error value finite).2.2.1⟩

theorem sigmoid_strict_bounds (value : Binary32) (finite : value.Finite)
    (lo : -100 ≤ numerical32 value) (hi : numerical32 value ≤ 16) :
    0 < numerical32 (Portable.sigmoid value) ∧ numerical32 (Portable.sigmoid value) < 1 := by
  have herr := sigmoid_error value finite
  set x : ℝ := (numerical32 value : ℝ)
  have hxLo : (-100 : ℝ) ≤ x := by simpa [x] using (Rat.cast_le (K := ℝ)).mpr lo
  have hxHi : x ≤ 16 := by simpa [x] using (Rat.cast_le (K := ℝ)).mpr hi
  have hlog2 := log2_bounds
  have hsig_gt : (2 : ℝ) ^ (-146 : Int) < realSigmoid x := by
    have h1 : (2 : ℝ) ^ (-145 : Int) < Real.exp x := by
      have harg : ((-145 : Int) : ℝ) * Real.log 2 < x := by push_cast; linarith [hlog2.1]
      calc
        (2 : ℝ) ^ (-145 : Int) = Real.exp (((-145 : Int) : ℝ) * Real.log 2) :=
          (exp_zpow_log2 (-145)).symm
        _ < Real.exp x := Real.exp_lt_exp.mpr harg
    rw [realSigmoid_eq_exp_div]
    by_cases hxp : x ≤ 0
    · have hexp_le1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hxp
      have hden : 1 + Real.exp x ≤ 2 := by linarith
      calc
        (2 : ℝ) ^ (-146 : Int) = (2 : ℝ) ^ (-145 : Int) / 2 := by
          rw [show (-146 : Int) = (-145 : Int) - 1 by omega,
            zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
        _ < Real.exp x / 2 := div_lt_div_of_pos_right h1 (by norm_num)
        _ ≤ Real.exp x / (1 + Real.exp x) :=
          div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos x)) (by linarith [Real.exp_pos x]) hden
    · have hexp_ge1 : 1 ≤ Real.exp x := Real.one_le_exp (by linarith)
      have hhalf : (1 / 2 : ℝ) ≤ Real.exp x / (1 + Real.exp x) := by
        rw [le_div_iff₀ (by linarith [Real.exp_pos x])]
        linarith
      have hnum : (2 : ℝ) ^ (-146 : Int) < 1 / 2 := by
        have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr
          (by decide : (-146 : Int) < -1)
        simpa using this
      linarith
  have hsig_lt : realSigmoid x < 1 - (2 : ℝ) ^ (-24 : Int) := by
    rw [realSigmoid_eq_div]
    have hden_pos : (0 : ℝ) < 1 + Real.exp (-x) := by linarith [Real.exp_pos (-x)]
    rw [div_lt_iff₀ hden_pos]
    have hlo_e : (2 : ℝ) ^ (-23 : Int) * (3 / 4) < Real.exp (-x) := by
      have harg : ((-23 : Int) : ℝ) * Real.log 2 - 1 / 10 < -x := by push_cast; linarith [hlog2.2]
      have h23 : Real.exp (((-23 : Int) : ℝ) * Real.log 2) = (2 : ℝ) ^ (-23 : Int) :=
        exp_zpow_log2 (-23)
      have hinv : (3 / 4 : ℝ) < Real.exp (-1 / 10) := by
        have hpos1 : (0 : ℝ) < Real.exp (1 / 10) := Real.exp_pos _
        have hbound := Real.exp_bound (show |(1 / 10 : ℝ)| ≤ 1 by norm_num) (by decide : 0 < 3)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
          at hbound
        have hup : Real.exp (1 / 10) < 4 / 3 := by
          have h1 := (abs_le.mp hbound).2
          norm_num at h1
          linarith
        rw [show (-1 / 10 : ℝ) = -(1 / 10) by ring, Real.exp_neg]
        have := inv_strictAnti₀ hpos1 hup
        linarith
      have hprod : (2 : ℝ) ^ (-23 : Int) * (3 / 4) <
          Real.exp (((-23 : Int) : ℝ) * Real.log 2 - 1 / 10) := by
        rw [sub_eq_add_neg, Real.exp_add, h23, show -(1 / 10 : ℝ) = -1 / 10 by ring]
        exact mul_lt_mul_of_pos_left hinv (by positivity)
      exact lt_trans hprod (Real.exp_lt_exp.mpr harg)
    calc
      (1 : ℝ) < 1 - (2 : ℝ) ^ (-24 : Int) +
          (1 - (2 : ℝ) ^ (-24 : Int)) * ((2 : ℝ) ^ (-23 : Int) * (3 / 4)) := by norm_num
      _ < 1 - (2 : ℝ) ^ (-24 : Int) + (1 - (2 : ℝ) ^ (-24 : Int)) * Real.exp (-x) :=
        add_lt_add_of_le_of_lt (le_refl _)
          (mul_lt_mul_of_pos_left hlo_e (by norm_num : (0 : ℝ) < 1 - (2 : ℝ) ^ (-24 : Int)))
      _ = (1 - (2 : ℝ) ^ (-24 : Int)) * (1 + Real.exp (-x)) := by ring
  have hulp_le : ulp Format.binary32 (realSigmoid x) ≤ (2 : ℝ) ^ (-24 : Int) := by
    have hlt1 : realSigmoid x < 1 := realSigmoid_lt_one x
    have hbin_le : binade (realSigmoid x) ≤ -1 := by
      have hlo := (binade_spec (realSigmoid x) (ne_of_gt (realSigmoid_pos x))).1
      rw [abs_of_pos (realSigmoid_pos x)] at hlo
      have hlt : binade (realSigmoid x) < 0 := by
        have := lt_of_le_of_lt hlo hlt1
        rw [← zpow_zero (2 : ℝ)] at this
        exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp this
      omega
    have hce : cexp Format.binary32 (realSigmoid x) ≤ -24 := by
      simp only [cexp, ne_of_gt (realSigmoid_pos x), ↓reduceIte, Format.targetExponent,
        Format.mantissaBits, Format.minExponent]
      change max (binade (realSigmoid x) + 1 - (23 + 1)) (-149) ≤ -24
      omega
    exact zpow_le_zpow_right₀ (by norm_num) hce
  obtain ⟨herrLo, herrHi⟩ := abs_le.mp herr.2.2.2.1
  constructor
  · have hpos_r : (0 : ℝ) < (numerical32 (Portable.sigmoid value) : ℝ) := by
      have hulp_small : ulp Format.binary32 (realSigmoid x) ≤ realSigmoid x / 2 := by
        by_cases hsub : realSigmoid x < (2 : ℝ) ^ (-126 : Int)
        · have hce : cexp Format.binary32 (realSigmoid x) = -149 := by
            have hlo := (binade_spec (realSigmoid x) (ne_of_gt (realSigmoid_pos x))).1
            rw [abs_of_pos (realSigmoid_pos x)] at hlo
            have hlt : binade (realSigmoid x) < -126 :=
              (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (lt_of_le_of_lt hlo hsub)
            simp only [cexp, ne_of_gt (realSigmoid_pos x), ↓reduceIte, Format.targetExponent,
              Format.mantissaBits, Format.minExponent]
            change max (binade (realSigmoid x) + 1 - (23 + 1)) (-149) = -149
            omega
          rw [ulp, hce]
          have hpow : (2 : ℝ) ^ (-149 : Int) ≤ (2 : ℝ) ^ (-146 : Int) / 2 := by
            rw [show (2 : ℝ) ^ (-146 : Int) / 2 = (2 : ℝ) ^ (-147 : Int) by
              rw [show (-147 : Int) = (-146 : Int) - 1 by omega,
                zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]]
            exact zpow_le_zpow_right₀ (by norm_num) (by decide)
          exact le_trans hpow (div_le_div_of_nonneg_right (le_of_lt hsig_gt) (by norm_num))
        · have hge : (2 : ℝ) ^ (-126 : Int) ≤ realSigmoid x := le_of_not_gt hsub
          have hbin_ge : -126 ≤ binade (realSigmoid x) := by
            have := binade_mono (zpow_pos (by norm_num) (-126 : Int)) hge
            rwa [binade_zpow] at this
          have hce : cexp Format.binary32 (realSigmoid x) = binade (realSigmoid x) - 23 := by
            simp only [cexp, ne_of_gt (realSigmoid_pos x), ↓reduceIte, Format.targetExponent,
              Format.mantissaBits, Format.minExponent]
            change max (binade (realSigmoid x) + 1 - (23 + 1)) (-149) = binade (realSigmoid x) - 23
            omega
          have hbin_le := (binade_spec (realSigmoid x) (ne_of_gt (realSigmoid_pos x))).1
          rw [abs_of_pos (realSigmoid_pos x)] at hbin_le
          rw [ulp, hce]
          have hpow : (2 : ℝ) ^ (binade (realSigmoid x) - 23) =
              (2 : ℝ) ^ (-23 : Int) * (2 : ℝ) ^ binade (realSigmoid x) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
          rw [hpow]
          calc
            (2 : ℝ) ^ (-23 : Int) * (2 : ℝ) ^ binade (realSigmoid x) ≤
                (1 / 2) * realSigmoid x :=
              mul_le_mul (by norm_num) hbin_le (by positivity) (by norm_num)
            _ = realSigmoid x / 2 := by ring
      have hmul : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * ulp Format.binary32 (realSigmoid x) <
          realSigmoid x := by
        calc
          (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * ulp Format.binary32 (realSigmoid x) ≤
              (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * (realSigmoid x / 2) :=
            mul_le_mul_of_nonneg_left hulp_small (by positivity)
          _ = ((1 / 2 + (2 : ℝ) ^ (-15 : Int)) * (1 / 2)) * realSigmoid x := by ring
          _ < 1 * realSigmoid x :=
            mul_lt_mul_of_pos_right (by norm_num) (realSigmoid_pos x)
          _ = realSigmoid x := one_mul _
      linarith only [herrLo, hmul]
    exact (Rat.cast_pos (K := ℝ)).mp hpos_r
  · have hlt_r : (numerical32 (Portable.sigmoid value) : ℝ) < 1 := by
      have h1 : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * ulp Format.binary32 (realSigmoid x) <
          (2 : ℝ) ^ (-24 : Int) := by
        calc
          (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * ulp Format.binary32 (realSigmoid x) ≤
              (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * (2 : ℝ) ^ (-24 : Int) :=
            mul_le_mul_of_nonneg_left hulp_le (by positivity)
          _ < (2 : ℝ) ^ (-24 : Int) := by norm_num
      change (numerical32 (Portable.sigmoid value) : ℝ) - realSigmoid x ≤ _ at herrHi
      calc
        (numerical32 (Portable.sigmoid value) : ℝ) =
            ((numerical32 (Portable.sigmoid value) : ℝ) - realSigmoid x) + realSigmoid x := by ring
        _ < (2 : ℝ) ^ (-24 : Int) + (1 - (2 : ℝ) ^ (-24 : Int)) :=
          add_lt_add (lt_of_le_of_lt herrHi h1) hsig_lt
        _ = 1 := by ring
    exact (Rat.cast_lt (K := ℝ)).mp (by simpa using hlt_r)

theorem sigmoid_error_one_ulp (value : Binary32) (finite : value.Finite) :
    (Portable.sigmoid value).Finite ∧
      |(numerical32 (Portable.sigmoid value) : ℝ) - realSigmoid (numerical32 value : ℝ)| ≤
        ulp Format.binary32 (numerical32 (Portable.sigmoid value) : ℝ) := by
  have h := sigmoid_error value finite
  refine ⟨h.1, le_trans h.2.2.2.2.2 ?_⟩
  have hpos := ulp_pos Format.binary32 (numerical32 (Portable.sigmoid value) : ℝ)
  calc
    (1 / 2 + (2 : ℝ) ^ (-15 : Int)) *
        ulp Format.binary32 (numerical32 (Portable.sigmoid value) : ℝ) ≤
        1 * ulp Format.binary32 (numerical32 (Portable.sigmoid value) : ℝ) :=
      mul_le_mul_of_nonneg_right (by norm_num) (le_of_lt hpos)
    _ = ulp Format.binary32 (numerical32 (Portable.sigmoid value) : ℝ) := one_mul _

private def expm1HexCoeffs : List Binary64 :=
  [⟨0x3e927e4fb7789f5c⟩, ⟨0x3ec71de3a556c734⟩, ⟨0x3efa01a01a01a01a⟩,
   ⟨0x3f2a01a01a01a01a⟩, ⟨0x3f56c16c16c16c17⟩, ⟨0x3f81111111111111⟩,
   ⟨0x3fa5555555555555⟩, ⟨0x3fc5555555555555⟩, ⟨0x3fe0000000000000⟩,
   ⟨0x3ff0000000000000⟩]

private theorem expm1Series_eq (arg : Binary64) :
    Portable.expm1Series arg = Binary64.hornerFrom arg ⟨0⟩ expm1HexCoeffs := rfl

private noncomputable def expm1ExactCoeffs : List ℝ :=
  [1 / 3628800, 1 / 362880, 1 / 40320, 1 / 5040, 1 / 720, 1 / 120, 1 / 24, 1 / 6, 1 / 2, 1]

private theorem evalHorner_expm1_mul (r : ℝ) :
    r * evalHorner r 0 expm1ExactCoeffs =
      (∑ m ∈ Finset.range 11, r ^ m / (m.factorial : ℝ)) - 1 := by
  simp only [evalHorner, expm1ExactCoeffs, List.foldl_cons, List.foldl_nil,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  norm_num
  ring

private theorem expm1_hex_forall₂ :
    List.Forall₂
      (fun (c : Binary64) (r : ℝ) =>
        c.Finite ∧ |(numerical64 c : ℝ)| ≤ 1 ∧ |(numerical64 c : ℝ) - r| ≤ (2 : ℝ) ^ (-53 : Int))
      expm1HexCoeffs expm1ExactCoeffs := by
  unfold expm1HexCoeffs expm1ExactCoeffs
  refine List.Forall₂.cons ⟨by decide, ?_, ?_⟩
    (List.Forall₂.cons ⟨by decide, ?_, ?_⟩
    (List.Forall₂.cons ⟨by decide, ?_, ?_⟩
    (List.Forall₂.cons ⟨by decide, ?_, ?_⟩
    (List.Forall₂.cons ⟨by decide, ?_, ?_⟩
    (List.Forall₂.cons ⟨by decide, ?_, ?_⟩
    (List.Forall₂.cons ⟨by decide, ?_, ?_⟩
    (List.Forall₂.cons ⟨by decide, ?_, ?_⟩
    (List.Forall₂.cons ⟨by decide, ?_, ?_⟩
    (List.Forall₂.cons ⟨by decide, ?_, ?_⟩ List.Forall₂.nil)))))))))
  · have hv : numerical64 ⟨0x3e927e4fb7789f5c⟩ = 5205430426443612 * (2 : ℚ) ^ (-74 : Int) := by
      change (1 : ℚ) * 5205430426443612 * (2 : ℚ) ^ (-74 : Int) = _; ring
    rw [hv]; push_cast; norm_num
  · have hv : numerical64 ⟨0x3e927e4fb7789f5c⟩ = 5205430426443612 * (2 : ℚ) ^ (-74 : Int) := by
      change (1 : ℚ) * 5205430426443612 * (2 : ℚ) ^ (-74 : Int) = _; ring
    rw [hv]; push_cast; norm_num
  · have hv : numerical64 ⟨0x3ec71de3a556c734⟩ = 6506788033054516 * (2 : ℚ) ^ (-71 : Int) := by
      change (1 : ℚ) * 6506788033054516 * (2 : ℚ) ^ (-71 : Int) = _; ring
    rw [hv]; push_cast; norm_num
  · have hv : numerical64 ⟨0x3ec71de3a556c734⟩ = 6506788033054516 * (2 : ℚ) ^ (-71 : Int) := by
      change (1 : ℚ) * 6506788033054516 * (2 : ℚ) ^ (-71 : Int) = _; ring
    rw [hv]; push_cast; norm_num
  · have hv : numerical64 ⟨0x3efa01a01a01a01a⟩ = 7320136537186330 * (2 : ℚ) ^ (-68 : Int) := by
      change (1 : ℚ) * 7320136537186330 * (2 : ℚ) ^ (-68 : Int) = _; ring
    rw [hv]; push_cast; norm_num
  · have hv : numerical64 ⟨0x3efa01a01a01a01a⟩ = 7320136537186330 * (2 : ℚ) ^ (-68 : Int) := by
      change (1 : ℚ) * 7320136537186330 * (2 : ℚ) ^ (-68 : Int) = _; ring
    rw [hv]; push_cast; norm_num
  · have hv : numerical64 ⟨0x3f2a01a01a01a01a⟩ = 7320136537186330 * (2 : ℚ) ^ (-65 : Int) := by
      change (1 : ℚ) * 7320136537186330 * (2 : ℚ) ^ (-65 : Int) = _; ring
    rw [hv]; push_cast; norm_num
  · have hv : numerical64 ⟨0x3f2a01a01a01a01a⟩ = 7320136537186330 * (2 : ℚ) ^ (-65 : Int) := by
      change (1 : ℚ) * 7320136537186330 * (2 : ℚ) ^ (-65 : Int) = _; ring
    rw [hv]; push_cast; norm_num
  · have hv : numerical64 ⟨0x3f56c16c16c16c17⟩ = 6405119470038039 * (2 : ℚ) ^ (-62 : Int) := by
      change (1 : ℚ) * 6405119470038039 * (2 : ℚ) ^ (-62 : Int) = _; ring
    rw [hv]; push_cast; norm_num
  · have hv : numerical64 ⟨0x3f56c16c16c16c17⟩ = 6405119470038039 * (2 : ℚ) ^ (-62 : Int) := by
      change (1 : ℚ) * 6405119470038039 * (2 : ℚ) ^ (-62 : Int) = _; ring
    rw [hv]; push_cast; norm_num
  · have hv : numerical64 ⟨0x3f81111111111111⟩ = 4803839602528529 * (2 : ℚ) ^ (-59 : Int) := by
      change (1 : ℚ) * 4803839602528529 * (2 : ℚ) ^ (-59 : Int) = _; ring
    rw [hv]; push_cast; norm_num
  · have hv : numerical64 ⟨0x3f81111111111111⟩ = 4803839602528529 * (2 : ℚ) ^ (-59 : Int) := by
      change (1 : ℚ) * 4803839602528529 * (2 : ℚ) ^ (-59 : Int) = _; ring
    rw [hv]; push_cast; norm_num
  · have hv : numerical64 ⟨0x3fa5555555555555⟩ = 6004799503160661 * (2 : ℚ) ^ (-57 : Int) := by
      change (1 : ℚ) * 6004799503160661 * (2 : ℚ) ^ (-57 : Int) = _; ring
    rw [hv]; push_cast; norm_num
  · have hv : numerical64 ⟨0x3fa5555555555555⟩ = 6004799503160661 * (2 : ℚ) ^ (-57 : Int) := by
      change (1 : ℚ) * 6004799503160661 * (2 : ℚ) ^ (-57 : Int) = _; ring
    rw [hv]; push_cast; norm_num
  · have hv : numerical64 ⟨0x3fc5555555555555⟩ = 6004799503160661 * (2 : ℚ) ^ (-55 : Int) := by
      change (1 : ℚ) * 6004799503160661 * (2 : ℚ) ^ (-55 : Int) = _; ring
    rw [hv]; push_cast; norm_num
  · have hv : numerical64 ⟨0x3fc5555555555555⟩ = 6004799503160661 * (2 : ℚ) ^ (-55 : Int) := by
      change (1 : ℚ) * 6004799503160661 * (2 : ℚ) ^ (-55 : Int) = _; ring
    rw [hv]; push_cast; norm_num
  · rw [half64_val]; push_cast; norm_num
  · rw [half64_val]; push_cast; norm_num
  · rw [one64_val]; push_cast; norm_num
  · rw [one64_val]; push_cast; norm_num

private theorem expm1Series_error (rWord : Binary64) (hrFin : rWord.Finite)
    (hrPos : 0 < (numerical64 rWord : ℝ)) (hrLe : (numerical64 rWord : ℝ) ≤ 1 / 4) :
    (Portable.expm1Series rWord).Finite ∧
      |(numerical64 rWord : ℝ) * (numerical64 (Portable.expm1Series rWord) : ℝ) -
        (Real.exp (numerical64 rWord : ℝ) - 1)| ≤
        (2 : ℝ) ^ (-44 : Int) * (Real.exp (numerical64 rWord : ℝ) - 1) := by
  set r : ℝ := (numerical64 rWord : ℝ)
  have hrAbs : |r| ≤ 1 / 4 := by rw [abs_of_pos hrPos]; exact hrLe
  have hhorner := hornerFrom_error rWord r expm1HexCoeffs expm1ExactCoeffs
    (1 / 4) (3 / 2) 1 0 ((2 : ℝ) ^ (-53 : Int)) (-1) 1
    hrFin (by norm_num) (by norm_num) (by positivity) hrAbs hrAbs
    (by simp [r]) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) expm1_hex_forall₂
  rw [← expm1Series_eq] at hhorner
  have hhorner_num : |(numerical64 (Portable.expm1Series rWord) : ℝ) -
      evalHorner r 0 expm1ExactCoeffs| ≤ (2 : ℝ) ^ (-50 : Int) :=
    le_trans hhorner.2.2 (by norm_num)
  have htrunc := Real.exp_bound (le_trans hrAbs (by norm_num : (1 / 4 : ℝ) ≤ 1))
    (by decide : 0 < 11)
  have hr11 : |r| ^ 11 = r * r ^ 10 := by
    rw [abs_of_pos hrPos, show (11 : Nat) = 1 + 10 by omega, pow_add, pow_one]
  have hr10 : r ^ 10 ≤ (1 / 4 : ℝ) ^ 10 := pow_le_pow_left₀ (le_of_lt hrPos) hrLe 10
  have htrunc_r : |Real.exp r - 1 - r * evalHorner r 0 expm1ExactCoeffs| ≤
      (2 : ℝ) ^ (-45 : Int) * r := by
    rw [evalHorner_expm1_mul r, show Real.exp r - 1 - ((∑ m ∈ Finset.range 11,
      r ^ m / (m.factorial : ℝ)) - 1) = Real.exp r - ∑ m ∈ Finset.range 11,
      r ^ m / (m.factorial : ℝ) by ring]
    refine le_trans htrunc ?_
    rw [hr11]
    have hfac : ((Nat.succ 11 : ℕ) : ℝ) / (((Nat.factorial 11 : ℕ) : ℝ) * ((11 : ℕ) : ℝ)) =
        12 / (39916800 * 11) := by
      have h11 : Nat.factorial 11 = 39916800 := by decide
      rw [h11]; norm_num
    rw [hfac, mul_assoc]
    have hprod : r ^ 10 * (12 / (39916800 * 11)) ≤ (2 : ℝ) ^ (-45 : Int) := by
      calc
        r ^ 10 * (12 / (39916800 * 11)) ≤ (1 / 4 : ℝ) ^ 10 * (12 / (39916800 * 11)) :=
          mul_le_mul_of_nonneg_right hr10 (by norm_num)
        _ ≤ (2 : ℝ) ^ (-45 : Int) := by norm_num
    calc
      r * (r ^ 10 * (12 / (39916800 * 11))) ≤ r * (2 : ℝ) ^ (-45 : Int) :=
        mul_le_mul_of_nonneg_left hprod (le_of_lt hrPos)
      _ = (2 : ℝ) ^ (-45 : Int) * r := mul_comm _ _
  have hge_r : r ≤ Real.exp r - 1 := by linarith [Real.add_one_le_exp r]
  refine ⟨hhorner.1, ?_⟩
  have hdecomp : r * (numerical64 (Portable.expm1Series rWord) : ℝ) - (Real.exp r - 1) =
      r * ((numerical64 (Portable.expm1Series rWord) : ℝ) - evalHorner r 0 expm1ExactCoeffs) -
      (Real.exp r - 1 - r * evalHorner r 0 expm1ExactCoeffs) := by ring
  have htri := abs_add_le
    (r * ((numerical64 (Portable.expm1Series rWord) : ℝ) - evalHorner r 0 expm1ExactCoeffs))
    (-(Real.exp r - 1 - r * evalHorner r 0 expm1ExactCoeffs))
  rw [← sub_eq_add_neg, abs_neg, abs_mul, abs_of_pos hrPos] at htri
  rw [hdecomp]
  have h1 : r * |(numerical64 (Portable.expm1Series rWord) : ℝ) - evalHorner r 0 expm1ExactCoeffs| ≤
      (2 : ℝ) ^ (-50 : Int) * r := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hhorner_num (le_of_lt hrPos)
  have hnum : (2 : ℝ) ^ (-50 : Int) + (2 : ℝ) ^ (-45 : Int) ≤ (2 : ℝ) ^ (-44 : Int) := by norm_num
  have htot : (2 : ℝ) ^ (-50 : Int) * r + (2 : ℝ) ^ (-45 : Int) * r ≤
      (2 : ℝ) ^ (-44 : Int) * (Real.exp r - 1) := by
    calc
      _ = ((2 : ℝ) ^ (-50 : Int) + (2 : ℝ) ^ (-45 : Int)) * r := by ring
      _ ≤ (2 : ℝ) ^ (-44 : Int) * r := mul_le_mul_of_nonneg_right hnum (le_of_lt hrPos)
      _ ≤ (2 : ℝ) ^ (-44 : Int) * (Real.exp r - 1) :=
        mul_le_mul_of_nonneg_left hge_r (by positivity)
  linarith

private theorem binary32_mul_two_exact_normal (a : Binary32) (haFin : a.Finite)
    (haLo : 1 / 8 ≤ numerical32 a) (haHi : numerical32 a < 10) :
    ((Binary32.mk 0x40000000).mul a).Finite ∧
      numerical32 ((Binary32.mk 0x40000000).mul a) = 2 * numerical32 a := by
  have haPos : 0 < numerical32 a := by linarith
  have hdecomp := PortableLnError.widen_pos_decomp a haFin haPos
  dsimp only at hdecomp
  obtain ⟨he_lo, he_hi, q₀, hq_lo, hq_hi, hmant0_val, hval_eq⟩ := hdecomp
  set k₀ : Int := ((((Conversion.widen a).bits >>> 52 &&& 0x7ff : UInt64).toNat : Int) - 1023)
  have ha_dyad : numerical32 a = (q₀ : ℚ) * (2 : ℚ) ^ (k₀ - 23) := by
    rw [hval_eq, hmant0_val, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    congr 2
    omega
  have hk_ge : -3 ≤ k₀ := by
    by_contra hlt
    have hk_le : k₀ ≤ -4 := by omega
    have hq_lt : (q₀ : ℚ) < (2 : ℚ) ^ (24 : Nat) := by exact_mod_cast hq_hi
    have h1 : numerical32 a < 1 / 8 := by
      rw [ha_dyad]
      have hpow : (2 : ℚ) ^ (k₀ - 23) ≤ (2 : ℚ) ^ (-27 : Int) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      calc
        (q₀ : ℚ) * (2 : ℚ) ^ (k₀ - 23) < (2 : ℚ) ^ (24 : Nat) * (2 : ℚ) ^ (k₀ - 23) :=
          mul_lt_mul_of_pos_right hq_lt (zpow_pos (by norm_num) _)
        _ ≤ (2 : ℚ) ^ (24 : Nat) * (2 : ℚ) ^ (-27 : Int) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = 1 / 8 := by norm_num
    linarith
  have hln := (canonical32 ⟨0x40000000⟩ two32_val.1).2.1
  have hrn := (canonical32 a haFin).2.1
  have hbound : |numerical32 ⟨0x40000000⟩ * numerical32 a| ≤ (2 : ℚ) ^ (5 : Int) := by
    rw [two32_val.2, abs_of_pos (by linarith)]
    norm_num
    linarith
  have hloc := model_mul_dyadic_local Format.binary32
    (decoded32 ⟨0x40000000⟩) (decoded32 a) hln hrn 5
    (by simpa only [numerical32] using hbound)
  have hfits : ModelFits Format.binary32
      (UnpackedFloat.mul Format.binary32 (decoded32 ⟨0x40000000⟩) (decoded32 a)) := by
    apply model_fits_of_value_bound Format.binary32 _ (model_normalized_finite _ _ hloc.1)
      6 (by decide)
    have htri := abs_add_le
      (unpackedValue (UnpackedFloat.mul Format.binary32 (decoded32 ⟨0x40000000⟩) (decoded32 a)) -
        numerical32 ⟨0x40000000⟩ * numerical32 a)
      (numerical32 ⟨0x40000000⟩ * numerical32 a)
    rw [sub_add_cancel] at htri
    have herr : |unpackedValue (UnpackedFloat.mul Format.binary32
        (decoded32 ⟨0x40000000⟩) (decoded32 a)) -
        numerical32 ⟨0x40000000⟩ * numerical32 a| ≤ 1 := by
      apply le_trans hloc.2
      norm_num [Format.mantissaBits, Format.minExponent]
    have hpow5 : (2 : ℚ) ^ (5 : Int) = 32 := by norm_num
    have hpow6 : (2 : ℚ) ^ (6 : Int) = 64 := by norm_num
    rw [hpow5] at hbound
    rw [hpow6]
    linarith
  have hdec : decoded32 ((Binary32.mk 0x40000000).mul a) =
      UnpackedFloat.mul Format.binary32 (decoded32 ⟨0x40000000⟩) (decoded32 a) := by
    change unpack Format.binary32 (pack Format.binary32
      (UnpackedFloat.mul Format.binary32 (Float32.Model.ofBits (0x40000000 : UInt32)).unpack
        (Float32.Model.ofBits a.bits).unpack)) = _
    rw [model_ofBits32_decoded ⟨0x40000000⟩ two32_val.1, model_ofBits32_decoded a haFin]
    exact model_unpack_pack_normalized _ _ hloc.1 hfits
  have hmulFin : ((Binary32.mk 0x40000000).mul a).Finite := by
    apply (model_decoded32_finite _).mp
    rw [hdec]
    exact model_normalized_finite _ _ hloc.1
  refine ⟨hmulFin, ?_⟩
  have hround := binary32_mul_roundNearestEven ⟨0x40000000⟩ a two32_val.1 haFin hmulFin
  rw [two32_val.2, ha_dyad] at hround
  have hdyad : ((2 : ℚ) : ℝ) * (((q₀ : ℚ) * (2 : ℚ) ^ (k₀ - 23) : ℚ) : ℝ) =
      (((q₀ : Int) : ℝ)) * (2 : ℝ) ^ (k₀ - 22) := by
    push_cast
    rw [mul_left_comm, mul_comm (2 : ℝ), ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 2
    omega
  rw [hdyad, roundNearestEven_dyadic_exact Format.binary32 (q₀ : Int) (k₀ - 22)
    (by change q₀ < 2 ^ 24; omega) (by change -149 ≤ k₀ - 22; omega), ← hdyad, ← ha_dyad] at hround
  exact (Rat.cast_inj (α := ℝ)).mp (by push_cast; exact hround)

private theorem tanhMagnitude_error (a : Binary32) (haFin : a.Finite)
    (haPos : 0 < numerical32 a) :
    (Portable.tanhMagnitude a).Finite ∧
      0 ≤ numerical32 (Portable.tanhMagnitude a) ∧
      numerical32 (Portable.tanhMagnitude a) ≤ 1 ∧
      |(numerical32 (Portable.tanhMagnitude a) : ℝ) - realTanh (numerical32 a : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-14 : Int)) *
          ulp Format.binary32 (realTanh (numerical32 a : ℝ)) ∧
      ulp Format.binary32 (realTanh (numerical32 a : ℝ)) ≤
        ulp Format.binary32 (numerical32 (Portable.tanhMagnitude a) : ℝ) ∧
      |(numerical32 (Portable.tanhMagnitude a) : ℝ) - realTanh (numerical32 a : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-14 : Int)) *
          ulp Format.binary32 (numerical32 (Portable.tanhMagnitude a) : ℝ) := by
  set x : ℝ := (numerical32 a : ℝ)
  have hxPos : 0 < x := Rat.cast_pos.mpr haPos
  have htPos : 0 < realTanh x := by
    have h0 : realTanh 0 = 0 := by unfold realTanh; simp
    rw [← h0]
    exact realTanh_strictMono hxPos
  have htLt1 : realTanh x < 1 := (realTanh_bounds x).2
  unfold Portable.tanhMagnitude
  by_cases hge10 : (!a.less ⟨0x41200000⟩) = true
  · rw [ite_eq_left hge10]
    have hx_ge10_q : 10 ≤ numerical32 a := by
      have hf : a.less ⟨0x41200000⟩ = false := by
        revert hge10; cases a.less ⟨0x41200000⟩ <;> simp
      rw [numerical32_less a ⟨0x41200000⟩ haFin ten32_val.1,
        ten32_val.2, decide_eq_false_iff_not] at hf
      linarith
    have hx_ge10 : (10 : ℝ) ≤ x := by simpa [x] using (Rat.cast_le (K := ℝ)).mpr hx_ge10_q
    have hexp_lt : Real.exp (-(2 * x)) < (2 : ℝ) ^ (-28 : Int) := by
      have hlog2 := log2_bounds.2
      have harg : -(2 * x) < ((-28 : Int) : ℝ) * Real.log 2 := by push_cast; linarith
      calc
        Real.exp (-(2 * x)) < Real.exp (((-28 : Int) : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr harg
        _ = (2 : ℝ) ^ (-28 : Int) := exp_zpow_log2 (-28)
    have hdiff_lt : 1 - realTanh x < (2 : ℝ) ^ (-27 : Int) := by
      rw [realTanh_eq_neg_exp]
      have hden : (1 : ℝ) < 1 + Real.exp (-(2 * x)) := by linarith [Real.exp_pos (-(2 * x))]
      have hsub : 1 - (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))) =
          2 * Real.exp (-(2 * x)) / (1 + Real.exp (-(2 * x))) := by
        field_simp
        ring
      rw [hsub]
      calc
        2 * Real.exp (-(2 * x)) / (1 + Real.exp (-(2 * x))) < 2 * Real.exp (-(2 * x)) / 1 :=
          div_lt_div_of_pos_left (by linarith [Real.exp_pos (-(2 * x))]) zero_lt_one hden
        _ = 2 * Real.exp (-(2 * x)) := div_one _
        _ < 2 * (2 : ℝ) ^ (-28 : Int) := by linarith
        _ = (2 : ℝ) ^ (-27 : Int) := by norm_num
    have ht_ge_half : (2 : ℝ) ^ (-1 : Int) ≤ realTanh x := by
      have hnum : (2 : ℝ) ^ (-1 : Int) ≤ 1 - (2 : ℝ) ^ (-27 : Int) := by norm_num
      linarith
    have hbin : binade (realTanh x) = -1 := by
      apply binade_eq_of_bounds _ (-1)
      · rw [abs_of_pos htPos]; exact ht_ge_half
      · rw [abs_of_pos htPos, show (-1 : Int) + 1 = 0 by omega, zpow_zero]; exact htLt1
    have hulp_t : ulp Format.binary32 (realTanh x) = (2 : ℝ) ^ (-24 : Int) := by
      simp only [ulp, cexp, ne_of_gt htPos, ↓reduceIte, hbin, Format.targetExponent,
        Format.mantissaBits, Format.minExponent]
      rfl
    have hulp_le : ulp Format.binary32 (realTanh x) ≤ ulp Format.binary32 (1 : ℝ) := by
      rw [hulp_t, ulp32_one]
      exact zpow_le_zpow_right₀ (by norm_num) (by decide)
    have herr_t : |1 - realTanh x| ≤
        (1 / 2 + (2 : ℝ) ^ (-14 : Int)) * ulp Format.binary32 (realTanh x) := by
      rw [abs_of_pos (by linarith), hulp_t]
      have hnum : (2 : ℝ) ^ (-27 : Int) ≤
          (1 / 2 + (2 : ℝ) ^ (-14 : Int)) * (2 : ℝ) ^ (-24 : Int) := by norm_num
      exact le_trans (le_of_lt hdiff_lt) hnum
    refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
    · rw [one32_val]; norm_num
    · rw [one32_val]
    · rw [one32_val, Rat.cast_one]; exact herr_t
    · rw [one32_val, Rat.cast_one]; exact hulp_le
    · rw [one32_val, Rat.cast_one]
      exact le_trans herr_t (mul_le_mul_of_nonneg_left hulp_le (by positivity))
  · rw [ite_eq_right hge10]
    have hx_lt10_q : numerical32 a < 10 := by
      have ht : a.less ⟨0x41200000⟩ = true := by
        revert hge10; cases a.less ⟨0x41200000⟩ <;> simp
      rw [numerical32_less a ⟨0x41200000⟩ haFin ten32_val.1, ten32_val.2, decide_eq_true_eq] at ht
      exact ht
    by_cases hlt8 : a.less ⟨0x3e000000⟩ = true
    · rw [ite_eq_left hlt8]
      have hx_lt8_q : numerical32 a < 1 / 8 := by
        rw [numerical32_less a ⟨0x3e000000⟩ haFin eighth32_val.1, eighth32_val.2,
          decide_eq_true_eq] at hlt8
        exact hlt8
      have hx_lt8 : x < 1 / 8 := by simpa [x] using (Rat.cast_lt (K := ℝ)).mpr hx_lt8_q
      have hdecomp := PortableLnError.widen_pos_decomp a haFin haPos
      dsimp only at hdecomp
      obtain ⟨he_lo, he_hi, q₀, hq_lo, hq_hi, hmant0_val, hval_eq⟩ := hdecomp
      set k₀ : Int := ((((Conversion.widen a).bits >>> 52 &&& 0x7ff : UInt64).toNat : Int) - 1023)
      have ha_dyad : numerical32 a = (q₀ : ℚ) * (2 : ℚ) ^ (k₀ - 23) := by
        rw [hval_eq, hmant0_val, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
        congr 2; omega
      have hwideFin : (Conversion.widen a).Finite := Conversion.widen_finite a haFin
      have hwideVal : numerical64 (Conversion.widen a) = numerical32 a :=
        numerical_widen_exact a haFin
      set rWord := (Conversion.widen a).mul ⟨0x4000000000000000⟩
      have hrBound_q : |numerical64 (Conversion.widen a) *
          numerical64 (⟨0x4000000000000000⟩ : Binary64)| ≤ 65536 := by
        rw [hwideVal, two64_val, abs_of_pos (by linarith)]
        linarith
      have hrFin : rWord.Finite :=
        (binary64_mul_finite_error (Conversion.widen a) ⟨0x4000000000000000⟩
          hwideFin two64_fin hrBound_q).1
      have hrVal : (numerical64 rWord : ℝ) = 2 * x := by
        have hround := binary64_mul_roundNearestEven (Conversion.widen a) ⟨0x4000000000000000⟩
          hwideFin two64_fin hrFin
        rw [hwideVal, two64_val, ha_dyad] at hround
        have hdyad : (((q₀ : ℚ) * (2 : ℚ) ^ (k₀ - 23) : ℚ) : ℝ) * ((2 : ℚ) : ℝ) =
            (((q₀ : Int) : ℝ)) * (2 : ℝ) ^ (k₀ - 22) := by
          push_cast
          rw [mul_assoc, ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 2; omega
        rw [hdyad, roundNearestEven_dyadic_exact Format.binary64 (q₀ : Int) (k₀ - 22)
          (by change q₀ < 2 ^ 53; omega) (by change -1074 ≤ k₀ - 22; omega), ← hdyad, ← ha_dyad]
          at hround
        rw [hround]; push_cast; ring
      have hx_ge_min : (2 : ℝ) ^ (-149 : Int) ≤ x := by
        have h1 : (2 : ℚ) ^ (-149 : Int) ≤ numerical32 a := by
          rw [ha_dyad]
          have hq1 : (2 : ℚ) ^ (23 : Nat) ≤ (q₀ : ℚ) := by exact_mod_cast hq_lo
          have hpow : (2 : ℚ) ^ (-172 : Int) ≤ (2 : ℚ) ^ (k₀ - 23) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
          calc
            (2 : ℚ) ^ (-149 : Int) = (2 : ℚ) ^ (23 : Nat) * (2 : ℚ) ^ (-172 : Int) := by
              rw [← zpow_natCast (2 : ℚ) 23, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; rfl
            _ ≤ _ := mul_le_mul hq1 hpow (by positivity) (by positivity)
        simpa [x] using (Rat.cast_le (K := ℝ)).mpr h1
      have hser := expm1Series_error rWord hrFin (by rw [hrVal]; linarith)
        (by rw [hrVal]; linarith)
      rw [hrVal] at hser
      set sWord := Portable.expm1Series rWord
      set U : ℝ := Real.exp (2 * x) - 1
      have hU_ge : 2 * x ≤ U := by dsimp [U]; linarith [Real.add_one_le_exp (2 * x)]
      have hU_pos : 0 < U := by linarith
      have hU_ub : U ≤ 3 / 10 := by
        dsimp [U]
        have h1 := Real.exp_bound (show |(2 * x)| ≤ 1 by rw [abs_of_pos (by linarith)]; linarith)
          (by decide : 0 < 3)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h1
        have h2 := (abs_le.mp h1).2
        rw [abs_of_pos (by linarith)] at h2
        have hx2 : (2 * x) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        have hx3 : (2 * x) ^ 3 ≤ (1 / 4 : ℝ) ^ 3 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 3
        norm_num at h2
        linarith
      have hprod_ge : (2 : ℝ) ^ (-150 : Int) ≤ 2 * x * (numerical64 sWord : ℝ) := by
        have h1 := (abs_le.mp hser.2).1
        have h2 : (1 - (2 : ℝ) ^ (-44 : Int)) * U ≤ 2 * x * (numerical64 sWord : ℝ) := by
          linarith only [h1]
        have h2x_ge : 2 * (2 : ℝ) ^ (-149 : Int) ≤ U := by linarith only [hx_ge_min, hU_ge]
        calc
          (2 : ℝ) ^ (-150 : Int) ≤ (2 : ℝ) ^ (-149 : Int) :=
            zpow_le_zpow_right₀ (by norm_num) (by decide)
          _ = (1 / 2) * (2 * (2 : ℝ) ^ (-149 : Int)) := by ring
          _ ≤ (1 - (2 : ℝ) ^ (-44 : Int)) * U :=
            mul_le_mul (by norm_num) h2x_ge (by positivity) (by norm_num)
          _ ≤ 2 * x * (numerical64 sWord : ℝ) := h2
      have hprod_ub : 2 * x * (numerical64 sWord : ℝ) ≤ 1 / 2 := by
        have h1 := (abs_le.mp hser.2).2
        have h2 : 2 * x * (numerical64 sWord : ℝ) ≤ (1 + (2 : ℝ) ^ (-44 : Int)) * U := by
          linarith only [h1]
        calc
          2 * x * (numerical64 sWord : ℝ) ≤ (1 + (2 : ℝ) ^ (-44 : Int)) * U := h2
          _ ≤ (1 + (2 : ℝ) ^ (-44 : Int)) * (3 / 10) :=
            mul_le_mul_of_nonneg_left hU_ub (by positivity)
          _ ≤ 1 / 2 := by norm_num
      set uWord := rWord.mul sWord
      have huBound_q : |numerical64 rWord * numerical64 sWord| ≤ 65536 := by
        exact (Rat.cast_le (K := ℝ)).mp (by
          push_cast
          rw [hrVal, abs_of_pos
            (by linarith only [hprod_ge, zpow_pos (by norm_num : (0 : ℝ) < 2) (-150 : Int)])]
          exact le_trans hprod_ub (by norm_num))
      have huFin : uWord.Finite :=
        (binary64_mul_finite_error rWord sWord hrFin hser.1 huBound_q).1
      have huRound := binary64_mul_roundNearestEven rWord sWord hrFin hser.1 huFin
      rw [hrVal] at huRound
      have huMulErr : |(numerical64 uWord : ℝ) - 2 * x * (numerical64 sWord : ℝ)| ≤
          (2 : ℝ) ^ (-53 : Int) * (2 * x * (numerical64 sWord : ℝ)) := by
        rw [huRound]
        have hge_min : (2 : ℝ) ^ (-1022 : Int) ≤ |2 * x * (numerical64 sWord : ℝ)| := by
          rw [abs_of_pos (lt_of_lt_of_le (zpow_pos (by norm_num) (-150 : Int)) hprod_ge)]
          exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by decide)) hprod_ge
        have hrel := roundAt64_rel _ hge_min
        rw [abs_of_pos (lt_of_lt_of_le (zpow_pos (by norm_num) (-150 : Int)) hprod_ge)] at hrel
        exact hrel
      set u : ℝ := (numerical64 uWord : ℝ)
      have huErr : |u - U| ≤ (2 : ℝ) ^ (-43 : Int) * U := by
        have hdecomp : u - U =
            (u - 2 * x * (numerical64 sWord : ℝ)) + (2 * x * (numerical64 sWord : ℝ) - U) := by ring
        have ht := abs_add_le (u - 2 * x * (numerical64 sWord : ℝ))
          (2 * x * (numerical64 sWord : ℝ) - U)
        rw [← hdecomp] at ht
        have hprod_le_U : 2 * x * (numerical64 sWord : ℝ) ≤ (1 + (2 : ℝ) ^ (-44 : Int)) * U := by
          linarith only [(abs_le.mp hser.2).2]
        have hu1 : |u - 2 * x * (numerical64 sWord : ℝ)| ≤
            ((2 : ℝ) ^ (-53 : Int) * (1 + (2 : ℝ) ^ (-44 : Int))) * U := by
          calc
            |u - 2 * x * (numerical64 sWord : ℝ)| ≤
                (2 : ℝ) ^ (-53 : Int) * (2 * x * (numerical64 sWord : ℝ)) := huMulErr
            _ ≤ (2 : ℝ) ^ (-53 : Int) * ((1 + (2 : ℝ) ^ (-44 : Int)) * U) :=
              mul_le_mul_of_nonneg_left hprod_le_U (by positivity)
            _ = ((2 : ℝ) ^ (-53 : Int) * (1 + (2 : ℝ) ^ (-44 : Int))) * U := by ring
        have hsum := le_trans ht (add_le_add hu1 hser.2)
        have hcomb : ((2 : ℝ) ^ (-53 : Int) * (1 + (2 : ℝ) ^ (-44 : Int))) * U +
            (2 : ℝ) ^ (-44 : Int) * U =
            ((2 : ℝ) ^ (-53 : Int) * (1 + (2 : ℝ) ^ (-44 : Int)) + (2 : ℝ) ^ (-44 : Int)) * U := by
          ring
        rw [hcomb] at hsum
        exact le_trans hsum (mul_le_mul_of_nonneg_right (by norm_num) (le_of_lt hU_pos))
      have huGe : (2 : ℝ) ^ (-151 : Int) ≤ u := by
        have h1 := (abs_le.mp huMulErr).1
        have h2 : (1 - (2 : ℝ) ^ (-53 : Int)) * (2 * x * (numerical64 sWord : ℝ)) ≤ u := by
          linarith only [h1]
        calc
          (2 : ℝ) ^ (-151 : Int) = (1 / 2) * (2 : ℝ) ^ (-150 : Int) := by
            rw [show (-151 : Int) = (-1 : Int) + (-150 : Int) by omega,
              zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          _ ≤ (1 - (2 : ℝ) ^ (-53 : Int)) * (2 * x * (numerical64 sWord : ℝ)) :=
            mul_le_mul (by norm_num) hprod_ge (by positivity) (by norm_num)
          _ ≤ u := h2
      have huUb : u ≤ 1 := by
        have h1 := (abs_le.mp huErr).2
        have h2 : u ≤ (1 + (2 : ℝ) ^ (-43 : Int)) * U := by linarith only [h1]
        calc
          u ≤ (1 + (2 : ℝ) ^ (-43 : Int)) * U := h2
          _ ≤ (1 + (2 : ℝ) ^ (-43 : Int)) * (3 / 10) :=
            mul_le_mul_of_nonneg_left hU_ub (by positivity)
          _ ≤ 1 := by norm_num
      have hu_gt0 : 0 < u := lt_of_lt_of_le (zpow_pos (by norm_num) (-151 : Int)) huGe
      set denWord := (Binary64.mk 0x4000000000000000).add uWord
      have haddBound_r : |(2 : ℝ) + u| ≤ 4 := by
        rw [abs_of_pos (by linarith only [hu_gt0])]
        linarith only [huUb]
      have haddBound_q : |numerical64 (⟨0x4000000000000000⟩ : Binary64) + numerical64 uWord| ≤
          65536 := by
        rw [two64_val]
        exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact le_trans haddBound_r (by norm_num))
      have hdenFin : denWord.Finite :=
        (binary64_add_finite_error ⟨0x4000000000000000⟩ uWord two64_fin huFin haddBound_q).1
      have hdenRound := binary64_add_roundNearestEven ⟨0x4000000000000000⟩ uWord
        two64_fin huFin hdenFin
      rw [two64_val] at hdenRound
      push_cast at hdenRound
      change (numerical64 denWord : ℝ) = roundNearestEven Format.binary64 (2 + u) at hdenRound
      have hdenErr : |(numerical64 denWord : ℝ) - (2 + u)| ≤ (2 : ℝ) ^ (-53 : Int) * (2 + u) := by
        rw [hdenRound]
        have hpos2u : 0 < 2 + u := by linarith only [hu_gt0]
        have hge_min : (2 : ℝ) ^ (-1022 : Int) ≤ |2 + u| := by
          rw [abs_of_pos hpos2u]
          have h1 : (2 : ℝ) ^ (-1022 : Int) ≤ 2 := by
            have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : (-1022 : Int) ≤ 1)
            simpa using this
          linarith only [h1, hu_gt0]
        have hrel := roundAt64_rel (2 + u) hge_min
        rw [abs_of_pos hpos2u] at hrel
        exact hrel
      have hdenLo : (2 : ℝ) ≤ (numerical64 denWord : ℝ) := by
        rw [hdenRound]
        have h2 : roundNearestEven Format.binary64 (2 : ℝ) = 2 := by
          simpa using roundNearestEven_zpow Format.binary64 1 (by decide)
        calc
          (2 : ℝ) = roundNearestEven Format.binary64 (2 : ℝ) := h2.symm
          _ ≤ roundNearestEven Format.binary64 (2 + u) :=
            roundNearestEven_mono Format.binary64 (by linarith only [hu_gt0])
      have hdenHi : (numerical64 denWord : ℝ) ≤ 4 := by
        have h1 := (abs_le.mp hdenErr).2
        have h2 : (numerical64 denWord : ℝ) ≤ (1 + (2 : ℝ) ^ (-53 : Int)) * (2 + u) := by
          linarith only [h1]
        calc
          (numerical64 denWord : ℝ) ≤ (1 + (2 : ℝ) ^ (-53 : Int)) * (2 + u) := h2
          _ ≤ (1 + (2 : ℝ) ^ (-53 : Int)) * 3 :=
            mul_le_mul_of_nonneg_left (by linarith only [huUb]) (by positivity)
          _ ≤ 4 := by norm_num
      have huNorm : (2 : ℝ) ^ (-200 : Int) ≤ u :=
        le_trans (zpow_le_zpow_right₀ (by norm_num) (by decide)) huGe
      have hratio := unit_ratio_bounds uWord denWord u (numerical64 denWord : ℝ)
        huFin hdenFin rfl rfl (le_of_lt hu_gt0) (by linarith only [huUb, hdenLo])
        (by linarith only [hdenLo]) hdenHi (Or.inr huNorm)
      set qWord := uWord.div denWord
      have hnarrow := narrow_unit_bounds qWord hratio.1 hratio.2.1 hratio.2.2.1
      have hround := narrow_roundNearestEven qWord hratio.1 hnarrow.1
      have hrel_q : |(numerical64 qWord : ℝ) - realTanh x| ≤
          (2 : ℝ) ^ (-42 : Int) * realTanh x := by
        set d := (numerical64 denWord : ℝ)
        have h2u_pos : 0 < 2 + u := by linarith only [hu_gt0]
        have h2U_pos : 0 < 2 + U := by linarith only [hU_pos]
        have hd_pos : 0 < d := by linarith only [hdenLo]
        have ht_eq : realTanh x = U / (2 + U) := realTanh_eq_expm1 x
        have h1 : |u / (2 + u) - U / (2 + U)| ≤ (2 : ℝ) ^ (-43 : Int) * realTanh x := by
          have hdiff : u / (2 + u) - U / (2 + U) = 2 * (u - U) / ((2 + u) * (2 + U)) := by
            have hne1 : 2 + u ≠ 0 := ne_of_gt h2u_pos
            have hne2 : 2 + U ≠ 0 := ne_of_gt h2U_pos
            field_simp
            ring
          rw [hdiff, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (mul_pos h2u_pos h2U_pos), ht_eq]
          have hden_ge : 2 * (2 + U) ≤ (2 + u) * (2 + U) := by nlinarith only [hu_gt0, hU_pos]
          calc
            2 * |u - U| / ((2 + u) * (2 + U)) ≤
                2 * ((2 : ℝ) ^ (-43 : Int) * U) / ((2 + u) * (2 + U)) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left huErr (by norm_num))
                (by positivity)
            _ ≤ 2 * ((2 : ℝ) ^ (-43 : Int) * U) / (2 * (2 + U)) :=
              div_le_div_of_nonneg_left (by positivity) (by linarith only [hU_pos]) hden_ge
            _ = (2 : ℝ) ^ (-43 : Int) * (U / (2 + U)) := by
              have hne : 2 + U ≠ 0 := ne_of_gt h2U_pos
              field_simp
        have h2 : |u / d - u / (2 + u)| ≤ (2 : ℝ) ^ (-52 : Int) * (u / (2 + u)) := by
          have hdiff : u / d - u / (2 + u) = u * ((2 + u) - d) / (d * (2 + u)) := by
            have hne1 : d ≠ 0 := ne_of_gt hd_pos
            have hne2 : 2 + u ≠ 0 := ne_of_gt h2u_pos
            field_simp
          rw [hdiff, abs_div, abs_mul, abs_of_pos hu_gt0,
            abs_of_pos (mul_pos hd_pos h2u_pos), abs_sub_comm]
          have hd_ge : (1 / 2 : ℝ) * (2 + u) ≤ d := by
            have hlow := (abs_le.mp hdenErr).1
            calc
              (1 / 2 : ℝ) * (2 + u) ≤ (1 - (2 : ℝ) ^ (-53 : Int)) * (2 + u) :=
                mul_le_mul_of_nonneg_right (by norm_num) (le_of_lt h2u_pos)
              _ = (2 + u) + -((2 : ℝ) ^ (-53 : Int) * (2 + u)) := by ring
              _ ≤ (2 + u) + (d - (2 + u)) := add_le_add (le_refl _) hlow
              _ = d := by ring
          calc
            u * |d - (2 + u)| / (d * (2 + u)) ≤
                u * ((2 : ℝ) ^ (-53 : Int) * (2 + u)) / (d * (2 + u)) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdenErr (le_of_lt hu_gt0))
                (by positivity)
            _ = (2 : ℝ) ^ (-53 : Int) * (u / d) := by
              have hne : 2 + u ≠ 0 := by linarith only [hu_gt0]
              field_simp
            _ ≤ (2 : ℝ) ^ (-53 : Int) * (2 * (u / (2 + u))) := by
              have hle : u / d ≤ u / ((1 / 2) * (2 + u)) :=
                div_le_div_of_nonneg_left (le_of_lt hu_gt0) (by linarith only [hu_gt0]) hd_ge
              have heq : u / ((1 / 2) * (2 + u)) = 2 * (u / (2 + u)) := by
                have hne : 2 + u ≠ 0 := by linarith only [hu_gt0]
                field_simp
              rw [heq] at hle
              exact mul_le_mul_of_nonneg_left hle (by positivity)
            _ = (2 : ℝ) ^ (-52 : Int) * (u / (2 + u)) := by norm_num; ring
        have hu_div_ub : u / (2 + u) ≤ (1 + (2 : ℝ) ^ (-43 : Int)) * realTanh x := by
          have ht := abs_add_le (u / (2 + u) - U / (2 + U)) (U / (2 + U))
          rw [sub_add_cancel, ← ht_eq, abs_of_pos htPos,
            abs_of_pos (div_pos hu_gt0 (by linarith only [hu_gt0]))] at ht
          rw [← ht_eq] at h1
          linarith only [ht, h1]
        have hud_ub : u / d ≤ (1 + (2 : ℝ) ^ (-52 : Int)) * (u / (2 + u)) := by
          have ht := abs_add_le (u / d - u / (2 + u)) (u / (2 + u))
          rw [sub_add_cancel, abs_of_pos (div_pos hu_gt0 (by linarith only [hdenLo])),
            abs_of_pos (div_pos hu_gt0 (by linarith only [hu_gt0]))] at ht
          linarith only [ht, h2]
        have hdecomp : (numerical64 qWord : ℝ) - realTanh x =
            ((numerical64 qWord : ℝ) - u / d) + (u / d - u / (2 + u)) +
            (u / (2 + u) - U / (2 + U)) := by rw [ht_eq]; ring
        have ht1 := abs_add_le (((numerical64 qWord : ℝ) - u / d) + (u / d - u / (2 + u)))
          (u / (2 + u) - U / (2 + U))
        have ht2 := abs_add_le ((numerical64 qWord : ℝ) - u / d) (u / d - u / (2 + u))
        rw [hdecomp]
        have hqerr := hratio.2.2.2
        have hud_T : u / d ≤
            (1 + (2 : ℝ) ^ (-52 : Int)) * ((1 + (2 : ℝ) ^ (-43 : Int)) * realTanh x) :=
          le_trans hud_ub (mul_le_mul_of_nonneg_left hu_div_ub (by positivity))
        have hq_T : |(numerical64 qWord : ℝ) - u / d| ≤
            ((2 : ℝ) ^ (-53 : Int) * ((1 + (2 : ℝ) ^ (-52 : Int)) *
              (1 + (2 : ℝ) ^ (-43 : Int)))) * realTanh x := by
          calc
            |(numerical64 qWord : ℝ) - u / d| ≤ (2 : ℝ) ^ (-53 : Int) * (u / d) := hqerr
            _ ≤ (2 : ℝ) ^ (-53 : Int) * ((1 + (2 : ℝ) ^ (-52 : Int)) *
                  ((1 + (2 : ℝ) ^ (-43 : Int)) * realTanh x)) :=
              mul_le_mul_of_nonneg_left hud_T (by positivity)
            _ = ((2 : ℝ) ^ (-53 : Int) * ((1 + (2 : ℝ) ^ (-52 : Int)) *
                  (1 + (2 : ℝ) ^ (-43 : Int)))) * realTanh x := by ring
        have h2_T : |u / d - u / (2 + u)| ≤
            ((2 : ℝ) ^ (-52 : Int) * (1 + (2 : ℝ) ^ (-43 : Int))) * realTanh x := by
          calc
            |u / d - u / (2 + u)| ≤ (2 : ℝ) ^ (-52 : Int) * (u / (2 + u)) := h2
            _ ≤ (2 : ℝ) ^ (-52 : Int) * ((1 + (2 : ℝ) ^ (-43 : Int)) * realTanh x) :=
              mul_le_mul_of_nonneg_left hu_div_ub (by positivity)
            _ = ((2 : ℝ) ^ (-52 : Int) * (1 + (2 : ℝ) ^ (-43 : Int))) * realTanh x := by ring
        have hsum12 := le_trans ht2 (add_le_add hq_T h2_T)
        have hsum123 := le_trans ht1 (add_le_add hsum12 h1)
        have hcomb :
            ((2 : ℝ) ^ (-53 : Int) * ((1 + (2 : ℝ) ^ (-52 : Int)) *
              (1 + (2 : ℝ) ^ (-43 : Int)))) * realTanh x +
            ((2 : ℝ) ^ (-52 : Int) * (1 + (2 : ℝ) ^ (-43 : Int))) * realTanh x +
            (2 : ℝ) ^ (-43 : Int) * realTanh x =
            ((2 : ℝ) ^ (-53 : Int) * ((1 + (2 : ℝ) ^ (-52 : Int)) *
              (1 + (2 : ℝ) ^ (-43 : Int))) +
              (2 : ℝ) ^ (-52 : Int) * (1 + (2 : ℝ) ^ (-43 : Int)) +
              (2 : ℝ) ^ (-43 : Int)) * realTanh x := by ring
        rw [hcomb] at hsum123
        exact le_trans hsum123 (mul_le_mul_of_nonneg_right (by norm_num) (le_of_lt htPos))
      have hulp_pert : |(numerical64 qWord : ℝ) - realTanh x| ≤
          (2 : ℝ) ^ (-14 : Int) * ulp Format.binary32 (realTanh x) := by
        have habs := abs_le_two_pow_24_mul_ulp32 (realTanh x)
        rw [abs_of_pos htPos] at habs
        calc
          |(numerical64 qWord : ℝ) - realTanh x| ≤
              (2 : ℝ) ^ (-42 : Int) * realTanh x := hrel_q
          _ ≤ (2 : ℝ) ^ (-42 : Int) *
                ((2 : ℝ) ^ (24 : Nat) * ulp Format.binary32 (realTanh x)) :=
            mul_le_mul_of_nonneg_left habs (by positivity)
          _ = (2 : ℝ) ^ (-18 : Int) * ulp Format.binary32 (realTanh x) := by
            rw [← mul_assoc, ← zpow_natCast (2 : ℝ) 24, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            rfl
          _ ≤ (2 : ℝ) ^ (-14 : Int) * ulp Format.binary32 (realTanh x) :=
            mul_le_mul_of_nonneg_right
              (zpow_le_zpow_right₀ (by norm_num) (by omega)) (le_of_lt (ulp_pos _ _))
      have hpert := roundNearestEven_perturbed_ulp Format.binary32
        (numerical64 qWord : ℝ) (realTanh x) ((2 : ℝ) ^ (-14 : Int))
        (by positivity) (by norm_num) hulp_pert
      refine ⟨hnarrow.1, hnarrow.2.1, hnarrow.2.2, ?_, ?_, ?_⟩ <;> rw [hround]
      · exact hpert.1
      · exact hpert.2.1
      · exact hpert.2.2
    · rw [ite_eq_right hlt8]
      have hx_ge8_q : 1 / 8 ≤ numerical32 a := by
        have hf : a.less ⟨0x3e000000⟩ = false := by
          revert hlt8; cases a.less ⟨0x3e000000⟩ <;> simp
        rw [numerical32_less a ⟨0x3e000000⟩ haFin eighth32_val.1, eighth32_val.2,
          decide_eq_false_iff_not] at hf
        linarith
      have hx_ge8 : (1 / 8 : ℝ) ≤ x := by simpa [x] using (Rat.cast_le (K := ℝ)).mpr hx_ge8_q
      have h2x := binary32_mul_two_exact_normal a haFin hx_ge8_q hx_lt10_q
      set twoX := (Binary32.mk 0x40000000).mul a
      have hnegFin : twoX.negate.Finite := negate32_finite twoX h2x.1
      have hnegVal : numerical32 twoX.negate = -(2 * numerical32 a) := by
        rw [numerical32_negate twoX h2x.1, h2x.2]
      have hnegVal_r : (numerical32 twoX.negate : ℝ) = -(2 * x) := by
        rw [hnegVal]; push_cast; ring
      have he := expWide_rel_error twoX.negate hnegFin (by rw [hnegVal]; linarith)
        (by rw [hnegVal]; linarith)
      rw [hnegVal_r] at he
      set eWord := Portable.expWide twoX.negate
      set e : ℝ := (numerical64 eWord : ℝ)
      set E : ℝ := Real.exp (-(2 * x))
      have hE_pos : 0 < E := Real.exp_pos _
      have hE_le : E ≤ 78 / 100 := by
        have h1 : E ≤ Real.exp (-(1 / 4 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        have hinv : Real.exp (-(1 / 4 : ℝ)) = (Real.exp (1 / 4))⁻¹ := Real.exp_neg (1 / 4)
        have h2 : (493 / 384 : ℝ) ≤ Real.exp (1 / 4) := by
          have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) 4
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
            Nat.factorial] at hs
          norm_num at hs
          exact hs
        have h3 : (Real.exp (1 / 4))⁻¹ ≤ (493 / 384 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
        have h4 : (493 / 384 : ℝ)⁻¹ ≤ 78 / 100 := by norm_num
        linarith
      have hePos : 0 < e := by
        have h1 := (abs_le.mp he.2).1
        have h2 : (0 : ℝ) < (1 - (2 : ℝ) ^ (-41 : Int)) * E := mul_pos (by norm_num) hE_pos
        linarith only [h1, h2]
      have heLe : e ≤ 79 / 100 := by
        have h1 := (abs_le.mp he.2).2
        have h2 : e ≤ (1 + (2 : ℝ) ^ (-41 : Int)) * E := by linarith only [h1]
        calc
          e ≤ (1 + (2 : ℝ) ^ (-41 : Int)) * E := h2
          _ ≤ (1 + (2 : ℝ) ^ (-41 : Int)) * (78 / 100) :=
            mul_le_mul_of_nonneg_left hE_le (by positivity)
          _ ≤ 79 / 100 := by norm_num
      set numWord := (Binary64.mk 0x3ff0000000000000).sub eWord
      set denWord := (Binary64.mk 0x3ff0000000000000).add eWord
      have hsubBound_r : |(1 : ℝ) - e| ≤ 1 := by
        rw [abs_of_pos (by linarith only [heLe])]; linarith only [hePos]
      have hsubBound_q : |numerical64 (⟨0x3ff0000000000000⟩ : Binary64) - numerical64 eWord| ≤
          65536 := by
        rw [one64_val]
        exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact le_trans hsubBound_r (by norm_num))
      have hnumFin : numWord.Finite :=
        (binary64_sub_finite_error ⟨0x3ff0000000000000⟩ eWord one64_fin he.1 hsubBound_q).1
      have hnumRound := binary64_sub_roundNearestEven ⟨0x3ff0000000000000⟩ eWord
        one64_fin he.1 hnumFin
      rw [one64_val, Rat.cast_one] at hnumRound
      change (numerical64 numWord : ℝ) = roundNearestEven Format.binary64 (1 - e) at hnumRound
      have hnumErr : |(numerical64 numWord : ℝ) - (1 - e)| ≤ (2 : ℝ) ^ (-53 : Int) * (1 - e) := by
        rw [hnumRound]
        have hpos1e : 0 < 1 - e := by linarith only [heLe]
        have hge_min : (2 : ℝ) ^ (-1022 : Int) ≤ |1 - e| := by
          rw [abs_of_pos hpos1e]
          have h1 : (2 : ℝ) ^ (-1022 : Int) ≤ 21 / 100 :=
            le_trans (zpow_le_zpow_right₀ (by norm_num) (by decide : (-1022 : Int) ≤ -3))
              (by norm_num)
          linarith only [h1, heLe]
        have hrel := roundAt64_rel (1 - e) hge_min
        rw [abs_of_pos hpos1e] at hrel
        exact hrel
      have haddBound_r : |(1 : ℝ) + e| ≤ 2 := by
        rw [abs_of_pos (by linarith only [hePos])]; linarith only [heLe]
      have haddBound_q : |numerical64 (⟨0x3ff0000000000000⟩ : Binary64) + numerical64 eWord| ≤
          65536 := by
        rw [one64_val]
        exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact le_trans haddBound_r (by norm_num))
      have hdenFin : denWord.Finite :=
        (binary64_add_finite_error ⟨0x3ff0000000000000⟩ eWord one64_fin he.1 haddBound_q).1
      have hdenRound := binary64_add_roundNearestEven ⟨0x3ff0000000000000⟩ eWord
        one64_fin he.1 hdenFin
      rw [one64_val, Rat.cast_one] at hdenRound
      change (numerical64 denWord : ℝ) = roundNearestEven Format.binary64 (1 + e) at hdenRound
      have hdenErr : |(numerical64 denWord : ℝ) - (1 + e)| ≤ (2 : ℝ) ^ (-53 : Int) * (1 + e) := by
        rw [hdenRound]
        have hpos1e : 0 < 1 + e := by linarith only [hePos]
        have hge_min : (2 : ℝ) ^ (-1022 : Int) ≤ |1 + e| := by
          rw [abs_of_pos hpos1e]
          have h1 : (2 : ℝ) ^ (-1022 : Int) ≤ 1 := by
            simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
              (by decide : (-1022 : Int) ≤ 0)
          linarith only [h1, hePos]
        have hrel := roundAt64_rel (1 + e) hge_min
        rw [abs_of_pos hpos1e] at hrel
        exact hrel
      set n : ℝ := (numerical64 numWord : ℝ)
      set d : ℝ := (numerical64 denWord : ℝ)
      have hnLo : (1 / 5 : ℝ) ≤ n := by
        have h1 := (abs_le.mp hnumErr).1
        have h2 : (1 - (2 : ℝ) ^ (-53 : Int)) * (1 - e) ≤ n := by linarith only [h1]
        calc
          (1 / 5 : ℝ) ≤ (1 - (2 : ℝ) ^ (-53 : Int)) * (21 / 100) := by norm_num
          _ ≤ (1 - (2 : ℝ) ^ (-53 : Int)) * (1 - e) :=
            mul_le_mul_of_nonneg_left (by linarith only [heLe]) (by norm_num)
          _ ≤ n := h2
      have hnLe1 : n ≤ 1 := by
        rw [show n = roundNearestEven Format.binary64 (1 - e) from hnumRound]
        have h1 : roundNearestEven Format.binary64 (1 : ℝ) = 1 := by
          simpa using roundNearestEven_zpow Format.binary64 0 (by decide)
        calc
          roundNearestEven Format.binary64 (1 - e) ≤ roundNearestEven Format.binary64 (1 : ℝ) :=
            roundNearestEven_mono Format.binary64 (by linarith only [hePos])
          _ = 1 := h1
      have hdLo : (1 : ℝ) ≤ d := by
        rw [show d = roundNearestEven Format.binary64 (1 + e) from hdenRound]
        have h1 : roundNearestEven Format.binary64 (1 : ℝ) = 1 := by
          simpa using roundNearestEven_zpow Format.binary64 0 (by decide)
        calc
          (1 : ℝ) = roundNearestEven Format.binary64 (1 : ℝ) := h1.symm
          _ ≤ roundNearestEven Format.binary64 (1 + e) :=
            roundNearestEven_mono Format.binary64 (by linarith only [hePos])
      have hdHi : d ≤ 2 := by
        have h1 := (abs_le.mp hdenErr).2
        have h2 : d ≤ (1 + (2 : ℝ) ^ (-53 : Int)) * (1 + e) := by linarith only [h1]
        calc
          d ≤ (1 + (2 : ℝ) ^ (-53 : Int)) * (1 + e) := h2
          _ ≤ (1 + (2 : ℝ) ^ (-53 : Int)) * (179 / 100) :=
            mul_le_mul_of_nonneg_left (by linarith only [heLe]) (by positivity)
          _ ≤ 2 := by norm_num
      have hnNorm : (2 : ℝ) ^ (-200 : Int) ≤ n :=
        le_trans
          (le_trans (zpow_le_zpow_right₀ (by norm_num) (by decide : (-200 : Int) ≤ -3))
            (by norm_num))
          hnLo
      have hratio := unit_ratio_bounds numWord denWord n d hnumFin hdenFin rfl rfl
        (by linarith only [hnLo]) (by linarith only [hnLe1, hdLo])
        (le_trans (by norm_num) hdLo) (le_trans hdHi (by norm_num)) (Or.inr hnNorm)
      set qWord := numWord.div denWord
      have hnarrow := narrow_unit_bounds qWord hratio.1 hratio.2.1 hratio.2.2.1
      have hround := narrow_roundNearestEven qWord hratio.1 hnarrow.1
      have hrel_q : |(numerical64 qWord : ℝ) - realTanh x| ≤
          (2 : ℝ) ^ (-38 : Int) * realTanh x := by
        have h1e_pos : 0 < 1 + e := by linarith only [hePos]
        have h1me_pos : 0 < 1 - e := by linarith only [heLe]
        have h1E_pos : 0 < 1 + E := by linarith only [hE_pos]
        have hd_pos : 0 < d := by linarith only [hdLo]
        have hn_pos : 0 < n := by linarith only [hnLo]
        have ht_eq : realTanh x = (1 - E) / (1 + E) := realTanh_eq_neg_exp x
        have h1 : |(1 - e) / (1 + e) - (1 - E) / (1 + E)| ≤
            (71 / 10) * (2 : ℝ) ^ (-41 : Int) * realTanh x := by
          have hdiff : (1 - e) / (1 + e) - (1 - E) / (1 + E) =
              2 * (E - e) / ((1 + e) * (1 + E)) := by
            have hne1 : 1 + e ≠ 0 := ne_of_gt h1e_pos
            have hne2 : 1 + E ≠ 0 := ne_of_gt h1E_pos
            field_simp
            ring
          rw [hdiff, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm,
            abs_of_pos (mul_pos h1e_pos h1E_pos), ht_eq]
          have hfactor : 2 * E / (1 + e) ≤ (71 / 10) * (1 - E) := by
            have h1 : 2 * E / (1 + e) ≤ 2 * E / 1 :=
              div_le_div_of_nonneg_left (by linarith only [hE_pos]) zero_lt_one
                (by linarith only [hePos])
            linarith only [h1, hE_le]
          calc
            2 * |e - E| / ((1 + e) * (1 + E)) ≤
                2 * ((2 : ℝ) ^ (-41 : Int) * E) / ((1 + e) * (1 + E)) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he.2 (by norm_num))
                (by positivity)
            _ = (2 : ℝ) ^ (-41 : Int) * (2 * E / (1 + e)) / (1 + E) := by
              have hne1 : 1 + e ≠ 0 := ne_of_gt h1e_pos
              have hne2 : 1 + E ≠ 0 := ne_of_gt h1E_pos
              field_simp
            _ ≤ (2 : ℝ) ^ (-41 : Int) * ((71 / 10) * (1 - E)) / (1 + E) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hfactor (by positivity)) (le_of_lt h1E_pos)
            _ = (71 / 10) * (2 : ℝ) ^ (-41 : Int) * ((1 - E) / (1 + E)) := by ring
        have h2 : |n / d - (1 - e) / (1 + e)| ≤ (2 : ℝ) ^ (-51 : Int) * ((1 - e) / (1 + e)) := by
          have hdiff : n / d - (1 - e) / (1 + e) =
              (n - (1 - e)) / d + (1 - e) * ((1 + e) - d) / (d * (1 + e)) := by
            have hne1 : d ≠ 0 := ne_of_gt hd_pos
            have hne2 : 1 + e ≠ 0 := ne_of_gt h1e_pos
            field_simp
            ring
          have hd_ge : (1 / 2 : ℝ) * (1 + e) ≤ d := by
            have hlow := (abs_le.mp hdenErr).1
            calc
              (1 / 2 : ℝ) * (1 + e) ≤ (1 - (2 : ℝ) ^ (-53 : Int)) * (1 + e) :=
                mul_le_mul_of_nonneg_right (by norm_num) (le_of_lt h1e_pos)
              _ = (1 + e) + -((2 : ℝ) ^ (-53 : Int) * (1 + e)) := by ring
              _ ≤ (1 + e) + (d - (1 + e)) := add_le_add (le_refl _) hlow
              _ = d := by ring
          have ha_part : |(n - (1 - e)) / d| ≤ (2 : ℝ) ^ (-52 : Int) * ((1 - e) / (1 + e)) := by
            rw [abs_div, abs_of_pos hd_pos]
            calc
              |n - (1 - e)| / d ≤ ((2 : ℝ) ^ (-53 : Int) * (1 - e)) / d :=
                div_le_div_of_nonneg_right hnumErr (le_of_lt hd_pos)
              _ ≤ ((2 : ℝ) ^ (-53 : Int) * (1 - e)) / ((1 / 2) * (1 + e)) :=
                div_le_div_of_nonneg_left (mul_nonneg (by positivity) (le_of_lt h1me_pos))
                  (by linarith only [h1e_pos]) hd_ge
              _ = (2 : ℝ) ^ (-52 : Int) * ((1 - e) / (1 + e)) := by
                have hne : 1 + e ≠ 0 := ne_of_gt h1e_pos
                field_simp
          have hb_part : |(1 - e) * ((1 + e) - d) / (d * (1 + e))| ≤
              (2 : ℝ) ^ (-52 : Int) * ((1 - e) / (1 + e)) := by
            rw [abs_div, abs_mul, abs_of_pos h1me_pos,
              abs_of_pos (mul_pos hd_pos h1e_pos), abs_sub_comm]
            calc
              (1 - e) * |d - (1 + e)| / (d * (1 + e)) ≤
                  (1 - e) * ((2 : ℝ) ^ (-53 : Int) * (1 + e)) / (d * (1 + e)) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hdenErr (le_of_lt h1me_pos)) (by positivity)
              _ = (2 : ℝ) ^ (-53 : Int) * ((1 - e) / d) := by
                have hne : 1 + e ≠ 0 := ne_of_gt h1e_pos
                field_simp
              _ ≤ (2 : ℝ) ^ (-53 : Int) * ((1 - e) / ((1 / 2) * (1 + e))) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_left (le_of_lt h1me_pos)
                    (by linarith only [h1e_pos]) hd_ge) (by positivity)
              _ = (2 : ℝ) ^ (-52 : Int) * ((1 - e) / (1 + e)) := by
                have hne : 1 + e ≠ 0 := ne_of_gt h1e_pos
                field_simp
          have ht := abs_add_le ((n - (1 - e)) / d) ((1 - e) * ((1 + e) - d) / (d * (1 + e)))
          rw [← hdiff] at ht
          have hsum := le_trans ht (add_le_add ha_part hb_part)
          have hcomb : (2 : ℝ) ^ (-52 : Int) * ((1 - e) / (1 + e)) +
              (2 : ℝ) ^ (-52 : Int) * ((1 - e) / (1 + e)) =
              ((2 : ℝ) ^ (-52 : Int) + (2 : ℝ) ^ (-52 : Int)) * ((1 - e) / (1 + e)) := by ring
          rw [hcomb, show (2 : ℝ) ^ (-52 : Int) + (2 : ℝ) ^ (-52 : Int) = (2 : ℝ) ^ (-51 : Int) by
            norm_num] at hsum
          exact hsum
        have h1e_ub : (1 - e) / (1 + e) ≤
            (1 + (71 / 10) * (2 : ℝ) ^ (-41 : Int)) * realTanh x := by
          have ht := abs_add_le ((1 - e) / (1 + e) - (1 - E) / (1 + E)) ((1 - E) / (1 + E))
          rw [sub_add_cancel, ← ht_eq, abs_of_pos htPos,
            abs_of_pos (div_pos h1me_pos h1e_pos)] at ht
          rw [← ht_eq] at h1
          linarith only [ht, h1]
        have hnd_ub : n / d ≤ (1 + (2 : ℝ) ^ (-51 : Int)) * ((1 - e) / (1 + e)) := by
          have ht := abs_add_le (n / d - (1 - e) / (1 + e)) ((1 - e) / (1 + e))
          rw [sub_add_cancel, abs_of_pos (div_pos hn_pos hd_pos),
            abs_of_pos (div_pos h1me_pos h1e_pos)] at ht
          linarith only [ht, h2]
        have hdecomp : (numerical64 qWord : ℝ) - realTanh x =
            ((numerical64 qWord : ℝ) - n / d) + (n / d - (1 - e) / (1 + e)) +
            ((1 - e) / (1 + e) - (1 - E) / (1 + E)) := by rw [ht_eq]; ring
        have ht1 := abs_add_le (((numerical64 qWord : ℝ) - n / d) + (n / d - (1 - e) / (1 + e)))
          ((1 - e) / (1 + e) - (1 - E) / (1 + E))
        have ht2 := abs_add_le ((numerical64 qWord : ℝ) - n / d) (n / d - (1 - e) / (1 + e))
        rw [hdecomp]
        have hqerr := hratio.2.2.2
        have hnd_T : n / d ≤ (1 + (2 : ℝ) ^ (-51 : Int)) *
            ((1 + (71 / 10) * (2 : ℝ) ^ (-41 : Int)) * realTanh x) :=
          le_trans hnd_ub (mul_le_mul_of_nonneg_left h1e_ub (by positivity))
        have hq_T : |(numerical64 qWord : ℝ) - n / d| ≤
            ((2 : ℝ) ^ (-53 : Int) * ((1 + (2 : ℝ) ^ (-51 : Int)) *
              (1 + (71 / 10) * (2 : ℝ) ^ (-41 : Int)))) * realTanh x := by
          calc
            |(numerical64 qWord : ℝ) - n / d| ≤ (2 : ℝ) ^ (-53 : Int) * (n / d) := hqerr
            _ ≤ (2 : ℝ) ^ (-53 : Int) * ((1 + (2 : ℝ) ^ (-51 : Int)) *
                  ((1 + (71 / 10) * (2 : ℝ) ^ (-41 : Int)) * realTanh x)) :=
              mul_le_mul_of_nonneg_left hnd_T (by positivity)
            _ = ((2 : ℝ) ^ (-53 : Int) * ((1 + (2 : ℝ) ^ (-51 : Int)) *
                  (1 + (71 / 10) * (2 : ℝ) ^ (-41 : Int)))) * realTanh x := by ring
        have h2_T : |n / d - (1 - e) / (1 + e)| ≤
            ((2 : ℝ) ^ (-51 : Int) * (1 + (71 / 10) * (2 : ℝ) ^ (-41 : Int))) * realTanh x := by
          calc
            |n / d - (1 - e) / (1 + e)| ≤ (2 : ℝ) ^ (-51 : Int) * ((1 - e) / (1 + e)) := h2
            _ ≤ (2 : ℝ) ^ (-51 : Int) *
                  ((1 + (71 / 10) * (2 : ℝ) ^ (-41 : Int)) * realTanh x) :=
              mul_le_mul_of_nonneg_left h1e_ub (by positivity)
            _ = ((2 : ℝ) ^ (-51 : Int) * (1 + (71 / 10) * (2 : ℝ) ^ (-41 : Int))) * realTanh x := by
              ring
        have hsum12 := le_trans ht2 (add_le_add hq_T h2_T)
        have hsum123 := le_trans ht1 (add_le_add hsum12 h1)
        have hcomb :
            ((2 : ℝ) ^ (-53 : Int) * ((1 + (2 : ℝ) ^ (-51 : Int)) *
              (1 + (71 / 10) * (2 : ℝ) ^ (-41 : Int)))) * realTanh x +
            ((2 : ℝ) ^ (-51 : Int) * (1 + (71 / 10) * (2 : ℝ) ^ (-41 : Int))) * realTanh x +
            (71 / 10) * (2 : ℝ) ^ (-41 : Int) * realTanh x =
            ((2 : ℝ) ^ (-53 : Int) * ((1 + (2 : ℝ) ^ (-51 : Int)) *
              (1 + (71 / 10) * (2 : ℝ) ^ (-41 : Int))) +
              (2 : ℝ) ^ (-51 : Int) * (1 + (71 / 10) * (2 : ℝ) ^ (-41 : Int)) +
              (71 / 10) * (2 : ℝ) ^ (-41 : Int)) * realTanh x := by ring
        rw [hcomb] at hsum123
        exact le_trans hsum123 (mul_le_mul_of_nonneg_right (by norm_num) (le_of_lt htPos))
      have hulp_pert : |(numerical64 qWord : ℝ) - realTanh x| ≤
          (2 : ℝ) ^ (-14 : Int) * ulp Format.binary32 (realTanh x) := by
        have habs := abs_le_two_pow_24_mul_ulp32 (realTanh x)
        rw [abs_of_pos htPos] at habs
        calc
          |(numerical64 qWord : ℝ) - realTanh x| ≤
              (2 : ℝ) ^ (-38 : Int) * realTanh x := hrel_q
          _ ≤ (2 : ℝ) ^ (-38 : Int) *
                ((2 : ℝ) ^ (24 : Nat) * ulp Format.binary32 (realTanh x)) :=
            mul_le_mul_of_nonneg_left habs (by positivity)
          _ = (2 : ℝ) ^ (-14 : Int) * ulp Format.binary32 (realTanh x) := by
            rw [← mul_assoc, ← zpow_natCast (2 : ℝ) 24, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            rfl
      have hpert := roundNearestEven_perturbed_ulp Format.binary32
        (numerical64 qWord : ℝ) (realTanh x) ((2 : ℝ) ^ (-14 : Int))
        (by positivity) (by norm_num) hulp_pert
      refine ⟨hnarrow.1, hnarrow.2.1, hnarrow.2.2, ?_, ?_, ?_⟩ <;> rw [hround]
      · exact hpert.1
      · exact hpert.2.1
      · exact hpert.2.2

theorem tanh_zero : Portable.tanh .zero = .zero := by decide

theorem tanh_error (value : Binary32) (finite : value.Finite) :
    (Portable.tanh value).Finite ∧
      -1 ≤ numerical32 (Portable.tanh value) ∧
      numerical32 (Portable.tanh value) ≤ 1 ∧
      |(numerical32 (Portable.tanh value) : ℝ) - realTanh (numerical32 value : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-14 : Int)) *
          ulp Format.binary32 (realTanh (numerical32 value : ℝ)) ∧
      ulp Format.binary32 (realTanh (numerical32 value : ℝ)) ≤
        ulp Format.binary32 (numerical32 (Portable.tanh value) : ℝ) ∧
      |(numerical32 (Portable.tanh value) : ℝ) - realTanh (numerical32 value : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-14 : Int)) *
          ulp Format.binary32 (numerical32 (Portable.tanh value) : ℝ) := by
  have hnan : value.isNaN = false := Binary32.finite_not_nan value finite
  unfold Portable.tanh
  simp only [hnan, Bool.false_eq_true, ↓reduceIte]
  by_cases hmag0 : value.magnitudeEq 0 = true
  · rw [ite_eq_left hmag0]
    have hmag_eq : value.magnitude = 0 := by
      rw [Binary32.magnitudeEq_exact] at hmag0
      simpa using hmag0
    have hval0 : numerical32 value = 0 := by
      rw [numerical32_fieldUnits value finite, hmag_eq, fieldUnits_zero]
      simp
    have hreal0 : realTanh 0 = 0 := by unfold realTanh; simp
    refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
    · rw [zero32_val]; norm_num
    · rw [zero32_val]; norm_num
    · rw [zero32_val, hval0, Rat.cast_zero, hreal0, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (le_of_lt (ulp_pos _ _))
    · rw [zero32_val, hval0, Rat.cast_zero, hreal0]
    · rw [zero32_val, hval0, Rat.cast_zero, hreal0, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (le_of_lt (ulp_pos _ _))
  · rw [ite_eq_right hmag0]
    have hmag_ne : value.magnitude ≠ 0 := by
      intro h
      exact hmag0 (by rw [Binary32.magnitudeEq_exact, h]; rfl)
    set a : Binary32 := ⟨value.bits &&& 0x7fffffff⟩
    have haFin : a.Finite := absWord32_finite value finite
    have haVal : numerical32 a = |numerical32 value| := numerical32_absWord value finite
    have hsign := negative_iff_neg_of_nonzero value finite hmag_ne
    have haPos : 0 < numerical32 a := by
      rw [haVal]
      cases hn : value.negative
      · rw [abs_of_pos (hsign.2 hn)]; exact hsign.2 hn
      · rw [abs_of_neg (hsign.1 hn)]; linarith [hsign.1 hn]
    have hmag_err := tanhMagnitude_error a haFin haPos
    set res := Portable.tanhMagnitude a
    cases hn : value.negative
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hx_pos : 0 < numerical32 value := hsign.2 hn
      have ha_eq : numerical32 a = numerical32 value := by rw [haVal, abs_of_pos hx_pos]
      rw [ha_eq] at hmag_err
      exact ⟨hmag_err.1, by linarith [hmag_err.2.1], hmag_err.2.2.1, hmag_err.2.2.2.1,
        hmag_err.2.2.2.2.1, hmag_err.2.2.2.2.2⟩
    · simp only [↓reduceIte]
      have hx_neg : numerical32 value < 0 := hsign.1 hn
      have ha_eq : numerical32 a = -numerical32 value := by rw [haVal, abs_of_neg hx_neg]
      have ha_eq_r : (numerical32 a : ℝ) = -(numerical32 value : ℝ) := by
        rw [ha_eq]; push_cast; rfl
      have hresNegFin : res.negate.Finite := negate32_finite res hmag_err.1
      have hresNegVal : numerical32 res.negate = -numerical32 res :=
        numerical32_negate res hmag_err.1
      have hresNegVal_r : (numerical32 res.negate : ℝ) = -(numerical32 res : ℝ) := by
        rw [hresNegVal]; push_cast; rfl
      rw [ha_eq_r, realTanh_odd] at hmag_err
      refine ⟨hresNegFin, by rw [hresNegVal]; linarith [hmag_err.2.2.1],
        by rw [hresNegVal]; linarith [hmag_err.2.1], ?_, ?_, ?_⟩
      · rw [hresNegVal_r]
        have hsub : -(numerical32 res : ℝ) - realTanh (numerical32 value : ℝ) =
            -((numerical32 res : ℝ) - -realTanh (numerical32 value : ℝ)) := by ring
        rw [hsub, abs_neg]
        have h1 := hmag_err.2.2.2.1
        rwa [ulp_neg] at h1
      · rw [hresNegVal_r, ulp_neg]
        have h1 := hmag_err.2.2.2.2.1
        rwa [ulp_neg] at h1
      · rw [hresNegVal_r, ulp_neg]
        have hsub : -(numerical32 res : ℝ) - realTanh (numerical32 value : ℝ) =
            -((numerical32 res : ℝ) - -realTanh (numerical32 value : ℝ)) := by ring
        rw [hsub, abs_neg]
        exact hmag_err.2.2.2.2.2

theorem tanh_finite (value : Binary32) (finite : value.Finite) :
    (Portable.tanh value).Finite :=
  (tanh_error value finite).1

theorem tanh_bounds (value : Binary32) (finite : value.Finite) :
    -1 ≤ numerical32 (Portable.tanh value) ∧ numerical32 (Portable.tanh value) ≤ 1 :=
  ⟨(tanh_error value finite).2.1, (tanh_error value finite).2.2.1⟩

theorem tanh_odd (value : Binary32) (finite : value.Finite) :
    numerical32 (Portable.tanh value.negate) = -numerical32 (Portable.tanh value) := by
  have hnegFin : value.negate.Finite := negate32_finite value finite
  have hnan : value.isNaN = false := Binary32.finite_not_nan value finite
  have hnan_neg : value.negate.isNaN = false := Binary32.finite_not_nan value.negate hnegFin
  unfold Portable.tanh
  simp only [hnan, hnan_neg, Bool.false_eq_true, ↓reduceIte]
  have hmeq_same : value.negate.magnitudeEq 0 = value.magnitudeEq 0 := by
    rw [Binary32.magnitudeEq_exact, Binary32.magnitudeEq_exact, negate32_magnitude]
  rw [hmeq_same]
  by_cases hmag0 : value.magnitudeEq 0 = true
  · rw [ite_eq_left hmag0, ite_eq_left hmag0]
    simp [zero32_val]
  · rw [ite_eq_right hmag0, ite_eq_right hmag0]
    have hmag_word : (value.negate.bits &&& 0x7fffffff) = (value.bits &&& 0x7fffffff) := by
      apply UInt32.toNat.inj
      exact negate32_magnitude value
    rw [hmag_word]
    have hneg_flip : value.negate.negative = !value.negative := by
      have hlt := value.bits.toNat_lt
      apply Bool.eq_iff_iff.mpr
      rw [Binary32.negative_iff, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        Binary32.negative_iff]
      unfold Binary32.Negative Binary32.negate
      simp only [UInt32.toNat_xor]
      change 2 ^ 31 ≤ value.bits.toNat ^^^ 2 ^ 31 ↔ ¬ 2 ^ 31 ≤ value.bits.toNat
      have hdiv : (value.bits.toNat ^^^ 2 ^ 31) / 2 ^ 31 = (value.bits.toNat / 2 ^ 31) ^^^ 1 := by
        rw [Nat.xor_div_two_pow, Nat.div_self (Nat.two_pow_pos 31)]
      have hlt2 : value.bits.toNat ^^^ 2 ^ 31 < 2 ^ 32 :=
        (value.bits ^^^ 0x80000000).toNat_lt
      have hcases : value.bits.toNat / 2 ^ 31 = 0 ∨ value.bits.toNat / 2 ^ 31 = 1 := by omega
      rcases hcases with h0 | h1
      · rw [h0] at hdiv
        simp only [Nat.zero_xor] at hdiv
        constructor <;> intro _ <;> omega
      · rw [h1] at hdiv
        simp only [Nat.xor_self] at hdiv
        constructor <;> intro _ <;> omega
    have hmag_ne : value.magnitude ≠ 0 := by
      intro h
      exact hmag0 (by rw [Binary32.magnitudeEq_exact, h]; rfl)
    set a : Binary32 := ⟨value.bits &&& 0x7fffffff⟩
    have haFin : a.Finite := absWord32_finite value finite
    have haVal : numerical32 a = |numerical32 value| := numerical32_absWord value finite
    have hsign := negative_iff_neg_of_nonzero value finite hmag_ne
    have haPos : 0 < numerical32 a := by
      rw [haVal]
      cases hn : value.negative
      · rw [abs_of_pos (hsign.2 hn)]; exact hsign.2 hn
      · rw [abs_of_neg (hsign.1 hn)]; linarith [hsign.1 hn]
    have hresFin : (Portable.tanhMagnitude a).Finite := (tanhMagnitude_error a haFin haPos).1
    rw [hneg_flip]
    cases value.negative
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      exact numerical32_negate (Portable.tanhMagnitude a) hresFin
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [numerical32_negate (Portable.tanhMagnitude a) hresFin, neg_neg]

theorem tanh_error_one_ulp (value : Binary32) (finite : value.Finite) :
    (Portable.tanh value).Finite ∧
      |(numerical32 (Portable.tanh value) : ℝ) - realTanh (numerical32 value : ℝ)| ≤
        ulp Format.binary32 (numerical32 (Portable.tanh value) : ℝ) := by
  have h := tanh_error value finite
  refine ⟨h.1, le_trans h.2.2.2.2.2 ?_⟩
  have hpos := ulp_pos Format.binary32 (numerical32 (Portable.tanh value) : ℝ)
  calc
    (1 / 2 + (2 : ℝ) ^ (-14 : Int)) * ulp Format.binary32 (numerical32 (Portable.tanh value) : ℝ) ≤
        1 * ulp Format.binary32 (numerical32 (Portable.tanh value) : ℝ) :=
      mul_le_mul_of_nonneg_right (by norm_num) (le_of_lt hpos)
    _ = ulp Format.binary32 (numerical32 (Portable.tanh value) : ℝ) := one_mul _

end AcornVerif.PortableActivationError
