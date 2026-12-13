module

public import AcornVerif.Intent.CsluImplOps

@[expose] public section

namespace AcornVerif.Intent.CsluImplementation

open Acorn Acorn.Poly Acorn.Wire Acorn.R2A2Cap Acorn.Cslu
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentDivision AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableExpError AcornVerif.PortableActivationError
open AcornVerif.Intent.R2A2CapImplementation
open AcornVerif.Intent.R2A2CapImplementation.Internal
open AcornVerif.Intent.CsluImplementation.Internal
open Float.Model (Format UnpackedFloat)

namespace Internal

private theorem cexp_of_ne_local (spec : Format) {x : ℝ} (hx : x ≠ 0) :
    cexp spec x = max (binade x + 1 - (spec.mantissaBits : Int)) spec.minExponent := by
  unfold cexp
  exact ite_eq_right hx

private theorem rat_le_real {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) :=
  (Rat.cast_le (K := ℝ)).mpr h

private theorem rat_lt_real {a b : ℚ} (h : a < b) : (a : ℝ) < (b : ℝ) :=
  (Rat.cast_lt (K := ℝ)).mpr h

private theorem real_le_rat {a b : ℚ} (h : (a : ℝ) ≤ (b : ℝ)) : a ≤ b :=
  (Rat.cast_le (K := ℝ)).mp h

private theorem abs_max_sub_max_le (a x y : ℝ) :
    |max a x - max a y| ≤ |x - y| := by
  rcases le_total a x with hax | hxa <;> rcases le_total a y with hay | hya
  · rw [max_eq_right hax, max_eq_right hay]
  · rw [max_eq_right hax, max_eq_left hya, abs_of_nonneg (by linarith)]
    exact le_trans (by linarith) (le_abs_self (x - y))
  · rw [max_eq_left hxa, max_eq_right hay, abs_of_nonpos (by linarith)]
    exact le_trans (by linarith) (neg_le_abs (x - y))
  · rw [max_eq_left hxa, max_eq_left hya, sub_self, abs_zero]
    exact abs_nonneg _

private theorem min_one_eq_neg_max (x : ℝ) : min (1 : ℝ) x = -max (-1 : ℝ) (-x) := by
  rcases le_total 1 x with h | h
  · rw [min_eq_left h, max_eq_left (by linarith), neg_neg]
  · rw [min_eq_right h, max_eq_right (by linarith), neg_neg]

private theorem abs_clamp_unit_sub_le (x y : ℝ) :
    |max (-1 : ℝ) (min 1 x) - max (-1 : ℝ) (min 1 y)| ≤ |x - y| := by
  have h1 := abs_max_sub_max_le (-1 : ℝ) (min 1 x) (min 1 y)
  have h2 : |min (1 : ℝ) x - min (1 : ℝ) y| ≤ |x - y| := by
    have hNeg := abs_max_sub_max_le (-1 : ℝ) (-x) (-y)
    rw [min_one_eq_neg_max x, min_one_eq_neg_max y,
      show -max (-1 : ℝ) (-x) - -max (-1 : ℝ) (-y) =
        -(max (-1 : ℝ) (-x) - max (-1 : ℝ) (-y)) by ring, abs_neg]
    have hEq : -x - -y = -(x - y) := by ring
    rw [hEq, abs_neg] at hNeg
    exact hNeg
  exact le_trans h1 h2

private theorem roundAt64_le_rel_of_bound {x M : ℝ} (hM : (2 : ℝ) ^ (-149 : Int) ≤ M)
    (hx : |x| ≤ 2 * M) :
    |roundNearestEven Format.binary64 x - x| ≤ (2 : ℝ) ^ (-52 : Int) * M := by
  by_cases hBig : (2 : ℝ) ^ (-1022 : Int) ≤ |x|
  · have hRel := roundAt64_rel x hBig
    have hMul : (2 : ℝ) ^ (-53 : Int) * |x| ≤ (2 : ℝ) ^ (-53 : Int) * (2 * M) :=
      mul_le_mul_of_nonneg_left hx (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
    have hPow : (2 : ℝ) ^ (-53 : Int) * (2 * M) = (2 : ℝ) ^ (-52 : Int) * M := by
      have h2 : (2 : ℝ) ^ (-53 : Int) * (2 : ℝ) = (2 : ℝ) ^ (-52 : Int) := by
        conv_lhs => arg 2; rw [← zpow_one (2 : ℝ)]
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        rfl
      rw [← mul_assoc, h2]
    exact le_trans hRel (hPow ▸ hMul)
  · have hLt : |x| ≤ (2 : ℝ) ^ (-1022 : Int) := le_of_not_ge hBig
    have hLoc := roundAt64_local x (-1022) hLt le_rfl
    have hLhs : (2 : ℝ) ^ ((-1022 : Int) - 52) / 2 = (2 : ℝ) ^ (-1075 : Int) := by
      rw [div_eq_mul_inv, ← zpow_neg_one (2 : ℝ),
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      rfl
    have hRhs : (2 : ℝ) ^ (-52 : Int) * (2 : ℝ) ^ (-149 : Int) = (2 : ℝ) ^ (-201 : Int) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      rfl
    have hCmp : (2 : ℝ) ^ ((-1022 : Int) - 52) / 2 ≤
        (2 : ℝ) ^ (-52 : Int) * (2 : ℝ) ^ (-149 : Int) := by
      rw [hLhs, hRhs]
      exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have hMul : (2 : ℝ) ^ (-52 : Int) * (2 : ℝ) ^ (-149 : Int) ≤
        (2 : ℝ) ^ (-52 : Int) * M :=
      mul_le_mul_of_nonneg_left hM (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
    exact le_trans hLoc (le_trans hCmp hMul)

private theorem two_pow_le_two_pow {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right Nat.zero_lt_two h

private theorem magnitudeUnits32_ge_pow_of_pos (m : Binary32) (hMag : m.magnitude ≠ 0) :
    2 ^ 925 ≤ Conversion.magnitudeUnits32 m := by
  unfold Conversion.magnitudeUnits32
  dsimp only
  by_cases hExp : m.magnitude / 2 ^ 23 = 0
  · rw [ite_eq_left hExp]
    have hFracPos : 1 ≤ m.magnitude % 2 ^ 23 := by omega
    calc
      2 ^ 925 = 1 * 2 ^ 925 := (Nat.one_mul _).symm
      _ ≤ (m.magnitude % 2 ^ 23) * 2 ^ 925 := Nat.mul_le_mul_right _ hFracPos
  · rw [ite_eq_right hExp]
    have hExpGe : 925 ≤ m.magnitude / 2 ^ 23 + 924 := by omega
    have hPow : 2 ^ 925 ≤ 2 ^ (m.magnitude / 2 ^ 23 + 924) := two_pow_le_two_pow hExpGe
    have hMant : 1 ≤ 2 ^ 23 + m.magnitude % 2 ^ 23 := by omega
    calc
      2 ^ 925 ≤ 2 ^ (m.magnitude / 2 ^ 23 + 924) := hPow
      _ = 1 * 2 ^ (m.magnitude / 2 ^ 23 + 924) := (Nat.one_mul _).symm
      _ ≤ (2 ^ 23 + m.magnitude % 2 ^ 23) * 2 ^ (m.magnitude / 2 ^ 23 + 924) :=
        Nat.mul_le_mul_right _ hMant

private theorem binary32_pos_ge_subnormal (m : Binary32) (hm : m.Finite)
    (hpos : 0 < numerical32 m) :
    (2 : ℝ) ^ (-149 : Int) ≤ (numerical32 m : ℝ) := by
  have hB : m.bits < (0x7f800000 : UInt32) := by
    rcases bits_lt_or_negZero_of_nonneg m hm (le_of_lt hpos) with h | rfl
    · exact h
    · exfalso
      have hz : numerical32 (⟨0x80000000⟩ : Binary32) = 0 := by decide
      linarith
  have hSign : UnpackedFloat.unpackSign (spec := Format.binary32) m.bits.toBitVec = 0#1 := by
    apply BitVec.eq_of_toNat_eq
    change (m.bits.toNat >>> 31) % 2 = 0
    rw [Nat.shiftRight_eq_div_pow]
    have : m.bits.toNat < 0x7f800000 := hB
    omega
  have hU := numerical32_units m hm
  rw [hSign] at hU
  have hSign0 : UnpackedFloat.Sign.ofBitVec 0#1 = .positive := rfl
  rw [hSign0, signCoefficient, one_mul] at hU
  have hMagNe : m.magnitude ≠ 0 := by
    intro h0
    have hBits0 : m.bits = 0 := by
      apply UInt32.toNat_inj.mp
      unfold Binary32.magnitude at h0
      rw [UInt32.toNat_and] at h0
      change m.bits.toNat &&& (2 ^ 31 - 1) = 0 at h0
      rw [Nat.and_two_pow_sub_one_eq_mod m.bits.toNat 31] at h0
      have : m.bits.toNat < 0x7f800000 := hB
      change m.bits.toNat = 0
      omega
    have hmZ : m = Binary32.zero := by
      cases m with
      | mk bits =>
        dsimp only at hBits0
        subst hBits0
        rfl
    rw [hmZ, zero32_val] at hpos
    exact lt_irrefl 0 hpos
  have hGe := magnitudeUnits32_ge_pow_of_pos m hMagNe
  have hQ : (2 : ℚ) ^ (-149 : Int) ≤ numerical32 m := by
    rw [hU]
    have hCast : ((2 ^ 925 : Nat) : ℚ) ≤ (Conversion.magnitudeUnits32 m : ℚ) :=
      Nat.cast_le.mpr hGe
    have hPowEq : ((2 ^ 925 : Nat) : ℚ) * (2 : ℚ) ^ (-1074 : Int) =
        (2 : ℚ) ^ (-149 : Int) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
        ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      rfl
    calc
      (2 : ℚ) ^ (-149 : Int) = ((2 ^ 925 : Nat) : ℚ) * (2 : ℚ) ^ (-1074 : Int) := hPowEq.symm
      _ ≤ (Conversion.magnitudeUnits32 m : ℚ) * (2 : ℚ) ^ (-1074 : Int) :=
        mul_le_mul_of_nonneg_right hCast (zpow_nonneg (by norm_num : (0 : ℚ) ≤ 2) _)
  have hR := rat_le_real hQ
  simpa only [Rat.cast_zpow, Rat.cast_ofNat] using hR

private theorem roundNearestEven_le_binary32_of_rel (m : Binary32) (hm : m.Finite)
    (hpos : 0 < numerical32 m) (x : ℝ)
    (hx : x ≤ (1 + (2 : ℝ) ^ (-45 : Int)) * (numerical32 m : ℝ)) :
    roundNearestEven Format.binary32 x ≤ (numerical32 m : ℝ) := by
  set y : ℝ := (numerical32 m : ℝ)
  have hyPos : 0 < y := by
    simpa only [Rat.cast_zero] using rat_lt_real hpos
  have hySub : (2 : ℝ) ^ (-149 : Int) ≤ y := binary32_pos_ge_subnormal m hm hpos
  by_cases hle : x ≤ y
  · calc
      roundNearestEven Format.binary32 x ≤ roundNearestEven Format.binary32 y :=
        roundNearestEven_mono Format.binary32 hle
      _ = y := roundNearestEven_exact32 m hm
  · have hyx : y < x := lt_of_not_ge hle
    have hxPos : 0 < x := lt_trans hyPos hyx
    have hUlpY := abs_le_two_pow_24_mul_ulp32 y
    rw [abs_of_pos hyPos] at hUlpY
    have hDiff : x - y < (1 / 2 : ℝ) * ulp Format.binary32 y := by
      have h1 : x - y ≤ (2 : ℝ) ^ (-45 : Int) * y := by linarith only [hx]
      have h2 : (2 : ℝ) ^ (-45 : Int) * y ≤
          (2 : ℝ) ^ (-45 : Int) * ((2 : ℝ) ^ (24 : Nat) * ulp Format.binary32 y) :=
        mul_le_mul_of_nonneg_left hUlpY (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      have hUlpPos : 0 < ulp Format.binary32 y := ulp_pos Format.binary32 y
      have hC : (2 : ℝ) ^ (-45 : Int) * (2 : ℝ) ^ (24 : Nat) < 1 / 2 := by norm_num
      have h3 : (2 : ℝ) ^ (-45 : Int) * ((2 : ℝ) ^ (24 : Nat) * ulp Format.binary32 y) <
          (1 / 2 : ℝ) * ulp Format.binary32 y := by
        rw [← mul_assoc]
        exact mul_lt_mul_of_pos_right hC hUlpPos
      exact lt_of_le_of_lt (le_trans h1 h2) h3
    set c : Int := cexp Format.binary32 y
    have hUlpEq : ulp Format.binary32 y = (2 : ℝ) ^ c := rfl
    have hTwoCPos : (0 : ℝ) < (2 : ℝ) ^ c := zpow_pos (by norm_num : (0 : ℝ) < 2) c
    have hTwoNegCPos : (0 : ℝ) < (2 : ℝ) ^ (-c) := zpow_pos (by norm_num : (0 : ℝ) < 2) (-c)
    have hExact := roundNearestEven_exact32 m hm
    set N : Int := nearestEvenInt (y * (2 : ℝ) ^ (-c))
    have hyEq : (N : ℝ) * (2 : ℝ) ^ c = y := hExact
    have hBySpec := binade_spec y (ne_of_gt hyPos)
    rw [abs_of_pos hyPos] at hBySpec
    have hByGe : (-149 : Int) ≤ binade y := by
      have h1 := binade_mono (zpow_pos (by norm_num : (0 : ℝ) < 2) (-149 : Int)) hySub
      rwa [binade_zpow] at h1
    have hcLe : c ≤ binade y + 1 := by
      dsimp only [c]
      rw [cexp_of_ne_local Format.binary32 (ne_of_gt hyPos)]
      change max (binade y + 1 - 24) (-149) ≤ binade y + 1
      omega
    set d : Nat := (binade y + 1 - c).toNat
    have hdEq : (d : Int) + c = binade y + 1 := by
      dsimp only [d]; omega
    have hTopEq : (2 : ℝ) ^ (binade y + 1) = ((2 ^ d : Nat) : ℝ) * (2 : ℝ) ^ c := by
      rw [← hdEq, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
      norm_cast
    have hNLt : N < (2 ^ d : Nat) := by
      by_contra hGe
      have hGeR : ((2 ^ d : Nat) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (not_lt.mp hGe)
      have hMul := mul_le_mul_of_nonneg_right hGeR (le_of_lt hTwoCPos)
      rw [hyEq, ← hTopEq] at hMul
      linarith only [hMul, hBySpec.2]
    have hN1Le : ((N + 1 : Int) : ℝ) ≤ ((2 ^ d : Nat) : ℝ) := by
      have hI : N + 1 ≤ ((2 ^ d : Nat) : Int) := Int.add_one_le_iff.mpr hNLt
      have hR := Int.cast_le (R := ℝ).mpr hI
      simpa only [Int.cast_natCast] using hR
    have hNextLe : y + (2 : ℝ) ^ c ≤ (2 : ℝ) ^ (binade y + 1) := by
      rw [hTopEq, ← hyEq, show (N : ℝ) * (2 : ℝ) ^ c + (2 : ℝ) ^ c =
        ((N + 1 : Int) : ℝ) * (2 : ℝ) ^ c by push_cast; ring]
      exact mul_le_mul_of_nonneg_right hN1Le (le_of_lt hTwoCPos)
    have hxLtTop : x < (2 : ℝ) ^ (binade y + 1) := by
      rw [hUlpEq] at hDiff
      linarith only [hDiff, hNextLe, hTwoCPos]
    have hBinX : binade x = binade y :=
      binade_eq_of_bounds x (binade y)
        (by rw [abs_of_pos hxPos]; exact le_trans hBySpec.1 (le_of_lt hyx))
        (by rw [abs_of_pos hxPos]; exact hxLtTop)
    have hCexpX : cexp Format.binary32 x = c := by
      dsimp only [c]
      rw [cexp_of_ne_local Format.binary32 (ne_of_gt hxPos),
        cexp_of_ne_local Format.binary32 (ne_of_gt hyPos), hBinX]
    have hScale : x * (2 : ℝ) ^ (-c) = (N : ℝ) + (x - y) * (2 : ℝ) ^ (-c) := by
      have hInv : (2 : ℝ) ^ c * (2 : ℝ) ^ (-c) = 1 := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
      calc
        x * (2 : ℝ) ^ (-c) = (y + (x - y)) * (2 : ℝ) ^ (-c) := by ring
        _ = (N : ℝ) * ((2 : ℝ) ^ c * (2 : ℝ) ^ (-c)) + (x - y) * (2 : ℝ) ^ (-c) := by
          rw [← hyEq]; ring
        _ = (N : ℝ) + (x - y) * (2 : ℝ) ^ (-c) := by rw [hInv, mul_one]
    have hFracPos : 0 < (x - y) * (2 : ℝ) ^ (-c) := mul_pos (by linarith only [hyx]) hTwoNegCPos
    have hFracLt : (x - y) * (2 : ℝ) ^ (-c) < 1 / 2 := by
      have hInv : (2 : ℝ) ^ c * (2 : ℝ) ^ (-c) = 1 := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
      rw [hUlpEq] at hDiff
      have hM := mul_lt_mul_of_pos_right hDiff hTwoNegCPos
      have hRhs : (1 / 2 : ℝ) * (2 : ℝ) ^ c * (2 : ℝ) ^ (-c) = 1 / 2 := by
        rw [mul_assoc, hInv, mul_one]
      linarith only [hM, hRhs]
    have hFl : ⌊x * (2 : ℝ) ^ (-c)⌋ = N := by
      rw [Int.floor_eq_iff, hScale]
      constructor <;> linarith only [hFracPos, hFracLt]
    have hNei : nearestEvenInt (x * (2 : ℝ) ^ (-c)) = N := by
      rw [nearestEvenInt_eq_floor_of_frac_lt_half _ (by rw [hFl, hScale]; linarith only [hFracLt]),
        hFl]
    unfold roundNearestEven
    rw [hCexpX, hNei, hyEq]

private theorem binary64_div_finite_error_24 (left right : Binary64) (leftFinite : left.Finite)
    (rightFinite : right.Finite) (nonzero : numerical64 right ≠ 0)
    (bound : |numerical64 left / numerical64 right| ≤ 16777216) :
    (left.div right).Finite ∧
      |numerical64 (left.div right) - numerical64 left / numerical64 right| ≤ 1 / 134217728 := by
  have leftNormal := (model_unpack_format Format.binary64 (by decide) left.bits.toBitVec
    ((model_decoded64_finite left).mpr leftFinite)).1
  have rightNormal := (model_unpack_format Format.binary64 (by decide) right.bits.toBitVec
    ((model_decoded64_finite right).mpr rightFinite)).1
  have power : (2 : ℚ) ^ (24 : Int) = 16777216 := by norm_num
  have localProof := model_div_dyadic_local Format.binary64 (decoded64 left) (decoded64 right)
    leftNormal rightNormal nonzero 24 (by simpa only [numerical64, power] using bound)
  have radius : 2 * (2 : ℚ) ^ (max ((24 : Int) + 1 - Format.binary64.mantissaBits)
      Format.binary64.minExponent) = 1 / 134217728 := by
    norm_num [Format.mantissaBits, Format.minExponent]
  have error : |unpackedValue (UnpackedFloat.div Format.binary64 (decoded64 left)
      (decoded64 right)) - numerical64 left / numerical64 right| ≤ 1 / 134217728 := by
    simpa only [numerical64, radius] using localProof.2
  have fits : ModelFits Format.binary64 (UnpackedFloat.div Format.binary64
      (decoded64 left) (decoded64 right)) := by
    apply model_fits_of_value_bound Format.binary64 _
      (model_normalized_finite _ _ localProof.1) 25 (by decide)
    have ht := abs_add_le
      (unpackedValue (UnpackedFloat.div Format.binary64 (decoded64 left) (decoded64 right)) -
        numerical64 left / numerical64 right) (numerical64 left / numerical64 right)
    have triangle : |unpackedValue (UnpackedFloat.div Format.binary64 (decoded64 left)
        (decoded64 right))| ≤ 1 / 134217728 + 16777216 := by
      have hs : unpackedValue (UnpackedFloat.div Format.binary64 (decoded64 left)
          (decoded64 right)) -
          numerical64 left / numerical64 right + numerical64 left / numerical64 right =
          unpackedValue (UnpackedFloat.div Format.binary64 (decoded64 left)
            (decoded64 right)) := by ring
      rw [hs] at ht
      exact le_trans ht (add_le_add error bound)
    exact le_trans triangle (by norm_num)
  have exactDecoded := model_div64_decoded left right leftFinite rightFinite localProof.1 fits
  constructor
  · apply (model_decoded64_finite _).mp
    rw [exactDecoded]
    exact model_normalized_finite _ _ localProof.1
  · unfold numerical64
    rw [exactDecoded]
    exact error

private theorem slotScale_lvEff_props (v64 a64 lv64 eps64 : Binary64)
    (hvF : v64.Finite) (haF : a64.Finite) (hlF : lv64.Finite) (heF : eps64.Finite)
    (hv0 : 0 ≤ numerical64 v64) (hvHi : numerical64 v64 ≤ 1024)
    (ha0 : 0 ≤ numerical64 a64) (haHi : numerical64 a64 ≤ 1024)
    (hl0 : 0 ≤ numerical64 lv64) (hlHi : numerical64 lv64 ≤ 1 / 4)
    (heLo : 1 / 100000 ≤ numerical64 eps64) (heHi : numerical64 eps64 ≤ 1) :
    let lvEff := ((PortableTrig.two64.mul lv64).mul a64).div ((a64.add v64).add eps64)
    let vR : ℝ := numerical64 v64
    let aR : ℝ := numerical64 a64
    let lR : ℝ := numerical64 lv64
    let eR : ℝ := numerical64 eps64
    lvEff.Finite ∧
      0 ≤ numerical64 lvEff ∧
      numerical64 lvEff ≤ 1 ∧
      |(numerical64 lvEff : ℝ) - 2 * lR * aR / (aR + vR + eR)| ≤ 1 / 6000000 := by
  intro lvEff vR aR lR eR
  have hvR0 : (0 : ℝ) ≤ vR := by simpa only [Rat.cast_zero] using rat_le_real hv0
  have hvRHi : vR ≤ 1024 := by simpa only [Rat.cast_ofNat] using rat_le_real hvHi
  have haR0 : (0 : ℝ) ≤ aR := by simpa only [Rat.cast_zero] using rat_le_real ha0
  have haRHi : aR ≤ 1024 := by simpa only [Rat.cast_ofNat] using rat_le_real haHi
  have hlR0 : (0 : ℝ) ≤ lR := by simpa only [Rat.cast_zero] using rat_le_real hl0
  have hlRHi : lR ≤ 1 / 4 := by
    have := rat_le_real hlHi; simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using this
  have heRLo : (1 / 100000 : ℝ) ≤ eR := by
    have := rat_le_real heLo; simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using this
  have heRHi : eR ≤ 1 := by simpa only [Rat.cast_one] using rat_le_real heHi
  have hAV := binary64_add_finite_error a64 v64 haF hvF
    (by rw [abs_le]; constructor <;> linarith only [ha0, hv0, haHi, hvHi])
  set av := a64.add v64
  have hAVLoc : |(numerical64 av : ℝ) - (aR + vR)| ≤ 1 / 4000000000000 := by
    have hR := binary64_add_roundNearestEven a64 v64 haF hvF hAV.1
    rw [hR]
    have hB : |aR + vR| ≤ (2 : ℝ) ^ (11 : Int) := by
      have h211 : (2 : ℝ) ^ (11 : Int) = 2048 := by norm_num
      rw [h211, abs_le]; constructor <;> linarith only [haR0, hvR0, haRHi, hvRHi]
    have hL := roundAt64_local (aR + vR) 11 hB (by omega)
    have hP : (2 : ℝ) ^ ((11 : Int) - 52) / 2 ≤ 1 / 4000000000000 := by norm_num
    exact le_trans hL hP
  have hAVGeA : numerical64 a64 ≤ numerical64 av := by
    apply real_le_rat
    have hR := binary64_add_roundNearestEven a64 v64 haF hvF hAV.1
    rw [hR]
    conv_lhs => rw [← roundNearestEven_exact64 a64 haF]
    exact roundNearestEven_mono Format.binary64 (le_add_of_nonneg_right hvR0)
  have hDen := binary64_add_finite_error av eps64 hAV.1 heF
    (by
      have h1 := abs_le.mp hAV.2
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, ha0, hv0, haHi, hvHi, heLo, heHi])
  set den := av.add eps64
  have hDenLoc : |(numerical64 den : ℝ) - (aR + vR + eR)| ≤ 1 / 1000000000000 := by
    have hR := binary64_add_roundNearestEven av eps64 hAV.1 heF hDen.1
    have h1 := abs_le.mp hAVLoc
    have hB : |(numerical64 av : ℝ) + eR| ≤ (2 : ℝ) ^ (12 : Int) := by
      have h212 : (2 : ℝ) ^ (12 : Int) = 4096 := by norm_num
      rw [h212, abs_le]
      constructor <;> linarith only [h1.1, h1.2, haR0, hvR0, haRHi, hvRHi, heRLo, heRHi]
    have hL := roundAt64_local ((numerical64 av : ℝ) + eR) 12 hB (by omega)
    have hP : (2 : ℝ) ^ ((12 : Int) - 52) / 2 ≤ 1 / 2000000000000 := by norm_num
    have hL2 := abs_le.mp (le_trans hL hP)
    rw [hR, abs_le]; constructor <;> linarith only [h1.1, h1.2, hL2.1, hL2.2]
  have hDenRLo : (1 / 200000 : ℝ) ≤ (numerical64 den : ℝ) := by
    have h1 := abs_le.mp hDenLoc
    linarith only [h1.1, haR0, hvR0, heRLo]
  have hDenQLo : (1 / 200000 : ℚ) ≤ numerical64 den := by
    apply real_le_rat
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hDenRLo
  have hDenGeA : numerical64 a64 ≤ numerical64 den := by
    apply real_le_rat
    have hR := binary64_add_roundNearestEven av eps64 hAV.1 heF hDen.1
    rw [hR]
    conv_lhs => rw [← roundNearestEven_exact64 a64 haF]
    have hAVGeAR : aR ≤ (numerical64 av : ℝ) := rat_le_real hAVGeA
    exact roundNearestEven_mono Format.binary64
      (by change aR ≤ (numerical64 av : ℝ) + eR; linarith only [hAVGeAR, heRLo])
  have hTwoLv := binary64_mul_finite_error PortableTrig.two64 lv64 two64_finite hlF
    (by rw [two64_val, abs_le]; constructor <;> linarith only [hl0, hlHi])
  set twoLv := PortableTrig.two64.mul lv64
  have hTwoLvLoc : |(numerical64 twoLv : ℝ) - 2 * lR| ≤ 1 / 9000000000000000 := by
    have hR := binary64_mul_roundNearestEven PortableTrig.two64 lv64 two64_finite hlF hTwoLv.1
    rw [two64_val, Rat.cast_ofNat] at hR
    rw [hR]
    have hB : |2 * lR| ≤ (2 : ℝ) ^ (0 : Int) := by
      rw [zpow_zero, abs_le]; constructor <;> linarith only [hlR0, hlRHi]
    have hL := roundAt64_local (2 * lR) 0 hB (by omega)
    have hP : (2 : ℝ) ^ ((0 : Int) - 52) / 2 ≤ 1 / 9000000000000000 := by norm_num
    exact le_trans hL hP
  have hTwoLv01 : 0 ≤ numerical64 twoLv ∧ numerical64 twoLv ≤ 1 := by
    have hR := binary64_mul_roundNearestEven PortableTrig.two64 lv64 two64_finite hlF hTwoLv.1
    rw [two64_val, Rat.cast_ofNat] at hR
    constructor
    · apply real_le_rat
      rw [Rat.cast_zero, hR]
      exact roundNearestEven_nonneg Format.binary64 (by change 0 ≤ 2 * lR; linarith only [hlR0])
    · apply real_le_rat
      rw [Rat.cast_one, hR, ← Rat.cast_one, ← one64_val,
        ← roundNearestEven_exact64 PortableTrig.one64 one64_finite, one64_val, Rat.cast_one]
      exact roundNearestEven_mono Format.binary64 (by change 2 * lR ≤ 1; linarith only [hlRHi])
  have hNum := binary64_mul_finite_error twoLv a64 hTwoLv.1 haF
    (by rw [abs_le]; constructor <;> nlinarith only [hTwoLv01.1, hTwoLv01.2, ha0, haHi])
  set num := twoLv.mul a64
  have hNumLoc : |(numerical64 num : ℝ) - 2 * lR * aR| ≤ 1 / 4000000000000 := by
    have hR := binary64_mul_roundNearestEven twoLv a64 hTwoLv.1 haF hNum.1
    have hT0 : (0 : ℝ) ≤ (numerical64 twoLv : ℝ) := by
      simpa only [Rat.cast_zero] using rat_le_real hTwoLv01.1
    have hT1 : (numerical64 twoLv : ℝ) ≤ 1 := by
      simpa only [Rat.cast_one] using rat_le_real hTwoLv01.2
    have hProdB : |(numerical64 twoLv : ℝ) * aR| ≤ (2 : ℝ) ^ (10 : Int) := by
      have h210 : (2 : ℝ) ^ (10 : Int) = 1024 := by norm_num
      rw [h210, abs_of_nonneg (mul_nonneg hT0 haR0)]
      nlinarith only [hT0, hT1, haR0, haRHi]
    have hL := roundAt64_local ((numerical64 twoLv : ℝ) * aR) 10 hProdB (by omega)
    have hLP : (2 : ℝ) ^ ((10 : Int) - 52) / 2 ≤ 1 / 8000000000000 := by norm_num
    have hL2 := abs_le.mp (le_trans hL hLP)
    have hMulErr : |((numerical64 twoLv : ℝ) - 2 * lR) * aR| ≤ 1 / 8500000000000 := by
      rw [abs_mul, abs_of_nonneg haR0]
      have h1 : |(numerical64 twoLv : ℝ) - 2 * lR| * aR ≤ (1 / 9000000000000000 : ℝ) * 1024 :=
        mul_le_mul hTwoLvLoc haRHi haR0 (by norm_num)
      have hP : (1 / 9000000000000000 : ℝ) * 1024 ≤ 1 / 8500000000000 := by norm_num
      exact le_trans h1 hP
    have hME := abs_le.mp (by rwa [sub_mul] at hMulErr)
    have hL2' := abs_le.mp (show |(numerical64 num : ℝ) - (numerical64 twoLv : ℝ) * aR| ≤
        1 / 8000000000000 by
      change |(numerical64 (twoLv.mul a64) : ℝ) -
        (numerical64 twoLv : ℝ) * (numerical64 a64 : ℝ)| ≤ _
      rw [hR]
      exact le_trans hL hLP)
    rw [abs_le]; constructor <;> linarith only [hL2'.1, hL2'.2, hME.1, hME.2]
  have hNum0A : 0 ≤ numerical64 num ∧ numerical64 num ≤ numerical64 a64 := by
    have hR := binary64_mul_roundNearestEven twoLv a64 hTwoLv.1 haF hNum.1
    have hT0 : (0 : ℝ) ≤ (numerical64 twoLv : ℝ) := by
      simpa only [Rat.cast_zero] using rat_le_real hTwoLv01.1
    have hT1 : (numerical64 twoLv : ℝ) ≤ 1 := by
      simpa only [Rat.cast_one] using rat_le_real hTwoLv01.2
    constructor
    · apply real_le_rat
      rw [Rat.cast_zero, hR]
      exact roundNearestEven_nonneg Format.binary64 (mul_nonneg hT0 haR0)
    · apply real_le_rat
      rw [hR]
      conv_rhs => rw [← roundNearestEven_exact64 a64 haF]
      exact roundNearestEven_mono Format.binary64 (mul_le_of_le_one_left haR0 hT1)
  have hDenQPos : (0 : ℚ) < numerical64 den := lt_of_lt_of_le (by norm_num) hDenQLo
  have hDiv := binary64_div_finite_error num den hNum.1 hDen.1 (ne_of_gt hDenQPos)
    (by
      have hQ0 : 0 ≤ numerical64 num / numerical64 den := div_nonneg hNum0A.1 (le_of_lt hDenQPos)
      have hQ1 : numerical64 num / numerical64 den ≤ 1 :=
        (div_le_iff₀ hDenQPos).mpr (by linarith only [hNum0A.2, hDenGeA])
      rw [abs_of_nonneg hQ0]; linarith only [hQ1])
  have hDenRPos : (0 : ℝ) < (numerical64 den : ℝ) := lt_of_lt_of_le (by norm_num) hDenRLo
  have hQ0 : (0 : ℝ) ≤ (numerical64 num : ℝ) / (numerical64 den : ℝ) :=
    div_nonneg (by simpa only [Rat.cast_zero] using rat_le_real hNum0A.1) (le_of_lt hDenRPos)
  have hQ1 : (numerical64 num : ℝ) / (numerical64 den : ℝ) ≤ 1 :=
    (div_le_iff₀ hDenRPos).mpr (by
      have h1 : (numerical64 num : ℝ) ≤ aR := rat_le_real hNum0A.2
      have h2 : aR ≤ (numerical64 den : ℝ) := rat_le_real hDenGeA
      linarith only [h1, h2])
  have hDivR := binary64_div_roundNearestEven num den hNum.1 hDen.1 (ne_of_gt hDenQPos) hDiv.1
  have hLv0 : 0 ≤ numerical64 lvEff := by
    apply real_le_rat
    rw [Rat.cast_zero]
    exact hDivR ▸ roundNearestEven_nonneg Format.binary64 hQ0
  have hLv1 : numerical64 lvEff ≤ 1 := by
    apply real_le_rat
    rw [Rat.cast_one]
    calc
      (numerical64 lvEff : ℝ) = roundNearestEven Format.binary64
          ((numerical64 num : ℝ) / (numerical64 den : ℝ)) := hDivR
      _ ≤ roundNearestEven Format.binary64 (1 : ℝ) := roundNearestEven_mono Format.binary64 hQ1
      _ = 1 := by
        simpa only [one64_val, Rat.cast_one] using
          roundNearestEven_exact64 PortableTrig.one64 one64_finite
  refine ⟨hDiv.1, hLv0, hLv1, ?_⟩
  set lvEffR : ℝ := 2 * lR * aR / (aR + vR + eR)
  have hD0Pos : 0 < aR + vR + eR := by linarith only [haR0, hvR0, heRLo]
  have hRound := roundAt64_local ((numerical64 num : ℝ) / (numerical64 den : ℝ)) 0
    (by rw [zpow_zero, abs_of_nonneg hQ0]; exact hQ1) (by omega)
  have hRoundB : |(numerical64 lvEff : ℝ) - (numerical64 num : ℝ) / (numerical64 den : ℝ)| ≤
      1 / 8000000000000000 := by
    change |roundNearestEven Format.binary64 ((numerical64 num : ℝ) / (numerical64 den : ℝ)) -
      (numerical64 num : ℝ) / (numerical64 den : ℝ)| ≤ _ at hRound
    rw [← hDivR] at hRound
    have hP : (2 : ℝ) ^ ((0 : Int) - 52) / 2 ≤ 1 / 8000000000000000 := by norm_num
    exact le_trans hRound hP
  have hLvExact : 0 ≤ lvEffR ∧ lvEffR ≤ 1 / 2 := by
    dsimp only [lvEffR]
    refine ⟨div_nonneg (by nlinarith only [hlR0, haR0]) (le_of_lt hD0Pos),
      (div_le_iff₀ hD0Pos).mpr (by nlinarith only [hlRHi, haR0, hvR0, heRLo])⟩
  have hSplit : (numerical64 num : ℝ) / (numerical64 den : ℝ) - lvEffR =
      ((numerical64 num : ℝ) - 2 * lR * aR) / (numerical64 den : ℝ) +
        lvEffR * ((aR + vR + eR) - (numerical64 den : ℝ)) / (numerical64 den : ℝ) := by
    dsimp only [lvEffR]
    field_simp [ne_of_gt hD0Pos, ne_of_gt hDenRPos]
    ring
  have hTerm1 : |((numerical64 num : ℝ) - 2 * lR * aR) / (numerical64 den : ℝ)| ≤
      1 / 20000000 := by
    rw [abs_div, abs_of_pos hDenRPos, div_le_iff₀ hDenRPos]
    linarith only [hNumLoc, hDenRLo]
  have hTerm2 : |lvEffR * ((aR + vR + eR) - (numerical64 den : ℝ)) / (numerical64 den : ℝ)| ≤
      1 / 10000000 := by
    rw [abs_div, abs_mul, abs_of_nonneg hLvExact.1, abs_of_pos hDenRPos, abs_sub_comm,
      div_le_iff₀ hDenRPos]
    have hM1 : lvEffR * |(numerical64 den : ℝ) - (aR + vR + eR)| ≤
        (1 / 2 : ℝ) * (1 / 1000000000000) :=
      mul_le_mul hLvExact.2 hDenLoc (abs_nonneg _) (by norm_num)
    linarith only [hM1, hDenRLo]
  have hTri := abs_add_le
    ((numerical64 lvEff : ℝ) - (numerical64 num : ℝ) / (numerical64 den : ℝ))
    ((numerical64 num : ℝ) / (numerical64 den : ℝ) - lvEffR)
  rw [sub_add_sub_cancel] at hTri
  have hTri2 := abs_add_le
    (((numerical64 num : ℝ) - 2 * lR * aR) / (numerical64 den : ℝ))
    (lvEffR * ((aR + vR + eR) - (numerical64 den : ℝ)) / (numerical64 den : ℝ))
  rw [← hSplit] at hTri2
  linarith only [hTri, hTri2, hRoundB, hTerm1, hTerm2]

end Internal

open Internal

theorem slotScaleUpdate32_props (cfg : Acorn.Cslu.Config) (vOld ag : Binary32) :
    (slotScaleUpdate32 cfg vOld ag).Finite ∧
      0 ≤ numerical32 (slotScaleUpdate32 cfg vOld ag) ∧
      slotScaleUpdate32 cfg vOld .zero = admitNonneg32 vOld ∧
      slotScaleUpdate32 cfg vOld ⟨0x80000000⟩ = admitNonneg32 vOld ∧
      (vOld.Finite → 0 ≤ numerical32 vOld →
        numerical32 (slotScaleUpdate32 cfg vOld .zero) = numerical32 vOld) := by
  have hRet : (slotScaleUpdate32 cfg vOld ag).Finite ∧
      0 ≤ numerical32 (slotScaleUpdate32 cfg vOld ag) := by
    unfold slotScaleUpdate32
    dsimp only
    split
    · exact ⟨(admitNonneg32_props vOld).1, (admitNonneg32_props vOld).2.1⟩
    · exact ⟨(admitNonneg32_props _).1, (admitNonneg32_props _).2.1⟩
  have hZ : slotScaleUpdate32 cfg vOld .zero = admitNonneg32 vOld := by
    unfold slotScaleUpdate32; dsimp only
    have hAd0 : admitNonneg32 .zero = .zero := by decide
    rw [hAd0]; simp
  have hNZ : slotScaleUpdate32 cfg vOld ⟨0x80000000⟩ = admitNonneg32 vOld := by
    unfold slotScaleUpdate32; dsimp only
    have hAd0 : admitNonneg32 ⟨0x80000000⟩ = .zero := by decide
    rw [hAd0]; simp
  refine ⟨hRet.1, hRet.2, hZ, hNZ, fun hv hnn => ?_⟩
  rw [hZ]
  exact (admitNonneg32_props vOld).2.2.2 hv hnn

theorem slotScaleUpdate32_universal (cfg : Acorn.Cslu.Config) (vOld ag : Binary32)
    (hlF : cfg.lv.Finite) (hl0 : 0 ≤ numerical32 cfg.lv) (hlHi : numerical32 cfg.lv ≤ 1 / 4)
    (heF : cfg.epsSlot.Finite) (heLo : 1 / 100000 ≤ numerical32 cfg.epsSlot)
    (heHi : numerical32 cfg.epsSlot ≤ 1)
    (hv : vOld.Finite) (hv0 : 0 ≤ numerical32 vOld) (hvHi : numerical32 vOld ≤ 1024)
    (ha : ag.Finite) (ha0 : 0 ≤ numerical32 ag) (haHi : numerical32 ag ≤ 1024) :
    let res := slotScaleUpdate32 cfg vOld ag
    let v : ℝ := numerical32 vOld
    let a : ℝ := numerical32 ag
    let l : ℝ := numerical32 cfg.lv
    let e : ℝ := numerical32 cfg.epsSlot
    let lvEff : ℝ := 2 * l * a / (a + v + e)
    numerical32 ag ≤ numerical32 res ∧
      numerical32 res ≤ max (numerical32 vOld) (numerical32 ag) ∧
      |(numerical32 res : ℝ) - max a ((1 - lvEff) * v + lvEff * a)| ≤ 1 / 1000 := by
  intro res vR aR lR eR lvEffR
  have hvAd := admitNonneg32_props vOld
  have haAd := admitNonneg32_props ag
  have hlAd := admitNonneg32_props cfg.lv
  have heAd := admitNonneg32_props cfg.epsSlot
  have hvEq := hvAd.2.2.2 hv hv0
  have haEq := haAd.2.2.2 ha ha0
  have hlEq := hlAd.2.2.2 hlF hl0
  have heEq := heAd.2.2.2 heF (le_trans (by norm_num) heLo)
  have hvR0 : (0 : ℝ) ≤ vR := by simpa only [Rat.cast_zero] using rat_le_real hv0
  have hvRHi : vR ≤ 1024 := by simpa only [Rat.cast_ofNat] using rat_le_real hvHi
  have haR0 : (0 : ℝ) ≤ aR := by simpa only [Rat.cast_zero] using rat_le_real ha0
  have haRHi : aR ≤ 1024 := by simpa only [Rat.cast_ofNat] using rat_le_real haHi
  unfold res slotScaleUpdate32; dsimp only
  split
  · rename_i hAz
    have hA0 : admitNonneg32 ag = .zero := beq_iff_eq.mp hAz
    have hAgQ0 : numerical32 ag = 0 := by rw [← haEq, hA0, zero32_val]
    have hAgR0 : aR = 0 := by dsimp only [aR]; rw [hAgQ0, Rat.cast_zero]
    rw [hvEq]
    refine ⟨by rw [hAgQ0]; exact hv0, le_max_left _ _, ?_⟩
    have hLv0 : lvEffR = 0 := by dsimp only [lvEffR]; rw [hAgR0]; simp
    rw [hAgR0, hLv0, sub_zero, one_mul, zero_mul, add_zero, max_eq_right hvR0, sub_self, abs_zero]
    norm_num
  · rename_i hAnz
    have haPosQ : 0 < numerical32 ag := by
      by_contra hLe
      have hEq0 : numerical32 ag = 0 := le_antisymm (not_lt.mp hLe) ha0
      have hAdEq0 : numerical32 (admitNonneg32 ag) = 0 := by rw [haEq, hEq0]
      have hBits := admitNonneg32_bits_lt ag
      rcases zero_or_negZero_of_numerical_eq_zero (admitNonneg32 ag) haAd.1 hAdEq0 with hZ | hNZ
      · exact hAnz (beq_iff_eq.mpr hZ)
      · rw [hNZ] at hBits
        exact absurd hBits (by decide)
    set v := admitNonneg32 vOld
    set a := admitNonneg32 ag
    set lvW := admitNonneg32 cfg.lv
    set epsW := admitNonneg32 cfg.epsSlot
    set v64 := Conversion.widen v
    set a64 := Conversion.widen a
    set lv64 := Conversion.widen lvW
    set eps64 := Conversion.widen epsW
    have hv64F := Conversion.widen_finite v hvAd.1
    have ha64F := Conversion.widen_finite a haAd.1
    have hLv64F := Conversion.widen_finite lvW hlAd.1
    have hEps64F := Conversion.widen_finite epsW heAd.1
    have hv64V : numerical64 v64 = numerical32 vOld := (numerical_widen_exact v hvAd.1).trans hvEq
    have ha64V : numerical64 a64 = numerical32 ag := (numerical_widen_exact a haAd.1).trans haEq
    have hLv64V : numerical64 lv64 = numerical32 cfg.lv :=
      (numerical_widen_exact lvW hlAd.1).trans hlEq
    have hEps64V : numerical64 eps64 = numerical32 cfg.epsSlot :=
      (numerical_widen_exact epsW heAd.1).trans heEq
    have hLvProps := slotScale_lvEff_props v64 a64 lv64 eps64 hv64F ha64F hLv64F hEps64F
      (hv64V ▸ hv0) (hv64V ▸ hvHi) (ha64V ▸ ha0) (ha64V ▸ haHi)
      (hLv64V ▸ hl0) (hLv64V ▸ hlHi) (hEps64V ▸ heLo) (hEps64V ▸ heHi)
    set lvEff := ((PortableTrig.two64.mul lv64).mul a64).div ((a64.add v64).add eps64)
    have hLvEffF : lvEff.Finite := hLvProps.1
    have hLvEff0 : 0 ≤ numerical64 lvEff := hLvProps.2.1
    have hLvEff1 : numerical64 lvEff ≤ 1 := hLvProps.2.2.1
    have hLvEffErr : |(numerical64 lvEff : ℝ) - lvEffR| ≤ 1 / 6000000 := by
      simpa only [lvEffR, vR, aR, lR, eR, hv64V, ha64V, hLv64V, hEps64V] using hLvProps.2.2.2
    have hLvEffR0 : (0 : ℝ) ≤ (numerical64 lvEff : ℝ) := by
      simpa only [Rat.cast_zero] using rat_le_real hLvEff0
    have hLvEffR1 : (numerical64 lvEff : ℝ) ≤ 1 := by
      simpa only [Rat.cast_one] using rat_le_real hLvEff1
    have hOm := binary64_sub_finite_error PortableTrig.one64 lvEff one64_finite hLvEffF
      (by rw [one64_val, abs_le]; constructor <;> linarith only [hLvEff0, hLvEff1])
    set om := PortableTrig.one64.sub lvEff
    have hOm01 : 0 ≤ numerical64 om ∧ numerical64 om ≤ 1 := by
      have hR := binary64_sub_roundNearestEven PortableTrig.one64 lvEff one64_finite hLvEffF hOm.1
      rw [one64_val, Rat.cast_one] at hR
      constructor
      · apply real_le_rat
        rw [Rat.cast_zero, hR]
        exact roundNearestEven_nonneg Format.binary64 (by linarith only [hLvEffR1])
      · apply real_le_rat
        rw [Rat.cast_one, hR]
        calc
          roundNearestEven Format.binary64 (1 - (numerical64 lvEff : ℝ))
              ≤ roundNearestEven Format.binary64 (1 : ℝ) :=
            roundNearestEven_mono Format.binary64 (by linarith only [hLvEffR0])
          _ = 1 := by
            simpa only [one64_val, Rat.cast_one] using
              roundNearestEven_exact64 PortableTrig.one64 one64_finite
    have hOmLoc : |(numerical64 om : ℝ) - (1 - (numerical64 lvEff : ℝ))| ≤
        (2 : ℝ) ^ (-53 : Int) := by
      have hR := binary64_sub_roundNearestEven PortableTrig.one64 lvEff one64_finite hLvEffF hOm.1
      rw [one64_val, Rat.cast_one] at hR
      rw [hR]
      have hB : |1 - (numerical64 lvEff : ℝ)| ≤ (2 : ℝ) ^ (0 : Int) := by
        rw [zpow_zero, abs_le]; constructor <;> linarith only [hLvEffR0, hLvEffR1]
      have hL := roundAt64_local (1 - (numerical64 lvEff : ℝ)) 0 hB (by omega)
      have hP : (2 : ℝ) ^ ((0 : Int) - 52) / 2 = (2 : ℝ) ^ (-53 : Int) := by norm_num
      exact hP ▸ hL
    have hOmR0 : (0 : ℝ) ≤ (numerical64 om : ℝ) := by
      simpa only [Rat.cast_zero] using rat_le_real hOm01.1
    have hOmR1 : (numerical64 om : ℝ) ≤ 1 := by
      simpa only [Rat.cast_one] using rat_le_real hOm01.2
    have hMv := binary64_mul_finite_error om v64 hOm.1 hv64F
      (by rw [hv64V, abs_le]; constructor <;> nlinarith only [hOm01.1, hOm01.2, hv0, hvHi])
    have hMa := binary64_mul_finite_error lvEff a64 hLvEffF ha64F
      (by rw [ha64V, abs_le]; constructor <;> nlinarith only [hLvEff0, hLvEff1, ha0, haHi])
    set mv := om.mul v64
    set ma := lvEff.mul a64
    have hMv0 : (0 : ℝ) ≤ (numerical64 mv : ℝ) ∧ (numerical64 mv : ℝ) ≤ 1024 := by
      have hR := binary64_mul_roundNearestEven om v64 hOm.1 hv64F hMv.1
      rw [hv64V] at hR
      constructor
      · rw [hR]; exact roundNearestEven_nonneg Format.binary64 (mul_nonneg hOmR0 hvR0)
      · rw [hR]
        have h1024 := roundNearestEven_zpow Format.binary64 10 (by decide)
        have h210 : (2 : ℝ) ^ (10 : Int) = 1024 := by norm_num
        rw [h210] at h1024
        rw [← h1024]
        exact roundNearestEven_mono Format.binary64 (by nlinarith only [hOmR0, hOmR1, hvR0, hvRHi])
    have hMa0 : (0 : ℝ) ≤ (numerical64 ma : ℝ) ∧ (numerical64 ma : ℝ) ≤ 1024 := by
      have hR := binary64_mul_roundNearestEven lvEff a64 hLvEffF ha64F hMa.1
      rw [ha64V] at hR
      constructor
      · rw [hR]; exact roundNearestEven_nonneg Format.binary64 (mul_nonneg hLvEffR0 haR0)
      · rw [hR]
        have h1024 := roundNearestEven_zpow Format.binary64 10 (by decide)
        have h210 : (2 : ℝ) ^ (10 : Int) = 1024 := by norm_num
        rw [h210] at h1024
        rw [← h1024]
        exact roundNearestEven_mono Format.binary64
          (by nlinarith only [hLvEffR0, hLvEffR1, haR0, haRHi])
    have hVDec := binary64_add_finite_error mv ma hMv.1 hMa.1
      (by
        have h1 : (0 : ℚ) ≤ numerical64 mv :=
          real_le_rat (by simpa only [Rat.cast_zero] using hMv0.1)
        have h2 : numerical64 mv ≤ 1024 :=
          real_le_rat (by simpa only [Rat.cast_ofNat] using hMv0.2)
        have h3 : (0 : ℚ) ≤ numerical64 ma :=
          real_le_rat (by simpa only [Rat.cast_zero] using hMa0.1)
        have h4 : numerical64 ma ≤ 1024 :=
          real_le_rat (by simpa only [Rat.cast_ofNat] using hMa0.2)
        rw [abs_le]; constructor <;> linarith only [h1, h2, h3, h4])
    set vDec := mv.add ma
    set m : Binary32 := if v.less a then a else v
    have hmF : m.Finite := by dsimp only [m]; split <;> [exact haAd.1; exact hvAd.1]
    have hmVal : numerical32 m = max (numerical32 vOld) (numerical32 ag) := by
      dsimp only [m]
      rw [numerical32_less v a hvAd.1 haAd.1, hvEq, haEq]
      split
      · rename_i hLt
        rw [decide_eq_true_eq] at hLt
        rw [haEq, max_eq_right (le_of_lt hLt)]
      · rename_i hNotLt
        rw [decide_eq_true_eq] at hNotLt
        rw [hvEq, max_eq_left (not_lt.mp hNotLt)]
    have hmPosQ : 0 < numerical32 m := by rw [hmVal]; exact lt_of_lt_of_le haPosQ (le_max_right _ _)
    set mR : ℝ := (numerical32 m : ℝ)
    have hmRVal : mR = max vR aR := by
      dsimp only [mR, vR, aR]; rw [hmVal]; exact Rat.cast_max _ _
    have hmSub : (2 : ℝ) ^ (-149 : Int) ≤ mR := binary32_pos_ge_subnormal m hmF hmPosQ
    have hmRPos : 0 < mR := by simpa only [Rat.cast_zero] using rat_lt_real hmPosQ
    have hvLeM : vR ≤ mR := by rw [hmRVal]; exact le_max_left _ _
    have haLeM : aR ≤ mR := by rw [hmRVal]; exact le_max_right _ _
    have hmRHi : mR ≤ 1024 := by rw [hmRVal]; exact max_le hvRHi haRHi
    have hMvRel : (numerical64 mv : ℝ) ≤
        (numerical64 om : ℝ) * mR + (2 : ℝ) ^ (-52 : Int) * mR := by
      have hR := binary64_mul_roundNearestEven om v64 hOm.1 hv64F hMv.1
      rw [hv64V] at hR
      have hProdB : |(numerical64 om : ℝ) * vR| ≤ 2 * mR := by
        rw [abs_of_nonneg (mul_nonneg hOmR0 hvR0)]
        nlinarith only [hOmR0, hOmR1, hvR0, hvLeM, hmRPos]
      have hE := abs_le.mp (roundAt64_le_rel_of_bound hmSub hProdB)
      rw [← hR] at hE
      have hOmV : (numerical64 om : ℝ) * vR ≤ (numerical64 om : ℝ) * mR :=
        mul_le_mul_of_nonneg_left hvLeM hOmR0
      linarith only [hE.2, hOmV]
    have hMaRel : (numerical64 ma : ℝ) ≤
        (numerical64 lvEff : ℝ) * mR + (2 : ℝ) ^ (-52 : Int) * mR := by
      have hR := binary64_mul_roundNearestEven lvEff a64 hLvEffF ha64F hMa.1
      rw [ha64V] at hR
      have hProdB : |(numerical64 lvEff : ℝ) * aR| ≤ 2 * mR := by
        rw [abs_of_nonneg (mul_nonneg hLvEffR0 haR0)]
        nlinarith only [hLvEffR0, hLvEffR1, haR0, haLeM, hmRPos]
      have hE := abs_le.mp (roundAt64_le_rel_of_bound hmSub hProdB)
      rw [← hR] at hE
      have hLvA : (numerical64 lvEff : ℝ) * aR ≤ (numerical64 lvEff : ℝ) * mR :=
        mul_le_mul_of_nonneg_left haLeM hLvEffR0
      linarith only [hE.2, hLvA]
    have hSumRel : (numerical64 mv : ℝ) + (numerical64 ma : ℝ) ≤
        (1 + (2 : ℝ) ^ (-53 : Int) + 2 * (2 : ℝ) ^ (-52 : Int)) * mR := by
      have hOmSum : (numerical64 om : ℝ) + (numerical64 lvEff : ℝ) ≤
          1 + (2 : ℝ) ^ (-53 : Int) := by
        have h1 := abs_le.mp hOmLoc; linarith only [h1.2]
      have hM := mul_le_mul_of_nonneg_right hOmSum (le_of_lt hmRPos)
      linarith only [hMvRel, hMaRel, hM]
    have hVDecRel : (numerical64 vDec : ℝ) ≤ (1 + (2 : ℝ) ^ (-45 : Int)) * mR := by
      have hR := binary64_add_roundNearestEven mv ma hMv.1 hMa.1 hVDec.1
      have hC1 : (1 + (2 : ℝ) ^ (-53 : Int) + 2 * (2 : ℝ) ^ (-52 : Int)) ≤ 2 := by norm_num
      have hSumB : |(numerical64 mv : ℝ) + (numerical64 ma : ℝ)| ≤ 2 * mR := by
        rw [abs_of_nonneg (add_nonneg hMv0.1 hMa0.1)]
        exact le_trans hSumRel (mul_le_mul_of_nonneg_right hC1 (le_of_lt hmRPos))
      have hE := abs_le.mp (roundAt64_le_rel_of_bound hmSub hSumB)
      rw [← hR] at hE
      have hC2 : (1 + (2 : ℝ) ^ (-53 : Int) + 2 * (2 : ℝ) ^ (-52 : Int)) +
          (2 : ℝ) ^ (-52 : Int) ≤ 1 + (2 : ℝ) ^ (-45 : Int) := by norm_num
      have hM2 := mul_le_mul_of_nonneg_right hC2 (le_of_lt hmRPos)
      linarith only [hE.2, hSumRel, hM2]
    set vNew := if vDec.less a64 then a64 else vDec
    have hVNewF : vNew.Finite := by
      dsimp only [vNew]; split <;> [exact ha64F; exact hVDec.1]
    have hVNewVal : (numerical64 vNew : ℝ) = max aR (numerical64 vDec : ℝ) := by
      dsimp only [vNew]
      rw [numerical64_less vDec a64 hVDec.1 ha64F]
      split
      · rename_i hLt
        rw [decide_eq_true_eq, ha64V] at hLt
        have hLtR : (numerical64 vDec : ℝ) < aR := rat_lt_real hLt
        rw [ha64V, max_eq_left (le_of_lt hLtR)]
      · rename_i hNotLt
        rw [decide_eq_true_eq, ha64V] at hNotLt
        have hGeR : aR ≤ (numerical64 vDec : ℝ) := rat_le_real (not_lt.mp hNotLt)
        rw [max_eq_right hGeR]
    have hVNewGeA : numerical32 ag ≤ numerical64 vNew := by
      apply real_le_rat
      rw [hVNewVal]
      exact le_max_left _ _
    have hVNewRel : (numerical64 vNew : ℝ) ≤ (1 + (2 : ℝ) ^ (-45 : Int)) * mR := by
      rw [hVNewVal]
      have hALe : aR ≤ (1 + (2 : ℝ) ^ (-45 : Int)) * mR := by
        have h1 : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ (-45 : Int) := by norm_num
        calc
          aR ≤ mR := haLeM
          _ = 1 * mR := (one_mul _).symm
          _ ≤ (1 + (2 : ℝ) ^ (-45 : Int)) * mR :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt hmRPos)
      exact max_le hALe hVDecRel
    have hVNewLe : numerical64 vNew ≤ 2048 := by
      apply real_le_rat
      have hC : (1 + (2 : ℝ) ^ (-45 : Int)) * 1024 ≤ (2048 : ℝ) := by norm_num
      have h1 : (numerical64 vNew : ℝ) ≤ (1 + (2 : ℝ) ^ (-45 : Int)) * 1024 :=
        le_trans hVNewRel (mul_le_mul_of_nonneg_left hmRHi (by norm_num))
      simpa only [Rat.cast_ofNat] using le_trans h1 hC
    have hNar := cslu_b64_to_b32_nonneg_of_nonneg vNew hVNewF (le_trans ha0 hVNewGeA) hVNewLe
    rw [hNar.2.2.2]
    have hResGe : numerical32 ag ≤ numerical32 (Conversion.narrow vNew) := by
      apply real_le_rat
      rw [narrow_roundNearestEven vNew hVNewF hNar.1, ← roundNearestEven_exact32 ag ha]
      exact roundNearestEven_mono Format.binary32 (rat_le_real hVNewGeA)
    have hResLe : numerical32 (Conversion.narrow vNew) ≤
        max (numerical32 vOld) (numerical32 ag) := by
      rw [← hmVal]
      apply real_le_rat
      rw [narrow_roundNearestEven vNew hVNewF hNar.1]
      exact roundNearestEven_le_binary32_of_rel m hmF hmPosQ (numerical64 vNew : ℝ) hVNewRel
    refine ⟨hResGe, hResLe, ?_⟩
    have hVDecErr : |(numerical64 vDec : ℝ) - ((1 - lvEffR) * vR + lvEffR * aR)| ≤
        1 / 2000 := by
      have hMvE : |(numerical64 mv : ℝ) - (numerical64 om : ℝ) * vR| ≤
          (2 : ℝ) ^ (-41 : Int) := by
        have hR := binary64_mul_roundNearestEven om v64 hOm.1 hv64F hMv.1
        rw [hv64V] at hR
        rw [hR]
        have hB : |(numerical64 om : ℝ) * vR| ≤ (2 : ℝ) ^ (10 : Int) := by
          have h210 : (2 : ℝ) ^ (10 : Int) = 1024 := by norm_num
          rw [h210, abs_of_nonneg (mul_nonneg hOmR0 hvR0)]
          nlinarith only [hOmR0, hOmR1, hvR0, hvRHi]
        have hL := roundAt64_local ((numerical64 om : ℝ) * vR) 10 hB (by omega)
        have hP : (2 : ℝ) ^ ((10 : Int) - 52) / 2 ≤ (2 : ℝ) ^ (-41 : Int) := by norm_num
        exact le_trans hL hP
      have hMaE : |(numerical64 ma : ℝ) - (numerical64 lvEff : ℝ) * aR| ≤
          (2 : ℝ) ^ (-41 : Int) := by
        have hR := binary64_mul_roundNearestEven lvEff a64 hLvEffF ha64F hMa.1
        rw [ha64V] at hR
        rw [hR]
        have hB : |(numerical64 lvEff : ℝ) * aR| ≤ (2 : ℝ) ^ (10 : Int) := by
          have h210 : (2 : ℝ) ^ (10 : Int) = 1024 := by norm_num
          rw [h210, abs_of_nonneg (mul_nonneg hLvEffR0 haR0)]
          nlinarith only [hLvEffR0, hLvEffR1, haR0, haRHi]
        have hL := roundAt64_local ((numerical64 lvEff : ℝ) * aR) 10 hB (by omega)
        have hP : (2 : ℝ) ^ ((10 : Int) - 52) / 2 ≤ (2 : ℝ) ^ (-41 : Int) := by norm_num
        exact le_trans hL hP
      have hAddE : |(numerical64 vDec : ℝ) -
          ((numerical64 mv : ℝ) + (numerical64 ma : ℝ))| ≤ (2 : ℝ) ^ (-41 : Int) := by
        have hR := binary64_add_roundNearestEven mv ma hMv.1 hMa.1 hVDec.1
        rw [hR]
        have hB : |(numerical64 mv : ℝ) + (numerical64 ma : ℝ)| ≤ (2 : ℝ) ^ (11 : Int) := by
          have h211 : (2 : ℝ) ^ (11 : Int) = 2048 := by norm_num
          rw [h211, abs_of_nonneg (add_nonneg hMv0.1 hMa0.1)]
          linarith only [hMv0.2, hMa0.2]
        have hL := roundAt64_local ((numerical64 mv : ℝ) + (numerical64 ma : ℝ)) 11 hB
          (by omega)
        have hP : (2 : ℝ) ^ ((11 : Int) - 52) / 2 ≤ (2 : ℝ) ^ (-41 : Int) := by norm_num
        exact le_trans hL hP
      have hOmLocRat : |(numerical64 om : ℝ) - (1 - (numerical64 lvEff : ℝ))| ≤
          1 / 8000000000000000 :=
        le_trans hOmLoc (by norm_num)
      have hOmDiff : |(numerical64 om : ℝ) - (1 - lvEffR)| ≤
          1 / 8000000000000000 + 1 / 6000000 := by
        have h1 := abs_le.mp hOmLocRat
        have h2 := abs_le.mp hLvEffErr
        rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
      have hExactSplit :
          (numerical64 om : ℝ) * vR + (numerical64 lvEff : ℝ) * aR -
            ((1 - lvEffR) * vR + lvEffR * aR) =
          ((numerical64 om : ℝ) - (1 - lvEffR)) * vR +
            ((numerical64 lvEff : ℝ) - lvEffR) * aR := by
        ring
      have hAlg : |((numerical64 om : ℝ) * vR + (numerical64 lvEff : ℝ) * aR) -
          ((1 - lvEffR) * vR + lvEffR * aR)| ≤
          (1 / 8000000000000000 + 1 / 6000000) * 1024 + (1 / 6000000) * 1024 := by
        rw [hExactSplit]
        have hT := abs_add_le
          (((numerical64 om : ℝ) - (1 - lvEffR)) * vR)
          (((numerical64 lvEff : ℝ) - lvEffR) * aR)
        rw [abs_mul, abs_mul, abs_of_nonneg hvR0, abs_of_nonneg haR0] at hT
        have h1 : |(numerical64 om : ℝ) - (1 - lvEffR)| * vR ≤
            (1 / 8000000000000000 + 1 / 6000000) * 1024 :=
          mul_le_mul hOmDiff hvRHi hvR0 (by norm_num)
        have h2 : |(numerical64 lvEff : ℝ) - lvEffR| * aR ≤ (1 / 6000000) * 1024 :=
          mul_le_mul hLvEffErr haRHi haR0 (by norm_num)
        linarith only [hT, h1, h2]
      have hMvERat : |(numerical64 mv : ℝ) - (numerical64 om : ℝ) * vR| ≤
          1 / 2000000000000 :=
        le_trans hMvE (by norm_num)
      have hMaERat : |(numerical64 ma : ℝ) - (numerical64 lvEff : ℝ) * aR| ≤
          1 / 2000000000000 :=
        le_trans hMaE (by norm_num)
      have hAddERat : |(numerical64 vDec : ℝ) -
          ((numerical64 mv : ℝ) + (numerical64 ma : ℝ))| ≤ 1 / 2000000000000 :=
        le_trans hAddE (by norm_num)
      have h1 := abs_le.mp hMvERat
      have h2 := abs_le.mp hMaERat
      have h3 := abs_le.mp hAddERat
      have h4 := abs_le.mp hAlg
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
    have hMaxErr : |(numerical64 vNew : ℝ) -
        max aR ((1 - lvEffR) * vR + lvEffR * aR)| ≤ 1 / 2000 := by
      rw [hVNewVal]
      exact le_trans (abs_max_sub_max_le aR _ _) hVDecErr
    have hVNewAbs : |(numerical64 vNew : ℝ)| ≤ 2048 := by
      rw [abs_of_nonneg (by simpa only [Rat.cast_zero] using rat_le_real (le_trans ha0 hVNewGeA))]
      simpa only [Rat.cast_ofNat] using rat_le_real hVNewLe
    have hNarErr := (narrow_finite_and_error vNew hVNewF le_rfl hVNewAbs).2
    have hVNewAbsPow : |(numerical64 vNew : ℝ)| ≤ (2 : ℝ) ^ (11 : Int) := by
      have h211 : (2 : ℝ) ^ (11 : Int) = 2048 := by norm_num
      exact h211.symm ▸ hVNewAbs
    have hUlpB := ulp32_le_of_abs_le_zpow (k := 11) (by omega) hVNewAbsPow
    have hNarNum : |(numerical32 (Conversion.narrow vNew) : ℝ) - (numerical64 vNew : ℝ)| ≤
        1 / 8192 := by
      have hP : (2 : ℝ) ^ ((11 : Int) - 23) / 2 ≤ 1 / 8192 := by norm_num
      exact le_trans hNarErr (le_trans (div_le_div_of_nonneg_right hUlpB (by norm_num)) hP)
    have hTri := abs_add_le
      ((numerical32 (Conversion.narrow vNew) : ℝ) - (numerical64 vNew : ℝ))
      ((numerical64 vNew : ℝ) - max aR ((1 - lvEffR) * vR + lvEffR * aR))
    rw [sub_add_sub_cancel] at hTri
    linarith only [hTri, hNarNum, hMaxErr]

theorem slotScaleUpdate32_peak_ge (w : WireInterface) (vOld ag : Binary32)
    (hv : vOld.Finite) (hv0 : 0 ≤ numerical32 vOld) (hvHi : numerical32 vOld ≤ 1024)
    (ha : ag.Finite) (ha0 : 0 ≤ numerical32 ag) (haHi : numerical32 ag ≤ 1024) :
    numerical32 ag ≤ numerical32 (slotScaleUpdate32 (Acorn.Cslu.Config.forWire w) vOld ag) :=
  (slotScaleUpdate32_universal (Acorn.Cslu.Config.forWire w) vOld ag
    (by change defaultLambdaV.Finite; decide)
    (by change 0 ≤ numerical32 defaultLambdaV; rw [defaultLambdaV_val]; norm_num)
    (by change numerical32 defaultLambdaV ≤ 1 / 4; rw [defaultLambdaV_val]; norm_num)
    (by change defaultEpsSlot.Finite; decide)
    (by change 1 / 100000 ≤ numerical32 defaultEpsSlot; rw [defaultEpsSlot_val]; norm_num)
    (by change numerical32 defaultEpsSlot ≤ 1; rw [defaultEpsSlot_val]; norm_num)
    hv hv0 hvHi ha ha0 haHi).1

set_option maxRecDepth 4096 in
theorem slotScaleUpdate32_witnesses (w : WireInterface) :
    slotScaleUpdate32 (Acorn.Cslu.Config.forWire w) ⟨0x3f000000⟩ Binary32.one = Binary32.one ∧
      (1 / 2 : ℚ) < numerical32 (slotScaleUpdate32 (Acorn.Cslu.Config.forWire w)
        Binary32.one ⟨0x3f000000⟩) ∧
      numerical32 (slotScaleUpdate32 (Acorn.Cslu.Config.forWire w)
        Binary32.one ⟨0x3f000000⟩) < 1 ∧
      numerical32 (slotScaleUpdate32 { Acorn.Cslu.Config.forWire w with lv := ⟨0x3dcccccd⟩ }
        Binary32.one ⟨0x3f000000⟩) <
        numerical32 (slotScaleUpdate32 (Acorn.Cslu.Config.forWire w)
          Binary32.one ⟨0x3f000000⟩) := by
  have hLv : (Acorn.Cslu.Config.forWire w).lv = defaultLambdaV := rfl
  have hEps : (Acorn.Cslu.Config.forWire w).epsSlot = defaultEpsSlot := rfl
  have h1 : slotScaleUpdate32 (Acorn.Cslu.Config.forWire w) ⟨0x3f000000⟩ Binary32.one =
      Binary32.one := by
    unfold slotScaleUpdate32; dsimp only; rw [hLv, hEps]; decide
  have hS1F : (slotScaleUpdate32 (Acorn.Cslu.Config.forWire w)
      Binary32.one ⟨0x3f000000⟩).Finite :=
    (slotScaleUpdate32_props _ _ _).1
  have hS2F : (slotScaleUpdate32 { Acorn.Cslu.Config.forWire w with lv := ⟨0x3dcccccd⟩ }
      Binary32.one ⟨0x3f000000⟩).Finite := (slotScaleUpdate32_props _ _ _).1
  have hHalfF : (⟨0x3f000000⟩ : Binary32).Finite := by decide
  have hHalfV : numerical32 ⟨0x3f000000⟩ = 1 / 2 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-24 : Int) = 1 / 2; norm_num
  have hLt1 : (⟨0x3f000000⟩ : Binary32).less
      (slotScaleUpdate32 (Acorn.Cslu.Config.forWire w) Binary32.one ⟨0x3f000000⟩) = true := by
    unfold slotScaleUpdate32; dsimp only; rw [hLv, hEps]; decide
  have hLt2 : (slotScaleUpdate32 (Acorn.Cslu.Config.forWire w) Binary32.one ⟨0x3f000000⟩).less
      Binary32.one = true := by
    unfold slotScaleUpdate32; dsimp only; rw [hLv, hEps]; decide
  have hLt3 : (slotScaleUpdate32 { Acorn.Cslu.Config.forWire w with lv := ⟨0x3dcccccd⟩ }
      Binary32.one ⟨0x3f000000⟩).less
      (slotScaleUpdate32 (Acorn.Cslu.Config.forWire w) Binary32.one ⟨0x3f000000⟩) = true := by
    unfold slotScaleUpdate32; dsimp only; rw [hLv, hEps]; decide
  rw [numerical32_less _ _ hHalfF hS1F, hHalfV, decide_eq_true_eq] at hLt1
  rw [numerical32_less _ _ hS1F one32_finite, one32_val, decide_eq_true_eq] at hLt2
  rw [numerical32_less _ _ hS2F hS1F, decide_eq_true_eq] at hLt3
  exact ⟨h1, hLt1, hLt2, hLt3⟩

theorem slotNormStep32_props (w : WireInterface) (gp vNew : Binary32) :
    let cfg := Acorn.Cslu.Config.forWire w
    (slotNormStep32 cfg gp vNew).Finite ∧
      -numerical32 defaultAlphaRec ≤ numerical32 (slotNormStep32 cfg gp vNew) ∧
      numerical32 (slotNormStep32 cfg gp vNew) ≤ numerical32 defaultAlphaRec ∧
      slotNormStep32 cfg .zero .zero = .zero ∧
      slotNormStep32 cfg Binary32.one .zero = defaultAlphaRec ∧
      slotNormStep32 cfg Binary32.one.negate .zero = defaultAlphaRec.negate := by
  intro cfg
  have hArAd : admitNonneg32 cfg.alphaRec = defaultAlphaRec := by
    change admitNonneg32 defaultAlphaRec = defaultAlphaRec; decide
  have hArF : defaultAlphaRec.Finite := by decide
  have hArNegF : defaultAlphaRec.negate.Finite := by decide
  have hArNegV : numerical32 defaultAlphaRec.negate = -numerical32 defaultAlphaRec := by
    rw [defaultAlphaRec_val]
    change (-1 : ℚ) * 13421773 * (2 : ℚ) ^ (-28 : Int) = -(13421773 / 268435456); norm_num
  have hSat := saturate32_exact Binary32.one.negate Binary32.one
    (Conversion.narrow ((Conversion.widen (admit32 gp)).div
      ((Conversion.widen (admitNonneg32 vNew)).add (Conversion.widen (admitNonneg32 cfg.epsSlot)))))
    negOne32_finite one32_finite (by rw [negOne32_val, one32_val]; norm_num)
  rw [negOne32_val, one32_val] at hSat
  set ratio := (Conversion.narrow ((Conversion.widen (admit32 gp)).div
    ((Conversion.widen (admitNonneg32 vNew)).add
      (Conversion.widen (admitNonneg32 cfg.epsSlot))))).saturate Binary32.one.negate Binary32.one
  have hProdB : |numerical32 defaultAlphaRec * numerical32 ratio| ≤ 512 := by
    rw [abs_mul, defaultAlphaRec_val]
    have hRA : |numerical32 ratio| ≤ 1 := abs_le.mpr ⟨hSat.2.1, hSat.2.2.1⟩
    rw [abs_of_nonneg (by norm_num)]
    nlinarith
  have hMulF := (binary32_rounded_mul defaultAlphaRec ratio hArF hSat.1 hProdB).1
  have hRne := binary32_mul_roundNearestEven defaultAlphaRec ratio hArF hSat.1 hMulF
  have hResEq : slotNormStep32 cfg gp vNew = defaultAlphaRec.mul ratio := by
    unfold slotNormStep32; dsimp only
    rw [hArAd]
    exact admit32_of_finite _ hMulF
  have hArPos : (0 : ℝ) ≤ (numerical32 defaultAlphaRec : ℝ) := by
    rw [defaultAlphaRec_val]; norm_num
  have hLo : -numerical32 defaultAlphaRec ≤ numerical32 (defaultAlphaRec.mul ratio) := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_neg, hRne]
    calc
      -(numerical32 defaultAlphaRec : ℝ)
          = (numerical32 defaultAlphaRec.negate : ℝ) := by rw [hArNegV, Rat.cast_neg]
      _ = roundNearestEven Format.binary32 (numerical32 defaultAlphaRec.negate : ℝ) :=
        (roundNearestEven_exact32 defaultAlphaRec.negate hArNegF).symm
      _ = roundNearestEven Format.binary32 (-(numerical32 defaultAlphaRec : ℝ)) := by
        rw [hArNegV, Rat.cast_neg]
      _ ≤ roundNearestEven Format.binary32
          ((numerical32 defaultAlphaRec : ℝ) * (numerical32 ratio : ℝ)) := by
        refine roundNearestEven_mono Format.binary32 ?_
        have hR1 : (-1 : ℝ) ≤ (numerical32 ratio : ℝ) := by exact_mod_cast hSat.2.1
        nlinarith
  have hHi : numerical32 (defaultAlphaRec.mul ratio) ≤ numerical32 defaultAlphaRec := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [hRne]
    calc
      roundNearestEven Format.binary32
          ((numerical32 defaultAlphaRec : ℝ) * (numerical32 ratio : ℝ))
          ≤ roundNearestEven Format.binary32 (numerical32 defaultAlphaRec : ℝ) := by
        refine roundNearestEven_mono Format.binary32 ?_
        have hR2 : (numerical32 ratio : ℝ) ≤ 1 := by exact_mod_cast hSat.2.2.1
        nlinarith
      _ = (numerical32 defaultAlphaRec : ℝ) := roundNearestEven_exact32 defaultAlphaRec hArF
  have hEpsCfg : cfg.epsSlot = defaultEpsSlot := rfl
  have hArCfg : cfg.alphaRec = defaultAlphaRec := rfl
  have hW0 : slotNormStep32 cfg .zero .zero = .zero := by
    unfold slotNormStep32; dsimp only; rw [hEpsCfg, hArCfg]; decide
  have hW1 : slotNormStep32 cfg Binary32.one .zero = defaultAlphaRec := by
    unfold slotNormStep32; dsimp only; rw [hEpsCfg, hArCfg]; decide
  have hWM1 : slotNormStep32 cfg Binary32.one.negate .zero = defaultAlphaRec.negate := by
    unfold slotNormStep32; dsimp only; rw [hEpsCfg, hArCfg]; decide
  rw [hResEq]
  exact ⟨hMulF, hLo, hHi, hW0, hW1, hWM1⟩

theorem slotNormStep32_universal (w : WireInterface) (gp vNew : Binary32)
    (hg : gp.Finite) (hgB : |numerical32 gp| ≤ 1024)
    (hv : vNew.Finite) (hv0 : 0 ≤ numerical32 vNew) (hvHi : numerical32 vNew ≤ 1024) :
    let cfg := Acorn.Cslu.Config.forWire w
    let res := slotNormStep32 cfg gp vNew
    let g : ℝ := numerical32 gp
    let v : ℝ := numerical32 vNew
    let e : ℝ := numerical32 defaultEpsSlot
    let ar : ℝ := numerical32 defaultAlphaRec
    (v + e + 1 / 1000000 ≤ g → numerical32 res = numerical32 defaultAlphaRec) ∧
      (g ≤ -(v + e + 1 / 1000000) → numerical32 res = -numerical32 defaultAlphaRec) ∧
      |(numerical32 res : ℝ) - ar * max (-1) (min 1 (g / (v + e)))| ≤ 1 / 100000 := by
  intro cfg res gR vR eR arR
  have hArAd : admitNonneg32 cfg.alphaRec = defaultAlphaRec := by
    change admitNonneg32 defaultAlphaRec = defaultAlphaRec; decide
  have hEpsAd : admitNonneg32 cfg.epsSlot = defaultEpsSlot := by
    change admitNonneg32 defaultEpsSlot = defaultEpsSlot; decide
  have hArF : defaultAlphaRec.Finite := by decide
  have hArNegF : defaultAlphaRec.negate.Finite := by decide
  have hEpsF : defaultEpsSlot.Finite := by decide
  have hArNegV : numerical32 defaultAlphaRec.negate = -numerical32 defaultAlphaRec := by
    rw [defaultAlphaRec_val]
    change (-1 : ℚ) * 13421773 * (2 : ℚ) ^ (-28 : Int) = -(13421773 / 268435456); norm_num
  have hArRB : (0 : ℝ) ≤ arR ∧ arR ≤ 1 / 16 := by
    dsimp only [arR]; rw [defaultAlphaRec_val]; norm_num
  have hEpsRB : (9 / 100000 : ℝ) ≤ eR ∧ eR ≤ 1 / 9999 := by
    dsimp only [eR]; rw [defaultEpsSlot_val]; norm_num
  have hvR0 : (0 : ℝ) ≤ vR := by simpa only [Rat.cast_zero] using rat_le_real hv0
  have hvRHi : vR ≤ 1024 := by simpa only [Rat.cast_ofNat] using rat_le_real hvHi
  have hgRB : |gR| ≤ 1024 := by
    simpa only [Rat.cast_ofNat] using cast_abs_le_real hgB
  have hAdGp : admit32 gp = gp := admit32_of_finite gp hg
  have hvAd := admitNonneg32_props vNew
  have hvEq := hvAd.2.2.2 hv hv0
  set g64 := Conversion.widen gp
  set v64 := Conversion.widen (admitNonneg32 vNew)
  set e64 := Conversion.widen defaultEpsSlot
  have hg64F := Conversion.widen_finite gp hg
  have hv64F := Conversion.widen_finite _ hvAd.1
  have he64F := Conversion.widen_finite defaultEpsSlot hEpsF
  have hg64V : numerical64 g64 = numerical32 gp := numerical_widen_exact gp hg
  have hv64V : numerical64 v64 = numerical32 vNew := (numerical_widen_exact _ hvAd.1).trans hvEq
  have he64V : numerical64 e64 = numerical32 defaultEpsSlot :=
    numerical_widen_exact defaultEpsSlot hEpsF
  have hDen := binary64_add_finite_error v64 e64 hv64F he64F
    (by
      rw [hv64V, he64V, defaultEpsSlot_val, abs_le]
      constructor <;> linarith only [hv0, hvHi])
  set den := v64.add e64
  have hDenLoc : |(numerical64 den : ℝ) - (vR + eR)| ≤ 1 / 4000000000000 := by
    have hR := binary64_add_roundNearestEven v64 e64 hv64F he64F hDen.1
    rw [hv64V, he64V] at hR
    rw [hR]
    have hB : |vR + eR| ≤ (2 : ℝ) ^ (11 : Int) := by
      have h211 : (2 : ℝ) ^ (11 : Int) = 2048 := by norm_num
      rw [h211, abs_le]; constructor <;> linarith only [hvR0, hvRHi, hEpsRB.1, hEpsRB.2]
    have hL := roundAt64_local (vR + eR) 11 hB (by omega)
    have hP : (2 : ℝ) ^ ((11 : Int) - 52) / 2 ≤ 1 / 4000000000000 := by norm_num
    exact le_trans hL hP
  have hDenRLo : (8 / 100000 : ℝ) ≤ (numerical64 den : ℝ) := by
    have h1 := abs_le.mp hDenLoc
    linarith only [h1.1, hvR0, hEpsRB.1]
  have hDenQLo : (8 / 100000 : ℚ) ≤ numerical64 den := by
    apply real_le_rat
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hDenRLo
  have hDenQPos : (0 : ℚ) < numerical64 den := lt_of_lt_of_le (by norm_num) hDenQLo
  have hDenRPos : (0 : ℝ) < (numerical64 den : ℝ) := lt_of_lt_of_le (by norm_num) hDenRLo
  have hDiv := binary64_div_finite_error_24 g64 den hg64F hDen.1 (ne_of_gt hDenQPos)
    (by
      rw [hg64V, abs_div, abs_of_pos hDenQPos, div_le_iff₀ hDenQPos]
      nlinarith only [hgB, hDenQLo])
  set q := g64.div den
  have hQAbs : |(numerical64 q : ℝ)| <
      (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by
    have h1 := abs_le.mp hDiv.2
    have hRatB : |numerical64 g64 / numerical64 den| ≤ 16777216 := by
      rw [hg64V, abs_div, abs_of_pos hDenQPos, div_le_iff₀ hDenQPos]
      nlinarith only [hgB, hDenQLo]
    have hR2 := abs_le.mp hRatB
    have hQB : |numerical64 q| ≤ 16777217 := by
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hR2.1, hR2.2]
    have hQR : |(numerical64 q : ℝ)| ≤ 16777217 := by
      simpa only [Rat.cast_ofNat] using cast_abs_le_real hQB
    have hBig : (16777217 : ℝ) <
        (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by norm_num
    linarith only [hQR, hBig]
  set raw := Conversion.narrow q
  have hRawF : raw.Finite := narrow_finite_of_abs_lt q hDiv.1 hQAbs
  have hSat := saturate32_exact Binary32.one.negate Binary32.one raw negOne32_finite one32_finite
    (by rw [negOne32_val, one32_val]; norm_num)
  rw [negOne32_val, one32_val] at hSat
  set ratio := raw.saturate Binary32.one.negate Binary32.one
  have hRatioVal : (numerical32 ratio : ℝ) = max (-1 : ℝ) (min 1 (numerical32 raw : ℝ)) := by
    rcases lt_or_ge (numerical32 raw) (-1) with hLo | hGeLo
    · have hEq := hSat.2.2.2.2.2.1 hRawF hLo
      rw [hEq, negOne32_val, Rat.cast_neg, Rat.cast_one]
      have hLoR : (numerical32 raw : ℝ) < -1 := by
        simpa only [Rat.cast_neg, Rat.cast_one] using rat_lt_real hLo
      rw [min_eq_right (by linarith only [hLoR]), max_eq_left (by linarith only [hLoR])]
    · rcases lt_or_ge 1 (numerical32 raw) with hHi | hLeHi
      · have hEq := hSat.2.2.2.2.2.2.1 hRawF hHi
        rw [hEq, one32_val, Rat.cast_one]
        have hHiR : (1 : ℝ) < (numerical32 raw : ℝ) := by
          simpa only [Rat.cast_one] using rat_lt_real hHi
        rw [min_eq_left (by linarith only [hHiR]), max_eq_right (by norm_num)]
      · have hEq := hSat.2.2.2.2.2.2.2 hRawF hGeLo hLeHi
        rw [hEq]
        have h1 : (-1 : ℝ) ≤ (numerical32 raw : ℝ) := by
          simpa only [Rat.cast_neg, Rat.cast_one] using rat_le_real hGeLo
        have h2 : (numerical32 raw : ℝ) ≤ 1 := by
          simpa only [Rat.cast_one] using rat_le_real hLeHi
        rw [min_eq_right h2, max_eq_right h1]
  have hProdB : |numerical32 defaultAlphaRec * numerical32 ratio| ≤ 512 := by
    rw [abs_mul, defaultAlphaRec_val]
    have hRA : |numerical32 ratio| ≤ 1 := abs_le.mpr ⟨hSat.2.1, hSat.2.2.1⟩
    rw [abs_of_nonneg (by norm_num)]
    nlinarith only [hRA]
  have hMulF := (binary32_rounded_mul defaultAlphaRec ratio hArF hSat.1 hProdB).1
  have hResEq : res = defaultAlphaRec.mul ratio := by
    unfold res slotNormStep32; dsimp only
    rw [hAdGp, hEpsAd, hArAd]
    exact admit32_of_finite _ hMulF
  have hRne := binary32_mul_roundNearestEven defaultAlphaRec ratio hArF hSat.1 hMulF
  have hPosSat : vR + eR + 1 / 1000000 ≤ gR →
      numerical32 res = numerical32 defaultAlphaRec := by
    intro hG
    have hDenLe : (numerical64 den : ℝ) ≤ gR := by
      have h1 := abs_le.mp hDenLoc
      linarith only [h1.2, hG]
    have hQGe1 : (1 : ℝ) ≤ (numerical64 q : ℝ) := by
      have hR := binary64_div_roundNearestEven g64 den hg64F hDen.1 (ne_of_gt hDenQPos) hDiv.1
      rw [hR, hg64V]
      calc
        (1 : ℝ) = roundNearestEven Format.binary64 (1 : ℝ) := by
          simpa only [one64_val, Rat.cast_one] using
            (roundNearestEven_exact64 PortableTrig.one64 one64_finite).symm
        _ ≤ roundNearestEven Format.binary64 (gR / (numerical64 den : ℝ)) :=
          roundNearestEven_mono Format.binary64 ((one_le_div hDenRPos).mpr hDenLe)
    have hRawGe1 : (1 : ℝ) ≤ (numerical32 raw : ℝ) := by
      rw [narrow_roundNearestEven q hDiv.1 hRawF]
      calc
        (1 : ℝ) = roundNearestEven Format.binary32 (1 : ℝ) := by
          simpa only [one32_val, Rat.cast_one] using
            (roundNearestEven_exact32 Binary32.one one32_finite).symm
        _ ≤ roundNearestEven Format.binary32 (numerical64 q : ℝ) :=
          roundNearestEven_mono Format.binary32 hQGe1
    have hRatio1 : (numerical32 ratio : ℝ) = 1 := by
      rw [hRatioVal, min_eq_left hRawGe1, max_eq_right (by norm_num)]
    apply Rat.cast_injective (α := ℝ)
    rw [hResEq, hRne, hRatio1, mul_one, roundNearestEven_exact32 defaultAlphaRec hArF]
  have hNegSat : gR ≤ -(vR + eR + 1 / 1000000) →
      numerical32 res = -numerical32 defaultAlphaRec := by
    intro hG
    have hGLe : gR ≤ -(numerical64 den : ℝ) := by
      have h1 := abs_le.mp hDenLoc
      linarith only [h1.2, hG]
    have hQLeM1 : (numerical64 q : ℝ) ≤ -1 := by
      have hR := binary64_div_roundNearestEven g64 den hg64F hDen.1 (ne_of_gt hDenQPos) hDiv.1
      have hNeg1F : PortableTrig.one64.negate.Finite := by decide
      have hNeg1V : numerical64 PortableTrig.one64.negate = -1 := by
        change (-1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-52 : Int) = -1; norm_num
      rw [hR, hg64V]
      calc
        roundNearestEven Format.binary64 (gR / (numerical64 den : ℝ))
            ≤ roundNearestEven Format.binary64 (-1 : ℝ) :=
          roundNearestEven_mono Format.binary64
            ((div_le_iff₀ hDenRPos).mpr (by linarith only [hGLe]))
        _ = -1 := by
          simpa only [hNeg1V, Rat.cast_neg, Rat.cast_one] using
            roundNearestEven_exact64 PortableTrig.one64.negate hNeg1F
    have hRawLeM1 : (numerical32 raw : ℝ) ≤ -1 := by
      rw [narrow_roundNearestEven q hDiv.1 hRawF]
      calc
        roundNearestEven Format.binary32 (numerical64 q : ℝ)
            ≤ roundNearestEven Format.binary32 (-1 : ℝ) :=
          roundNearestEven_mono Format.binary32 hQLeM1
        _ = -1 := by
          simpa only [negOne32_val, Rat.cast_neg, Rat.cast_one] using
            roundNearestEven_exact32 Binary32.one.negate negOne32_finite
    have hRatioM1 : (numerical32 ratio : ℝ) = -1 := by
      rw [hRatioVal, min_eq_right (by linarith only [hRawLeM1]), max_eq_left hRawLeM1]
    apply Rat.cast_injective (α := ℝ)
    rw [hResEq, hRne, hRatioM1, mul_neg_one, Rat.cast_neg,
      show -(numerical32 defaultAlphaRec : ℝ) = (numerical32 defaultAlphaRec.negate : ℝ) by
        rw [hArNegV, Rat.cast_neg],
      roundNearestEven_exact32 defaultAlphaRec.negate hArNegF]
  refine ⟨hPosSat, hNegSat, ?_⟩
  by_cases hPos : vR + eR + 1 / 1000000 ≤ gR
  · have hEq := hPosSat hPos
    have hDivGt : 1 ≤ gR / (vR + eR) :=
      (one_le_div (by linarith only [hvR0, hEpsRB.1])).mpr (by linarith only [hPos])
    rw [hEq, min_eq_left hDivGt, max_eq_right (by norm_num), mul_one, sub_self, abs_zero]
    norm_num
  · by_cases hNeg : gR ≤ -(vR + eR + 1 / 1000000)
    · have hEq := hNegSat hNeg
      have hDivLt : gR / (vR + eR) ≤ -1 :=
        (div_le_iff₀ (by linarith only [hvR0, hEpsRB.1])).mpr (by linarith only [hNeg])
      rw [hEq, Rat.cast_neg, min_eq_right (by linarith only [hDivLt]), max_eq_left hDivLt,
        mul_neg_one, sub_self, abs_zero]
      norm_num
    · have hgMid : |gR| ≤ vR + eR + 1 / 1000000 := by
        rw [abs_le]; constructor <;> linarith only [hPos, hNeg]
      have hdPos : 0 < vR + eR := by linarith only [hvR0, hEpsRB.1]
      have hGDivDenB : |gR / (numerical64 den : ℝ)| ≤ 2 := by
        rw [abs_div, abs_of_pos hDenRPos, div_le_iff₀ hDenRPos]
        have h1 := abs_le.mp hDenLoc
        linarith only [hgMid, h1.1, hvR0, hEpsRB.1]
      have hQRound : |(numerical64 q : ℝ) - gR / (numerical64 den : ℝ)| ≤
          1 / 4000000000000000 := by
        have hR := binary64_div_roundNearestEven g64 den hg64F hDen.1 (ne_of_gt hDenQPos) hDiv.1
        rw [hR, hg64V]
        have hL := roundAt64_local (gR / (numerical64 den : ℝ)) 1
          (by simpa only [zpow_one] using hGDivDenB) (by omega)
        have hP : (2 : ℝ) ^ ((1 : Int) - 52) / 2 ≤ 1 / 4000000000000000 := by norm_num
        exact le_trans hL hP
      have hDivDiff : |gR / (numerical64 den : ℝ) - gR / (vR + eR)| ≤
          1 / 134217728 := by
        have hEq : gR / (numerical64 den : ℝ) - gR / (vR + eR) =
            (gR / (vR + eR)) * ((vR + eR) - (numerical64 den : ℝ)) / (numerical64 den : ℝ) := by
          field_simp [ne_of_gt hdPos, ne_of_gt hDenRPos]
        rw [hEq, abs_div, abs_mul, abs_div, abs_of_pos hdPos, abs_of_pos hDenRPos, abs_sub_comm,
          div_le_iff₀ hDenRPos]
        have hGRat : |gR| / (vR + eR) ≤ 2 := by
          rw [div_le_iff₀ hdPos]; linarith only [hgMid, hvR0, hEpsRB.1]
        have hProd : |gR| / (vR + eR) * |(numerical64 den : ℝ) - (vR + eR)| ≤
            2 * (1 / 4000000000000) :=
          mul_le_mul hGRat hDenLoc (abs_nonneg _) (by norm_num)
        linarith only [hProd, hDenRLo]
      have hQAbs4 : |(numerical64 q : ℝ)| ≤ 4 := by
        have h1 := abs_le.mp hQRound
        have h2 := abs_le.mp hGDivDenB
        rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
      have hNarE := (narrow_finite_and_error q hDiv.1 (by norm_num : (4 : ℝ) ≤ 2048) hQAbs4).2
      have hQAbsPow : |(numerical64 q : ℝ)| ≤ (2 : ℝ) ^ (2 : Int) := by
        have h22 : (2 : ℝ) ^ (2 : Int) = 4 := by norm_num
        exact h22.symm ▸ hQAbs4
      have hUlpQ := ulp32_le_of_abs_le_zpow (k := 2) (by omega) hQAbsPow
      have hRawToQ : |(numerical32 raw : ℝ) - (numerical64 q : ℝ)| ≤ 1 / 4194304 := by
        have hP : (2 : ℝ) ^ ((2 : Int) - 23) / 2 ≤ 1 / 4194304 := by norm_num
        exact le_trans hNarE (le_trans (div_le_div_of_nonneg_right hUlpQ (by norm_num)) hP)
      have hRawErr : |(numerical32 raw : ℝ) - gR / (vR + eR)| ≤
          1 / 4194304 + 1 / 4000000000000000 + 1 / 134217728 := by
        have h1 := abs_le.mp hRawToQ
        have h2 := abs_le.mp hQRound
        have h3 := abs_le.mp hDivDiff
        rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
      have hRatioErr : |(numerical32 ratio : ℝ) - max (-1 : ℝ) (min 1 (gR / (vR + eR)))| ≤
          1 / 4194304 + 1 / 4000000000000000 + 1 / 134217728 := by
        rw [hRatioVal]
        exact le_trans (abs_clamp_unit_sub_le _ _) hRawErr
      have hMulAbs : |arR * (numerical32 ratio : ℝ)| ≤ (2 : ℝ) ^ (0 : Int) := by
        rw [zpow_zero, abs_mul, abs_of_nonneg hArRB.1]
        have hRA : |(numerical32 ratio : ℝ)| ≤ 1 := by
          simpa only [Rat.cast_one] using cast_abs_le_real (abs_le.mpr ⟨hSat.2.1, hSat.2.2.1⟩)
        nlinarith only [hArRB.1, hArRB.2, hRA, abs_nonneg (numerical32 ratio : ℝ)]
      have hMulRound : |(numerical32 res : ℝ) - arR * (numerical32 ratio : ℝ)| ≤
          1 / 16777216 := by
        rw [hResEq, hRne]
        have hHalf := roundNearestEven_half_ulp Format.binary32 (arR * (numerical32 ratio : ℝ))
        have hUlpM := ulp32_le_of_abs_le_zpow (k := 0) (by omega) hMulAbs
        have hP : (2 : ℝ) ^ ((0 : Int) - 23) / 2 ≤ 1 / 16777216 := by norm_num
        exact le_trans hHalf (le_trans (div_le_div_of_nonneg_right hUlpM (by norm_num)) hP)
      have hScaleErr : |arR * (numerical32 ratio : ℝ) -
          arR * max (-1 : ℝ) (min 1 (gR / (vR + eR)))| ≤
          (1 / 16 : ℝ) * (1 / 4194304 + 1 / 4000000000000000 + 1 / 134217728) := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hArRB.1]
        exact mul_le_mul hArRB.2 hRatioErr (abs_nonneg _) (by norm_num)
      have hTri := abs_add_le
        ((numerical32 res : ℝ) - arR * (numerical32 ratio : ℝ))
        (arR * (numerical32 ratio : ℝ) - arR * max (-1 : ℝ) (min 1 (gR / (vR + eR))))
      rw [sub_add_sub_cancel] at hTri
      linarith only [hTri, hMulRound, hScaleErr]

theorem forWire_slotIndices_coupled (w : WireInterface) (seed : UInt64) :
    let s0 := csluWireFactory.init w seed
    let c := s0.cfg
    ∀ u < c.memUnits, ∀ k < c.sparseFanIn,
      s0.mem.wiring.inIdx[u * c.sparseFanIn + k]? = (c.slotIndices[u]?.bind (·[k]?)) := by
  intro s0 c u hu k hk
  have hInit : s0 = CsluState.initialWith defaultCsluOps w (Acorn.Cslu.Config.forWire w) seed :=
    csluWireFactory_init_eq w seed
  have hCfg : c = Acorn.Cslu.Config.forWire w := by
    dsimp only [c]; rw [hInit, CsluState.initialWith_cfg]
  rw [hCfg] at hu hk ⊢
  rw [hInit, CsluState.initialWith_inIdx_get? defaultCsluOps w
    (Acorn.Cslu.Config.forWire w) seed u k hu hk]
  have hValid := buildSlotIndices_valid
  have hu16 : u < (Acorn.Cslu.Config.forWire w).slotIndices.length := by
    change u < (buildSlotIndices 64 16 16 8).length
    rw [hValid.1]; exact hu
  have hRowSome : (Acorn.Cslu.Config.forWire w).slotIndices[u]? =
      some ((Acorn.Cslu.Config.forWire w).slotIndices[u]'hu16) :=
    List.getElem?_eq_getElem hu16
  have hRowMem : (Acorn.Cslu.Config.forWire w).slotIndices[u]'hu16 ∈
      buildSlotIndices 64 16 16 8 := List.getElem_mem hu16
  have hk16 : k < ((Acorn.Cslu.Config.forWire w).slotIndices[u]'hu16).length := by
    rw [(hValid.2 _ hRowMem).1]; exact hk
  have hColSome : ((Acorn.Cslu.Config.forWire w).slotIndices[u]'hu16)[k]? =
      some (((Acorn.Cslu.Config.forWire w).slotIndices[u]'hu16)[k]'hk16) :=
    List.getElem?_eq_getElem hk16
  unfold slotIndexAt
  rw [hRowSome, Option.bind_some]
  dsimp only
  rw [hColSome]

end AcornVerif.Intent.CsluImplementation
