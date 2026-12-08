module

public import AcornVerif.CurrentWorld
public import AcornVerif.CurrentCertificates

@[expose] public section

namespace AcornVerif.Intent.BigClassGridTerrain

open Acorn Acorn.Host
open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentDivision AcornVerif.CurrentRounding
open AcornVerif.CurrentStep AcornVerif.CurrentWorld AcornVerif.CurrentCertificates

def bigClassSide : Coordinate := ⟨1024, by decide⟩

def bigClassBaseScale : Binary32 := ⟨0x6c800000⟩

def bigClassSeed : UInt64 := 2

def bigClassRawConfig : RawWorldConfig where
  seed := bigClassSeed
  side := bigClassSide
  dayLength := 2048
  regrow := 100
  foodInterval := 100
  foodCap := 0
  deerCap := 0
  baseScale := bigClassBaseScale

theorem bigClassRawConfig_admit_isOk : (WorldConfig.admit bigClassRawConfig).isOk = true := by
  decide +kernel

def bigClassConfig : WorldConfig :=
  match h : WorldConfig.admit bigClassRawConfig with
  | .ok config => config
  | .error _ =>
    absurd (h ▸ bigClassRawConfig_admit_isOk) (by simp [Except.isOk, Except.toBool])

theorem bigClassConfig_admit : WorldConfig.admit bigClassRawConfig = .ok bigClassConfig := by
  unfold bigClassConfig
  split
  · next h => exact h
  · next h =>
    exact absurd (h ▸ bigClassRawConfig_admit_isOk) (by simp [Except.isOk, Except.toBool])

theorem bigClassConfig_admissible : bigClassConfig.raw.admissible = true :=
  WorldConfig.admit_admissible bigClassRawConfig bigClassConfig bigClassConfig_admit

theorem bigClassConfig_raw : bigClassConfig.raw = bigClassRawConfig := by
  have h := bigClassConfig_admit
  unfold WorldConfig.admit at h
  rw [dite_eq_left (by decide +kernel), dite_eq_left (by decide +kernel),
    dite_eq_left (by decide +kernel), ite_eq_left (by decide +kernel),
    ite_eq_left (by decide +kernel)] at h
  cases h
  rfl

theorem bigClassConfig_side : bigClassConfig.side = 1024 := by
  unfold WorldConfig.side
  rw [bigClassConfig_raw]
  rfl

theorem bigClassConfig_center_x : (BoxPosition.center bigClassConfig).x.val = 512 := by
  simp only [BoxPosition.center, bigClassConfig_side]

theorem bigClassConfig_center_y : (BoxPosition.center bigClassConfig).y.val = 512 := by
  simp only [BoxPosition.center, bigClassConfig_side]

private theorem pack32_finite (u : UnpackedFloat) (norm : ModelNormalized Format.binary32 u)
    (fits : ModelFits Format.binary32 u) :
    (⟨UInt32.ofBitVec (pack Format.binary32 u)⟩ : Binary32).Finite := by
  have hdec : (decoded32 ⟨UInt32.ofBitVec (pack Format.binary32 u)⟩).isFinite = true := by
    change (unpack Format.binary32 (pack Format.binary32 u)).isFinite = true
    rw [model_unpack_pack_normalized Format.binary32 u norm fits]
    exact model_normalized_finite Format.binary32 u norm
  exact (model_decoded32_finite _).mp hdec

private theorem pack32_of_bound (u : UnpackedFloat) (norm : ModelNormalized Format.binary32 u)
    (hbound : |unpackedValue u| ≤ (2 : ℚ) ^ (16 : Int)) :
    (⟨UInt32.ofBitVec (pack Format.binary32 u)⟩ : Binary32).Finite :=
  pack32_finite u norm
    (model_fits_of_value_bound Format.binary32 u (model_normalized_finite _ _ norm) 16
      (by decide) hbound)

private theorem err10_div_le :
    2 * (2 : ℚ) ^ (max ((10 : Int) + 1 - Format.binary32.mantissaBits)
      Format.binary32.minExponent) ≤ 1 := by
  change (2 : ℚ) * (2 : ℚ) ^ (-13 : Int) ≤ 1
  rw [show (2 : ℚ) * (2 : ℚ) ^ (-13 : Int) = (2 : ℚ) ^ (1 : Int) * (2 : ℚ) ^ (-13 : Int) by
      rw [zpow_one], ← zpow_add₀ two_ne_zero]
  exact (zpow_le_zpow_right₀ one_le_two (by decide : (1 : Int) + -13 ≤ 0)).trans
    (le_of_eq (zpow_zero 2))

private theorem err10_half_le :
    (2 : ℚ) ^ (max ((10 : Int) + 1 - Format.binary32.mantissaBits)
      Format.binary32.minExponent) / 2 ≤ 1 := by
  change (2 : ℚ) ^ (-13 : Int) / 2 ≤ 1
  exact div_le_one_of_le₀
    ((zpow_le_zpow_right₀ one_le_two (by decide : (-13 : Int) ≤ 1)).trans (le_of_eq (zpow_one 2)))
    (by decide)

private theorem one_add_pow2_10_le_16 : (1 : ℚ) + (2 : ℚ) ^ (10 : Int) ≤ (2 : ℚ) ^ (16 : Int) := by
  change ((1 : Nat) : ℚ) + ((2 : Nat) : ℚ) ^ ((10 : Nat) : Int) ≤
    ((2 : Nat) : ℚ) ^ ((16 : Nat) : Int)
  rw [zpow_natCast, zpow_natCast, ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_add]
  exact Nat.cast_le.mpr (by decide)

private theorem pack32_dyadic10_of_err (u : UnpackedFloat)
    (norm : ModelNormalized Format.binary32 u)
    (v : ℚ) (hbound : |v| ≤ (2 : ℚ) ^ (10 : Int)) (herr : |unpackedValue u - v| ≤ 1) :
    (⟨UInt32.ofBitVec (pack Format.binary32 u)⟩ : Binary32).Finite := by
  have htri : |unpackedValue u| ≤ |unpackedValue u - v| + |v| := by
    have h := abs_add_le (unpackedValue u - v) v
    rwa [sub_add_cancel] at h
  exact pack32_of_bound u norm ((htri.trans (add_le_add herr hbound)).trans one_add_pow2_10_le_16)

private theorem binary32_div_finite_small (a b : Binary32) (ha : a.Finite) (hb : b.Finite)
    (hb_nz : numerical32 b ≠ 0) (hbound : |numerical32 a / numerical32 b| ≤ (2 : ℚ) ^ (10 : Int)) :
    (a.div b).Finite := by
  have hloc := model_div_dyadic_local Format.binary32 (decoded32 a) (decoded32 b)
    (canonical32 a ha).2.1 (canonical32 b hb).2.1 hb_nz 10 hbound
  have hbits : (a.div b).bits =
      UInt32.ofBitVec (pack Format.binary32
        (UnpackedFloat.div Format.binary32 (decoded32 a) (decoded32 b))) := by
    change (Float32.Model.pack (UnpackedFloat.div Format.binary32
      (Float32.Model.ofBits a.bits).unpack (Float32.Model.ofBits b.bits).unpack)).toBits = _
    rw [model_ofBits32_decoded a ha, model_ofBits32_decoded b hb]
    rfl
  cases hd : a.div b with
  | mk w =>
    rw [hd] at hbits
    change w = _ at hbits
    rw [hbits]
    exact pack32_dyadic10_of_err _ hloc.1 _ hbound (hloc.2.trans err10_div_le)

private theorem binary32_mul_finite_small (a b : Binary32) (ha : a.Finite) (hb : b.Finite)
    (hbound : |numerical32 a * numerical32 b| ≤ (2 : ℚ) ^ (10 : Int)) :
    (a.mul b).Finite := by
  have hloc := model_mul_dyadic_local Format.binary32 (decoded32 a) (decoded32 b)
    (canonical32 a ha).2.1 (canonical32 b hb).2.1 10 hbound
  have hbits : (a.mul b).bits =
      UInt32.ofBitVec (pack Format.binary32
        (UnpackedFloat.mul Format.binary32 (decoded32 a) (decoded32 b))) := by
    change (Float32.Model.pack (UnpackedFloat.mul Format.binary32
      (Float32.Model.ofBits a.bits).unpack (Float32.Model.ofBits b.bits).unpack)).toBits = _
    rw [model_ofBits32_decoded a ha, model_ofBits32_decoded b hb]
    rfl
  cases hm : a.mul b with
  | mk w =>
    rw [hm] at hbits
    change w = _ at hbits
    rw [hbits]
    exact pack32_dyadic10_of_err _ hloc.1 _ hbound (hloc.2.trans err10_half_le)

private theorem binary32_sub_finite_small (a b : Binary32) (ha : a.Finite) (hb : b.Finite)
    (hbound : |numerical32 a - numerical32 b| ≤ (2 : ℚ) ^ (10 : Int)) :
    (a.sub b).Finite := by
  have hloc := model_sub_dyadic_local Format.binary32 (decoded32 a) (decoded32 b)
    (canonical32 a ha).2.1 (canonical32 b hb).2.1 10 hbound
  have hbits : (a.sub b).bits =
      UInt32.ofBitVec (pack Format.binary32
        (UnpackedFloat.sub Format.binary32 (decoded32 a) (decoded32 b))) := by
    change (Float32.Model.pack (UnpackedFloat.sub Format.binary32
      (Float32.Model.ofBits a.bits).unpack (Float32.Model.ofBits b.bits).unpack)).toBits = _
    rw [model_ofBits32_decoded a ha, model_ofBits32_decoded b hb]
    rfl
  cases hs : a.sub b with
  | mk w =>
    rw [hs] at hbits
    change w = _ at hbits
    rw [hbits]
    exact pack32_dyadic10_of_err _ hloc.1 _ hbound (hloc.2.trans err10_half_le)

private theorem decoded32_pos_finite (v : Binary32) (hf : v.Finite) (hpos : 0 < numerical32 v) :
    ∃ m e hpm, decoded32 v = .finite .positive m e hpm := by
  have cv := canonical32 v hf
  cases hdv : decoded32 v with
  | notANumber => have h := cv.1; rw [hdv] at h; cases h
  | infinity _ => have h := cv.1; rw [hdv] at h; cases h
  | zero _ =>
    unfold numerical32 at hpos
    rw [hdv] at hpos
    exact absurd hpos (lt_irrefl 0)
  | finite sv mv ev hmv =>
    cases sv with
    | positive => exact ⟨mv, ev, hmv, rfl⟩
    | negative =>
      have hneg : numerical32 v < 0 := by
        unfold numerical32
        rw [hdv]
        simp only [unpackedValue, signCoefficient, neg_mul, one_mul]
        exact neg_lt_zero.mpr (mul_pos (Nat.cast_pos.mpr hmv) (zpow_pos two_pos _))
      exact absurd hneg (not_lt_of_gt hpos)

private theorem packComponents_not_neg (exp : BitVec 8) (man : BitVec 23) :
    ¬ (⟨UInt32.ofBitVec (packComponents Format.binary32 .positive exp man)⟩ :
      Binary32).Negative := by
  have hbits_eq : (packComponents Format.binary32 .positive exp man).toNat =
      (exp.toNat * 2 ^ 23) ||| man.toNat := by
    unfold packComponents
    simp only [Sign.toBitVec]
    change ((0#1 ++ exp) ++ man).toNat = _
    rw [BitVec.toNat_append, BitVec.toNat_append]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.shiftLeft_eq, Nat.zero_mul, Nat.zero_or]
  have hlt : (packComponents Format.binary32 .positive exp man).toNat < 2 ^ 31 := by
    have he : exp.toNat < 2 ^ 8 := exp.isLt
    have hm : man.toNat < 2 ^ 23 := man.isLt
    rw [hbits_eq]
    have hdiv : ((exp.toNat * 2 ^ 23) ||| man.toNat) / 2 ^ 23 = exp.toNat := by
      rw [Nat.or_div_two_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos 23),
        Nat.div_eq_of_lt hm, Nat.or_zero]
    have hlt1 : ((exp.toNat * 2 ^ 23) ||| man.toNat) / 2 ^ 23 < 2 ^ 8 := by
      rw [hdiv]; exact he
    have hlt2 : ((exp.toNat * 2 ^ 23) ||| man.toNat) < 2 ^ 8 * 2 ^ 23 :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 23)).mp hlt1
    exact Nat.lt_of_lt_of_eq hlt2 (by rw [← Nat.pow_add])
  unfold Binary32.Negative
  change ¬ 2 ^ 31 ≤ (packComponents Format.binary32 .positive exp man).toNat
  exact Nat.not_le_of_lt hlt

private theorem pack_roundWithAccuracy_pos_not_neg (m : Nat) (e : Int) (acc : Accuracy) :
    ¬ (⟨UInt32.ofBitVec
      (pack Format.binary32 (roundWithAccuracy Format.binary32 .positive m e acc))⟩ :
      Binary32).Negative := by
  set u := roundWithAccuracy Format.binary32 .positive m e acc
  have hu : u = .zero .positive ∨ ∃ mf ef hp, u = .finite .positive mf ef hp := by
    dsimp only [u, roundWithAccuracy]
    set p := shiftToTargetExponent Format.binary32
        (shiftToTargetExponent Format.binary32 m e acc).1.roundedMantissa
        (shiftToTargetExponent Format.binary32 m e acc).2 Accuracy.exact
    by_cases h0 : p.1.mantissa = 0
    · exact Or.inl (dite_eq_left h0)
    · exact Or.inr ⟨p.1.mantissa, p.2, Nat.pos_of_ne_zero h0, dite_eq_right h0⟩
  rcases hu with hzero | ⟨mf, ef, hp, hfin⟩
  · rw [hzero]; decide
  · rw [hfin]
    unfold pack
    dsimp only
    split
    · decide
    · split
      · exact packComponents_not_neg _ _
      · exact packComponents_not_neg _ _

private theorem mag_neg_key_of_not_neg (x : Binary32) (hn : ¬ x.Negative) :
    x.magnitude = x.bits.toNat ∧ x.negative = false ∧ x.key = (x.bits.toNat : Int) := by
  have hb : x.bits.toNat < 2 ^ 31 := Nat.lt_of_not_ge hn
  have hmag : x.magnitude = x.bits.toNat := by
    unfold Binary32.magnitude
    rw [UInt32.toNat_and, show (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb]
  have hnegf : x.negative = false := by
    cases h : x.negative with
    | false => rfl
    | true => exact absurd ((Binary32.negative_iff x).mp h) hn
  have hkeyx : x.key = (x.bits.toNat : Int) := by
    rw [Binary32.key_eq_negative, hnegf, hmag]
    rfl
  exact ⟨hmag, hnegf, hkeyx⟩

private theorem b32_zero_fin : (⟨0⟩ : Binary32).Finite := by decide
private theorem b32_zero_num : numerical32 ⟨0⟩ = 0 := by decide

private theorem eq_zero_of_finite_not_neg_val (x : Binary32) (hf : x.Finite) (hn : ¬ x.Negative)
    (h0 : numerical32 x = 0) : x = ⟨0⟩ := by
  have hkeyx := (mag_neg_key_of_not_neg x hn).2.2
  have hle1 := (numerical32_order x ⟨0⟩ hf b32_zero_fin).mp (by rw [h0, b32_zero_num])
  have hle2 := (numerical32_order ⟨0⟩ x b32_zero_fin hf).mp (by rw [h0, b32_zero_num])
  rw [hkeyx] at hle1 hle2
  have hbits0 : x.bits.toNat = 0 := Int.ofNat.inj (le_antisymm hle1 hle2)
  cases x with
  | mk b =>
    congr 1
    exact UInt32.toNat_inj.mp hbits0

private theorem not_neg_of_pos_val (x : Binary32) (hf : x.Finite) (hpos : 0 < numerical32 x) :
    ¬ x.Negative := by
  intro hneg
  have hneg_b : x.negative = true := (Binary32.negative_iff x).mpr hneg
  have hkey : x.key = -(x.magnitude : Int) := by
    rw [Binary32.key_eq_negative, hneg_b]
    rfl
  have hle : x.key ≤ (⟨0⟩ : Binary32).key := by
    rw [hkey]
    exact Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)
  have hq := (numerical32_order x ⟨0⟩ hf b32_zero_fin).mpr hle
  rw [b32_zero_num] at hq
  exact not_lt_of_ge hq hpos

private theorem nonneg_of_not_neg (x : Binary32) (hf : x.Finite) (hn : ¬ x.Negative) :
    0 ≤ numerical32 x := by
  have hkeyx := (mag_neg_key_of_not_neg x hn).2.2
  have hle : (⟨0⟩ : Binary32).key ≤ x.key := by
    rw [hkeyx]
    exact Int.natCast_nonneg _
  have hq := (numerical32_order ⟨0⟩ x b32_zero_fin hf).mpr hle
  rwa [b32_zero_num] at hq

private theorem floor32_eq_zero_of_lt_one (x : Binary32) (hf : x.Finite) (hn : ¬ x.Negative)
    (hlt : numerical32 x < 1) : floor32 x = ⟨0⟩ := by
  obtain ⟨hmag, hnegf, hkeyx⟩ := mag_neg_key_of_not_neg x hn
  have h1 := pow2_word32_eq_rat 0x3f800000 0 (by decide) (by decide)
  have h1val : numerical32 ⟨0x3f800000⟩ = 1 := h1.2
  have hlt_key := (numerical32_strict_order x ⟨0x3f800000⟩ hf h1.1).mp (by rw [h1val]; exact hlt)
  rw [hkeyx] at hlt_key
  have hbits_lt : x.bits.toNat < 0x3f800000 := Int.ofNat_lt.mp hlt_key
  have hexp : x.magnitude / 2 ^ 23 < 127 := by
    rw [hmag]
    exact Nat.div_lt_of_lt_mul hbits_lt
  rw [floor32_eq_spec]
  unfold floor32Spec
  have hne255 : x.magnitude / 2 ^ 23 ≠ 255 := Nat.ne_of_lt (Nat.lt_trans hexp (by decide))
  have hnot150 : ¬ x.magnitude / 2 ^ 23 ≥ 150 := Nat.not_le_of_lt (Nat.lt_trans hexp (by decide))
  simp only [hne255, hnot150, hexp, hnegf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem roundNearestEven32_underflow_zero :
    roundNearestEven Format.binary32 ((2 : ℝ) ^ (-160 : Int)) = 0 := by
  unfold roundNearestEven
  have hcexp : cexp Format.binary32 ((2 : ℝ) ^ (-160 : Int)) = -149 := by
    rw [cexp_zpow]
    decide
  rw [hcexp]
  have hmul : (2 : ℝ) ^ (-160 : Int) * (2 : ℝ) ^ (-(-149 : Int)) = (2 : ℝ) ^ (-11 : Int) := by
    rw [← zpow_add₀ two_ne_zero]
    rfl
  rw [hmul]
  have hhi : (2 : ℝ) ^ (-11 : Int) < 1 / 2 := by
    rw [one_div, ← zpow_neg_one (2 : ℝ)]
    exact zpow_lt_zpow_right₀ one_lt_two (by decide)
  have hfl : ⌊(2 : ℝ) ^ (-11 : Int)⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by rw [Int.cast_zero]; exact le_of_lt (zpow_pos two_pos _),
      by rw [Int.cast_zero, zero_add]; exact lt_trans hhi ((div_lt_one two_pos).mpr one_lt_two)⟩
  have hne : nearestEvenInt ((2 : ℝ) ^ (-11 : Int)) = 0 := by
    rw [nearestEvenInt_eq_floor_of_frac_lt_half]
    · exact hfl
    · rw [hfl, Int.cast_zero, sub_zero]; exact hhi
  rw [hne, Int.cast_zero, zero_mul]

private theorem mul_self_eq_zero_of_tiny (u : Binary32) (hf : u.Finite) (hn : ¬ u.Negative)
    (hsmall : numerical32 u ≤ (2 : ℚ) ^ (-80 : Int)) : u.mul u = ⟨0⟩ := by
  have hnn := nonneg_of_not_neg u hf hn
  by_cases h0 : numerical32 u = 0
  · rw [eq_zero_of_finite_not_neg_val u hf hn h0]
    decide
  · have hpos : 0 < numerical32 u := lt_of_le_of_ne hnn (Ne.symm h0)
    have hsq_le : numerical32 u * numerical32 u ≤ (2 : ℚ) ^ (-160 : Int) := by
      calc numerical32 u * numerical32 u
          ≤ (2 : ℚ) ^ (-80 : Int) * (2 : ℚ) ^ (-80 : Int) :=
            mul_le_mul hsmall hsmall hnn (le_of_lt (zpow_pos two_pos _))
        _ = (2 : ℚ) ^ (-160 : Int) := by
            rw [← zpow_add₀ two_ne_zero]
            rfl
    have hsq_bound : |numerical32 u * numerical32 u| ≤ (2 : ℚ) ^ (10 : Int) := by
      rw [abs_of_nonneg (mul_nonneg hnn hnn)]
      exact le_trans hsq_le (zpow_le_zpow_right₀ one_le_two (by decide))
    have hfin := binary32_mul_finite_small u u hf hf hsq_bound
    obtain ⟨m, e, hm, hd⟩ := decoded32_pos_finite u hf hpos
    have hmul_eq : u.mul u = ⟨UInt32.ofBitVec (pack Format.binary32
        (roundWithAccuracy Format.binary32 .positive (m * m) (e + e) Accuracy.exact))⟩ := by
      have hbits : (u.mul u).bits = UInt32.ofBitVec (pack Format.binary32
          (UnpackedFloat.mul Format.binary32 (decoded32 u) (decoded32 u))) := by
        change (Float32.Model.pack (UnpackedFloat.mul Format.binary32
          (Float32.Model.ofBits u.bits).unpack (Float32.Model.ofBits u.bits).unpack)).toBits = _
        rw [model_ofBits32_decoded u hf]
        rfl
      rw [hd] at hbits
      cases hres : u.mul u with
      | mk w =>
        rw [hres] at hbits
        exact congrArg Binary32.mk hbits
    have hmul_nneg : ¬ (u.mul u).Negative := by
      rw [hmul_eq]
      exact pack_roundWithAccuracy_pos_not_neg _ _ _
    have hmul_round := binary32_mul_roundNearestEven u u hf hf hfin
    have hmul_le0 : numerical32 (u.mul u) ≤ 0 := by
      have hr_le : (numerical32 u : ℝ) * (numerical32 u : ℝ) ≤ (2 : ℝ) ^ (-160 : Int) := by
        have h := (Rat.cast_le (K := ℝ)).mpr hsq_le
        rwa [Rat.cast_mul, Rat.cast_zpow, Rat.cast_ofNat] at h
      have hm := roundNearestEven_mono Format.binary32 hr_le
      rw [roundNearestEven32_underflow_zero, ← hmul_round] at hm
      exact (Rat.cast_nonpos (K := ℝ)).mp hm
    have hmul_ge0 := nonneg_of_not_neg (u.mul u) hfin hmul_nneg
    exact eq_zero_of_finite_not_neg_val (u.mul u) hfin hmul_nneg (le_antisymm hmul_le0 hmul_ge0)

private theorem zero_mul_pos_eq_zero (v : Binary32) (hf : v.Finite) (hpos : 0 < numerical32 v) :
    (⟨0⟩ : Binary32).mul v = ⟨0⟩ := by
  obtain ⟨m, e, hm, hd⟩ := decoded32_pos_finite v hf hpos
  have hbits : ((⟨0⟩ : Binary32).mul v).bits = UInt32.ofBitVec (pack Format.binary32
      (UnpackedFloat.mul Format.binary32 (decoded32 ⟨0⟩) (decoded32 v))) := by
    change (Float32.Model.pack (UnpackedFloat.mul Format.binary32
      (Float32.Model.ofBits (0 : UInt32)).unpack (Float32.Model.ofBits v.bits).unpack)).toBits = _
    rw [model_ofBits32_decoded v hf]
    rfl
  have h0d : decoded32 ⟨0⟩ = .zero .positive := rfl
  rw [h0d, hd] at hbits
  have hmul0 : UnpackedFloat.mul Format.binary32 (.zero .positive) (.finite .positive m e hm) =
      .zero .positive := rfl
  rw [hmul0] at hbits
  cases hr : (⟨0⟩ : Binary32).mul v with
  | mk w =>
    rw [hr] at hbits
    exact congrArg Binary32.mk (hbits.trans (by decide))

private theorem b32_two_info : (⟨0x40000000⟩ : Binary32).Finite ∧
    numerical32 ⟨0x40000000⟩ = 2 := by
  have h := pow2_word32_eq_rat 0x40000000 1 (by decide) (by decide)
  exact ⟨h.1, h.2⟩

private theorem b32_three_info : (⟨0x40400000⟩ : Binary32).Finite ∧
    numerical32 ⟨0x40400000⟩ = 3 := by
  have h := normal_pos_word32_numerical 0x40400000 (by decide) (by decide)
  refine ⟨h.1, h.2.trans ?_⟩
  change (((3 * 2 ^ 22 : Nat) : ℚ)) * (2 : ℚ) ^ (-((22 : Nat) : Int)) = 3
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, zpow_neg, zpow_natCast,
    mul_inv_cancel_right₀ (pow_ne_zero 22 two_ne_zero)]

private theorem q_two_mul_neg80_le_one : (2 : ℚ) * (2 : ℚ) ^ (-80 : Int) ≤ 1 := by
  rw [show (2 : ℚ) * (2 : ℚ) ^ (-80 : Int) = (2 : ℚ) ^ (1 : Int) * (2 : ℚ) ^ (-80 : Int) by
      rw [zpow_one], ← zpow_add₀ two_ne_zero]
  exact (zpow_le_zpow_right₀ one_le_two (by decide : (1 : Int) + -80 ≤ 0)).trans
    (le_of_eq (zpow_zero 2))

private theorem q_one_le_pow10 : (1 : ℚ) ≤ (2 : ℚ) ^ (10 : Int) :=
  (le_of_eq (zpow_zero 2).symm).trans (zpow_le_zpow_right₀ one_le_two (by decide))

private theorem q_three_le_pow10 : (3 : ℚ) ≤ (2 : ℚ) ^ (10 : Int) := by
  change ((3 : Nat) : ℚ) ≤ ((2 : Nat) : ℚ) ^ ((10 : Nat) : Int)
  rw [zpow_natCast, ← Nat.cast_pow]
  exact Nat.cast_le.mpr (by decide)

private theorem q_neg80_lt_one : (2 : ℚ) ^ (-80 : Int) < 1 :=
  (zpow_lt_zpow_right₀ one_lt_two (by decide : (-80 : Int) < 0)).trans_eq (zpow_zero 2)

private theorem q_pow10_div_pow90 :
    ((2 ^ 10 : Nat) : ℚ) / ((2 ^ 90 : Nat) : ℚ) = (2 : ℚ) ^ (-80 : Int) := by
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_natCast,
    ← zpow_sub₀ two_ne_zero]
  rfl

private theorem smooth_eq_zero_of_tiny (u : Binary32) (hf : u.Finite) (hn : ¬ u.Negative)
    (hsmall : numerical32 u ≤ (2 : ℚ) ^ (-80 : Int)) : smooth u = ⟨0⟩ := by
  unfold smooth
  rw [mul_self_eq_zero_of_tiny u hf hn hsmall]
  have hnn := nonneg_of_not_neg u hf hn
  have h2u_le : numerical32 ⟨0x40000000⟩ * numerical32 u ≤ 1 := by
    rw [b32_two_info.2]
    exact (mul_le_mul_of_nonneg_left hsmall (by decide)).trans q_two_mul_neg80_le_one
  have h2u_nn : 0 ≤ numerical32 ⟨0x40000000⟩ * numerical32 u := by
    rw [b32_two_info.2]
    exact mul_nonneg (by decide) hnn
  have hw_fin := binary32_mul_finite_small ⟨0x40000000⟩ u b32_two_info.1 hf
    ((abs_of_nonneg h2u_nn).symm ▸ h2u_le.trans q_one_le_pow10)
  have hw_round := binary32_mul_roundNearestEven ⟨0x40000000⟩ u b32_two_info.1 hf hw_fin
  have hw_le1 : numerical32 ((⟨0x40000000⟩ : Binary32).mul u) ≤ 1 := by
    have hr : (numerical32 ⟨0x40000000⟩ : ℝ) * (numerical32 u : ℝ) ≤ ((2 ^ 0 : Nat) : ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr h2u_le
      rw [Rat.cast_mul, Rat.cast_one] at h
      rwa [Nat.pow_zero, Nat.cast_one]
    have hm := roundNearestEven_mono Format.binary32 hr
    rw [roundNearestEven32_pow2 0, ← hw_round, Nat.pow_zero, Nat.cast_one] at hm
    exact (Rat.cast_le (K := ℝ)).mp (by rwa [Rat.cast_one])
  have hw_nn : 0 ≤ numerical32 ((⟨0x40000000⟩ : Binary32).mul u) := by
    have hr : (0 : ℝ) ≤ (numerical32 ⟨0x40000000⟩ : ℝ) * (numerical32 u : ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr h2u_nn
      rwa [Rat.cast_zero, Rat.cast_mul] at h
    have hm := roundNearestEven_nonneg Format.binary32 hr
    rw [← hw_round] at hm
    exact (Rat.cast_nonneg (K := ℝ)).mp hm
  have hsub_ge2 : (2 : ℚ) ≤
      numerical32 ⟨0x40400000⟩ - numerical32 ((⟨0x40000000⟩ : Binary32).mul u) := by
    rw [b32_three_info.2]
    have h := sub_le_sub_left hw_le1 (3 : ℚ)
    rwa [show (3 : ℚ) - 1 = 2 by
      change ((3 : Int) : ℚ) - (1 : Int) = (2 : Int); rw [← Int.cast_sub]; rfl] at h
  have hsub_le3 :
      numerical32 ⟨0x40400000⟩ - numerical32 ((⟨0x40000000⟩ : Binary32).mul u) ≤ 3 := by
    rw [b32_three_info.2]
    exact sub_le_self (3 : ℚ) hw_nn
  have hv_fin := binary32_sub_finite_small ⟨0x40400000⟩ ((⟨0x40000000⟩ : Binary32).mul u)
    b32_three_info.1 hw_fin
    ((abs_of_nonneg ((by decide : (0 : ℚ) ≤ 2).trans hsub_ge2)).symm ▸
      hsub_le3.trans q_three_le_pow10)
  have hv_round := binary32_sub_roundNearestEven ⟨0x40400000⟩ ((⟨0x40000000⟩ : Binary32).mul u)
    b32_three_info.1 hw_fin hv_fin
  have hv_pos :
      0 < numerical32 ((⟨0x40400000⟩ : Binary32).sub ((⟨0x40000000⟩ : Binary32).mul u)) := by
    have hr : ((2 ^ 1 : Nat) : ℝ) ≤
        (numerical32 ⟨0x40400000⟩ : ℝ) - (numerical32 ((⟨0x40000000⟩ : Binary32).mul u) : ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr hsub_ge2
      rw [Rat.cast_sub] at h
      exact h
    have hm := roundNearestEven_mono Format.binary32 hr
    rw [roundNearestEven32_pow2 1, ← hv_round] at hm
    have hq : (2 : ℚ) ≤
        numerical32 ((⟨0x40400000⟩ : Binary32).sub ((⟨0x40000000⟩ : Binary32).mul u)) :=
      (Rat.cast_le (K := ℝ)).mp (by rwa [Rat.cast_ofNat])
    exact lt_of_lt_of_le two_pos hq
  exact zero_mul_pos_eq_zero _ hv_fin hv_pos

private theorem coord_div_tiny (c : Coordinate) (hc0 : 0 ≤ c.val) (hc1 : c.val < 1024)
    (k : Nat) (hk : 90 ≤ k) (scale : Binary32) (hs_fin : scale.Finite)
    (hs_val : numerical32 scale = ((2 ^ k : Nat) : ℚ)) :
    floor32 ((coordinateFloat c).div scale) = ⟨0⟩ ∧
      smooth (((coordinateFloat c).div scale).sub (floor32 ((coordinateFloat c).div scale))) =
        ⟨0⟩ := by
  have hs_pos : 0 < numerical32 scale := by
    rw [hs_val]; exact Nat.cast_pos.mpr (Nat.two_pow_pos k)
  by_cases hcz : c.val = 0
  · have hcf0 : coordinateFloat c = ⟨0⟩ := by
      rw [coordinateFloat_eq, ite_eq_right (Int.not_lt.mpr hc0), hcz]
      decide
    obtain ⟨ms, es, hms, hds⟩ := decoded32_pos_finite scale hs_fin hs_pos
    have hdiv0 : (⟨0⟩ : Binary32).div scale = ⟨0⟩ := by
      have hbits : ((⟨0⟩ : Binary32).div scale).bits = UInt32.ofBitVec (pack Format.binary32
          (UnpackedFloat.div Format.binary32 (decoded32 ⟨0⟩) (decoded32 scale))) := by
        change (Float32.Model.pack (UnpackedFloat.div Format.binary32
          (Float32.Model.ofBits (0 : UInt32)).unpack
          (Float32.Model.ofBits scale.bits).unpack)).toBits = _
        rw [model_ofBits32_decoded scale hs_fin]
        rfl
      have h0d : decoded32 ⟨0⟩ = .zero .positive := rfl
      rw [h0d, hds] at hbits
      have hd0 : UnpackedFloat.div Format.binary32 (.zero .positive) (.finite .positive ms es hms) =
          .zero .positive := rfl
      rw [hd0] at hbits
      cases hr : (⟨0⟩ : Binary32).div scale with
      | mk w =>
        rw [hr] at hbits
        exact congrArg Binary32.mk (hbits.trans (by decide))
    rw [hcf0, hdiv0]
    exact ⟨by decide, by decide⟩
  · have hcf_eq : coordinateFloat c = Binary32.ofUInt64 c.val.natAbs.toUInt64 := by
      rw [coordinateFloat_eq, ite_eq_right (Int.not_lt.mpr hc0)]
    have hnat_pos : 0 < c.val.natAbs := Int.natAbs_pos.mpr hcz
    have hnat_le : c.val.natAbs ≤ 2 ^ 10 := by
      have h1 : (c.val.natAbs : Int) = c.val := Int.natAbs_of_nonneg hc0
      exact Int.ofNat_le.mp (h1.symm ▸ Int.le_of_lt hc1)
    have hnat_63 : c.val.natAbs ≤ 2 ^ 63 := hnat_le.trans (by decide)
    have hcf_r := ofNat32_finite_and_roundNearestEven c.val.natAbs hnat_63
    have hcf_fin : (coordinateFloat c).Finite := by rw [hcf_eq]; exact hcf_r.1
    have hcf_pos : 0 < numerical32 (coordinateFloat c) := by
      rw [hcf_eq]; exact ofNat32_pos_of_pos c.val.natAbs hnat_pos hnat_63
    have hcf_le : numerical32 (coordinateFloat c) ≤ ((2 ^ 10 : Nat) : ℚ) := by
      rw [hcf_eq]
      have hm := roundNearestEven_mono Format.binary32 (Nat.cast_le (α := ℝ).mpr hnat_le)
      rw [roundNearestEven32_pow2 10, ← hcf_r.2] at hm
      exact (Rat.cast_le (K := ℝ)).mp (by rwa [Rat.cast_natCast])
    have hquot_pos : 0 < numerical32 (coordinateFloat c) / numerical32 scale :=
      div_pos hcf_pos hs_pos
    have hquot_le :
        numerical32 (coordinateFloat c) / numerical32 scale ≤ (2 : ℚ) ^ (-80 : Int) := by
      have hpow_le : ((2 ^ 90 : Nat) : ℚ) ≤ numerical32 scale := by
        rw [hs_val]
        exact Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hk)
      have h90_pos : (0 : ℚ) < ((2 ^ 90 : Nat) : ℚ) := Nat.cast_pos.mpr (Nat.two_pow_pos 90)
      calc numerical32 (coordinateFloat c) / numerical32 scale
          ≤ ((2 ^ 10 : Nat) : ℚ) / ((2 ^ 90 : Nat) : ℚ) :=
            div_le_div₀ (Nat.cast_nonneg _) hcf_le h90_pos hpow_le
        _ = (2 : ℚ) ^ (-80 : Int) := q_pow10_div_pow90
    have hfx_fin : ((coordinateFloat c).div scale).Finite :=
      binary32_div_finite_small (coordinateFloat c) scale hcf_fin hs_fin (ne_of_gt hs_pos) (by
        rw [abs_of_pos hquot_pos]
        exact le_trans hquot_le (zpow_le_zpow_right₀ one_le_two (by decide)))
    have hfx_round := binary32_div_roundNearestEven (coordinateFloat c) scale hcf_fin hs_fin
      (ne_of_gt hs_pos) hfx_fin
    have hfx_le : numerical32 ((coordinateFloat c).div scale) ≤ (2 : ℚ) ^ (-80 : Int) := by
      have hr : (numerical32 (coordinateFloat c) : ℝ) / (numerical32 scale : ℝ) ≤
          (2 : ℝ) ^ (-80 : Int) := by
        have h := (Rat.cast_le (K := ℝ)).mpr hquot_le
        rwa [Rat.cast_div, Rat.cast_zpow, Rat.cast_ofNat] at h
      have hm := roundNearestEven_mono Format.binary32 hr
      rw [roundNearestEven_zpow Format.binary32 (-80) (by decide), ← hfx_round] at hm
      exact (Rat.cast_le (K := ℝ)).mp (by rwa [Rat.cast_zpow, Rat.cast_ofNat])
    obtain ⟨mc, ec, hmc, hdc⟩ := decoded32_pos_finite (coordinateFloat c) hcf_fin hcf_pos
    obtain ⟨ms, es, hms, hds⟩ := decoded32_pos_finite scale hs_fin hs_pos
    have hfx_nneg : ¬ ((coordinateFloat c).div scale).Negative := by
      have hbits : ((coordinateFloat c).div scale).bits = UInt32.ofBitVec (pack Format.binary32
          (UnpackedFloat.div Format.binary32 (decoded32 (coordinateFloat c))
            (decoded32 scale))) := by
        change (Float32.Model.pack (UnpackedFloat.div Format.binary32
          (Float32.Model.ofBits (coordinateFloat c).bits).unpack
          (Float32.Model.ofBits scale.bits).unpack)).toBits = _
        rw [model_ofBits32_decoded _ hcf_fin, model_ofBits32_decoded _ hs_fin]
        rfl
      rw [hdc, hds] at hbits
      have heq : (coordinateFloat c).div scale = ⟨UInt32.ofBitVec (pack Format.binary32
          (roundWithAccuracy Format.binary32 .positive
            (divCore Format.binary32 mc ec ms es).1
            (divCore Format.binary32 mc ec ms es).2.1
            (divCore Format.binary32 mc ec ms es).2.2))⟩ := by
        cases hq : (coordinateFloat c).div scale with
        | mk w => rw [hq] at hbits; exact congrArg Binary32.mk hbits
      rw [heq]
      exact pack_roundWithAccuracy_pos_not_neg _ _ _
    have hfloor : floor32 ((coordinateFloat c).div scale) = ⟨0⟩ :=
      floor32_eq_zero_of_lt_one _ hfx_fin hfx_nneg (lt_of_le_of_lt hfx_le q_neg80_lt_one)
    refine ⟨hfloor, ?_⟩
    rw [hfloor]
    set fx := (coordinateFloat c).div scale
    by_cases hfx0 : numerical32 fx = 0
    · rw [eq_zero_of_finite_not_neg_val fx hfx_fin hfx_nneg hfx0]
      decide
    · have hfx_pos : 0 < numerical32 fx :=
        lt_of_le_of_ne (nonneg_of_not_neg fx hfx_fin hfx_nneg) (Ne.symm hfx0)
      have hu_fin : (fx.sub ⟨0⟩).Finite :=
        binary32_sub_finite_small fx ⟨0⟩ hfx_fin b32_zero_fin (by
          rw [b32_zero_num, sub_zero, abs_of_pos hfx_pos]
          exact le_trans hfx_le (zpow_le_zpow_right₀ one_le_two (by decide)))
      have hu_round := binary32_sub_roundNearestEven fx ⟨0⟩ hfx_fin b32_zero_fin hu_fin
      rw [b32_zero_num, Rat.cast_zero, sub_zero, roundNearestEven_exact32 fx hfx_fin] at hu_round
      have hu_val : numerical32 (fx.sub ⟨0⟩) = numerical32 fx := Rat.cast_injective hu_round
      have hu_nneg : ¬ (fx.sub ⟨0⟩).Negative :=
        not_neg_of_pos_val _ hu_fin (hu_val ▸ hfx_pos)
      exact smooth_eq_zero_of_tiny (fx.sub ⟨0⟩) hu_fin hu_nneg (hu_val ▸ hfx_le)

def coordZero : Coordinate := ⟨0, by decide⟩

def coordOne : Coordinate := ⟨1, by decide⟩

def originNoiseVal (seed : UInt64) : Binary32 :=
  let h00 := lattice coordZero coordZero seed
  let h10 := lattice coordOne coordZero seed
  let h01 := lattice coordZero coordOne seed
  let h11 := lattice coordOne coordOne seed
  let top := h00.add ((h10.sub h00).mul ⟨0⟩)
  let bot := h01.add ((h11.sub h01).mul ⟨0⟩)
  top.add ((bot.sub top).mul ⟨0⟩)

def originFbmVal (seed : UInt64) : Binary32 :=
  let v := originNoiseVal seed
  let s1 := (⟨0⟩ : Binary32).add ((⟨0x3f000000⟩ : Binary32).mul v)
  let s2 := s1.add ((⟨0x3e800000⟩ : Binary32).mul v)
  let s3 := s2.add ((⟨0x3e000000⟩ : Binary32).mul v)
  s3.add ((⟨0x3d800000⟩ : Binary32).mul v)

private theorem coordinateCast_zero : coordinateCast ⟨0⟩ = coordZero := by decide

private theorem checked_zero_succ : Coordinate.checked (coordZero.val + 1) = some coordOne := by
  decide

private theorem valueNoise_eq_originVal (position : Position)
    (hx0 : 0 ≤ position.x.val) (hx1 : position.x.val < 1024)
    (hy0 : 0 ≤ position.y.val) (hy1 : position.y.val < 1024)
    (k : Nat) (hk : 90 ≤ k) (scale : Binary32) (hs_fin : scale.Finite)
    (hs_val : numerical32 scale = ((2 ^ k : Nat) : ℚ)) (seed : UInt64) :
    valueNoise position scale seed = .ok (originNoiseVal seed) := by
  have hx := coord_div_tiny position.x hx0 hx1 k hk scale hs_fin hs_val
  have hy := coord_div_tiny position.y hy0 hy1 k hk scale hs_fin hs_val
  unfold valueNoise originNoiseVal
  dsimp only
  rw [hx.2, hy.2, hx.1, hy.1, coordinateCast_zero, checked_zero_succ]
  rfl

private theorem bigClassOctave0 :
    bigClassBaseScale.Finite ∧ numerical32 bigClassBaseScale = ((2 ^ 90 : Nat) : ℚ) :=
  pow2_word32_eq_rat 0x6c800000 90 (by decide) (by decide)

private theorem bigClassOctave1_eq : bigClassBaseScale.mul ⟨0x40000000⟩ = ⟨0x6d000000⟩ := by
  decide +kernel

private theorem bigClassOctave2_eq :
    (⟨0x6d000000⟩ : Binary32).mul ⟨0x40000000⟩ = ⟨0x6d800000⟩ := by decide +kernel

private theorem bigClassOctave3_eq :
    (⟨0x6d800000⟩ : Binary32).mul ⟨0x40000000⟩ = ⟨0x6e000000⟩ := by decide +kernel

private theorem amp1_eq :
    (⟨0x3f000000⟩ : Binary32).mul ⟨0x3f000000⟩ = ⟨0x3e800000⟩ := by decide +kernel

private theorem amp2_eq :
    (⟨0x3e800000⟩ : Binary32).mul ⟨0x3f000000⟩ = ⟨0x3e000000⟩ := by decide +kernel

private theorem amp3_eq :
    (⟨0x3e000000⟩ : Binary32).mul ⟨0x3f000000⟩ = ⟨0x3d800000⟩ := by decide +kernel

private theorem bigClassOctave1 :
    (⟨0x6d000000⟩ : Binary32).Finite ∧ numerical32 ⟨0x6d000000⟩ = ((2 ^ 91 : Nat) : ℚ) :=
  pow2_word32_eq_rat 0x6d000000 91 (by decide) (by decide)

private theorem bigClassOctave2 :
    (⟨0x6d800000⟩ : Binary32).Finite ∧ numerical32 ⟨0x6d800000⟩ = ((2 ^ 92 : Nat) : ℚ) :=
  pow2_word32_eq_rat 0x6d800000 92 (by decide) (by decide)

private theorem bigClassOctave3 :
    (⟨0x6e000000⟩ : Binary32).Finite ∧ numerical32 ⟨0x6e000000⟩ = ((2 ^ 93 : Nat) : ℚ) :=
  pow2_word32_eq_rat 0x6e000000 93 (by decide) (by decide)

theorem fbm_eq_originVal (position : Position)
    (hx0 : 0 ≤ position.x.val) (hx1 : position.x.val < 1024)
    (hy0 : 0 ≤ position.y.val) (hy1 : position.y.val < 1024) (seed : UInt64) :
    fbm position seed bigClassBaseScale = .ok (originFbmVal seed) := by
  have hv0 := valueNoise_eq_originVal position hx0 hx1 hy0 hy1 90 (by decide) _
    bigClassOctave0.1 bigClassOctave0.2 seed
  have hv1 := valueNoise_eq_originVal position hx0 hx1 hy0 hy1 91 (by decide) _
    bigClassOctave1.1 bigClassOctave1.2 seed
  have hv2 := valueNoise_eq_originVal position hx0 hx1 hy0 hy1 92 (by decide) _
    bigClassOctave2.1 bigClassOctave2.2 seed
  have hv3 := valueNoise_eq_originVal position hx0 hx1 hy0 hy1 93 (by decide) _
    bigClassOctave3.1 bigClassOctave3.2 seed
  unfold fbm
  rw [octaveLoop, hv0]
  simp only [bind, Except.bind, bigClassOctave1_eq, amp1_eq]
  rw [octaveLoop, hv1]
  simp only [bind, Except.bind, bigClassOctave2_eq, amp2_eq]
  rw [octaveLoop, hv2]
  simp only [bind, Except.bind, bigClassOctave3_eq, amp3_eq]
  rw [octaveLoop, hv3]
  rfl

def bigClassElevSeed : UInt64 := bigClassSeed ^^^ 0xe1e0e1e000000001

private theorem elev_hash00 :
    Rng.hash2 (coordinateWord coordZero) (coordinateWord coordZero) bigClassElevSeed >>> 32 =
      0x860e0d17 := by decide +kernel

private theorem elev_hash10 :
    Rng.hash2 (coordinateWord coordOne) (coordinateWord coordZero) bigClassElevSeed >>> 32 =
      0x6e1561d7 := by decide +kernel

private theorem elev_hash01 :
    Rng.hash2 (coordinateWord coordZero) (coordinateWord coordOne) bigClassElevSeed >>> 32 =
      0xd7eb4a70 := by decide +kernel

private theorem elev_hash11 :
    Rng.hash2 (coordinateWord coordOne) (coordinateWord coordOne) bigClassElevSeed >>> 32 =
      0xe513a402 := by decide +kernel

private theorem elev_lat00 :
    lattice coordZero coordZero bigClassElevSeed = ⟨0x3f060e0d⟩ := by
  unfold lattice; rw [elev_hash00]; decide +kernel

private theorem elev_lat10 :
    lattice coordOne coordZero bigClassElevSeed = ⟨0x3edc2ac4⟩ := by
  unfold lattice; rw [elev_hash10]; decide +kernel

private theorem elev_lat01 :
    lattice coordZero coordOne bigClassElevSeed = ⟨0x3f57eb4a⟩ := by
  unfold lattice; rw [elev_hash01]; decide +kernel

private theorem elev_lat11 :
    lattice coordOne coordOne bigClassElevSeed = ⟨0x3f6513a4⟩ := by
  unfold lattice; rw [elev_hash11]; decide +kernel

private theorem originNoiseVal_elev :
    originNoiseVal bigClassElevSeed = ⟨0x3f060e0d⟩ := by
  unfold originNoiseVal
  rw [elev_lat00, elev_lat10, elev_lat01, elev_lat11]
  decide +kernel

private theorem originFbmVal_elev :
    originFbmVal bigClassElevSeed = ⟨0x3efb5a59⟩ := by
  unfold originFbmVal
  rw [originNoiseVal_elev]
  decide +kernel

private theorem elev_not_lt_030 :
    ¬ (originFbmVal bigClassElevSeed).Less ⟨Acorn.Constants.band030Bits⟩ := by
  rw [originFbmVal_elev]
  have h : (⟨0x3efb5a59⟩ : Binary32).less ⟨Acorn.Constants.band030Bits⟩ = false := by decide
  intro hlt
  exact Bool.noConfusion (((Binary32.less_iff _ _).mpr hlt).symm.trans h)

private theorem elev_not_lt_0335 :
    ¬ (originFbmVal bigClassElevSeed).Less ⟨Acorn.Constants.band0335Bits⟩ := by
  rw [originFbmVal_elev]
  have h : (⟨0x3efb5a59⟩ : Binary32).less ⟨Acorn.Constants.band0335Bits⟩ = false := by decide
  intro hlt
  exact Bool.noConfusion (((Binary32.less_iff _ _).mpr hlt).symm.trans h)

private theorem elev_lt_060 :
    (originFbmVal bigClassElevSeed).Less ⟨Acorn.Constants.band060Bits⟩ := by
  rw [originFbmVal_elev]
  have h : (⟨0x3efb5a59⟩ : Binary32).less ⟨Acorn.Constants.band060Bits⟩ = true := by decide
  exact (Binary32.less_iff _ _).mp h

theorem bigClass_terrain_grass (position : Position)
    (hx0 : 0 ≤ position.x.val) (hx1 : position.x.val < 1024)
    (hy0 : 0 ≤ position.y.val) (hy1 : position.y.val < 1024) :
    terrain position bigClassConfig.raw.seed bigClassConfig.raw.baseScale = .ok .grass := by
  rw [bigClassConfig_raw]
  unfold terrain
  change (do
    let elevation ← fbm position bigClassElevSeed bigClassBaseScale
    let moisture ← fbm position (bigClassSeed ^^^ 0xe1e0e1e000000002) bigClassBaseScale
    return classifyTerrain position bigClassSeed elevation moisture) = .ok .grass
  rw [fbm_eq_originVal position hx0 hx1 hy0 hy1 _, fbm_eq_originVal position hx0 hx1 hy0 hy1 _]
  simp only [bind, Except.bind, pure, Except.pure, classifyTerrain, elev_not_lt_030,
    elev_not_lt_0335, elev_lt_060, ↓reduceIte]

theorem bigClass_box_enterable (world : World bigClassConfig) (pos : BoxPosition bigClassConfig) :
    world.enterable pos.position = .ok true := by
  rw [enterable_static]
  have hx : pos.x.val < 1024 := bigClassConfig_side ▸ pos.x.isLt
  have hy : pos.y.val < 1024 := bigClassConfig_side ▸ pos.y.isLt
  have hgrass := bigClass_terrain_grass pos.position
    (Int.natCast_nonneg pos.x.val) (Int.ofNat_lt.mpr hx)
    (Int.natCast_nonneg pos.y.val) (Int.ofNat_lt.mpr hy)
  rw [hgrass]
  rfl

def directionAction : Direction → Action
  | .north => .north
  | .south => .south
  | .east => .east
  | .west => .west

private theorem directionAction_direction (d : Direction) :
    (directionAction d).direction = some d := by
  cases d <;> rfl

private theorem directionAction_ne_eat (d : Direction) : directionAction d ≠ .eat := by
  cases d <;> decide

theorem bigClass_move_step (world : World bigClassConfig) (direction : Direction)
    (nextPos : BoxPosition bigClassConfig)
    (htr : world.body.position.position.translate direction.delta.1 direction.delta.2 =
      some nextPos.position)
    (henergy : 2 ≤ world.body.energy.val) :
    ∃ next events,
      world.step (directionAction direction) = .ok (next, events) ∧
      next.body.position = nextPos ∧
      world.body.energy.val - 2 ≤ next.body.energy.val := by
  have hok := admissible_step_isOk bigClassConfig_admissible world (directionAction direction)
  cases hstep : world.step (directionAction direction) with
  | error e => rw [hstep] at hok; cases hok
  | ok pair =>
    obtain ⟨next, events⟩ := pair
    refine ⟨next, events, rfl, ?_, ?_⟩
    · obtain ⟨active, hpaid, hbody, _⟩ := step_events world next _ events hstep
      rw [hbody]
      unfold payAndAct at hpaid
      have hcost : (directionAction direction).energyCost (decide (world.dayPhase.val ≥ 4)) ≤ 2 :=
        move_cost_le _ _ direction (directionAction_direction direction)
      cases hsp : world.body.energy.spend
          ((directionAction direction).energyCost (decide (world.dayPhase.val ≥ 4))) with
      | none =>
        exact absurd (spend_none _ _ hsp) (Nat.not_lt.mpr (hcost.trans henergy))
      | some energy =>
        rw [hsp] at hpaid
        dsimp only at hpaid
        have hent : ({ world with body := { world.body with energy := energy } } :
            World bigClassConfig).enterable nextPos.position = .ok true :=
          bigClass_box_enterable _ nextPos
        exact (perform_move { world with body := { world.body with energy := energy } }
          (directionAction direction) direction nextPos (directionAction_direction direction)
          htr hent active hpaid).1
    · obtain ⟨cost, _, hmove, houtcome⟩ := step_energy world next _ events hstep
      have hcost : cost ≤ 2 := hmove direction (directionAction_direction direction)
      rcases houtcome with ⟨_, hlt, _⟩ | ⟨_, _, _, hbal⟩
      · exact absurd hlt (Nat.not_lt.mpr (hcost.trans henergy))
      · have h := hbal (directionAction_ne_eat direction)
        exact Nat.le_trans (Nat.sub_le_sub_left hcost _)
          (Nat.le_of_eq (Nat.eq_sub_of_add_eq h).symm)

def boxDist (a b : BoxPosition bigClassConfig) : Nat :=
  (b.x.val - a.x.val : Int).natAbs + (b.y.val - a.y.val : Int).natAbs

private theorem natAbs_sub_succ_eq {a b : Nat} (h : a < b) :
    ((b : Int) - ((a + 1 : Nat) : Int)).natAbs + 1 = ((b : Int) - (a : Int)).natAbs := by
  have h1 : (b : Int) - ((a + 1 : Nat) : Int) = ((b - (a + 1) : Nat) : Int) :=
    (Int.ofNat_sub h).symm
  have h2 : (b : Int) - (a : Int) = ((b - a : Nat) : Int) :=
    (Int.ofNat_sub (Nat.le_of_lt h)).symm
  rw [h1, h2, Int.natAbs_natCast, Int.natAbs_natCast, Nat.sub_add_eq]
  exact Nat.sub_add_cancel (Nat.sub_pos_of_lt h)

private theorem natAbs_sub_pred_eq {a b : Nat} (h : b < a) :
    ((b : Int) - ((a - 1 : Nat) : Int)).natAbs + 1 = ((b : Int) - (a : Int)).natAbs := by
  have h1 : (b : Int) - ((a - 1 : Nat) : Int) = -(((a - 1 - b : Nat) : Int)) := by
    rw [← neg_sub, Int.ofNat_sub (Nat.le_sub_one_of_lt h)]
  have h2 : (b : Int) - (a : Int) = -(((a - b : Nat) : Int)) := by
    rw [← neg_sub, Int.ofNat_sub (Nat.le_of_lt h)]
  rw [h1, h2, Int.natAbs_neg, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast,
    Nat.sub_right_comm]
  exact Nat.sub_add_cancel (Nat.sub_pos_of_lt h)

private theorem box_step_toward (a b : BoxPosition bigClassConfig) (hne : 0 < boxDist a b) :
    ∃ (direction : Direction) (mid : BoxPosition bigClassConfig),
      a.position.translate direction.delta.1 direction.delta.2 = some mid.position ∧
      boxDist mid b + 1 = boxDist a b := by
  by_cases hxlt : a.x.val < b.x.val
  · have hlt : a.x.val + 1 < bigClassConfig.side := lt_of_le_of_lt hxlt b.x.isLt
    let mid : BoxPosition bigClassConfig := ⟨⟨a.x.val + 1, hlt⟩, a.y⟩
    refine ⟨.east, mid, translate_of_eq a.position mid.position 1 0
      (Int.natCast_add a.x.val 1) (Int.add_zero _).symm, ?_⟩
    unfold boxDist; dsimp only [mid]
    rw [Nat.add_right_comm, natAbs_sub_succ_eq hxlt]
  · by_cases hxgt : b.x.val < a.x.val
    · have hlt : a.x.val - 1 < bigClassConfig.side := lt_of_le_of_lt (Nat.sub_le _ _) a.x.isLt
      let mid : BoxPosition bigClassConfig := ⟨⟨a.x.val - 1, hlt⟩, a.y⟩
      refine ⟨.west, mid, translate_of_eq a.position mid.position (-1) 0
        (Int.ofNat_sub (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hxgt)))
        (Int.add_zero _).symm, ?_⟩
      unfold boxDist; dsimp only [mid]
      rw [Nat.add_right_comm, natAbs_sub_pred_eq hxgt]
    · by_cases hylt : a.y.val < b.y.val
      · have hlt : a.y.val + 1 < bigClassConfig.side := lt_of_le_of_lt hylt b.y.isLt
        let mid : BoxPosition bigClassConfig := ⟨a.x, ⟨a.y.val + 1, hlt⟩⟩
        refine ⟨.south, mid, translate_of_eq a.position mid.position 0 1
          (Int.add_zero _).symm (Int.natCast_add a.y.val 1), ?_⟩
        unfold boxDist; dsimp only [mid]
        rw [Nat.add_assoc, natAbs_sub_succ_eq hylt]
      · have hygt : b.y.val < a.y.val := by
          have hxEq : b.x.val = a.x.val :=
            Nat.le_antisymm (Nat.le_of_not_lt hxlt) (Nat.le_of_not_lt hxgt)
          unfold boxDist at hne
          rw [hxEq, Int.sub_self, Int.natAbs_zero, Nat.zero_add] at hne
          have hneY : (b.y.val : Int) - (a.y.val : Int) ≠ 0 := Int.natAbs_pos.mp hne
          exact Nat.lt_of_le_of_ne (Nat.le_of_not_lt hylt) (fun h => hneY (by rw [h, Int.sub_self]))
        have hlt : a.y.val - 1 < bigClassConfig.side := lt_of_le_of_lt (Nat.sub_le _ _) a.y.isLt
        let mid : BoxPosition bigClassConfig := ⟨a.x, ⟨a.y.val - 1, hlt⟩⟩
        refine ⟨.north, mid, translate_of_eq a.position mid.position 0 (-1)
          (Int.add_zero _).symm
          (Int.ofNat_sub (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hygt))), ?_⟩
        unfold boxDist; dsimp only [mid]
        rw [Nat.add_assoc, natAbs_sub_pred_eq hygt]

private theorem nat_eq_of_int_sub_natAbs_zero {a b : Nat}
    (h : ((b : Int) - (a : Int)).natAbs = 0) : a = b :=
  Int.ofNat.inj (Int.sub_eq_zero.mp (Int.natAbs_eq_zero.mp h)).symm

theorem bigClass_walk_exact :
    ∀ (steps : Nat) (world : World bigClassConfig) (target : BoxPosition bigClassConfig),
      boxDist world.body.position target = steps →
      2 * steps ≤ world.body.energy.val →
      ∃ (actions : List Action) (final : World bigClassConfig),
        actions.length = steps ∧
        world.advanceActions actions = .ok final ∧
        final.body.position = target
  | 0, world, target, hdist, _ => by
    refine ⟨[], world, rfl, rfl, ?_⟩
    unfold boxDist at hdist
    cases hp : world.body.position with
    | mk wx wy =>
      cases target with
      | mk tx ty =>
        rw [hp] at hdist
        dsimp only at hdist
        have ⟨hx0, hy0⟩ := Nat.eq_zero_of_add_eq_zero hdist
        have hx : wx = tx := Fin.ext (nat_eq_of_int_sub_natAbs_zero hx0)
        have hy : wy = ty := Fin.ext (nat_eq_of_int_sub_natAbs_zero hy0)
        rw [hx, hy]
  | steps + 1, world, target, hdist, henergy => by
    obtain ⟨dir, mid, htr, hstepDist⟩ :=
      box_step_toward world.body.position target (hdist.symm ▸ Nat.succ_pos steps)
    have hE2 : 2 ≤ world.body.energy.val :=
      Nat.le_trans (Nat.le_mul_of_pos_right 2 (Nat.succ_pos steps)) henergy
    obtain ⟨next, events, hstep, hpos, he⟩ := bigClass_move_step world dir mid htr hE2
    have hnextDist : boxDist next.body.position target = steps :=
      Nat.succ.inj (hpos.symm ▸ hstepDist.trans hdist)
    have hNextE : 2 * steps ≤ next.body.energy.val := by
      have h1 : 2 * steps ≤ world.body.energy.val - 2 :=
        Nat.le_sub_of_add_le (by rw [← Nat.mul_succ]; exact henergy)
      exact h1.trans he
    obtain ⟨rest, final, hlen, hadv, hfin⟩ :=
      bigClass_walk_exact steps next target hnextDist hNextE
    refine ⟨directionAction dir :: rest, final, by rw [List.length_cons, hlen], ?_, hfin⟩
    rw [World.advanceActions, hstep]
    exact hadv

theorem bigClass_find_feasible (target : BoxPosition bigClassConfig)
    (hdist : boxDist (BoxPosition.center bigClassConfig) target ≤ 45) :
    ∃ (actions : List Action) (final : World bigClassConfig),
      1 ≤ actions.length ∧ actions.length ≤ 45 ∧
      ((World.empty bigClassConfig).setGoal (.find target.position)).advanceActions actions =
        .ok final ∧
      final.goalSatisfied = true := by
  let startWorld := (World.empty bigClassConfig).setGoal (.find target.position)
  by_cases h0 : boxDist (BoxPosition.center bigClassConfig) target = 0
  · have hok := admissible_step_isOk bigClassConfig_admissible startWorld .wait
    cases hstep : startWorld.step .wait with
    | error e => rw [hstep] at hok; cases hok
    | ok pair =>
      obtain ⟨final, events⟩ := pair
      refine ⟨[.wait], final, by decide, by decide, ?_, ?_⟩
      · change startWorld.advanceActions [.wait] = .ok final
        rw [World.advanceActions, hstep]
        rfl
      · have hpos : final.body.position = BoxPosition.center bigClassConfig :=
          step_stays startWorld final .wait events hstep rfl
        have hgoal : final.goal = some (.find target.position) :=
          (World.step_goal startWorld final .wait events hstep).1
        apply (CurrentGoals.find_goal_iff final target.position hgoal).mpr
        rw [hpos]
        unfold boxDist at h0
        have ⟨hx0, hy0⟩ := Nat.eq_zero_of_add_eq_zero h0
        have hxE := nat_eq_of_int_sub_natAbs_zero hx0
        have hyE := nat_eq_of_int_sub_natAbs_zero hy0
        unfold CurrentGoals.InGoalBox BoxPosition.position
        dsimp only
        rw [hxE, hyE, Int.sub_self, Int.sub_self, Int.natAbs_zero]
        exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · have henergy : 2 * boxDist (BoxPosition.center bigClassConfig) target ≤
        startWorld.body.energy.val := by
      have hstart : startWorld.body.energy.val = 2000 := by
        change (Energy.new FeatureConstants.energyMax).val = 2000
        decide
      rw [hstart]
      exact (Nat.mul_le_mul_left 2 hdist).trans (by decide)
    obtain ⟨actions, final, hlen, hadv, hpos⟩ :=
      bigClass_walk_exact (boxDist (BoxPosition.center bigClassConfig) target)
        startWorld target rfl henergy
    refine ⟨actions, final, hlen.symm ▸ Nat.pos_of_ne_zero h0, hlen.symm ▸ hdist, hadv, ?_⟩
    have hgoal : final.goal = some (.find target.position) :=
      (World.advanceActions_goal startWorld final actions hadv).1
    apply (CurrentGoals.find_goal_iff final target.position hgoal).mpr
    rw [hpos]
    unfold CurrentGoals.InGoalBox
    simp only [sub_self, Int.natAbs_zero, FeatureConstants.reachRadius]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

end AcornVerif.Intent.BigClassGridTerrain
