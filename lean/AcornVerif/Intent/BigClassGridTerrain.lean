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
  decide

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
  split at h
  · split at h
    · split at h
      · split at h
        · split at h
          · cases h; rfl
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem bigClassConfig_side : bigClassConfig.side = 1024 := by
  unfold WorldConfig.side
  rw [bigClassConfig_raw]
  rfl

theorem bigClassConfig_center_x : (BoxPosition.center bigClassConfig).x.val = 512 := by
  simp [BoxPosition.center, bigClassConfig_side]

theorem bigClassConfig_center_y : (BoxPosition.center bigClassConfig).y.val = 512 := by
  simp [BoxPosition.center, bigClassConfig_side]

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

private theorem binary32_div_finite_small (a b : Binary32) (ha : a.Finite) (hb : b.Finite)
    (hb_nz : numerical32 b ≠ 0) (hbound : |numerical32 a / numerical32 b| ≤ (2 : ℚ) ^ (10 : Int)) :
    (a.div b).Finite := by
  have hloc := model_div_dyadic_local Format.binary32 (decoded32 a) (decoded32 b)
    (canonical32 a ha).2.1 (canonical32 b hb).2.1 hb_nz 10 hbound
  have hval : |unpackedValue (UnpackedFloat.div Format.binary32 (decoded32 a) (decoded32 b))| ≤
      (2 : ℚ) ^ (16 : Int) := by
    have htri := abs_add_le
      (unpackedValue (UnpackedFloat.div Format.binary32 (decoded32 a) (decoded32 b)) -
        unpackedValue (decoded32 a) / unpackedValue (decoded32 b))
      (unpackedValue (decoded32 a) / unpackedValue (decoded32 b))
    rw [sub_add_cancel] at htri
    have h2 := hloc.2
    unfold numerical32 at hbound
    norm_num [Format.mantissaBits, Format.minExponent] at h2 ⊢
    have h10 : ((2 : ℚ) ^ (10 : Int)) = 1024 := by norm_num
    rw [h10] at hbound
    linarith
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
    exact pack32_of_bound _ hloc.1 hval

private theorem binary32_mul_finite_small (a b : Binary32) (ha : a.Finite) (hb : b.Finite)
    (hbound : |numerical32 a * numerical32 b| ≤ (2 : ℚ) ^ (10 : Int)) :
    (a.mul b).Finite := by
  have hloc := model_mul_dyadic_local Format.binary32 (decoded32 a) (decoded32 b)
    (canonical32 a ha).2.1 (canonical32 b hb).2.1 10 hbound
  have hval : |unpackedValue (UnpackedFloat.mul Format.binary32 (decoded32 a) (decoded32 b))| ≤
      (2 : ℚ) ^ (16 : Int) := by
    have htri := abs_add_le
      (unpackedValue (UnpackedFloat.mul Format.binary32 (decoded32 a) (decoded32 b)) -
        unpackedValue (decoded32 a) * unpackedValue (decoded32 b))
      (unpackedValue (decoded32 a) * unpackedValue (decoded32 b))
    rw [sub_add_cancel] at htri
    have h2 := hloc.2
    unfold numerical32 at hbound
    norm_num [Format.mantissaBits, Format.minExponent] at h2 ⊢
    have h10 : ((2 : ℚ) ^ (10 : Int)) = 1024 := by norm_num
    rw [h10] at hbound
    linarith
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
    exact pack32_of_bound _ hloc.1 hval

private theorem binary32_sub_finite_small (a b : Binary32) (ha : a.Finite) (hb : b.Finite)
    (hbound : |numerical32 a - numerical32 b| ≤ (2 : ℚ) ^ (10 : Int)) :
    (a.sub b).Finite := by
  have hloc := model_sub_dyadic_local Format.binary32 (decoded32 a) (decoded32 b)
    (canonical32 a ha).2.1 (canonical32 b hb).2.1 10 hbound
  have hval : |unpackedValue (UnpackedFloat.sub Format.binary32 (decoded32 a) (decoded32 b))| ≤
      (2 : ℚ) ^ (16 : Int) := by
    have htri := abs_add_le
      (unpackedValue (UnpackedFloat.sub Format.binary32 (decoded32 a) (decoded32 b)) -
        (unpackedValue (decoded32 a) - unpackedValue (decoded32 b)))
      (unpackedValue (decoded32 a) - unpackedValue (decoded32 b))
    rw [sub_add_cancel] at htri
    have h2 := hloc.2
    unfold numerical32 at hbound
    norm_num [Format.mantissaBits, Format.minExponent] at h2 ⊢
    have h10 : ((2 : ℚ) ^ (10 : Int)) = 1024 := by norm_num
    rw [h10] at hbound
    linarith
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
    exact pack32_of_bound _ hloc.1 hval

private theorem decoded32_pos_finite (v : Binary32) (hf : v.Finite) (hpos : 0 < numerical32 v) :
    ∃ m e hpm, decoded32 v = .finite .positive m e hpm := by
  have cv := canonical32 v hf
  cases hdv : decoded32 v with
  | notANumber => rw [hdv] at cv; simp [UnpackedFloat.isFinite] at cv
  | infinity _ => rw [hdv] at cv; simp [UnpackedFloat.isFinite] at cv
  | zero _ => unfold numerical32 at hpos; rw [hdv] at hpos; simp [unpackedValue] at hpos
  | finite sv mv ev hmv =>
    cases sv with
    | positive => exact ⟨mv, ev, hmv, rfl⟩
    | negative =>
      have hneg : numerical32 v < 0 := by
        unfold numerical32; rw [hdv]
        simp only [unpackedValue, signCoefficient, neg_mul, one_mul]
        have hq : (0 : ℚ) < (mv : ℚ) * (2 : ℚ) ^ ev :=
          mul_pos (Nat.cast_pos.mpr hmv) (zpow_pos (by norm_num) _)
        linarith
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
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.shiftLeft_eq]
    have h0 : 0 * 2 ^ 8 ||| exp.toNat = exp.toNat := by simp
    rw [h0]
  have hlt : (packComponents Format.binary32 .positive exp man).toNat < 2 ^ 31 := by
    have he : exp.toNat < 2 ^ 8 := exp.isLt
    have hm : man.toNat < 2 ^ 23 := man.isLt
    rw [hbits_eq]
    have hdiv : ((exp.toNat * 2 ^ 23) ||| man.toNat) / 2 ^ 23 = exp.toNat := by
      rw [Nat.or_div_two_pow, Nat.mul_div_cancel _ (by decide),
        Nat.div_eq_of_lt hm, Nat.or_zero]
    omega
  unfold Binary32.Negative
  change ¬ 2 ^ 31 ≤ (packComponents Format.binary32 .positive exp man).toNat
  omega

private theorem pack_roundWithAccuracy_pos_not_neg (m : Nat) (e : Int) (acc : Accuracy) :
    ¬ (⟨UInt32.ofBitVec
      (pack Format.binary32 (roundWithAccuracy Format.binary32 .positive m e acc))⟩ :
      Binary32).Negative := by
  set u := roundWithAccuracy Format.binary32 .positive m e acc
  have hu : u = .zero .positive ∨ ∃ mf ef hp, u = .finite .positive mf ef hp := by
    dsimp [u, roundWithAccuracy]
    set p := shiftToTargetExponent Format.binary32
        (shiftToTargetExponent Format.binary32 m e acc).1.roundedMantissa
        (shiftToTargetExponent Format.binary32 m e acc).2 Accuracy.exact
    by_cases h0 : p.1.mantissa = 0
    · exact Or.inl (by simp [h0])
    · exact Or.inr ⟨p.1.mantissa, p.2, Nat.pos_of_ne_zero h0, by simp [h0]⟩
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

private theorem eq_zero_of_finite_not_neg_val (x : Binary32) (hf : x.Finite) (hn : ¬ x.Negative)
    (h0 : numerical32 x = 0) : x = ⟨0⟩ := by
  have hb : x.bits.toNat < 2 ^ 31 := by unfold Binary32.Negative at hn; omega
  have hmag : x.magnitude = x.bits.toNat := by
    unfold Binary32.magnitude
    rw [UInt32.toNat_and, show (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb]
  have hkey0 : (⟨0⟩ : Binary32).key = 0 := rfl
  have hfin0 : (⟨0⟩ : Binary32).Finite := by decide
  have hnum0 : numerical32 ⟨0⟩ = 0 := by decide
  have hnegf : x.negative = false := by
    cases h : x.negative with
    | false => rfl
    | true => exact absurd ((Binary32.negative_iff x).mp h) hn
  have hkeyx : x.key = (x.bits.toNat : Int) := by
    rw [Binary32.key_eq_negative]
    simp [hnegf, hmag]
  have hle1 := (numerical32_order x ⟨0⟩ hf hfin0).mp (by rw [h0, hnum0])
  have hle2 := (numerical32_order ⟨0⟩ x hfin0 hf).mp (by rw [h0, hnum0])
  rw [hkeyx, hkey0] at hle1 hle2
  have hbits0 : x.bits.toNat = 0 := by omega
  cases x with
  | mk b =>
    congr 1
    exact UInt32.toNat_inj.mp hbits0

private theorem not_neg_of_pos_val (x : Binary32) (hf : x.Finite) (hpos : 0 < numerical32 x) :
    ¬ x.Negative := by
  intro hneg
  have hneg_b : x.negative = true := (Binary32.negative_iff x).mpr hneg
  have hkey : x.key = -(x.magnitude : Int) := by
    rw [Binary32.key_eq_negative]
    simp [hneg_b]
  have hfin0 : (⟨0⟩ : Binary32).Finite := by decide
  have hnum0 : numerical32 ⟨0⟩ = 0 := by decide
  have hle : x.key ≤ (⟨0⟩ : Binary32).key := by
    rw [hkey]
    change -(x.magnitude : Int) ≤ 0
    omega
  have hq := (numerical32_order x ⟨0⟩ hf hfin0).mpr hle
  rw [hnum0] at hq
  linarith

private theorem nonneg_of_not_neg (x : Binary32) (hf : x.Finite) (hn : ¬ x.Negative) :
    0 ≤ numerical32 x := by
  have hb : x.bits.toNat < 2 ^ 31 := by unfold Binary32.Negative at hn; omega
  have hmag : x.magnitude = x.bits.toNat := by
    unfold Binary32.magnitude
    rw [UInt32.toNat_and, show (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb]
  have hnegf : x.negative = false := by
    cases h : x.negative with
    | false => rfl
    | true => exact absurd ((Binary32.negative_iff x).mp h) hn
  have hkeyx : x.key = (x.bits.toNat : Int) := by
    rw [Binary32.key_eq_negative]
    simp [hnegf, hmag]
  have hfin0 : (⟨0⟩ : Binary32).Finite := by decide
  have hnum0 : numerical32 ⟨0⟩ = 0 := by decide
  have hle : (⟨0⟩ : Binary32).key ≤ x.key := by
    rw [hkeyx]
    change (0 : Int) ≤ (x.bits.toNat : Int)
    omega
  have hq := (numerical32_order ⟨0⟩ x hfin0 hf).mpr hle
  rwa [hnum0] at hq

private theorem floor32_eq_zero_of_lt_one (x : Binary32) (hf : x.Finite) (hn : ¬ x.Negative)
    (hlt : numerical32 x < 1) : floor32 x = ⟨0⟩ := by
  have hb : x.bits.toNat < 2 ^ 31 := by unfold Binary32.Negative at hn; omega
  have hmag : x.magnitude = x.bits.toNat := by
    unfold Binary32.magnitude
    rw [UInt32.toNat_and, show (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb]
  have hnegf : x.negative = false := by
    cases h : x.negative with
    | false => rfl
    | true => exact absurd ((Binary32.negative_iff x).mp h) hn
  have hkeyx : x.key = (x.bits.toNat : Int) := by
    rw [Binary32.key_eq_negative]
    simp [hnegf, hmag]
  have h1 := pow2_word32_eq_rat 0x3f800000 0 (by decide) (by decide)
  have h1val : numerical32 ⟨0x3f800000⟩ = 1 := by simpa using h1.2
  have hlt_key := (numerical32_strict_order x ⟨0x3f800000⟩ hf h1.1).mp (by rw [h1val]; exact hlt)
  rw [hkeyx] at hlt_key
  have hbits_lt : x.bits.toNat < 0x3f800000 := by
    change (x.bits.toNat : Int) < (0x3f800000 : Int) at hlt_key
    omega
  have hexp : x.magnitude / 2 ^ 23 < 127 := by
    rw [hmag]
    omega
  rw [floor32_eq_spec]
  unfold floor32Spec
  have hne255 : x.magnitude / 2 ^ 23 ≠ 255 := by omega
  have hnot150 : ¬ x.magnitude / 2 ^ 23 ≥ 150 := by omega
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
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
  rw [hmul]
  have hhi : (2 : ℝ) ^ (-11 : Int) < 1 / 2 := by norm_num
  have hfl : ⌊(2 : ℝ) ^ (-11 : Int)⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by simp, by norm_num⟩
  have hne : nearestEvenInt ((2 : ℝ) ^ (-11 : Int)) = 0 := by
    rw [nearestEvenInt_eq_floor_of_frac_lt_half]
    · exact hfl
    · rw [hfl]; simp only [Int.cast_zero, sub_zero]; exact hhi
  rw [hne]
  simp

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
            mul_le_mul hsmall hsmall hnn (le_of_lt (zpow_pos (by norm_num) _))
        _ = (2 : ℚ) ^ (-160 : Int) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
            rfl
    have hsq_bound : |numerical32 u * numerical32 u| ≤ (2 : ℚ) ^ (10 : Int) := by
      rw [abs_of_nonneg (mul_nonneg hnn hnn)]
      exact le_trans hsq_le (zpow_le_zpow_right₀ (by norm_num) (by decide))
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
        simpa using (Rat.cast_le (K := ℝ)).mpr hsq_le
      have hm := roundNearestEven_mono Format.binary32 hr_le
      rw [roundNearestEven32_underflow_zero, ← hmul_round] at hm
      exact_mod_cast hm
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

private theorem smooth_eq_zero_of_tiny (u : Binary32) (hf : u.Finite) (hn : ¬ u.Negative)
    (hsmall : numerical32 u ≤ (2 : ℚ) ^ (-80 : Int)) : smooth u = ⟨0⟩ := by
  unfold smooth
  rw [mul_self_eq_zero_of_tiny u hf hn hsmall]
  have hnn := nonneg_of_not_neg u hf hn
  have h2_info := pow2_word32_eq_rat 0x40000000 1 (by decide) (by decide)
  have h2_val : numerical32 ⟨0x40000000⟩ = 2 := by simpa using h2_info.2
  have h3_info := normal_pos_word32_numerical 0x40400000 (by decide) (by decide)
  have h3_val : numerical32 ⟨0x40400000⟩ = 3 := by
    rw [h3_info.2]; norm_num
  have h2u_le : numerical32 ⟨0x40000000⟩ * numerical32 u ≤ 1 := by
    rw [h2_val]
    have hpow : (2 : ℚ) * (2 : ℚ) ^ (-80 : Int) ≤ 1 := by norm_num
    linarith
  have h2u_nn : 0 ≤ numerical32 ⟨0x40000000⟩ * numerical32 u := by
    rw [h2_val]; linarith
  have hw_fin := binary32_mul_finite_small ⟨0x40000000⟩ u h2_info.1 hf (by
    rw [abs_of_nonneg h2u_nn]
    exact le_trans h2u_le (by norm_num))
  have hw_round := binary32_mul_roundNearestEven ⟨0x40000000⟩ u h2_info.1 hf hw_fin
  have hw_le1 : numerical32 ((⟨0x40000000⟩ : Binary32).mul u) ≤ 1 := by
    have hr : (numerical32 ⟨0x40000000⟩ : ℝ) * (numerical32 u : ℝ) ≤ ((2 ^ 0 : Nat) : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr h2u_le
    have hm := roundNearestEven_mono Format.binary32 hr
    rw [roundNearestEven32_pow2 0, ← hw_round] at hm
    exact (Rat.cast_le (K := ℝ)).mp (by simpa using hm)
  have hw_nn : 0 ≤ numerical32 ((⟨0x40000000⟩ : Binary32).mul u) := by
    have hr : (0 : ℝ) ≤ (numerical32 ⟨0x40000000⟩ : ℝ) * (numerical32 u : ℝ) := by
      exact_mod_cast h2u_nn
    have hm := roundNearestEven_nonneg Format.binary32 hr
    rw [← hw_round] at hm
    exact_mod_cast hm
  have hv_fin := binary32_sub_finite_small ⟨0x40400000⟩ ((⟨0x40000000⟩ : Binary32).mul u)
    h3_info.1 hw_fin (by
      rw [h3_val, abs_of_nonneg (by linarith)]
      norm_num at hw_nn ⊢
      linarith)
  have hv_round := binary32_sub_roundNearestEven ⟨0x40400000⟩ ((⟨0x40000000⟩ : Binary32).mul u)
    h3_info.1 hw_fin hv_fin
  have hv_pos :
      0 < numerical32 ((⟨0x40400000⟩ : Binary32).sub ((⟨0x40000000⟩ : Binary32).mul u)) := by
    have hr : ((2 ^ 1 : Nat) : ℝ) ≤
        (numerical32 ⟨0x40400000⟩ : ℝ) - (numerical32 ((⟨0x40000000⟩ : Binary32).mul u) : ℝ) := by
      rw [h3_val]
      have hw_r : (numerical32 ((⟨0x40000000⟩ : Binary32).mul u) : ℝ) ≤ 1 := by
        exact_mod_cast hw_le1
      norm_num
      linarith
    have hm := roundNearestEven_mono Format.binary32 hr
    rw [roundNearestEven32_pow2 1, ← hv_round] at hm
    have hq : (2 : ℚ) ≤
        numerical32 ((⟨0x40400000⟩ : Binary32).sub ((⟨0x40000000⟩ : Binary32).mul u)) := by
      exact_mod_cast hm
    linarith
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
      rw [coordinateFloat_eq, ite_eq_right (by omega), show c.val.natAbs = 0 by omega]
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
      rw [coordinateFloat_eq, ite_eq_right (by omega)]
    have hnat_pos : 0 < c.val.natAbs := by omega
    have hnat_le : c.val.natAbs ≤ 2 ^ 10 := by omega
    have hnat_63 : c.val.natAbs ≤ 2 ^ 63 := by omega
    have hcf_r := ofNat32_finite_and_roundNearestEven c.val.natAbs hnat_63
    have hcf_fin : (coordinateFloat c).Finite := by rw [hcf_eq]; exact hcf_r.1
    have hcf_pos : 0 < numerical32 (coordinateFloat c) := by
      rw [hcf_eq]; exact ofNat32_pos_of_pos c.val.natAbs hnat_pos hnat_63
    have hcf_le : numerical32 (coordinateFloat c) ≤ ((2 ^ 10 : Nat) : ℚ) := by
      rw [hcf_eq]
      have hm := roundNearestEven_mono Format.binary32
        (show (c.val.natAbs : ℝ) ≤ ((2 ^ 10 : Nat) : ℝ) by exact_mod_cast hnat_le)
      rw [roundNearestEven32_pow2 10, ← hcf_r.2] at hm
      exact_mod_cast hm
    have hquot_pos : 0 < numerical32 (coordinateFloat c) / numerical32 scale :=
      div_pos hcf_pos hs_pos
    have hquot_le :
        numerical32 (coordinateFloat c) / numerical32 scale ≤ (2 : ℚ) ^ (-80 : Int) := by
      have hpow_le : ((2 ^ 90 : Nat) : ℚ) ≤ numerical32 scale := by
        rw [hs_val]
        exact_mod_cast Nat.pow_le_pow_right (by decide) hk
      have h90_pos : (0 : ℚ) < ((2 ^ 90 : Nat) : ℚ) := by norm_num
      calc numerical32 (coordinateFloat c) / numerical32 scale
          ≤ ((2 ^ 10 : Nat) : ℚ) / ((2 ^ 90 : Nat) : ℚ) :=
            div_le_div₀ (by positivity) hcf_le h90_pos hpow_le
        _ = (2 : ℚ) ^ (-80 : Int) := by norm_num
    have hfx_fin : ((coordinateFloat c).div scale).Finite :=
      binary32_div_finite_small (coordinateFloat c) scale hcf_fin hs_fin (ne_of_gt hs_pos) (by
        rw [abs_of_pos hquot_pos]
        exact le_trans hquot_le (zpow_le_zpow_right₀ (by norm_num) (by decide)))
    have hfx_round := binary32_div_roundNearestEven (coordinateFloat c) scale hcf_fin hs_fin
      (ne_of_gt hs_pos) hfx_fin
    have hfx_le : numerical32 ((coordinateFloat c).div scale) ≤ (2 : ℚ) ^ (-80 : Int) := by
      have hr : (numerical32 (coordinateFloat c) : ℝ) / (numerical32 scale : ℝ) ≤
          (2 : ℝ) ^ (-80 : Int) := by
        simpa using (Rat.cast_le (K := ℝ)).mpr hquot_le
      have hm := roundNearestEven_mono Format.binary32 hr
      rw [roundNearestEven_zpow Format.binary32 (-80) (by decide), ← hfx_round] at hm
      exact (Rat.cast_le (K := ℝ)).mp (by simpa using hm)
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
      floor32_eq_zero_of_lt_one _ hfx_fin hfx_nneg
        (lt_of_le_of_lt hfx_le (by norm_num))
    refine ⟨hfloor, ?_⟩
    rw [hfloor]
    set fx := (coordinateFloat c).div scale
    by_cases hfx0 : numerical32 fx = 0
    · rw [eq_zero_of_finite_not_neg_val fx hfx_fin hfx_nneg hfx0]
      decide
    · have hfx_pos : 0 < numerical32 fx :=
        lt_of_le_of_ne (nonneg_of_not_neg fx hfx_fin hfx_nneg) (Ne.symm hfx0)
      have h0_fin : (⟨0⟩ : Binary32).Finite := by decide
      have h0_val : numerical32 ⟨0⟩ = 0 := by decide
      have hu_fin : (fx.sub ⟨0⟩).Finite :=
        binary32_sub_finite_small fx ⟨0⟩ hfx_fin h0_fin (by
          rw [h0_val, sub_zero, abs_of_pos hfx_pos]
          exact le_trans hfx_le (zpow_le_zpow_right₀ (by norm_num) (by decide)))
      have hu_round := binary32_sub_roundNearestEven fx ⟨0⟩ hfx_fin h0_fin hu_fin
      rw [h0_val, Rat.cast_zero, sub_zero, roundNearestEven_exact32 fx hfx_fin] at hu_round
      have hu_val : numerical32 (fx.sub ⟨0⟩) = numerical32 fx := by exact_mod_cast hu_round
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
  decide

private theorem bigClassOctave2_eq :
    (⟨0x6d000000⟩ : Binary32).mul ⟨0x40000000⟩ = ⟨0x6d800000⟩ := by decide

private theorem bigClassOctave3_eq :
    (⟨0x6d800000⟩ : Binary32).mul ⟨0x40000000⟩ = ⟨0x6e000000⟩ := by decide

private theorem amp1_eq : (⟨0x3f000000⟩ : Binary32).mul ⟨0x3f000000⟩ = ⟨0x3e800000⟩ := by decide

private theorem amp2_eq : (⟨0x3e800000⟩ : Binary32).mul ⟨0x3f000000⟩ = ⟨0x3e000000⟩ := by decide

private theorem amp3_eq : (⟨0x3e000000⟩ : Binary32).mul ⟨0x3f000000⟩ = ⟨0x3d800000⟩ := by decide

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
      0x860e0d17 := by decide

private theorem elev_hash10 :
    Rng.hash2 (coordinateWord coordOne) (coordinateWord coordZero) bigClassElevSeed >>> 32 =
      0x6e1561d7 := by decide

private theorem elev_hash01 :
    Rng.hash2 (coordinateWord coordZero) (coordinateWord coordOne) bigClassElevSeed >>> 32 =
      0xd7eb4a70 := by decide

private theorem elev_hash11 :
    Rng.hash2 (coordinateWord coordOne) (coordinateWord coordOne) bigClassElevSeed >>> 32 =
      0xe513a402 := by decide

private theorem elev_lat00 :
    lattice coordZero coordZero bigClassElevSeed = ⟨0x3f060e0d⟩ := by
  unfold lattice; rw [elev_hash00]; decide

private theorem elev_lat10 :
    lattice coordOne coordZero bigClassElevSeed = ⟨0x3edc2ac4⟩ := by
  unfold lattice; rw [elev_hash10]; decide

private theorem elev_lat01 :
    lattice coordZero coordOne bigClassElevSeed = ⟨0x3f57eb4a⟩ := by
  unfold lattice; rw [elev_hash01]; decide

private theorem elev_lat11 :
    lattice coordOne coordOne bigClassElevSeed = ⟨0x3f6513a4⟩ := by
  unfold lattice; rw [elev_hash11]; decide

private theorem originNoiseVal_elev :
    originNoiseVal bigClassElevSeed = ⟨0x3f060e0d⟩ := by
  unfold originNoiseVal
  rw [elev_lat00, elev_lat10, elev_lat01, elev_lat11]
  decide

private theorem originFbmVal_elev :
    originFbmVal bigClassElevSeed = ⟨0x3efb5a59⟩ := by
  unfold originFbmVal
  rw [originNoiseVal_elev]
  decide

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
    (Int.natCast_nonneg pos.x.val) (by change (pos.x.val : Int) < 1024; omega)
    (Int.natCast_nonneg pos.y.val) (by change (pos.y.val : Int) < 1024; omega)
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
        have hlt := spend_none _ _ hsp
        omega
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
      · omega
      · have h := hbal (directionAction_ne_eat direction)
        omega

def boxDist (a b : BoxPosition bigClassConfig) : Nat :=
  (b.x.val - a.x.val : Int).natAbs + (b.y.val - a.y.val : Int).natAbs

private theorem box_step_toward (a b : BoxPosition bigClassConfig) (hne : 0 < boxDist a b) :
    ∃ (direction : Direction) (mid : BoxPosition bigClassConfig),
      a.position.translate direction.delta.1 direction.delta.2 = some mid.position ∧
      boxDist mid b + 1 = boxDist a b := by
  by_cases hxlt : a.x.val < b.x.val
  · have hlt : a.x.val + 1 < bigClassConfig.side := lt_of_le_of_lt hxlt b.x.isLt
    let mid : BoxPosition bigClassConfig := ⟨⟨a.x.val + 1, hlt⟩, a.y⟩
    refine ⟨.east, mid, translate_of_eq a.position mid.position 1 0 ?_ ?_, ?_⟩
    · change ((a.x.val + 1 : Nat) : Int) = (a.x.val : Int) + 1; omega
    · change (a.y.val : Int) = (a.y.val : Int) + 0; omega
    · unfold boxDist; dsimp [mid]; omega
  · by_cases hxgt : b.x.val < a.x.val
    · have hlt : a.x.val - 1 < bigClassConfig.side := lt_of_le_of_lt (Nat.sub_le _ _) a.x.isLt
      let mid : BoxPosition bigClassConfig := ⟨⟨a.x.val - 1, hlt⟩, a.y⟩
      refine ⟨.west, mid, translate_of_eq a.position mid.position (-1) 0 ?_ ?_, ?_⟩
      · change ((a.x.val - 1 : Nat) : Int) = (a.x.val : Int) + (-1); omega
      · change (a.y.val : Int) = (a.y.val : Int) + 0; omega
      · unfold boxDist; dsimp [mid]; omega
    · by_cases hylt : a.y.val < b.y.val
      · have hlt : a.y.val + 1 < bigClassConfig.side := lt_of_le_of_lt hylt b.y.isLt
        let mid : BoxPosition bigClassConfig := ⟨a.x, ⟨a.y.val + 1, hlt⟩⟩
        refine ⟨.south, mid, translate_of_eq a.position mid.position 0 1 ?_ ?_, ?_⟩
        · change (a.x.val : Int) = (a.x.val : Int) + 0; omega
        · change ((a.y.val + 1 : Nat) : Int) = (a.y.val : Int) + 1; omega
        · unfold boxDist; dsimp [mid]; omega
      · have hygt : b.y.val < a.y.val := by unfold boxDist at hne; omega
        have hlt : a.y.val - 1 < bigClassConfig.side := lt_of_le_of_lt (Nat.sub_le _ _) a.y.isLt
        let mid : BoxPosition bigClassConfig := ⟨a.x, ⟨a.y.val - 1, hlt⟩⟩
        refine ⟨.north, mid, translate_of_eq a.position mid.position 0 (-1) ?_ ?_, ?_⟩
        · change (a.x.val : Int) = (a.x.val : Int) + 0; omega
        · change ((a.y.val - 1 : Nat) : Int) = (a.y.val : Int) + (-1); omega
        · unfold boxDist; dsimp [mid]; omega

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
        have hx : wx = tx := Fin.ext (by omega)
        have hy : wy = ty := Fin.ext (by omega)
        rw [hx, hy]
  | steps + 1, world, target, hdist, henergy => by
    obtain ⟨dir, mid, htr, hstepDist⟩ := box_step_toward world.body.position target (by omega)
    obtain ⟨next, events, hstep, hpos, he⟩ := bigClass_move_step world dir mid htr (by omega)
    have hnextDist : boxDist next.body.position target = steps := by rw [hpos]; omega
    obtain ⟨rest, final, hlen, hadv, hfin⟩ :=
      bigClass_walk_exact steps next target hnextDist (by omega)
    refine ⟨directionAction dir :: rest, final, by simp [hlen], ?_, hfin⟩
    rw [World.advanceActions, hstep]
    exact hadv

theorem bigClass_reach_feasible (target : BoxPosition bigClassConfig)
    (hdist : boxDist (BoxPosition.center bigClassConfig) target ≤ 45) :
    ∃ (actions : List Action) (final : World bigClassConfig),
      1 ≤ actions.length ∧ actions.length ≤ 45 ∧
      ((World.empty bigClassConfig).setGoal (.reach target.position)).advanceActions actions =
        .ok final ∧
      final.goalSatisfied = true := by
  let startWorld := (World.empty bigClassConfig).setGoal (.reach target.position)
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
        have hgoal : final.goal = some (.reach target.position) :=
          (World.step_goal startWorld final .wait events hstep).1
        apply (CurrentGoals.reach_goal_iff final target.position hgoal).mpr
        rw [hpos]
        unfold boxDist at h0
        unfold CurrentGoals.InGoalBox BoxPosition.position
        dsimp only
        change _ ≤ 3 ∧ _ ≤ 3
        omega
  · have henergy : 2 * boxDist (BoxPosition.center bigClassConfig) target ≤
        startWorld.body.energy.val := by
      have hstart : startWorld.body.energy.val = 2000 := by
        change (Energy.new FeatureConstants.energyMax).val = 2000
        decide
      omega
    obtain ⟨actions, final, hlen, hadv, hpos⟩ :=
      bigClass_walk_exact (boxDist (BoxPosition.center bigClassConfig) target)
        startWorld target rfl henergy
    refine ⟨actions, final, by omega, by omega, hadv, ?_⟩
    have hgoal : final.goal = some (.reach target.position) :=
      (World.advanceActions_goal startWorld final actions hadv).1
    apply (CurrentGoals.reach_goal_iff final target.position hgoal).mpr
    rw [hpos]
    unfold CurrentGoals.InGoalBox
    simp [FeatureConstants.reachRadius]

end AcornVerif.Intent.BigClassGridTerrain
