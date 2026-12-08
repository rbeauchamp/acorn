module

public import AcornContractsVerif.CurrentRounding
public import AcornWorlds.Geometry

@[expose] public section

open Acorn
open Float.Model (Format totalExponent UnpackedFloat)
open Float.Model.UnpackedFloat
open AcornVerif.CurrentFloat AcornVerif.CurrentPower AcornVerif.CurrentArithmetic
open AcornVerif.CurrentOrder AcornVerif.CurrentOperations AcornVerif.CurrentDivision

namespace AcornVerif.CurrentRounding

section WorldAdmissionBridge

open Acorn.Host

theorem pow2_word32_eq_rat (bits : UInt32) (k : Nat) (hk : k ≤ 127)
    (hbits : bits.toNat = (k + 127) * 2 ^ 23) :
    (⟨bits⟩ : Binary32).Finite ∧ numerical32 ⟨bits⟩ = ((2 ^ k : Nat) : ℚ) := by
  have hdiv : bits.toNat / 2 ^ 23 = k + 127 := by
    rw [hbits, Nat.mul_div_cancel _ (by decide)]
  have hmod : bits.toNat % 2 ^ 23 = 0 := by
    rw [hbits, Nat.mul_mod_left]
  have hnorm := normal_pos_word32_numerical bits (by omega) (by omega)
  refine ⟨hnorm.1, ?_⟩
  rw [hnorm.2, hdiv, hmod, Nat.add_zero, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_ofNat,
    ← zpow_natCast (2 : ℚ) 23, ← zpow_add₀ two_ne_zero,
    show ((23 : Nat) : Int) + ((k : Int) + 127 - 150) = (k : Int) by omega, zpow_natCast,
    Nat.cast_pow, Nat.cast_ofNat]

theorem roundNearestEven32_pow2 (k : Nat) :
    roundNearestEven Format.binary32 ((2 ^ k : Nat) : ℝ) = ((2 ^ k : Nat) : ℝ) := by
  have hcast : ((2 ^ k : Nat) : ℝ) = (2 : ℝ) ^ (k : Int) := by
    rw [zpow_natCast]; push_cast; rfl
  rw [hcast]
  exact roundNearestEven_zpow Format.binary32 (k : Int)
    (by change -149 ≤ (k : Int); omega)

private theorem isFinite_pack32 (u : UnpackedFloat) (norm : ModelNormalized Format.binary32 u)
    (fits : ModelFits Format.binary32 u) :
    (⟨UInt32.ofBitVec (pack Format.binary32 u)⟩ : Binary32).Finite := by
  have hdec : (decoded32 ⟨UInt32.ofBitVec (pack Format.binary32 u)⟩).isFinite = true := by
    change (unpack Format.binary32 (pack Format.binary32 u)).isFinite = true
    rw [model_unpack_pack_normalized Format.binary32 u norm fits]
    exact model_normalized_finite Format.binary32 u norm
  exact (model_decoded32_finite _).mp hdec

private theorem magnitude_xor_sign (x : Binary32) :
    (⟨x.bits ^^^ 0x80000000⟩ : Binary32).magnitude = x.magnitude := by
  unfold Binary32.magnitude
  change (x.bits.toNat ^^^ 2 ^ 31) &&& (2 ^ 31 - 1) = x.bits.toNat &&& (2 ^ 31 - 1)
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.eq_of_testBit_eq
  intro i
  change ((x.bits.toNat ^^^ 2 ^ 31) % 2 ^ 31).testBit i = (x.bits.toNat % 2 ^ 31).testBit i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < 31
  · simp only [hi, Nat.testBit_xor, Nat.testBit_two_pow]
    simp [show 31 ≠ i by omega]
  · simp [hi]

private theorem finite_xor_sign (x : Binary32) (hx : x.Finite) :
    (⟨x.bits ^^^ 0x80000000⟩ : Binary32).Finite := by
  unfold Binary32.Finite at *
  rwa [magnitude_xor_sign]

theorem unpack_xor_sign (b : BitVec 32) :
    unpack Format.binary32 (b ^^^ 0x80000000#32) = (unpack Format.binary32 b).neg := by
  have hm : unpackMantissa (spec := Format.binary32) (b ^^^ 0x80000000#32) =
      unpackMantissa (spec := Format.binary32) b := by
    unfold unpackMantissa
    ext i hi
    have hlt : i < 23 := hi
    have hbit : (0x80000000#32).getLsbD i = false := by
      change Nat.testBit (2 ^ 31) i = false
      rw [Nat.testBit_two_pow]
      simp [show 31 ≠ i by omega]
    simp [hbit]
  have he : unpackExponent (spec := Format.binary32) (b ^^^ 0x80000000#32) =
      unpackExponent (spec := Format.binary32) b := by
    unfold unpackExponent
    ext i hi
    have hlt : i < 8 := hi
    have hbit : (0x80000000#32).getLsbD (23 + i) = false := by
      change Nat.testBit (2 ^ 31) (23 + i) = false
      rw [Nat.testBit_two_pow]
      simp [show 31 ≠ 23 + i by omega]
    simp [hbit]
  have hs : unpackSign (spec := Format.binary32) (b ^^^ 0x80000000#32) =
      unpackSign (spec := Format.binary32) b ^^^ 1#1 := by
    unfold unpackSign
    ext i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp
  have hsb : ∀ s : BitVec 1, Sign.ofBitVec (s ^^^ 1#1) = -(Sign.ofBitVec s) := by
    intro s
    have h : s = 0#1 ∨ s = 1#1 := by
      cases s using BitVec.casesOn with
      | ofFin s =>
        rcases s with ⟨v, hv⟩
        rcases v with _ | _ | _
        · exact Or.inl rfl
        · exact Or.inr rfl
        · omega
    rcases h with rfl | rfl <;> rfl
  unfold unpack
  dsimp only
  simp only [hm, he, hs, hsb]
  by_cases hexp1 : unpackExponent (spec := Format.binary32) b = -1#Format.binary32.exponentBits
  · by_cases hm0 :
        unpackMantissa (spec := Format.binary32) b = 0#Format.binary32.mantissaBitsWithoutImplicit
    · rw [ite_eq_left hexp1, ite_eq_left hm0, ite_eq_left hexp1, ite_eq_left hm0]; rfl
    · rw [ite_eq_left hexp1, ite_eq_right hm0, ite_eq_left hexp1, ite_eq_right hm0]; rfl
  · by_cases hexp0 : unpackExponent (spec := Format.binary32) b = 0#Format.binary32.exponentBits
    · by_cases hm0 :
          unpackMantissa (spec := Format.binary32) b = 0#Format.binary32.mantissaBitsWithoutImplicit
      · rw [ite_eq_right hexp1, ite_eq_left hexp0, dite_eq_left hm0,
          ite_eq_right hexp1, ite_eq_left hexp0, dite_eq_left hm0]; rfl
      · rw [ite_eq_right hexp1, ite_eq_left hexp0, dite_eq_right hm0,
          ite_eq_right hexp1, ite_eq_left hexp0, dite_eq_right hm0]; rfl
    · rw [ite_eq_right hexp1, ite_eq_right hexp0, ite_eq_right hexp1, ite_eq_right hexp0]
      rfl

private theorem div32_bits_eq (a b : Binary32) (ha : a.Finite) (hb : b.Finite) :
    (a.div b).bits =
      UInt32.ofBitVec (pack Format.binary32
        (UnpackedFloat.div Format.binary32 (decoded32 a) (decoded32 b))) := by
  change (Float32.Model.pack (UnpackedFloat.div Format.binary32
    (Float32.Model.ofBits a.bits).unpack (Float32.Model.ofBits b.bits).unpack)).toBits = _
  rw [model_ofBits32_decoded a ha, model_ofBits32_decoded b hb]
  rfl

theorem div_xor_sign_finite (a b : Binary32) (ha : a.Finite) (hb : b.Finite) :
    (⟨a.bits ^^^ 0x80000000⟩ : Binary32).div ⟨b.bits ^^^ 0x80000000⟩ = a.div b := by
  have ha' := finite_xor_sign a ha
  have hb' := finite_xor_sign b hb
  have h1 := div32_bits_eq ⟨a.bits ^^^ 0x80000000⟩ ⟨b.bits ^^^ 0x80000000⟩ ha' hb'
  have h2 := div32_bits_eq a b ha hb
  have hda : decoded32 ⟨a.bits ^^^ 0x80000000⟩ = (decoded32 a).neg := by
    change unpack Format.binary32 (a.bits.toBitVec ^^^ 0x80000000#32) = _
    exact unpack_xor_sign a.bits.toBitVec
  have hdb : decoded32 ⟨b.bits ^^^ 0x80000000⟩ = (decoded32 b).neg := by
    change unpack Format.binary32 (b.bits.toBitVec ^^^ 0x80000000#32) = _
    exact unpack_xor_sign b.bits.toBitVec
  have hsdiv : ∀ s1 s2 : Sign, (-s1) / (-s2) = s1 / s2 := by
    intro s1 s2; cases s1 <;> cases s2 <;> rfl
  have hneg_div : ∀ u v : UnpackedFloat,
      UnpackedFloat.div Format.binary32 u.neg v.neg = UnpackedFloat.div Format.binary32 u v := by
    intro u v
    cases u <;> cases v <;> simp [UnpackedFloat.neg, UnpackedFloat.div, hsdiv]
  rw [hda, hdb, hneg_div, ← h2] at h1
  cases hd1 : (⟨a.bits ^^^ 0x80000000⟩ : Binary32).div ⟨b.bits ^^^ 0x80000000⟩
  cases hd2 : a.div b
  rw [hd1, hd2] at h1
  exact congrArg Binary32.mk h1

theorem ofNat32_finite_and_roundNearestEven (n : Nat) (hn : n ≤ 2 ^ 63) :
    (Binary32.ofUInt64 n.toUInt64).Finite ∧
      ((numerical32 (Binary32.ofUInt64 n.toUInt64) : ℚ) : ℝ) =
        roundNearestEven Format.binary32 (n : ℝ) := by
  have hn_lt : n < UInt64.size := by change n < 2 ^ 64; omega
  have hn_mod : n.toUInt64.toNat = n := by
    change UInt64.toNat (UInt64.ofNat n) = n
    exact UInt64.toNat_ofNat_of_lt' hn_lt
  have hbits_eq : Binary32.ofUInt64 n.toUInt64 =
      ⟨UInt32.ofBitVec (pack Format.binary32 (UnpackedFloat.ofNat Format.binary32 n))⟩ := by
    change (⟨UInt32.ofBitVec (pack Format.binary32
      (UnpackedFloat.ofNat Format.binary32 n.toUInt64.toNat))⟩ : Binary32) = _
    rw [hn_mod]
  have hnorm_err := model_signed_round_value Format.binary32 n 0 .positive 63 (by
    rw [zpow_zero, mul_one, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hn)
  change ModelNormalized Format.binary32 (UnpackedFloat.ofNat Format.binary32 n) ∧
      |unpackedValue (UnpackedFloat.ofNat Format.binary32 n) -
        (n : ℚ) * (2 : ℚ) ^ (0 : Int)| ≤ _
    at hnorm_err
  have hfin_u : (UnpackedFloat.ofNat Format.binary32 n).isFinite = true :=
    model_normalized_finite _ _ hnorm_err.1
  have hfits : ModelFits Format.binary32 (UnpackedFloat.ofNat Format.binary32 n) := by
    apply model_fits_of_value_bound Format.binary32 _ hfin_u 64 (by decide)
    have h2 := hnorm_err.2
    rw [zpow_zero, mul_one] at h2
    have hErr : (2 : ℚ) ^ max ((63 : Int) + 1 - Format.binary32.mantissaBits)
        Format.binary32.minExponent / 2 ≤ (2 : ℚ) ^ 63 := by decide +kernel
    have htri := abs_add_le
      (unpackedValue (UnpackedFloat.ofNat Format.binary32 n) - (n : ℚ)) (n : ℚ)
    rw [sub_add_cancel] at htri
    have hn_q : |(n : ℚ)| ≤ (2 : ℚ) ^ 63 := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hn
    exact htri.trans ((add_le_add (h2.trans hErr) hn_q).trans (by decide +kernel))
  have hfin32 : (Binary32.ofUInt64 n.toUInt64).Finite := by
    rw [hbits_eq]
    exact isFinite_pack32 _ hnorm_err.1 hfits
  refine ⟨hfin32, ?_⟩
  have hdec : decoded32 (Binary32.ofUInt64 n.toUInt64) = UnpackedFloat.ofNat Format.binary32 n := by
    rw [hbits_eq]
    change unpack Format.binary32 (pack Format.binary32 _) = _
    exact model_unpack_pack_normalized Format.binary32 _ hnorm_err.1 hfits
  unfold numerical32
  rw [hdec]
  change (unpackedValue (normalize Format.binary32 (n : Int) 0 .positive) : ℝ) = _
  rw [unpackedValue_normalize_eq]
  simp only [Int.cast_natCast, zpow_zero, mul_one]

theorem ofNat32_pos_of_pos (n : Nat) (hpos : 0 < n) (hn : n ≤ 2 ^ 63) :
    0 < numerical32 (Binary32.ofUInt64 n.toUInt64) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
  have hround1 : roundNearestEven Format.binary32 (1 : ℝ) = 1 := by
    simpa only [pow_zero, Nat.cast_one] using roundNearestEven32_pow2 0
  have hm := roundNearestEven_mono Format.binary32 h1
  rw [hround1, ← (ofNat32_finite_and_roundNearestEven n hn).2] at hm
  exact_mod_cast lt_of_lt_of_le (zero_lt_one : (0 : ℝ) < 1) hm

private theorem packComponents_pos_finite (exp : BitVec 8) (man : BitVec 23)
    (hexp : exp.toNat < 255) :
    let q : Binary32 := ⟨UInt32.ofBitVec (packComponents Format.binary32 .positive exp man)⟩
    q.Finite ∧ ¬ q.Negative := by
  dsimp only
  have hman_lt : man.toNat < 2 ^ 23 := man.isLt
  have hbits_eq : (packComponents Format.binary32 .positive exp man).toNat =
      (exp.toNat * 2 ^ 23) ||| man.toNat := by
    unfold packComponents
    simp only [Sign.toBitVec]
    change ((0#1 ++ exp) ++ man).toNat = _
    rw [BitVec.toNat_append, BitVec.toNat_append]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.shiftLeft_eq]
    have h0 : 0 * 2 ^ 8 ||| exp.toNat = exp.toNat := by simp
    rw [h0]
  have hdiv : ((exp.toNat * 2 ^ 23) ||| man.toNat) / 2 ^ 23 = exp.toNat := by
    rw [Nat.or_div_two_pow, Nat.mul_div_cancel _ (by decide), Nat.div_eq_of_lt hman_lt, Nat.or_zero]
  have hbits_lt : (packComponents Format.binary32 .positive exp man).toNat < 255 * 2 ^ 23 := by
    rw [hbits_eq]
    omega
  have hmag :
      (⟨UInt32.ofBitVec (packComponents Format.binary32 .positive exp man)⟩ :
        Binary32).magnitude =
      (packComponents Format.binary32 .positive exp man).toNat := by
    unfold Binary32.magnitude
    change ((packComponents Format.binary32 .positive exp man).toNat &&&
        (0x7fffffff : UInt32).toNat) = _
    rw [show (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_⟩
  · unfold Binary32.Finite
    rw [hmag]
    exact hbits_lt
  · unfold Binary32.Negative
    change ¬ 2 ^ 31 ≤ (packComponents Format.binary32 .positive exp man).toNat
    omega

private theorem pack_roundWithAccuracy_pos_class (q : Binary32) (m : Nat) (e : Int)
    (acc : Accuracy)
    (hq : q = ⟨UInt32.ofBitVec
      (pack Format.binary32 (roundWithAccuracy Format.binary32 .positive m e acc))⟩) :
    (q.Finite ∧ ¬ q.Negative) ∨ q = ⟨0x7f800000⟩ := by
  subst hq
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
  · left
    rw [hzero]
    exact ⟨by decide, by decide⟩
  · rw [hfin]
    unfold pack
    dsimp only
    split
    · right; rfl
    · rename_i hlt
      left
      change ¬ 2 ^ 8 ≤
          (ef + ↑Format.binary32.exponentBias +
            ↑Format.binary32.mantissaBitsWithoutImplicit).toNat + 1 at hlt
      rw [show (Format.binary32.exponentBias : Int) = 127 from rfl,
        show (Format.binary32.mantissaBitsWithoutImplicit : Int) = 23 from rfl] at hlt ⊢
      have hexp_lt : (ef + 127 + 23).toNat < 255 := by omega
      split
      · exact packComponents_pos_finite _ _ (by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          exact hexp_lt)
      · exact packComponents_pos_finite _ _ (by decide)

private theorem packComponents_neg_ge (exp : BitVec 8) (man : BitVec 23) :
    2 ^ 31 ≤ (packComponents Format.binary32 .negative exp man).toNat := by
  unfold packComponents Sign.toBitVec
  change 2 ^ 31 ≤ ((1#1 ++ exp) ++ man).toNat
  rw [BitVec.append_assoc, BitVec.toNat_cast, BitVec.toNat_append,
    BitVec.toNat_ofNat, Nat.one_mod, Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.left_le_or

private theorem pack_neg_not_pastLast (u : UnpackedFloat)
    (hs : match u with
      | .infinity .negative | .zero .negative | .finite .negative _ _ _ => True
      | _ => False) :
    isPastLast ⟨UInt32.ofBitVec (pack Format.binary32 u)⟩ = false := by
  have hge : 2 ^ 31 ≤ (pack Format.binary32 u).toNat := by
    cases u with
    | notANumber => contradiction
    | infinity s =>
      cases s with
      | positive => contradiction
      | negative => decide
    | zero s =>
      cases s with
      | positive => contradiction
      | negative => decide
    | finite s m e hm =>
      cases s with
      | positive => contradiction
      | negative =>
        unfold pack
        dsimp only
        split
        · decide
        · split
          · exact packComponents_neg_ge _ _
          · exact packComponents_neg_ge _ _
  unfold isPastLast
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  right
  change ¬ (pack Format.binary32 u).toNat ≤ 0x7f800000
  omega

private theorem pack_roundWithAccuracy_neg_not_pastLast (q : Binary32) (m : Nat) (e : Int)
    (acc : Accuracy)
    (hq : q = ⟨UInt32.ofBitVec
      (pack Format.binary32 (roundWithAccuracy Format.binary32 .negative m e acc))⟩) :
    isPastLast q = false := by
  subst hq
  apply pack_neg_not_pastLast
  dsimp [roundWithAccuracy]
  split_ifs <;> trivial

theorem isPastLast_lt_threshold (q : Binary32) (fin : q.Finite) (nneg : ¬ q.Negative) :
    isPastLast q = false ↔ numerical32 q < ((2 ^ 63 : Nat) : ℚ) := by
  have hb : q.bits.toNat < 2 ^ 31 := by unfold Binary32.Negative at nneg; omega
  have hmag : q.magnitude = q.bits.toNat := by
    unfold Binary32.magnitude
    rw [UInt32.toNat_and, show (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb]
  have hp : isPastLast q = false ↔ q.bits.toNat < 0x5f000000 := by
    have hfin_lt : q.bits.toNat < 0x7f800000 := by unfold Binary32.Finite at fin; omega
    unfold isPastLast
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  rw [hp]
  have h263 := pow2_word32_eq_rat 0x5f000000 63 (by decide) (by decide)
  have hnneg_b : q.negative = false := by
    cases hb' : q.negative with
    | false => rfl
    | true => exact absurd ((Binary32.negative_iff q).mp hb') nneg
  have hkey : q.key = (q.bits.toNat : Int) := by
    rw [Binary32.key_eq_negative]
    simp [hnneg_b, hmag]
  have hlt := numerical32_strict_order q ⟨0x5f000000⟩ fin h263.1
  rw [hkey, show (⟨0x5f000000⟩ : Binary32).key = (0x5f000000 : Int) by rfl] at hlt
  have hlt_nat : q.bits.toNat < 0x5f000000 ↔ numerical32 q < numerical32 ⟨0x5f000000⟩ := by
    rw [hlt]; exact Int.ofNat_lt.symm
  rwa [← h263.2]

private theorem decoded32_signed_finite (v : Binary32) (hf : v.Finite) :
    (0 < numerical32 v → ∃ m e hpos, decoded32 v = .finite .positive m e hpos) ∧
    (numerical32 v < 0 → ∃ m e hpos, decoded32 v = .finite .negative m e hpos) := by
  have cv := canonical32 v hf
  constructor
  · intro hp
    cases hdv : decoded32 v with
    | notANumber => rw [hdv] at cv; simp [UnpackedFloat.isFinite] at cv
    | infinity _ => rw [hdv] at cv; simp [UnpackedFloat.isFinite] at cv
    | zero _ => unfold numerical32 at hp; rw [hdv] at hp; simp [unpackedValue] at hp
    | finite sv mv ev hmv =>
      cases sv with
      | positive => exact ⟨mv, ev, hmv, rfl⟩
      | negative =>
        have hneg : numerical32 v < 0 := by
          unfold numerical32; rw [hdv]; simp only [unpackedValue, signCoefficient, neg_mul, one_mul]
          have hpos_q : (0 : ℚ) < (mv : ℚ) * (2 : ℚ) ^ ev :=
            mul_pos (Nat.cast_pos.mpr hmv) (zpow_pos zero_lt_two _)
          exact neg_lt_zero.mpr hpos_q
        exact absurd hneg (not_lt_of_gt hp)
  · intro hn
    cases hdv : decoded32 v with
    | notANumber => rw [hdv] at cv; simp [UnpackedFloat.isFinite] at cv
    | infinity _ => rw [hdv] at cv; simp [UnpackedFloat.isFinite] at cv
    | zero _ => unfold numerical32 at hn; rw [hdv] at hn; simp [unpackedValue] at hn
    | finite sv mv ev hmv =>
      cases sv with
      | negative => exact ⟨mv, ev, hmv, rfl⟩
      | positive =>
        have hpos : 0 < numerical32 v := by
          unfold numerical32; rw [hdv]; simp only [unpackedValue, signCoefficient, one_mul]
          exact mul_pos (Nat.cast_pos.mpr hmv) (zpow_pos zero_lt_two _)
        exact absurd hpos (not_lt_of_gt hn)

private theorem div_eq_pack (sa sb : Sign) (a b : Binary32) (ma : Nat) (ea : Int) (hma : 0 < ma)
    (ha : a.Finite) (hda : decoded32 a = .finite sa ma ea hma)
    (mb : Nat) (eb : Int) (hmb : 0 < mb) (hb : b.Finite)
    (hdb : decoded32 b = .finite sb mb eb hmb) :
    a.div b = ⟨UInt32.ofBitVec (pack Format.binary32
      (roundWithAccuracy Format.binary32 (sa / sb) (divCore Format.binary32 ma ea mb eb).1
        (divCore Format.binary32 ma ea mb eb).2.1
        (divCore Format.binary32 ma ea mb eb).2.2))⟩ := by
  have hm := div32_bits_eq a b ha hb
  have hdiv_unfold : UnpackedFloat.div Format.binary32 (decoded32 a) (decoded32 b) =
      roundWithAccuracy Format.binary32 (sa / sb) (divCore Format.binary32 ma ea mb eb).1
        (divCore Format.binary32 ma ea mb eb).2.1
        (divCore Format.binary32 ma ea mb eb).2.2 := by
    rw [hda, hdb]
    rfl
  rw [hdiv_unfold] at hm
  cases hd : a.div b
  rw [hd] at hm
  exact congrArg Binary32.mk hm

private theorem div_pos_pos_class (a s : Binary32) (ha : a.Finite) (hs : s.Finite)
    (hapos : 0 < numerical32 a) (hspos : 0 < numerical32 s) :
    ((a.div s).Finite ∧ ¬ (a.div s).Negative) ∨ a.div s = ⟨0x7f800000⟩ := by
  obtain ⟨ma, ea, hma, hda⟩ := (decoded32_signed_finite a ha).1 hapos
  obtain ⟨ms, es, hms, hds⟩ := (decoded32_signed_finite s hs).1 hspos
  exact pack_roundWithAccuracy_pos_class (a.div s) _ _ _
    (div_eq_pack .positive .positive a s ma ea hma ha hda ms es hms hs hds)

private theorem div_pos_finite_of_bound (a s : Binary32) (ha : a.Finite) (hs : s.Finite)
    (hapos : 0 < numerical32 a) (hspos : 0 < numerical32 s) (k : Int) (hk : 24 ≤ k ∧ k ≤ 100)
    (hbound : |numerical32 a / numerical32 s| ≤ (2 : ℚ) ^ k) :
    (a.div s).Finite ∧ ¬ (a.div s).Negative := by
  have hs_nz : numerical32 s ≠ 0 := ne_of_gt hspos
  have hdiv_local := model_div_dyadic_local Format.binary32 (decoded32 a) (decoded32 s)
    (canonical32 a ha).2.1 (canonical32 s hs).2.1
    (by unfold numerical32 at hs_nz; exact hs_nz) k hbound
  have hfits : ModelFits Format.binary32
      (UnpackedFloat.div Format.binary32 (decoded32 a) (decoded32 s)) := by
    apply model_fits_of_value_bound Format.binary32 _
      (model_normalized_finite _ _ hdiv_local.1) (k + 1)
    · rw [show Format.binary32.exponentBits = 8 from rfl,
        show (Format.binary32.exponentBias : Int) = 127 from rfl,
        show (Format.binary32.mantissaBitsWithoutImplicit : Int) = 23 from rfl]
      omega
    have h2 := hdiv_local.2
    simp only [Format.mantissaBits, Format.minExponent] at h2
    rw [show (1 + 23 : Nat) = 24 from rfl,
      show (3 - (2 : Int) ^ (8 - 1) - ((24 : Nat) : Int)) = -149 from rfl] at h2
    have hmax : max (k + 1 - (24 : Nat)) (-149 : Int) = k + 1 - 24 := by omega
    rw [hmax, show (2 : ℚ) * (2 : ℚ) ^ (k + 1 - 24) = (2 : ℚ) ^ (k + 2 - 24) by
      rw [← zpow_one_add₀ two_ne_zero]; congr 1; omega] at h2
    have h2le : (2 : ℚ) ^ (k + 2 - 24) ≤ (2 : ℚ) ^ k :=
      zpow_le_zpow_right₀ one_le_two (by omega)
    have htri := abs_add_le
      (unpackedValue (UnpackedFloat.div Format.binary32 (decoded32 a) (decoded32 s)) -
        unpackedValue (decoded32 a) / unpackedValue (decoded32 s))
      (unpackedValue (decoded32 a) / unpackedValue (decoded32 s))
    rw [sub_add_cancel] at htri
    change |unpackedValue (decoded32 a) / unpackedValue (decoded32 s)| ≤ (2 : ℚ) ^ k at hbound
    rw [show (2 : ℚ) ^ (k + 1) = (2 : ℚ) ^ k + (2 : ℚ) ^ k by
      rw [zpow_add_one₀ two_ne_zero, mul_two]]
    exact htri.trans (add_le_add (h2.trans h2le) hbound)
  have hfin : (a.div s).Finite := by
    have hbits := div32_bits_eq a s ha hs
    have hfinp := isFinite_pack32 _ hdiv_local.1 hfits
    cases hd : a.div s with
    | mk b =>
      rw [hd] at hbits
      change b = _ at hbits
      rw [hbits]
      exact hfinp
  have hnneg : ¬ (a.div s).Negative := by
    rcases div_pos_pos_class a s ha hs hapos hspos with h | hinf
    · exact h.2
    · rw [hinf] at hfin
      exact absurd hfin (by decide)
  exact ⟨hfin, hnneg⟩

theorem div_pastLast_of_le (x y s : Binary32)
    (hx : x.Finite) (hy : y.Finite) (hs : s.Finite)
    (hxpos : 0 < numerical32 x) (hxy : numerical32 x ≤ numerical32 y) (hspos : 0 < numerical32 s)
    (hyok : isPastLast (y.div s) = false) :
    isPastLast (x.div s) = false := by
  have hy_pos : 0 < numerical32 y := lt_of_lt_of_le hxpos hxy
  have hy_fn : (y.div s).Finite ∧ ¬ (y.div s).Negative := by
    rcases div_pos_pos_class y s hy hs hy_pos hspos with h | hinf
    · exact h
    · rw [hinf] at hyok
      exact absurd hyok (by decide)
  have hy_lt63_q : numerical32 (y.div s) < ((2 ^ 63 : Nat) : ℚ) :=
    (isPastLast_lt_threshold (y.div s) hy_fn.1 hy_fn.2).mp hyok
  have hy_lt63 : ((numerical32 (y.div s) : ℚ) : ℝ) < ((2 ^ 63 : Nat) : ℝ) := by
    exact_mod_cast hy_lt63_q
  have hs_nz : numerical32 s ≠ 0 := ne_of_gt hspos
  have hy_round : ((numerical32 (y.div s) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 ((numerical32 y : ℝ) / (numerical32 s : ℝ)) :=
    binary32_div_roundNearestEven y s hy hs hs_nz hy_fn.1
  have h263_round :
      roundNearestEven Format.binary32 ((2 ^ 63 : Nat) : ℝ) = ((2 ^ 63 : Nat) : ℝ) :=
    roundNearestEven32_pow2 63
  have hry_lt : (numerical32 y : ℝ) / (numerical32 s : ℝ) < ((2 ^ 63 : Nat) : ℝ) := by
    by_contra hge
    have hm := roundNearestEven_mono Format.binary32 (le_of_not_gt hge)
    rw [h263_round, ← hy_round] at hm
    exact absurd (lt_of_le_of_lt hm hy_lt63) (lt_irrefl _)
  have hrx_le_ry :
      (numerical32 x : ℝ) / (numerical32 s : ℝ) ≤
        (numerical32 y : ℝ) / (numerical32 s : ℝ) := by
    have hs_r : (0 : ℝ) < (numerical32 s : ℝ) := by exact_mod_cast hspos
    exact div_le_div_of_nonneg_right (by exact_mod_cast hxy) (le_of_lt hs_r)
  have hx_q_bound : |numerical32 x / numerical32 s| ≤ (2 : ℚ) ^ (63 : Int) := by
    rw [abs_of_pos (div_pos hxpos hspos)]
    have hr : ((numerical32 x / numerical32 s : ℚ) : ℝ) < ((2 ^ 63 : Nat) : ℝ) := by
      push_cast; exact lt_of_le_of_lt hrx_le_ry hry_lt
    have hq : numerical32 x / numerical32 s < ((2 ^ 63 : Nat) : ℚ) := by exact_mod_cast hr
    have hcast : ((2 ^ 63 : Nat) : ℚ) = (2 : ℚ) ^ (63 : Int) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast]; rfl
    exact le_of_lt (hcast ▸ hq)
  have hx_fn := div_pos_finite_of_bound x s hx hs hxpos hspos 63 (by omega) hx_q_bound
  have hx_round : ((numerical32 (x.div s) : ℚ) : ℝ) =
      roundNearestEven Format.binary32 ((numerical32 x : ℝ) / (numerical32 s : ℝ)) :=
    binary32_div_roundNearestEven x s hx hs hs_nz hx_fn.1
  have hx_lt63 : numerical32 (x.div s) < ((2 ^ 63 : Nat) : ℚ) := by
    have hr : ((numerical32 (x.div s) : ℚ) : ℝ) < ((2 ^ 63 : Nat) : ℝ) := by
      rw [hx_round]
      exact lt_of_le_of_lt (roundNearestEven_mono Format.binary32 hrx_le_ry)
        (by rw [← hy_round]; exact hy_lt63)
    exact_mod_cast hr
  exact (isPastLast_lt_threshold (x.div s) hx_fn.1 hx_fn.2).mpr hx_lt63

private theorem coordinateFloat_pos_eq (c : Coordinate) (hpos : 0 ≤ c.val) :
    coordinateFloat c = Binary32.ofUInt64 c.val.natAbs.toUInt64 := by
  rw [coordinateFloat_eq, ite_eq_right (by omega)]

private theorem coordinateFloat_neg_eq (c : Coordinate) (hneg : c.val < 0) :
    coordinateFloat c = ⟨(Binary32.ofUInt64 c.val.natAbs.toUInt64).bits ^^^ 0x80000000⟩ := by
  rw [coordinateFloat_eq, ite_eq_left hneg]

private theorem coordinate_natAbs_le (c : Coordinate) : c.val.natAbs ≤ 2 ^ 63 := by
  have := c.property
  omega

theorem coordinateFloat_finite (c : Coordinate) : (coordinateFloat c).Finite := by
  have hf := (ofNat32_finite_and_roundNearestEven c.val.natAbs (coordinate_natAbs_le c)).1
  by_cases hneg : c.val < 0
  · rw [coordinateFloat_neg_eq c hneg]
    exact finite_xor_sign _ hf
  · rw [coordinateFloat_pos_eq c (by omega)]
    exact hf

private theorem numerical32_xor_sign (x : Binary32) :
    numerical32 ⟨x.bits ^^^ 0x80000000⟩ = -numerical32 x := by
  unfold numerical32
  have hxor : decoded32 ⟨x.bits ^^^ 0x80000000⟩ = (decoded32 x).neg := by
    change unpack Format.binary32 (x.bits.toBitVec ^^^ 0x80000000#32) = _
    exact unpack_xor_sign x.bits.toBitVec
  rw [hxor]
  cases decoded32 x with
  | notANumber => rfl
  | infinity _ => rfl
  | zero _ => simp [UnpackedFloat.neg, unpackedValue]
  | finite sg _ _ _ => cases sg <;> simp [UnpackedFloat.neg, unpackedValue, signCoefficient]

private theorem coordinateFloat_neg_lt_zero (c : Coordinate) (hneg : c.val < 0) :
    numerical32 (coordinateFloat c) < 0 := by
  have hpos : 0 < numerical32 (Binary32.ofUInt64 c.val.natAbs.toUInt64) :=
    ofNat32_pos_of_pos c.val.natAbs (Int.natAbs_pos.mpr (by omega)) (coordinate_natAbs_le c)
  rw [coordinateFloat_neg_eq c hneg, numerical32_xor_sign]
  exact neg_lt_zero.mpr hpos

theorem coordinateFloat_abs_le (c : Coordinate) :
    |numerical32 (coordinateFloat c)| ≤ (2 : ℚ) ^ 63 := by
  have hr := ofNat32_finite_and_roundNearestEven c.val.natAbs (coordinate_natAbs_le c)
  have h263_round :
      roundNearestEven Format.binary32 ((2 ^ 63 : Nat) : ℝ) = ((2 ^ 63 : Nat) : ℝ) :=
    roundNearestEven32_pow2 63
  have hmag_le : numerical32 (Binary32.ofUInt64 c.val.natAbs.toUInt64) ≤ (2 : ℚ) ^ 63 := by
    have hle_r : (c.val.natAbs : ℝ) ≤ ((2 ^ 63 : Nat) : ℝ) :=
      by exact_mod_cast coordinate_natAbs_le c
    have hm := roundNearestEven_mono Format.binary32 hle_r
    rw [h263_round, ← hr.2] at hm
    have hq : numerical32 (Binary32.ofUInt64 c.val.natAbs.toUInt64) ≤ ((2 ^ 63 : Nat) : ℚ) := by
      exact_mod_cast hm
    rw [Nat.cast_pow, Nat.cast_ofNat] at hq
    exact hq
  have hmag_nonneg : 0 ≤ numerical32 (Binary32.ofUInt64 c.val.natAbs.toUInt64) := by
    by_cases hc0 : c.val.natAbs = 0
    · rw [hc0]
      have h0 : Binary32.ofUInt64 (0 : Nat).toUInt64 = .zero := by decide
      rw [h0]
      decide
    · exact le_of_lt (ofNat32_pos_of_pos c.val.natAbs (Nat.pos_of_ne_zero hc0)
        (coordinate_natAbs_le c))
  by_cases hneg : c.val < 0
  · rw [coordinateFloat_neg_eq c hneg, numerical32_xor_sign, abs_neg, abs_of_nonneg hmag_nonneg]
    exact hmag_le
  · rw [coordinateFloat_pos_eq c (by omega), abs_of_nonneg hmag_nonneg]
    exact hmag_le

private theorem nonfinite_unpack (s : Binary32) (hnf : ¬ s.Finite) :
    (Float32.Model.ofBits s.bits).unpack = .notANumber ∨
      ∃ sg, (Float32.Model.ofBits s.bits).unpack = .infinity sg := by
  have huf : (decoded32 s).isFinite = false := by
    cases hb : (decoded32 s).isFinite with
    | false => rfl
    | true => exact absurd ((model_decoded32_finite s).mp hb) hnf
  have hpack : Float32.Model.ofBits s.bits = Float32.Model.pack (decoded32 s) := rfl
  rw [hpack]
  cases hdu : decoded32 s with
  | notANumber => left; rfl
  | infinity sg => right; exact ⟨sg, by cases sg <;> rfl⟩
  | zero _ => rw [hdu] at huf; simp [UnpackedFloat.isFinite] at huf
  | finite _ _ _ _ => rw [hdu] at huf; simp [UnpackedFloat.isFinite] at huf

private theorem div_zero_not_pastLast (s : Binary32) :
    isPastLast ((⟨0⟩ : Binary32).div s) = false := by
  have h0_unpack : (Float32.Model.ofBits (0 : UInt32)).unpack = .zero .positive := rfl
  change isPastLast ⟨(Float32.Model.pack (UnpackedFloat.div Format.binary32
      (Float32.Model.ofBits (0 : UInt32)).unpack
      (Float32.Model.ofBits s.bits).unpack)).toBits⟩ = false
  rw [h0_unpack]
  cases (Float32.Model.ofBits s.bits).unpack with
  | notANumber =>
    exact (by decide : isPastLast ⟨UInt32.ofBitVec (pack Format.binary32 .notANumber)⟩ = false)
  | infinity sg =>
    cases sg with
    | positive =>
      exact (by decide :
        isPastLast ⟨UInt32.ofBitVec (pack Format.binary32 (.zero .positive))⟩ = false)
    | negative =>
      exact (by decide :
        isPastLast ⟨UInt32.ofBitVec (pack Format.binary32 (.zero .negative))⟩ = false)
  | zero _ =>
    exact (by decide : isPastLast ⟨UInt32.ofBitVec (pack Format.binary32 .notANumber)⟩ = false)
  | finite sg _ _ _ =>
    cases sg with
    | positive =>
      exact (by decide :
        isPastLast ⟨UInt32.ofBitVec (pack Format.binary32 (.zero .positive))⟩ = false)
    | negative =>
      exact (by decide :
        isPastLast ⟨UInt32.ofBitVec (pack Format.binary32 (.zero .negative))⟩ = false)

theorem coordinateFloat_div_pastLast_interval (lo c hi : Coordinate)
    (hlo_neg : lo.val < 0) (hhi_pos : 0 < hi.val)
    (hlo_le : lo.val ≤ c.val) (hc_le : c.val ≤ hi.val) (s : Binary32)
    (hlo : isPastLast ((coordinateFloat lo).div s) = false)
    (hhi : isPastLast ((coordinateFloat hi).div s) = false) :
    isPastLast ((coordinateFloat c).div s) = false := by
  by_cases hc0 : c.val = 0
  · have hcf0 : coordinateFloat c = ⟨0⟩ := by
      rw [coordinateFloat_pos_eq c (by omega), show c.val.natAbs = 0 by omega]
      decide
    rw [hcf0]
    exact div_zero_not_pastLast s
  · by_cases hsf : s.Finite
    · have hds_eq : (Float32.Model.ofBits s.bits).unpack = decoded32 s :=
        model_ofBits32_decoded s hsf
      have hnonzero : ∀ (hsz : numerical32 s = 0), False := by
        intro hsz
        have cs := canonical32 s hsf
        cases hs_d : decoded32 s with
        | notANumber => rw [hs_d] at cs; simp [UnpackedFloat.isFinite] at cs
        | infinity _ => rw [hs_d] at cs; simp [UnpackedFloat.isFinite] at cs
        | finite _ ms _ hms =>
          unfold numerical32 at hsz; rw [hs_d] at hsz
          simp only [unpackedValue, mul_eq_zero] at hsz
          rcases hsz with h1 | h2
          · rcases h1 with hsign | hm0
            · cases ‹Sign› <;> simp [signCoefficient] at hsign
            · exact absurd hm0 (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hms))
          · exact absurd h2 (zpow_ne_zero _ two_ne_zero)
        | zero sg =>
          cases sg with
          | positive =>
            have hhi_f := coordinateFloat_finite hi
            obtain ⟨mhi, ehi, hmhi, hdhi⟩ :=
              (decoded32_signed_finite (coordinateFloat hi) hhi_f).1 (by
                rw [coordinateFloat_pos_eq hi (by omega)]
                exact ofNat32_pos_of_pos hi.val.natAbs (by omega) (coordinate_natAbs_le hi))
            have hinf : (coordinateFloat hi).div s = ⟨0x7f800000⟩ := by
              change (⟨(Float32.Model.pack (UnpackedFloat.div Format.binary32
                  (Float32.Model.ofBits (coordinateFloat hi).bits).unpack
                  (Float32.Model.ofBits s.bits).unpack)).toBits⟩ : Binary32) = _
              rw [model_ofBits32_decoded _ hhi_f, hds_eq, hdhi, hs_d,
                show UnpackedFloat.div Format.binary32 (.finite .positive mhi ehi hmhi)
                  (.zero .positive) = .infinity .positive from rfl]
              decide
            rw [hinf] at hhi
            exact absurd hhi (by decide)
          | negative =>
            have hlo_f := coordinateFloat_finite lo
            have hlo_n := coordinateFloat_neg_lt_zero lo hlo_neg
            obtain ⟨mlo, elo, hmlo, hdlo⟩ :=
              (decoded32_signed_finite (coordinateFloat lo) hlo_f).2 hlo_n
            have hinf : (coordinateFloat lo).div s = ⟨0x7f800000⟩ := by
              change (⟨(Float32.Model.pack (UnpackedFloat.div Format.binary32
                  (Float32.Model.ofBits (coordinateFloat lo).bits).unpack
                  (Float32.Model.ofBits s.bits).unpack)).toBits⟩ : Binary32) = _
              rw [model_ofBits32_decoded _ hlo_f, hds_eq, hdlo, hs_d,
                show UnpackedFloat.div Format.binary32 (.finite .negative mlo elo hmlo)
                  (.zero .negative) = .infinity .positive from rfl]
              decide
            rw [hinf] at hlo
            exact absurd hlo (by decide)
      rcases lt_trichotomy (numerical32 s) 0 with hs_neg | hs_zero | hs_pos
      · obtain ⟨ms, es, hms, hds⟩ := (decoded32_signed_finite s hsf).2 hs_neg
        by_cases hc_pos : 0 < c.val
        · have hcf := coordinateFloat_finite c
          obtain ⟨mc, ec, hmc, hdc⟩ := (decoded32_signed_finite (coordinateFloat c) hcf).1 (by
            rw [coordinateFloat_pos_eq c (by omega)]
            exact ofNat32_pos_of_pos c.val.natAbs (by omega) (coordinate_natAbs_le c))
          exact pack_roundWithAccuracy_neg_not_pastLast ((coordinateFloat c).div s) _ _ _
            (div_eq_pack .positive .negative (coordinateFloat c) s
              mc ec hmc hcf hdc ms es hms hsf hds)
        · have hc_neg : c.val < 0 := by omega
          have hs_opp_f : (⟨s.bits ^^^ 0x80000000⟩ : Binary32).Finite := finite_xor_sign s hsf
          have hs_opp_pos : 0 < numerical32 ⟨s.bits ^^^ 0x80000000⟩ := by
            rw [numerical32_xor_sign]; exact neg_pos.mpr hs_neg
          have hcm_f := (ofNat32_finite_and_roundNearestEven c.val.natAbs
            (coordinate_natAbs_le c)).1
          have hlom_f := (ofNat32_finite_and_roundNearestEven lo.val.natAbs
            (coordinate_natAbs_le lo)).1
          have hcm_pos := ofNat32_pos_of_pos c.val.natAbs
            (Int.natAbs_pos.mpr hc0) (coordinate_natAbs_le c)
          have hcm_le_lom : numerical32 (Binary32.ofUInt64 c.val.natAbs.toUInt64) ≤
              numerical32 (Binary32.ofUInt64 lo.val.natAbs.toUInt64) := by
            have h1 := (ofNat32_finite_and_roundNearestEven c.val.natAbs
              (coordinate_natAbs_le c)).2
            have h2 := (ofNat32_finite_and_roundNearestEven lo.val.natAbs
              (coordinate_natAbs_le lo)).2
            have hle_n : (c.val.natAbs : ℝ) ≤ (lo.val.natAbs : ℝ) :=
              by exact_mod_cast (by omega : c.val.natAbs ≤ lo.val.natAbs)
            have hm := roundNearestEven_mono Format.binary32 hle_n
            rw [← h1, ← h2] at hm
            exact_mod_cast hm
          have hs_inv : (⟨s.bits ^^^ 0x80000000 ^^^ 0x80000000⟩ : Binary32) = s := by
            cases s with | mk b =>
              congr 1
              exact UInt32.eq_of_toBitVec_eq (by
                rw [UInt32.toBitVec_xor, UInt32.toBitVec_xor, BitVec.xor_assoc,
                  BitVec.xor_self, BitVec.xor_zero])
          have hc_div : (coordinateFloat c).div s =
              (Binary32.ofUInt64 c.val.natAbs.toUInt64).div ⟨s.bits ^^^ 0x80000000⟩ := by
            rw [coordinateFloat_neg_eq c hc_neg]
            have := div_xor_sign_finite (Binary32.ofUInt64 c.val.natAbs.toUInt64)
              ⟨s.bits ^^^ 0x80000000⟩ hcm_f hs_opp_f
            simpa [hs_inv] using this
          have hlo_div : (coordinateFloat lo).div s =
              (Binary32.ofUInt64 lo.val.natAbs.toUInt64).div ⟨s.bits ^^^ 0x80000000⟩ := by
            rw [coordinateFloat_neg_eq lo hlo_neg]
            have := div_xor_sign_finite (Binary32.ofUInt64 lo.val.natAbs.toUInt64)
              ⟨s.bits ^^^ 0x80000000⟩ hlom_f hs_opp_f
            simpa [hs_inv] using this
          rw [hc_div]
          rw [hlo_div] at hlo
          exact div_pastLast_of_le _ _ _ hcm_f hlom_f hs_opp_f hcm_pos hcm_le_lom hs_opp_pos hlo
      · exact False.elim (hnonzero hs_zero)
      · obtain ⟨ms, es, hms, hds⟩ := (decoded32_signed_finite s hsf).1 hs_pos
        by_cases hc_pos : 0 < c.val
        · have hcf := coordinateFloat_finite c
          have hhif := coordinateFloat_finite hi
          have hc_p : 0 < numerical32 (coordinateFloat c) := by
            rw [coordinateFloat_pos_eq c (by omega)]
            exact ofNat32_pos_of_pos c.val.natAbs (by omega) (coordinate_natAbs_le c)
          have hc_le_hi : numerical32 (coordinateFloat c) ≤ numerical32 (coordinateFloat hi) := by
            rw [coordinateFloat_pos_eq c (by omega), coordinateFloat_pos_eq hi (by omega)]
            have h1 := (ofNat32_finite_and_roundNearestEven c.val.natAbs
              (coordinate_natAbs_le c)).2
            have h2 := (ofNat32_finite_and_roundNearestEven hi.val.natAbs
              (coordinate_natAbs_le hi)).2
            have hle_n : (c.val.natAbs : ℝ) ≤ (hi.val.natAbs : ℝ) :=
              by exact_mod_cast (by omega : c.val.natAbs ≤ hi.val.natAbs)
            have hm := roundNearestEven_mono Format.binary32 hle_n
            rw [← h1, ← h2] at hm
            exact_mod_cast hm
          exact div_pastLast_of_le (coordinateFloat c) (coordinateFloat hi) s
            hcf hhif hsf hc_p hc_le_hi hs_pos hhi
        · have hc_neg : c.val < 0 := by omega
          have hcf := coordinateFloat_finite c
          have hcn := coordinateFloat_neg_lt_zero c hc_neg
          obtain ⟨mc, ec, hmc, hdc⟩ := (decoded32_signed_finite (coordinateFloat c) hcf).2 hcn
          exact pack_roundWithAccuracy_neg_not_pastLast ((coordinateFloat c).div s) _ _ _
            (div_eq_pack .negative .positive (coordinateFloat c) s
              mc ec hmc hcf hdc ms es hms hsf hds)
    · have hcf := coordinateFloat_finite c
      have hcd := canonical32 (coordinateFloat c) hcf
      rcases nonfinite_unpack s hsf with hnan | ⟨sg, hinf⟩
      · have hdiv_nan : (coordinateFloat c).div s =
            ⟨UInt32.ofBitVec (pack Format.binary32 .notANumber)⟩ := by
          change (⟨(Float32.Model.pack (UnpackedFloat.div Format.binary32
              (Float32.Model.ofBits (coordinateFloat c).bits).unpack
              (Float32.Model.ofBits s.bits).unpack)).toBits⟩ : Binary32) = _
          rw [hnan]
          cases (Float32.Model.ofBits (coordinateFloat c).bits).unpack <;> rfl
        rw [hdiv_nan]
        decide
      · cases hu : (Float32.Model.ofBits (coordinateFloat c).bits).unpack with
        | notANumber =>
          rw [model_ofBits32_decoded _ hcf] at hu
          rw [hu] at hcd; simp [UnpackedFloat.isFinite] at hcd
        | infinity _ =>
          rw [model_ofBits32_decoded _ hcf] at hu
          rw [hu] at hcd; simp [UnpackedFloat.isFinite] at hcd
        | zero sc =>
          have hdiv_z : (coordinateFloat c).div s =
              ⟨UInt32.ofBitVec (pack Format.binary32 (.zero (sc / sg)))⟩ := by
            change (⟨(Float32.Model.pack (UnpackedFloat.div Format.binary32
                (Float32.Model.ofBits (coordinateFloat c).bits).unpack
                (Float32.Model.ofBits s.bits).unpack)).toBits⟩ : Binary32) = _
            rw [hu, hinf]
            rfl
          rw [hdiv_z]
          cases (sc / sg) <;> decide
        | finite sc _ _ _ =>
          have hdiv_z : (coordinateFloat c).div s =
              ⟨UInt32.ofBitVec (pack Format.binary32 (.zero (sc / sg)))⟩ := by
            change (⟨(Float32.Model.pack (UnpackedFloat.div Format.binary32
                (Float32.Model.ofBits (coordinateFloat c).bits).unpack
                (Float32.Model.ofBits s.bits).unpack)).toBits⟩ : Binary32) = _
            rw [hu, hinf]
            rfl
          rw [hdiv_z]
          cases (sc / sg) <;> decide

private theorem mul32_bits_eq (a b : Binary32) (ha : a.Finite) (hb : b.Finite) :
    (a.mul b).bits =
      UInt32.ofBitVec (pack Format.binary32
        (UnpackedFloat.mul Format.binary32 (decoded32 a) (decoded32 b))) := by
  change (Float32.Model.pack (UnpackedFloat.mul Format.binary32
    (Float32.Model.ofBits a.bits).unpack (Float32.Model.ofBits b.bits).unpack)).toBits = _
  rw [model_ofBits32_decoded a ha, model_ofBits32_decoded b hb]
  rfl

theorem binary32_mul_two_bounds (x : Binary32) (hx : x.Finite)
    (hlo : 8 ≤ numerical32 x) (hhi : numerical32 x ≤ 2 ^ 31) :
    (x.mul ⟨0x40000000⟩).Finite ∧
      8 ≤ numerical32 (x.mul ⟨0x40000000⟩) ∧
      numerical32 (x.mul ⟨0x40000000⟩) ≤ 2 * 2 ^ 31 := by
  have h2_info := pow2_word32_eq_rat 0x40000000 1 (by decide) (by decide)
  have h2_fin : (⟨0x40000000⟩ : Binary32).Finite := h2_info.1
  have h2_val : numerical32 ⟨0x40000000⟩ = 2 := h2_info.2.trans (by decide +kernel)
  have hx_nn : 0 ≤ numerical32 x := (by decide +kernel : (0 : ℚ) ≤ 8).trans hlo
  have hmul_nn : 0 ≤ numerical32 x * 2 := mul_nonneg hx_nn zero_le_two
  have hmul_le : numerical32 x * 2 ≤ (2 : ℚ) ^ (32 : Int) :=
    (mul_le_mul_of_nonneg_right hhi zero_le_two).trans (by decide +kernel)
  have hc := canonical32 x hx
  have hc2 := canonical32 ⟨0x40000000⟩ h2_fin
  have hnorm_err := model_mul_dyadic_local Format.binary32
    (decoded32 x) (decoded32 ⟨0x40000000⟩)
    hc.2.1 hc2.2.1 32 (by
      change |numerical32 x * numerical32 ⟨0x40000000⟩| ≤ (2 : ℚ) ^ (32 : Int)
      rw [h2_val, abs_of_nonneg hmul_nn]
      exact hmul_le)
  have hfits : ModelFits Format.binary32
      (UnpackedFloat.mul Format.binary32 (decoded32 x) (decoded32 ⟨0x40000000⟩)) := by
    apply model_fits_of_value_bound Format.binary32 _ (model_normalized_finite _ _ hnorm_err.1) 33
      (by decide)
    have h2 := hnorm_err.2
    have hErr : (2 : ℚ) ^ max ((32 : Int) + 1 - Format.binary32.mantissaBits)
        Format.binary32.minExponent / 2 ≤ (2 : ℚ) ^ (32 : Int) := by decide +kernel
    have htri := abs_add_le
      (unpackedValue (UnpackedFloat.mul Format.binary32
          (decoded32 x) (decoded32 ⟨0x40000000⟩)) -
        unpackedValue (decoded32 x) * unpackedValue (decoded32 ⟨0x40000000⟩))
      (unpackedValue (decoded32 x) * unpackedValue (decoded32 ⟨0x40000000⟩))
    rw [sub_add_cancel] at htri
    have h_abs : |unpackedValue (decoded32 x) * unpackedValue (decoded32 ⟨0x40000000⟩)| ≤
        (2 : ℚ) ^ (32 : Int) := by
      change |numerical32 x * numerical32 ⟨0x40000000⟩| ≤ _
      rw [h2_val, abs_of_nonneg hmul_nn]
      exact hmul_le
    exact htri.trans ((add_le_add (h2.trans hErr) h_abs).trans (by decide +kernel))
  have hfin : (x.mul ⟨0x40000000⟩).Finite := by
    have hbits := mul32_bits_eq x ⟨0x40000000⟩ hx h2_fin
    have hfinp := isFinite_pack32 _ hnorm_err.1 hfits
    cases hm : x.mul ⟨0x40000000⟩ with
    | mk b =>
      rw [hm] at hbits
      change b = _ at hbits
      rw [hbits]
      exact hfinp
  have hmul_round := binary32_mul_roundNearestEven x ⟨0x40000000⟩ hx h2_fin hfin
  rw [h2_val, Rat.cast_ofNat] at hmul_round
  have h8_round :
      roundNearestEven Format.binary32 ((2 ^ 3 : Nat) : ℝ) = ((2 ^ 3 : Nat) : ℝ) :=
    roundNearestEven32_pow2 3
  have h232_round :
      roundNearestEven Format.binary32 ((2 ^ 32 : Nat) : ℝ) = ((2 ^ 32 : Nat) : ℝ) :=
    roundNearestEven32_pow2 32
  refine ⟨hfin, ?_, ?_⟩
  · have h8_q : ((2 ^ 3 : Nat) : ℚ) ≤ numerical32 x * 2 :=
      (by decide +kernel : ((2 ^ 3 : Nat) : ℚ) ≤ 8 * 2).trans
        (mul_le_mul_of_nonneg_right hlo zero_le_two)
    have hm := roundNearestEven_mono Format.binary32
      (show ((2 ^ 3 : Nat) : ℝ) ≤ (numerical32 x : ℝ) * 2 by exact_mod_cast h8_q)
    rw [h8_round, ← hmul_round] at hm
    have hq : ((2 ^ 3 : Nat) : ℚ) ≤ numerical32 (x.mul ⟨0x40000000⟩) := by exact_mod_cast hm
    exact (by decide +kernel : (8 : ℚ) ≤ ((2 ^ 3 : Nat) : ℚ)).trans hq
  · have h32_q : numerical32 x * 2 ≤ ((2 ^ 32 : Nat) : ℚ) :=
      hmul_le.trans (by decide +kernel)
    have hm := roundNearestEven_mono Format.binary32
      (show (numerical32 x : ℝ) * 2 ≤ ((2 ^ 32 : Nat) : ℝ) by exact_mod_cast h32_q)
    rw [h232_round, ← hmul_round] at hm
    have hq : numerical32 (x.mul ⟨0x40000000⟩) ≤ ((2 ^ 32 : Nat) : ℚ) := by
      exact_mod_cast hm
    exact hq.trans (by decide +kernel)

theorem binary32_mul_two_le_finite (x upper : Binary32) (hx : x.Finite) (hu : upper.Finite)
    (hlo : 8 ≤ numerical32 x) (hhi : numerical32 x ≤ 2 ^ 31)
    (hupper : numerical32 x * 2 ≤ numerical32 upper) :
    (x.mul ⟨0x40000000⟩).Finite ∧
      8 ≤ numerical32 (x.mul ⟨0x40000000⟩) ∧
      numerical32 (x.mul ⟨0x40000000⟩) ≤ numerical32 upper := by
  have hb := binary32_mul_two_bounds x hx hlo hhi
  refine ⟨hb.1, hb.2.1, ?_⟩
  have h2_info := pow2_word32_eq_rat 0x40000000 1 (by decide) (by decide)
  have h2_fin : (⟨0x40000000⟩ : Binary32).Finite := h2_info.1
  have h2_val : numerical32 ⟨0x40000000⟩ = 2 := h2_info.2.trans (by decide +kernel)
  have hmul_round := binary32_mul_roundNearestEven x ⟨0x40000000⟩ hx h2_fin hb.1
  rw [h2_val, Rat.cast_ofNat] at hmul_round
  have hu_round :
      roundNearestEven Format.binary32 (numerical32 upper : ℝ) = numerical32 upper :=
    roundNearestEven_exact32 upper hu
  have hm := roundNearestEven_mono Format.binary32
    (show (numerical32 x : ℝ) * 2 ≤ numerical32 upper by exact_mod_cast hupper)
  rw [hu_round, ← hmul_round] at hm
  exact_mod_cast hm

theorem coordinateFloat_div_ge_eight_not_pastLast (c : Coordinate) (s : Binary32)
    (hs : s.Finite) (hs8 : 8 ≤ numerical32 s) :
    isPastLast ((coordinateFloat c).div s) = false := by
  have hs_pos : 0 < numerical32 s := lt_of_lt_of_le (by decide +kernel) hs8
  have hs_nz : numerical32 s ≠ 0 := ne_of_gt hs_pos
  have hcf := coordinateFloat_finite c
  by_cases hc0 : c.val = 0
  · have hcf0 : coordinateFloat c = ⟨0⟩ := by
      rw [coordinateFloat_pos_eq c (by omega), show c.val.natAbs = 0 by omega]
      decide
    rw [hcf0]
    exact div_zero_not_pastLast s
  · by_cases hneg : c.val < 0
    · obtain ⟨ms, es, hms, hds⟩ := (decoded32_signed_finite s hs).1 hs_pos
      have hcn := coordinateFloat_neg_lt_zero c hneg
      obtain ⟨mc, ec, hmc, hdc⟩ := (decoded32_signed_finite (coordinateFloat c) hcf).2 hcn
      exact pack_roundWithAccuracy_neg_not_pastLast ((coordinateFloat c).div s) _ _ _
        (div_eq_pack .negative .positive (coordinateFloat c) s
          mc ec hmc hcf hdc ms es hms hs hds)
    · have hc_pos : 0 < numerical32 (coordinateFloat c) := by
        rw [coordinateFloat_pos_eq c (by omega)]
        exact ofNat32_pos_of_pos c.val.natAbs (by omega) (coordinate_natAbs_le c)
      have hbound :
          |numerical32 (coordinateFloat c) / numerical32 s| ≤ (2 : ℚ) ^ (60 : Int) := by
        have hc_abs := coordinateFloat_abs_le c
        rw [abs_div, div_le_iff₀ (abs_pos.mpr hs_nz), abs_of_pos hs_pos]
        exact hc_abs.trans ((by decide +kernel : (2 : ℚ) ^ 63 ≤ (2 : ℚ) ^ (60 : Int) * 8).trans
          (mul_le_mul_of_nonneg_left hs8 (by decide +kernel)))
      have hdiv_fn := div_pos_finite_of_bound (coordinateFloat c) s hcf hs hc_pos hs_pos
        60 (by omega) hbound
      have hdiv_round := binary32_div_roundNearestEven (coordinateFloat c) s hcf hs hs_nz hdiv_fn.1
      have h260_round :
          roundNearestEven Format.binary32 ((2 ^ 60 : Nat) : ℝ) = ((2 ^ 60 : Nat) : ℝ) :=
        roundNearestEven32_pow2 60
      have hlt63 : numerical32 ((coordinateFloat c).div s) < ((2 ^ 63 : Nat) : ℚ) := by
        have hr_le : (numerical32 (coordinateFloat c) : ℝ) / (numerical32 s : ℝ) ≤
            ((2 ^ 60 : Nat) : ℝ) := by
          have hq : numerical32 (coordinateFloat c) / numerical32 s ≤ ((2 ^ 60 : Nat) : ℚ) := by
            have hle := (abs_le.mp hbound).2
            have hcast : ((2 ^ 60 : Nat) : ℚ) = (2 : ℚ) ^ (60 : Int) := by
              rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast]; rfl
            exact hcast ▸ hle
          exact_mod_cast hq
        have hm := roundNearestEven_mono Format.binary32 hr_le
        rw [h260_round, ← hdiv_round] at hm
        have hpow : ((2 ^ 60 : Nat) : ℝ) < ((2 ^ 63 : Nat) : ℝ) := by
          exact_mod_cast (by decide : (2 ^ 60 : Nat) < 2 ^ 63)
        exact_mod_cast lt_of_le_of_lt hm hpow
      exact (isPastLast_lt_threshold ((coordinateFloat c).div s) hdiv_fn.1 hdiv_fn.2).mpr hlt63

theorem octaveScale_ofNat_not_pastLast (sNat : Nat) (hs_lo : 8 ≤ sNat) (hs_hi : sNat ≤ 2 ^ 28)
    (c : Coordinate) (octave : Nat) (hoct : octave < 4) :
    isPastLast ((coordinateFloat c).div
      (octaveScale (Binary32.ofUInt64 sNat.toUInt64) octave)) = false := by
  have hs_r := ofNat32_finite_and_roundNearestEven sNat (by omega)
  have h8_round :
      roundNearestEven Format.binary32 ((2 ^ 3 : Nat) : ℝ) = ((2 ^ 3 : Nat) : ℝ) :=
    roundNearestEven32_pow2 3
  have h228_round :
      roundNearestEven Format.binary32 ((2 ^ 28 : Nat) : ℝ) = ((2 ^ 28 : Nat) : ℝ) :=
    roundNearestEven32_pow2 28
  have hs0_lo : 8 ≤ numerical32 (Binary32.ofUInt64 sNat.toUInt64) := by
    have hm := roundNearestEven_mono Format.binary32
      (show ((2 ^ 3 : Nat) : ℝ) ≤ (sNat : ℝ) by exact_mod_cast (by omega : 2 ^ 3 ≤ sNat))
    rw [h8_round, ← hs_r.2] at hm
    have hq : ((2 ^ 3 : Nat) : ℚ) ≤ numerical32 (Binary32.ofUInt64 sNat.toUInt64) :=
      by exact_mod_cast hm
    exact (by decide +kernel : (8 : ℚ) ≤ ((2 ^ 3 : Nat) : ℚ)).trans hq
  have hs0_hi28 : numerical32 (Binary32.ofUInt64 sNat.toUInt64) ≤ ((2 ^ 28 : Nat) : ℚ) := by
    have hm := roundNearestEven_mono Format.binary32
      (show (sNat : ℝ) ≤ ((2 ^ 28 : Nat) : ℝ) by exact_mod_cast hs_hi)
    rw [h228_round, ← hs_r.2] at hm
    exact_mod_cast hm
  have hs0_hi31 : numerical32 (Binary32.ofUInt64 sNat.toUInt64) ≤ 2 ^ 31 :=
    hs0_hi28.trans (by decide +kernel)
  have h229 := pow2_word32_eq_rat 0x4e000000 29 (by decide) (by decide)
  have h230 := pow2_word32_eq_rat 0x4e800000 30 (by decide) (by decide)
  have h231 := pow2_word32_eq_rat 0x4f000000 31 (by decide) (by decide)
  have hs1 := binary32_mul_two_le_finite (Binary32.ofUInt64 sNat.toUInt64) ⟨0x4e000000⟩
    hs_r.1 h229.1 hs0_lo hs0_hi31
    (by
      rw [h229.2]
      exact (mul_le_mul_of_nonneg_right hs0_hi28 zero_le_two).trans (by decide +kernel))
  have hs1_hi31 : numerical32 (octaveScale (Binary32.ofUInt64 sNat.toUInt64) 1) ≤ 2 ^ 31 := by
    change numerical32 ((Binary32.ofUInt64 sNat.toUInt64).mul ⟨0x40000000⟩) ≤ 2 ^ 31
    exact hs1.2.2.trans (by rw [h229.2]; decide +kernel)
  have hs2 := binary32_mul_two_le_finite
    (octaveScale (Binary32.ofUInt64 sNat.toUInt64) 1) ⟨0x4e800000⟩
    hs1.1 h230.1 hs1.2.1 hs1_hi31
    (by
      rw [h230.2]
      have h1_le : numerical32 (octaveScale (Binary32.ofUInt64 sNat.toUInt64) 1) ≤
          ((2 ^ 29 : Nat) : ℚ) := by rw [← h229.2]; exact hs1.2.2
      exact (mul_le_mul_of_nonneg_right h1_le zero_le_two).trans (by decide +kernel))
  have hs2_hi31 : numerical32 (octaveScale (Binary32.ofUInt64 sNat.toUInt64) 2) ≤ 2 ^ 31 := by
    change numerical32 ((octaveScale (Binary32.ofUInt64 sNat.toUInt64) 1).mul ⟨0x40000000⟩) ≤
      2 ^ 31
    exact hs2.2.2.trans (by rw [h230.2]; decide +kernel)
  have hs3 := binary32_mul_two_le_finite
    (octaveScale (Binary32.ofUInt64 sNat.toUInt64) 2) ⟨0x4f000000⟩
    hs2.1 h231.1 hs2.2.1 hs2_hi31
    (by
      rw [h231.2]
      have h2_le : numerical32 (octaveScale (Binary32.ofUInt64 sNat.toUInt64) 2) ≤
          ((2 ^ 30 : Nat) : ℚ) := by rw [← h230.2]; exact hs2.2.2
      exact (mul_le_mul_of_nonneg_right h2_le zero_le_two).trans (by decide +kernel))
  have hoct_fin : (octaveScale (Binary32.ofUInt64 sNat.toUInt64) octave).Finite ∧
      8 ≤ numerical32 (octaveScale (Binary32.ofUInt64 sNat.toUInt64) octave) := by
    rcases octave with _ | _ | _ | _ | _
    · exact ⟨hs_r.1, hs0_lo⟩
    · exact ⟨hs1.1, hs1.2.1⟩
    · exact ⟨hs2.1, hs2.2.1⟩
    · exact ⟨hs3.1, hs3.2.1⟩
    · omega
  exact coordinateFloat_div_ge_eight_not_pastLast c _ hoct_fin.1 hoct_fin.2

end WorldAdmissionBridge

end AcornVerif.CurrentRounding
