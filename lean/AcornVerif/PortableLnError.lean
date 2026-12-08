module

public import AcornVerif.PortableErrorBase
public import AcornVerif.CurrentLogarithm

@[expose] public section

open Float.Model (Format UnpackedFloat)
open Acorn Float.Model.UnpackedFloat
  AcornVerif.CurrentFloat AcornVerif.CurrentPower AcornVerif.CurrentArithmetic
  AcornVerif.CurrentOrder AcornVerif.CurrentOperations AcornVerif.CurrentDivision
  AcornVerif.CurrentRounding AcornVerif.CurrentReduction AcornVerif.CurrentSeries
  AcornVerif.CurrentLogarithm AcornVerif.PortableErrorBase

namespace AcornVerif.PortableLnError

private theorem two_r_ne : (2 : ℝ) ≠ 0 := two_ne_zero
private theorem two_r_pos : (0 : ℝ) < 2 := zero_lt_two
private theorem two_r_nn : (0 : ℝ) ≤ 2 := zero_le_two
private theorem two_r_one_le : (1 : ℝ) ≤ 2 := one_le_two
private theorem two_zpow_r_pos (n : Int) : (0 : ℝ) < (2 : ℝ) ^ n := zpow_pos two_r_pos n
private theorem two_zpow_r_nonneg (n : Int) : (0 : ℝ) ≤ (2 : ℝ) ^ n := (two_zpow_r_pos n).le
private theorem two_zpow_mul_r {a b c : Int} (h : a + b = c) :
    (2 : ℝ) ^ a * (2 : ℝ) ^ b = (2 : ℝ) ^ c := by rw [← zpow_add₀ two_r_ne, h]
private theorem two_zpow_le_r {a b : Int} (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  zpow_le_zpow_right₀ two_r_one_le h
private theorem rle {a b c : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := le_trans h1 h2
private theorem rlt {a b c : ℝ} (h1 : a < b) (h2 : b < c) : a < c := lt_trans h1 h2
private theorem radd {a b c d : ℝ} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := add_le_add h1 h2
private theorem rmul_l {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  mul_le_mul_of_nonneg_left h hc
private theorem rmul_r {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  mul_le_mul_of_nonneg_right h hc
private theorem rtri (a b : ℝ) : |a + b| ≤ |a| + |b| := abs_add_le a b
private theorem rsub_tri {a b c : ℝ} : |a - c| ≤ |a - b| + |b - c| := by
  have h := rtri (a - b) (b - c); rwa [sub_add_sub_cancel] at h
private theorem radd_sub_tri {a b : ℝ} : |a| ≤ |a - b| + |b| := by
  have h := rtri (a - b) b; rwa [sub_add_cancel] at h
private theorem rpow_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (k : Nat) : a ^ k ≤ b ^ k :=
  pow_le_pow_left₀ ha hab k

private theorem div_mod_pow52 {a b a' b' : Nat} (hb : b < 2 ^ 52) (hb' : b' < 2 ^ 52)
    (h : a * 2 ^ 52 + b = a' * 2 ^ 52 + b') : a = a' ∧ b = b' := by
  have hpos : 0 < 2 ^ 52 := Nat.two_pow_pos 52
  have h1 : 2 ^ 52 * a + b = 2 ^ 52 * a' + b' := by rwa [Nat.mul_comm a, Nat.mul_comm a'] at h
  have hdiv := congrArg (· / 2 ^ 52) h1
  rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hb, Nat.add_zero,
    Nat.mul_add_div hpos, Nat.div_eq_of_lt hb', Nat.add_zero] at hdiv
  have hmod := congrArg (· % 2 ^ 52) h1
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb, Nat.mul_add_mod, Nat.mod_eq_of_lt hb'] at hmod
  exact ⟨hdiv, hmod⟩

private theorem ofNat_pos_r (n : Nat) [n.AtLeastTwo] : (0 : ℝ) < OfNat.ofNat n := by
  rw [← Nat.cast_ofNat]
  exact Nat.cast_pos.mpr (Nat.lt_trans Nat.zero_lt_one Nat.AtLeastTwo.prop)

private theorem ofNat_nn_r (n : Nat) [n.AtLeastTwo] : (0 : ℝ) ≤ OfNat.ofNat n :=
  (ofNat_pos_r n).le

private theorem rat_div_nn_r (a b : Nat) [a.AtLeastTwo] [b.AtLeastTwo] :
    (0 : ℝ) ≤ OfNat.ofNat a / OfNat.ofNat b :=
  div_nonneg (ofNat_nn_r a) (ofNat_nn_r b)

private theorem rat_div_pos_r (a b : Nat) [a.AtLeastTwo] [b.AtLeastTwo] :
    (0 : ℝ) < OfNat.ofNat a / OfNat.ofNat b :=
  div_pos (ofNat_pos_r a) (ofNat_pos_r b)

private theorem rat_div_lt_one_r (a b : Nat) [a.AtLeastTwo] [b.AtLeastTwo]
    (h : Nat.ble (a + 1) b = true) : OfNat.ofNat a / OfNat.ofNat b < (1 : ℝ) := by
  rw [← Nat.cast_ofNat (n := a), ← Nat.cast_ofNat (n := b),
    div_lt_one (Nat.cast_pos.mpr (Nat.lt_trans Nat.zero_lt_one Nat.AtLeastTwo.prop))]
  exact Nat.cast_lt.mpr (Nat.le_of_ble_eq_true h)

private theorem rat_div_le_nat_r (a b c : Nat) [a.AtLeastTwo] [b.AtLeastTwo] [c.AtLeastTwo]
    (h : Nat.ble a (c * b) = true) : OfNat.ofNat a / OfNat.ofNat b ≤ (OfNat.ofNat c : ℝ) := by
  rw [← Nat.cast_ofNat (n := a), ← Nat.cast_ofNat (n := b), ← Nat.cast_ofNat (n := c),
    div_le_iff₀ (Nat.cast_pos.mpr (Nat.lt_trans Nat.zero_lt_one Nat.AtLeastTwo.prop)),
    ← Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)

private theorem lnQ :
    ((((((1 : ℚ) * 6369051672525773 * (2 : ℚ) ^ (-52 : Int) = 6369051672525773 / 4503599627370496) ∧
    (((1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-53 : Int) = 1 / 2) ∧
    ((693147 : ℝ) / 1000000 < 2977044471 / 4294967296 + 7382048951581815 /
      38685626227668133590597632 - (2 : ℝ) ^ (-85 : Int)))) ∧
    (((2977044471 : ℝ) / 4294967296 + 7382048951581815 / 38685626227668133590597632 + (2 : ℝ) ^
      (-85 : Int) < 693148 / 1000000) ∧
    (((1 : ℚ) ≤ 6369051672525773 / 4503599627370496) ∧
    ((6369051672525773 : ℚ) / 4503599627370496 / 2 < 1)))) ∧
    ((((0 : ℚ) ≤ 1 / 2) ∧
    (((2 : ℚ) * (1 / 2) ≤ 65536) ∧
    ((70710 : ℚ) / 100000 < 6369051672525773 / 4503599627370496 / 2))) ∧
    (((6369051672525773 : ℚ) / 4503599627370496 < 141422 / 100000) ∧
    (((-65536 : ℚ) ≤ 70710 / 100000 - 1) ∧
    ((141422 : ℚ) / 100000 - 1 ≤ 65536))))) ∧
    (((((-65536 : ℚ) ≤ 70710 / 100000 + 1) ∧
    (((141422 : ℚ) / 100000 + 1 ≤ 65536) ∧
    ((1 : ℝ) / 2 ≤ 1 - (2 : ℝ) ^ (-53 : Int)))) ∧
    (((2 : ℝ) ^ (-51 : Int) ≤ 1 / 2) ∧
    (((2 : ℝ) ^ (-53 : Int) * (1 + (2 : ℝ) ^ (-53 : Int)) + (2 : ℝ) ^ (-53 : Int) ≤ 3 * (2 : ℝ) ^
      (-53 : Int)) ∧
    ((0 : ℚ) ≤ 2977044471 / 4294967296)))) ∧
    ((((2977044471 : ℚ) / 4294967296 ≤ 1) ∧
    (((0 : ℚ) ≤ 149) ∧
    ((149 : ℚ) * 1 ≤ 65536))) ∧
    ((((2 : ℝ) ^ (-77 : Int) + (2 : ℝ) ^ (-24 : Int) ≤ (2 : ℝ) ^ (-23 : Int)) ∧
    ((2 : ℝ) ^ (-54 : Int) + (2 : ℝ) ^ (-1 : Int) ≤ 1)) ∧
    (((105 : ℝ) + 1 ≤ (2 : ℝ) ^ (7 : Int)) ∧
    ((1 : ℝ) / 2 + (2 : ℝ) ^ (-15 : Int) ≤ 1)))))) := by
  norm_num

private theorem sqrt2_finite : Portable.sqrt2.Finite := by decide

private theorem sqrt2_value :
    numerical64 Portable.sqrt2 = 6369051672525773 / 4503599627370496 := lnQ.1.1.1.1

private theorem half_finite : (⟨0x3fe0000000000000⟩ : Binary64).Finite := by decide

private theorem half_value : numerical64 (⟨0x3fe0000000000000⟩ : Binary64) = 1 / 2 := lnQ.1.1.1.2.1

private theorem one64_finite : (Binary64.ofUInt64 1).Finite := by decide
private theorem one64_value : numerical64 (Binary64.ofUInt64 1) = 1 :=
  numerical64_ofUInt64 1 (by decide)
private theorem two64_finite : (Binary64.ofUInt64 2).Finite := by decide
private theorem two64_value : numerical64 (Binary64.ofUInt64 2) = 2 :=
  numerical64_ofUInt64 2 (by decide)
private theorem zero32_value : numerical32 Binary32.zero = 0 := by decide

private theorem ln2Hi_real : (numerical64 Portable.ln2Hi : ℝ) = 2977044471 / 4294967296 := by
  rw [ln2Hi_value, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]

private theorem ln2Lo_real :
    (numerical64 Portable.ln2Lo : ℝ) = 7382048951581815 / 38685626227668133590597632 := by
  rw [ln2Lo_value, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]

private theorem log2_bounds :
    (693147 / 1000000 : ℝ) < Real.log 2 ∧ Real.log 2 < (693148 / 1000000 : ℝ) := by
  have h := abs_le.mp ln2_constants_error
  rw [ln2Hi_real, ln2Lo_real] at h
  exact ⟨lt_of_lt_of_le lnQ.1.1.1.2.2 (sub_le_comm.mp h.2),
    lt_of_le_of_lt (neg_le_sub_iff_le_add.mp h.1) lnQ.1.1.2.1⟩

theorem positive_sign_and_nonzero (value : Binary32) (finite : value.Finite)
    (positive : 0 < numerical32 value) :
    value.bits.toNat / 2 ^ 31 = 0 ∧ 0 < value.magnitude := by
  have hmag_ne : value.magnitude ≠ 0 := fun h0 => by
    rw [numerical32_fieldUnits value finite, h0, fieldUnits_zero, Nat.cast_zero, mul_zero,
      zero_mul] at positive
    exact lt_irrefl 0 positive
  have hsign : value.bits.toNat / 2 ^ 31 = 0 := by
    have hlt := value.bits.toNat_lt
    by_contra hne
    have hdiv1 : value.bits.toNat / 2 ^ 31 = 1 := by omega
    have hu : unpackSign (spec := Format.binary32) value.bits.toBitVec = 1#1 :=
      BitVec.eq_of_toNat_eq (by
        change (value.bits.toNat >>> 31) % 2 = 1; rw [Nat.shiftRight_eq_div_pow, hdiv1])
    have hq := numerical32_units value finite
    rw [hu, show Sign.ofBitVec 1#1 = .negative from rfl] at hq
    simp only [signCoefficient, neg_mul, one_mul] at hq
    have hnn : (0 : ℚ) ≤ (Conversion.magnitudeUnits32 value : ℚ) * (2 : ℚ) ^ (-1074 : Int) :=
      mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg (zero_le_two (α := ℚ)) _)
    exact not_lt_of_ge (hq ▸ neg_nonpos.mpr hnn) positive
  exact ⟨hsign, Nat.pos_of_ne_zero hmag_ne⟩

private theorem ln_positive_body (value : Binary32) (finite : value.Finite)
    (positive : 0 < numerical32 value) :
    let bits := (Conversion.widen value).bits
    let exponent₀ := Conversion.ofInt ((((bits >>> 52) &&& 0x7ff).toNat : Int) - 1023)
    let mantissa₀ : Binary64 :=
      ⟨(bits &&& (0xfffffffffffff : UInt64)) ||| ((1023 : UInt64) <<< 52)⟩
    let centered := Portable.sqrt2.less mantissa₀
    let mantissa := if centered then mantissa₀.mul ⟨0x3fe0000000000000⟩ else mantissa₀
    let exponent := if centered then exponent₀.add (Binary64.ofUInt64 1) else exponent₀
    let ratio := (mantissa.sub (Binary64.ofUInt64 1)).div
      (mantissa.add (Binary64.ofUInt64 1))
    let ratioSq := ratio.mul ratio
    let polynomial := Binary64.hornerFrom ratioSq ⟨0⟩ Portable.lnCoefficients
    let lnMantissa := ((Binary64.ofUInt64 2).mul ratio).mul polynomial
    Portable.ln value = Conversion.narrow ((exponent.mul Portable.ln2Hi).add
      ((exponent.mul Portable.ln2Lo).add lnMantissa)) := by
  have hnan : value.isNaN = false := Binary32.finite_not_nan value finite
  have hless : value.less .zero = false := by
    rw [numerical32_less value .zero finite (by decide), zero32_value, decide_eq_false_iff_not]
    exact not_lt.mpr positive.le
  have hpos := positive_sign_and_nonzero value finite positive
  have hnz : (value.magnitude == 0) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hpos.2)
  have hinf : (value.magnitude == 0x7f800000) = false :=
    beq_eq_false_iff_ne.mpr (Nat.ne_of_lt finite)
  unfold Portable.ln
  simp only [Binary32.magnitudeEq_exact, UInt32.toNat_ofNat, Portable.lnSeries_eq,
    Conversion.ofI32Word_eq, Portable.logarithmExponent_exact, hnan, hless, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, hnz, hinf]

theorem widen_pos_decomp (value : Binary32) (finite : value.Finite)
    (positive : 0 < numerical32 value) :
    let bits := (Conversion.widen value).bits
    let e64 := (((bits >>> 52) &&& 0x7ff) : UInt64).toNat
    let k₀ : Int := (e64 : Int) - 1023
    let mantissa₀ : Binary64 :=
      ⟨(bits &&& (0xfffffffffffff : UInt64)) ||| ((1023 : UInt64) <<< 52)⟩
    874 ≤ e64 ∧ e64 ≤ 1150 ∧
      ∃ q₀ : Nat, 2 ^ 23 ≤ q₀ ∧ q₀ < 2 ^ 24 ∧
        numerical64 mantissa₀ = (q₀ : ℚ) * (2 : ℚ) ^ (-23 : Int) ∧
        numerical32 value = numerical64 mantissa₀ * (2 : ℚ) ^ k₀ := by
  let w := Conversion.widen value
  let bits := w.bits
  let e64 := (((bits >>> 52) &&& 0x7ff) : UInt64).toNat
  let frac64 := ((bits &&& 0xfffffffffffff) : UInt64).toNat
  let k₀ : Int := (e64 : Int) - 1023
  let mantissa₀ : Binary64 :=
    ⟨(bits &&& (0xfffffffffffff : UInt64)) ||| ((1023 : UInt64) <<< 52)⟩
  have hpos := positive_sign_and_nonzero value finite positive
  have hwfin : w.Finite := Conversion.widen_finite value finite
  have hwsign : bits.toNat / 2 ^ 63 = 0 :=
    (Conversion.widen_sign value finite).trans hpos.1
  have hmantFin : mantissa₀.Finite := (ln_mantissa_fields bits).1
  have hfrac64_lt : frac64 < 2 ^ 52 := Conversion.fraction64_bound bits
  have hmantBits : mantissa₀.bits.toNat = 1023 * 2 ^ 52 + frac64 := by
    have hw := Conversion.wideFields_exact 1023 (bits &&& 0xfffffffffffff) (by decide) hfrac64_lt
    rwa [UInt64.or_comm] at hw
  have hmantBits_lt : 1023 * 2 ^ 52 + frac64 < 2 ^ 63 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hfrac64_lt _) (by decide)
  have hmantSign : unpackSign (spec := Format.binary64) mantissa₀.bits.toBitVec = 0#1 :=
    BitVec.eq_of_toNat_eq (by
      change (mantissa₀.bits.toNat >>> 63) % 2 = 0
      rw [Nat.shiftRight_eq_div_pow, hmantBits, Nat.div_eq_of_lt hmantBits_lt])
  have hposSign : Sign.ofBitVec 0#1 = .positive := rfl
  have hmantMag : mantissa₀.magnitude = 1023 * 2 ^ 52 + frac64 := by
    change mantissa₀.bits.toNat &&& (2 ^ 63 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, hmantBits, Nat.mod_eq_of_lt hmantBits_lt]
  have hmantVal :
      numerical64 mantissa₀ = ((2 ^ 52 + frac64 : Nat) : ℚ) * (2 : ℚ) ^ (-52 : Int) := by
    rw [numerical64_fieldUnits mantissa₀ hmantFin, hmantSign, hposSign, hmantMag,
      fieldUnits_fields 52 1023 frac64 hfrac64_lt,
      ite_eq_right (by decide : (1023 : Nat) ≠ 0)]
    change (1 : ℚ) * _ * _ = _
    rw [one_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc,
      ← zpow_natCast (2 : ℚ) (1023 - 1), ← zpow_add₀ (two_ne_zero (α := ℚ))]
    rfl
  let e32 : UInt32 := (value.bits >>> 23) &&& 0xff
  let f32 : UInt64 := (value.bits &&& 0x7fffff).toUInt64
  have hf32_eq : f32.toNat = ((value.bits &&& 0x7fffff) : UInt32).toNat :=
    UInt32.toNat_toUInt64 _
  have hfields32 : value.magnitude = e32.toNat * 2 ^ 23 + f32.toNat :=
    hf32_eq.symm ▸ Conversion.fields32_decomposition value
  have hf32_lt : f32.toNat < 2 ^ 23 := hf32_eq.symm ▸ (Conversion.fields32_bounds value).2
  have he32_lt : e32.toNat < 255 :=
    Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.le_add_right _ f32.toNat)
      (hfields32 ▸ show value.magnitude < 255 * 2 ^ 23 from finite))
  have hexcept : (e32 == 0xff) = false :=
    beq_eq_false_iff_ne.mpr fun heq => by rw [heq] at he32_lt; contradiction
  have hw_eq : w =
      if e32 == 0 then
        if f32 == 0 then Binary64.mk (Conversion.widenSign value.bits)
        else ⟨Conversion.widenSign value.bits |||
          (((f32.toNat.log2 + 874).toUInt64 <<< 52) |||
            Conversion.widenSubnormalFraction f32)⟩
      else ⟨Conversion.widenSign value.bits |||
        (((e32.toUInt64 + 896) <<< 52) ||| Conversion.widenFraction f32)⟩ := by
    change Conversion.widen value = _
    rw [Conversion.widen_def]
    change (if e32 == 0xff then _ else if e32 == 0 then _ else _) = _
    rw [hexcept]; rfl
  have hcore : 874 ≤ e64 ∧ e64 ≤ 1150 ∧
      ∃ q₀ : Nat, 2 ^ 23 ≤ q₀ ∧ q₀ < 2 ^ 24 ∧ 2 ^ 52 + frac64 = q₀ * 2 ^ 29 := by
    have hbits_decomp : w.magnitude = e64 * 2 ^ 52 + frac64 :=
      Conversion.fields64_decomposition w
    by_cases ez : e32 = 0
    · have hfpos : 0 < f32.toNat := by
        have h1 : value.magnitude = f32.toNat := by
          rw [hfields32, show e32.toNat = 0 from ez ▸ rfl, Nat.zero_mul, Nat.zero_add]
        exact h1 ▸ hpos.2
      have fne : (f32 == 0) = false :=
        beq_eq_false_iff_ne.mpr fun hf0 =>
          Nat.ne_of_gt hfpos (show f32.toNat = 0 from hf0 ▸ rfl)
      have hw_sub : w = ⟨Conversion.widenSign value.bits |||
          (((f32.toNat.log2 + 874).toUInt64 <<< 52) |||
            Conversion.widenSubnormalFraction f32)⟩ := by
        rw [hw_eq, show (e32 == 0) = true from beq_iff_eq.mpr ez, ite_eq_left rfl, fne,
          ite_eq_right Bool.false_ne_true]
      let L := f32.toNat.log2
      have hL_lt : L < 23 := (Nat.log2_lt (Nat.ne_of_gt hfpos)).mpr hf32_lt
      have hL_hi : L + 874 < 897 := Nat.add_lt_add_right hL_lt 874
      have hL_spec : 2 ^ L ≤ f32.toNat ∧ f32.toNat < 2 ^ (L + 1) :=
        (Nat.log2_eq_iff (Nat.ne_of_gt hfpos)).mp rfl
      have hecast : (L + 874).toUInt64.toNat = L + 874 :=
        Nat.mod_eq_of_lt (Nat.lt_trans hL_hi (by decide))
      have hfb := Conversion.widenSubnormalFraction_bound f32 hfpos hf32_lt
      have hwf := Conversion.wideFields_exact (L + 874).toUInt64
        (Conversion.widenSubnormalFraction f32)
        (hecast.symm ▸ Nat.lt_trans hL_hi (by decide)) hfb
      rw [hecast] at hwf
      have hwf_lt : (((L + 874).toUInt64 <<< 52) |||
          Conversion.widenSubnormalFraction f32).toNat < 2 ^ 63 :=
        hwf.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hfb _)
          (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_of_lt hL_hi)) _)
            (by decide))
      have hwmag : w.magnitude =
          (L + 874) * 2 ^ 52 + (Conversion.widenSubnormalFraction f32).toNat := by
        rw [hw_sub]
        exact (Conversion.widenSign_magnitude value.bits _ hwf_lt).trans hwf
      have ⟨he64_eq, hfrac64_eq⟩ := div_mod_pow52 hfrac64_lt hfb (hbits_decomp.symm.trans hwmag)
      refine ⟨he64_eq.symm ▸ Nat.le_add_left 874 L,
        he64_eq.symm ▸ Nat.le_trans (Nat.le_of_lt hL_hi) (by decide),
        f32.toNat * 2 ^ (23 - L), ?_, ?_, ?_⟩
      · have hpow : 2 ^ L * 2 ^ (23 - L) = 2 ^ 23 := by
          rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hL_lt)]
        exact hpow ▸ Nat.mul_le_mul_right _ hL_spec.1
      · have hpow : 2 ^ (L + 1) * 2 ^ (23 - L) = 2 ^ 24 := by
          rw [← Nat.pow_add, Nat.add_right_comm, Nat.add_sub_of_le (Nat.le_of_lt hL_lt)]
        exact hpow ▸ Nat.mul_lt_mul_of_pos_right hL_spec.2 (Nat.two_pow_pos _)
      · rw [hfrac64_eq, Conversion.widenSubnormalFraction_value f32 hfpos hf32_lt,
          Nat.mul_assoc, ← Nat.pow_add]
        dsimp only [L]
        rw [← Nat.sub_add_comm (Nat.le_of_lt hL_lt)]
    · have ene : (e32 == 0) = false := beq_false_of_ne ez
      have hw_norm : w = ⟨Conversion.widenSign value.bits |||
          (((e32.toUInt64 + 896) <<< 52) ||| Conversion.widenFraction f32)⟩ := by
        rw [hw_eq, ene, ite_eq_right Bool.false_ne_true]
      have he_hi : e32.toNat + 896 ≤ 1150 :=
        Nat.add_le_add_right (Nat.le_sub_one_of_lt he32_lt) 896
      have hecast : (e32.toUInt64 + 896).toNat = e32.toNat + 896 := by
        rw [UInt64.toNat_add, UInt32.toNat_toUInt64, show (896 : UInt64).toNat = 896 from rfl]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt he_hi (by decide))
      have hwf_exact := Conversion.widenFraction_exact f32 hf32_lt
      have hwf := Conversion.wideFields_exact (e32.toUInt64 + 896)
        (Conversion.widenFraction f32)
        (hecast.symm ▸ Nat.lt_of_le_of_lt he_hi (by decide)) hwf_exact.2
      rw [hecast] at hwf
      have hwf_lt : (((e32.toUInt64 + 896) <<< 52) |||
          Conversion.widenFraction f32).toNat < 2 ^ 63 :=
        hwf.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hwf_exact.2 _)
          (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ he_hi) _) (by decide))
      have hwmag : w.magnitude =
          (e32.toNat + 896) * 2 ^ 52 + (Conversion.widenFraction f32).toNat := by
        rw [hw_norm]
        exact (Conversion.widenSign_magnitude value.bits _ hwf_lt).trans hwf
      have ⟨he64_eq, hfrac64_eq⟩ :=
        div_mod_pow52 hfrac64_lt hwf_exact.2 (hbits_decomp.symm.trans hwmag)
      refine ⟨he64_eq.symm ▸ Nat.le_trans (by decide : 874 ≤ 896) (Nat.le_add_left 896 _),
        he64_eq.symm ▸ he_hi, 2 ^ 23 + f32.toNat, Nat.le_add_right _ _,
        Nat.add_lt_add_left hf32_lt (2 ^ 23), ?_⟩
      rw [hfrac64_eq, hwf_exact.1, Nat.add_mul]; rfl
  obtain ⟨he_lo, he_hi, q₀, hq_lo, hq_hi, hq_eq⟩ := hcore
  have hwSignBit : unpackSign (spec := Format.binary64) w.bits.toBitVec = 0#1 :=
    BitVec.eq_of_toNat_eq (by
      change (bits.toNat >>> 63) % 2 = 0; rw [Nat.shiftRight_eq_div_pow, hwsign])
  have hwVal : numerical64 w = numerical64 mantissa₀ * (2 : ℚ) ^ k₀ := by
    rw [numerical64_fieldUnits w hwfin, hwSignBit, hposSign, Conversion.fields64_decomposition w]
    change signCoefficient .positive * (fieldUnits 52 (e64 * 2 ^ 52 + frac64) : ℚ) *
      (2 : ℚ) ^ (-1074 : Int) = _
    rw [fieldUnits_fields 52 e64 frac64 hfrac64_lt,
      ite_eq_right (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) he_lo))]
    change (1 : ℚ) * _ * _ = _
    rw [one_mul, hmantVal, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, mul_assoc,
      ← zpow_natCast (2 : ℚ) (e64 - 1), ← zpow_add₀ (two_ne_zero (α := ℚ)),
      ← zpow_add₀ (two_ne_zero (α := ℚ))]
    congr 2
    dsimp only [k₀]
    rw [Int.ofNat_sub (Nat.le_trans (by decide) he_lo), sub_eq_add_neg, sub_eq_add_neg,
      add_assoc, add_left_comm (-52 : Int)]
    rfl
  refine ⟨he_lo, he_hi, q₀, hq_lo, hq_hi, ?_, (numerical_widen_exact value finite).symm.trans hwVal⟩
  rw [hmantVal, hq_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc,
    ← zpow_natCast (2 : ℚ) 29, ← zpow_add₀ (two_ne_zero (α := ℚ))]
  rfl

private theorem ln_center_exact (value : Binary32) (finite : value.Finite)
    (positive : 0 < numerical32 value) :
    let bits := (Conversion.widen value).bits
    let exponent₀ := Conversion.ofInt ((((bits >>> 52) &&& 0x7ff).toNat : Int) - 1023)
    let mantissa₀ : Binary64 :=
      ⟨(bits &&& (0xfffffffffffff : UInt64)) ||| ((1023 : UInt64) <<< 52)⟩
    let centered := Portable.sqrt2.less mantissa₀
    let mantissa := if centered then mantissa₀.mul ⟨0x3fe0000000000000⟩ else mantissa₀
    let exponent := if centered then exponent₀.add (Binary64.ofUInt64 1) else exponent₀
    ∃ (k : Int) (q : Nat),
      -149 ≤ k ∧ k ≤ 128 ∧ 2 ^ 23 ≤ q ∧ q < 2 ^ 25 ∧
      mantissa.Finite ∧ exponent.Finite ∧
      numerical64 mantissa = (q : ℚ) * (2 : ℚ) ^ (-24 : Int) ∧
      numerical64 exponent = (k : ℚ) ∧
      numerical64 Portable.sqrt2 / 2 < numerical64 mantissa ∧
      numerical64 mantissa ≤ numerical64 Portable.sqrt2 ∧
      Real.log (numerical32 value : ℝ) =
        (k : ℝ) * Real.log 2 + Real.log (numerical64 mantissa : ℝ) := by
  dsimp only
  obtain ⟨he_lo, he_hi, q₀, hq_lo, hq_hi, hmant0_val, hval_eq⟩ :=
    widen_pos_decomp value finite positive
  let bits := (Conversion.widen value).bits
  let e64 := (((bits >>> 52) &&& 0x7ff) : UInt64).toNat
  let k₀ : Int := (e64 : Int) - 1023
  let exponent₀ := Conversion.ofInt k₀
  let mantissa₀ : Binary64 :=
    ⟨(bits &&& (0xfffffffffffff : UInt64)) ||| ((1023 : UInt64) <<< 52)⟩
  let centered := Portable.sqrt2.less mantissa₀
  have hmf := ln_mantissa_fields bits
  have hmant0_fin : mantissa₀.Finite := hmf.1
  have hmant0_lo : 1 ≤ numerical64 mantissa₀ := hmf.2.1
  have hmant0_hi : numerical64 mantissa₀ ≤ 2 := hmf.2.2
  have hk0_lo : -149 ≤ k₀ := Int.sub_le_sub_right (Int.ofNat_le.mpr he_lo) 1023
  have hk0_hi : k₀ ≤ 127 := Int.sub_le_sub_right (Int.ofNat_le.mpr he_hi) 1023
  have hk0_abs : k₀.natAbs ≤ 149 :=
    Int.ofNat_le.mp (Int.abs_eq_natAbs _ ▸ abs_le.mpr ⟨hk0_lo, Int.le_trans hk0_hi (by decide)⟩)
  have hk0_small : k₀.natAbs < 2 ^ 53 := Nat.lt_of_le_of_lt hk0_abs (by decide)
  have hexp0_fin : exponent₀.Finite := ofInt_finite k₀ hk0_small
  have hexp0_val : numerical64 exponent₀ = (k₀ : ℚ) := numerical64_ofInt k₀ hk0_small
  have hless_eq : centered = decide (numerical64 Portable.sqrt2 < numerical64 mantissa₀) :=
    numerical64_less Portable.sqrt2 mantissa₀ sqrt2_finite hmant0_fin
  have hsqrt2_gt1 : (1 : ℚ) ≤ numerical64 Portable.sqrt2 :=
    sqrt2_value.symm ▸ lnQ.1.1.2.2.1
  have hsqrt2_half_lt1 : numerical64 Portable.sqrt2 / 2 < 1 :=
    sqrt2_value.symm ▸ lnQ.1.1.2.2.2
  by_cases hc : centered = true
  · have hgt : numerical64 Portable.sqrt2 < numerical64 mantissa₀ := by
      rw [hless_eq, decide_eq_true_eq] at hc; exact hc
    have hhalf_nn := lnQ.1.2.1.1
    have hprod_bound :
        |numerical64 mantissa₀ * numerical64 (⟨0x3fe0000000000000⟩ : Binary64)| ≤ 65536 := by
      rw [half_value, abs_of_nonneg (mul_nonneg (le_trans zero_le_one hmant0_lo) hhalf_nn)]
      exact (mul_le_mul_of_nonneg_right hmant0_hi hhalf_nn).trans lnQ.1.2.1.2.1
    have hmant_fin : (mantissa₀.mul ⟨0x3fe0000000000000⟩).Finite :=
      (binary64_mul_finite_error mantissa₀ ⟨0x3fe0000000000000⟩
        hmant0_fin half_finite hprod_bound).1
    have hmant_val :
        numerical64 (mantissa₀.mul ⟨0x3fe0000000000000⟩) =
          (q₀ : ℚ) * (2 : ℚ) ^ (-24 : Int) := by
      have hr := binary64_mul_roundNearestEven mantissa₀ ⟨0x3fe0000000000000⟩
        hmant0_fin half_finite hmant_fin
      rw [hmant0_val, half_value] at hr
      have hdyad : (((q₀ : ℚ) * (2 : ℚ) ^ (-23 : Int) : ℚ) : ℝ) * ((1 / 2 : ℚ) : ℝ) =
          (((q₀ : Int) : ℝ)) * (2 : ℝ) ^ (-24 : Int) := by
        rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat, Rat.cast_div,
          Rat.cast_one, Rat.cast_ofNat, Int.cast_natCast, mul_assoc, one_div,
          ← zpow_neg_one (2 : ℝ), two_zpow_mul_r (a := -23) (b := -1) (c := -24) rfl]
      rw [hdyad, roundNearestEven_dyadic_exact Format.binary64 (q₀ : Int) (-24)
        (Nat.lt_trans hq_hi (by decide)) (by decide)] at hr
      apply (Rat.cast_inj (α := ℝ)).mp
      rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat, ← Int.cast_natCast]
      exact hr
    have hk1_lo : -149 ≤ k₀ + 1 := Int.le_trans hk0_lo (Int.le_add_of_nonneg_right (by decide))
    have hk1_hi : k₀ + 1 ≤ 128 := Int.add_le_add_right hk0_hi 1
    have hk1_abs : (k₀ + 1).natAbs ≤ 149 :=
      Int.ofNat_le.mp (Int.abs_eq_natAbs _ ▸ abs_le.mpr ⟨hk1_lo, Int.le_trans hk1_hi (by decide)⟩)
    have hadd_bound : |numerical64 exponent₀ + numerical64 (Binary64.ofUInt64 1)| ≤ 65536 := by
      rw [hexp0_val, one64_value, ← Int.cast_one, ← Int.cast_add, ← Int.cast_abs,
        Int.abs_eq_natAbs, Int.cast_natCast]
      exact Nat.cast_le.mpr (Nat.le_trans hk1_abs (by decide))
    have hexp_fin : (exponent₀.add (Binary64.ofUInt64 1)).Finite :=
      (binary64_add_finite_error exponent₀ (Binary64.ofUInt64 1)
        hexp0_fin one64_finite hadd_bound).1
    have hexp_val :
        numerical64 (exponent₀.add (Binary64.ofUInt64 1)) = ((k₀ + 1 : Int) : ℚ) := by
      have hr := binary64_add_roundNearestEven exponent₀ (Binary64.ofUInt64 1)
        hexp0_fin one64_finite hexp_fin
      rw [hexp0_val, one64_value] at hr
      have hdyad :
          (((k₀ : ℚ) : ℝ) + ((1 : ℚ) : ℝ)) = (((k₀ + 1 : Int) : ℝ)) * (2 : ℝ) ^ (0 : Int) := by
        rw [Rat.cast_intCast, Rat.cast_one, zpow_zero, mul_one, Int.cast_add, Int.cast_one]
      rw [hdyad, roundNearestEven_dyadic_exact Format.binary64 (k₀ + 1) 0
        (Nat.lt_of_le_of_lt hk1_abs (by decide)) (by decide), zpow_zero, mul_one] at hr
      exact (Rat.cast_inj (α := ℝ)).mp (by rwa [Rat.cast_intCast])
    have hmant_half :
        numerical64 (mantissa₀.mul ⟨0x3fe0000000000000⟩) = numerical64 mantissa₀ / 2 := by
      rw [hmant_val, hmant0_val, div_eq_mul_inv, mul_assoc, ← zpow_neg_one (2 : ℚ),
        ← zpow_add₀ (two_ne_zero (α := ℚ))]
      rfl
    have hmant_le_sqrt2 :
        numerical64 (mantissa₀.mul ⟨0x3fe0000000000000⟩) ≤ numerical64 Portable.sqrt2 :=
      hmant_half.symm ▸ (div_le_div_of_nonneg_right hmant0_hi zero_le_two).trans
        ((div_self (two_ne_zero (α := ℚ))).le.trans hsqrt2_gt1)
    have hmant_pos : (0 : ℝ) < (numerical64 (mantissa₀.mul ⟨0x3fe0000000000000⟩) : ℝ) :=
      Rat.cast_pos.mpr
        (hmant_half.symm ▸ div_pos (lt_of_lt_of_le zero_lt_one hmant0_lo) zero_lt_two)
    have hprod_eq : (numerical32 value : ℝ) =
        (numerical64 (mantissa₀.mul ⟨0x3fe0000000000000⟩) : ℝ) * (2 : ℝ) ^ (k₀ + 1) := by
      have hq : numerical32 value =
          numerical64 (mantissa₀.mul ⟨0x3fe0000000000000⟩) * (2 : ℚ) ^ (k₀ + 1) := by
        rw [hval_eq, hmant_half, zpow_add₀ (two_ne_zero (α := ℚ)), zpow_one,
          mul_left_comm _ ((2 : ℚ) ^ k₀) 2, div_mul_cancel₀ _ two_ne_zero, mul_comm]
      have hr := congrArg (fun x : ℚ => (x : ℝ)) hq
      rwa [Rat.cast_mul, Rat.cast_zpow, Rat.cast_ofNat] at hr
    have hlog : Real.log (numerical32 value : ℝ) =
        ((k₀ + 1 : Int) : ℝ) * Real.log 2 +
          Real.log (numerical64 (mantissa₀.mul ⟨0x3fe0000000000000⟩) : ℝ) := by
      rw [hprod_eq, Real.log_mul hmant_pos.ne' (two_zpow_r_pos _).ne', Real.log_zpow, add_comm]
    rw [ite_eq_left hc, ite_eq_left hc]
    exact ⟨k₀ + 1, q₀, hk1_lo, hk1_hi, hq_lo, Nat.lt_trans hq_hi (by decide), hmant_fin,
      hexp_fin, hmant_val, hexp_val,
      by rw [hmant_half]; exact div_lt_div_of_pos_right hgt zero_lt_two,
      hmant_le_sqrt2, hlog⟩
  · have hle : numerical64 mantissa₀ ≤ numerical64 Portable.sqrt2 := by
      rw [hless_eq, decide_eq_true_eq] at hc; exact le_of_not_gt hc
    have hmant_val : numerical64 mantissa₀ = ((2 * q₀ : Nat) : ℚ) * (2 : ℚ) ^ (-24 : Int) := by
      rw [hmant0_val, Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℚ), mul_assoc,
        ← zpow_one_add₀ (two_ne_zero (α := ℚ))]
      rfl
    have hmant_pos : (0 : ℝ) < (numerical64 mantissa₀ : ℝ) :=
      Rat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hmant0_lo)
    have hprod_eq : (numerical32 value : ℝ) = (numerical64 mantissa₀ : ℝ) * (2 : ℝ) ^ k₀ := by
      have hr := congrArg (fun x : ℚ => (x : ℝ)) hval_eq
      rwa [Rat.cast_mul, Rat.cast_zpow, Rat.cast_ofNat] at hr
    have hlog : Real.log (numerical32 value : ℝ) =
        (k₀ : ℝ) * Real.log 2 + Real.log (numerical64 mantissa₀ : ℝ) := by
      rw [hprod_eq, Real.log_mul hmant_pos.ne' (two_zpow_r_pos _).ne', Real.log_zpow, add_comm]
    rw [ite_eq_right hc, ite_eq_right hc]
    exact ⟨k₀, 2 * q₀, hk0_lo, Int.le_trans hk0_hi (by decide),
      Nat.le_trans hq_lo (Nat.le_mul_of_pos_left _ Nat.zero_lt_two),
      Nat.mul_lt_mul_of_pos_left hq_hi Nat.zero_lt_two, hmant0_fin, hexp0_fin, hmant_val,
      hexp0_val, lt_of_lt_of_le hsqrt2_half_lt1 hmant0_lo, hle, hlog⟩

private theorem atanh_series_bounds (u : ℝ) (hu : |u| < 1) (n : Nat) :
    2 * |u| ≤ |Real.log ((1 + u) / (1 - u))| ∧
      |Real.log ((1 + u) / (1 - u)) -
        2 * ∑ j ∈ Finset.range n, u ^ (2 * j + 1) / (2 * (j : ℝ) + 1)| ≤
        2 * |u| ^ (2 * n + 1) / (1 - u ^ 2) := by
  have hnonneg : ∀ v : ℝ, 0 ≤ v → v < 1 →
      2 * v ≤ Real.log ((1 + v) / (1 - v)) ∧
      |Real.log ((1 + v) / (1 - v)) -
        2 * ∑ j ∈ Finset.range n, v ^ (2 * j + 1) / (2 * (j : ℝ) + 1)| ≤
        2 * v ^ (2 * n + 1) / (1 - v ^ 2) := fun v hv0 hv1 => by
    have h1 := Real.sum_range_le_log_div hv0 hv1 1
    simp only [Finset.range_one, Finset.sum_singleton, mul_zero, zero_add, pow_one,
      Nat.cast_zero, div_one] at h1
    have hrem_nn : 0 ≤ 2 * v ^ (2 * n + 1) / (1 - v ^ 2) :=
      div_nonneg (mul_nonneg two_r_nn (pow_nonneg hv0 _))
        (sub_nonneg.mpr (pow_lt_one₀ hv0 hv1 (by decide)).le)
    have h2v : 2 * v ≤ Real.log ((1 + v) / (1 - v)) := by
      have h := rmul_l h1 two_r_nn; rwa [← mul_assoc, mul_one_div_cancel two_r_ne, one_mul] at h
    have hlo2 : 2 * ∑ j ∈ Finset.range n, v ^ (2 * j + 1) / (2 * (j : ℝ) + 1) ≤
        Real.log ((1 + v) / (1 - v)) := by
      have h := rmul_l (Real.sum_range_le_log_div hv0 hv1 n) two_r_nn
      rwa [← mul_assoc, mul_one_div_cancel two_r_ne, one_mul] at h
    have hhi2 : Real.log ((1 + v) / (1 - v)) ≤
        2 * ∑ j ∈ Finset.range n, v ^ (2 * j + 1) / (2 * (j : ℝ) + 1) +
          2 * (v ^ (2 * n + 1) / (1 - v ^ 2)) := by
      have h := rmul_l (Real.log_div_le_sum_range_add hv0 hv1 n) two_r_nn
      rwa [← mul_assoc, mul_one_div_cancel two_r_ne, one_mul, mul_add] at h
    exact ⟨h2v, abs_le.mpr ⟨rle (neg_nonpos.mpr hrem_nn) (sub_nonneg.mpr hlo2),
      by rw [mul_div_assoc]; exact sub_le_iff_le_add'.mpr hhi2⟩⟩
  by_cases hu0 : 0 ≤ u
  · have hb := hnonneg u hu0 (by rwa [abs_of_nonneg hu0] at hu)
    rw [abs_of_nonneg hu0, abs_of_nonneg (rle (mul_nonneg two_r_nn hu0) hb.1)]
    exact hb
  · have huNeg : u < 0 := lt_of_not_ge hu0
    have hv0 : 0 ≤ -u := neg_nonneg.mpr huNeg.le
    have hb := hnonneg (-u) hv0 (by rwa [abs_of_neg huNeg] at hu)
    have hlog_neg : Real.log ((1 + -u) / (1 - -u)) = -Real.log ((1 + u) / (1 - u)) := by
      rw [show (1 + -u) / (1 - -u) = ((1 + u) / (1 - u))⁻¹ by
        rw [inv_div, ← sub_eq_add_neg, sub_neg_eq_add], Real.log_inv]
    have hsum_neg :
        ∑ j ∈ Finset.range n, (-u) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) =
        -(∑ j ∈ Finset.range n, u ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [Odd.neg_pow ⟨j, rfl⟩, neg_div]
    rw [hlog_neg, hsum_neg, neg_sq] at hb
    rw [abs_of_neg huNeg]
    refine ⟨by rw [abs_of_nonpos (neg_nonneg.mp (rle (mul_nonneg two_r_nn hv0) hb.1))]; exact hb.1,
      ?_⟩
    have hsub :
        -Real.log ((1 + u) / (1 - u)) -
          2 * -(∑ j ∈ Finset.range n, u ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) =
        -(Real.log ((1 + u) / (1 - u)) -
          2 * ∑ j ∈ Finset.range n, u ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) := by
      rw [mul_neg, sub_neg_eq_add, neg_sub, add_comm (-Real.log _), ← sub_eq_add_neg]
    rw [hsub, abs_neg] at hb; exact hb.2

private noncomputable def lnExactCoeffs : List ℝ :=
  ([15, 13, 11, 9, 7, 5, 3, 1] : List UInt64).map (fun d : UInt64 => (1 : ℝ) / (d.toNat : ℝ))

private noncomputable def lnOddRecips : Nat → List ℝ
  | 0 => []
  | n + 1 => (1 : ℝ) / ((2 * n + 1 : Nat) : ℝ) :: lnOddRecips n

private theorem lnExactCoeffs_eq_odd : lnExactCoeffs = lnOddRecips 8 := rfl

private theorem evalHorner_lnOdd (u : ℝ) : ∀ n acc,
    u * evalHorner (u ^ 2) acc (lnOddRecips n) =
      u ^ (2 * n + 1) * acc + ∑ j ∈ Finset.range n, u ^ (2 * j + 1) / (2 * (j : ℝ) + 1)
  | 0, acc => by
    rw [lnOddRecips, evalHorner, List.foldl_nil, Finset.range_zero, Finset.sum_empty, add_zero,
      Nat.mul_zero, Nat.zero_add, pow_one]
  | n + 1, acc => by
    rw [lnOddRecips, evalHorner, List.foldl_cons, ← evalHorner, evalHorner_lnOdd u n,
      Finset.sum_range_succ, mul_add, ← add_assoc, mul_one_div,
      show u ^ (2 * n + 1) * (acc * u ^ 2) = u ^ (2 * (n + 1) + 1) * acc by
        rw [mul_comm acc (u ^ 2), ← mul_assoc, ← pow_add]; rfl,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, add_right_comm, add_assoc]

private theorem evalHorner_lnExact (u : ℝ) :
    2 * u * evalHorner (u ^ 2) 0 lnExactCoeffs =
      2 * ∑ j ∈ Finset.range 8, u ^ (2 * j + 1) / (2 * (j : ℝ) + 1) := by
  rw [mul_assoc, lnExactCoeffs_eq_odd, evalHorner_lnOdd u 8 0, mul_zero, zero_add]

private theorem evalHorner_lnExact_ge_one (u : ℝ) : 1 ≤ evalHorner (u ^ 2) 0 lnExactCoeffs := by
  have hstep : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → 0 ≤ a * u ^ 2 + c := fun a c ha hc =>
    add_nonneg (mul_nonneg ha (sq_nonneg u)) hc
  have hd : ∀ n : Nat, (0 : ℝ) ≤ 1 / (n : ℝ) := fun n => div_nonneg zero_le_one (Nat.cast_nonneg n)
  have h1 : (1 : ℝ) / ((1 : UInt64).toNat : ℝ) = 1 := by
    change (1 : ℝ) / ((1 : Nat) : ℝ) = 1; rw [Nat.cast_one, div_one]
  change 1 ≤ evalHorner (u ^ 2) 0
    (([15, 13, 11, 9, 7, 5, 3, 1] : List UInt64).map (fun d : UInt64 => (1 : ℝ) / (d.toNat : ℝ)))
  simp only [List.map_cons, List.map_nil, evalHorner, List.foldl_cons, List.foldl_nil, h1]
  exact le_add_of_nonneg_left (mul_nonneg
    (hstep _ _ (hstep _ _ (hstep _ _ (hstep _ _ (hstep _ _ (hstep _ _
      (hstep _ _ le_rfl (hd _)) (hd _)) (hd _)) (hd _)) (hd _)) (hd _)) (hd _)) (sq_nonneg u))

private theorem lnCoeffs_forall₂ : List.Forall₂
    (fun (c : Binary64) (r : ℝ) =>
      c.Finite ∧ |(numerical64 c : ℝ)| ≤ 1 + (2 : ℝ) ^ (-53 : Int) ∧
        |(numerical64 c : ℝ) - r| ≤ (2 : ℝ) ^ (-53 : Int))
    Portable.lnCoefficients lnExactCoeffs :=
  forall₂_coefficients ([15, 13, 11, 9, 7, 5, 3, 1] : List UInt64) fun d hd => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem lnC :
    (((((((1716 / 10000 : ℝ) ^ 2 ≤ 3 / 100) ∧
    ((3 / 100 : ℝ) < 1)) ∧
    (((0 : ℝ) ≤ 3 / 2) ∧
    ((3 / 2 : ℝ) * (3 / 100) ≤ (2 : ℝ) ^ (-4 : Int)))) ∧
    ((((3 / 2 : ℝ) * (3 / 100) + (2 : ℝ) ^ (-4 - 52 : Int) / 2 + (1 + (2 : ℝ) ^ (-53 : Int)) ≤ (2
      : ℝ) ^ (1 : Int)) ∧
    ((3 / 2 : ℝ) * (3 / 100) + (1 + (2 : ℝ) ^ (-53 : Int)) + (2 : ℝ) ^ (-4 - 52 : Int) / 2 + (2 :
      ℝ) ^ (1 - 52 : Int) / 2 ≤ 3 / 2)) ∧
    (((1 - 1716 / 10000 : ℝ) ≤ (1 + 1716 / 10000) * (70710 / 100000)) ∧
    ((1 - 1716 / 10000 : ℝ) * (141422 / 100000) ≤ 1 + 1716 / 10000)))) ∧
    (((((97 / 100 : ℝ) = 1 - 3 / 100) ∧
    (2 * (1716 / 10000 : ℝ) ^ 3 / (97 / 100) + 2 * (1716 / 10000) ≤ 355 / 1000)) ∧
    (((4 : ℝ) = 3 + 1) ∧
    ((4 : ℝ) = (2 : ℝ) ^ (2 : Int)))) ∧
    ((((1 + (2 : ℝ) ^ (-53 : Int)) * (1716 / 10000 : ℝ) ≤ 1717 / 10000) ∧
    ((2 : ℝ) ^ (-53 : Int) * (1 + (2 : ℝ) ^ (-53 : Int)) ^ 2 + (2 + (2 : ℝ) ^ (-53 : Int)) * (2 :
      ℝ) ^ (-53 : Int) ≤ (2 : ℝ) ^ (-51 : Int))) ∧
    (((2 : ℝ) ^ (-51 : Int) * (3 / 100) + (1716 / 10000 : ℝ) ^ 2 ≤ 3 / 100) ∧
    (((3 / 2 : ℝ) * ((2 : ℝ) ^ (-51 : Int) * (3 / 100)) + (2 : ℝ) ^ (-53 : Int) + (2 : ℝ) ^ (-4 -
      52 : Int) / 2 + (2 : ℝ) ^ (1 - 52 : Int) / 2) / (1 - 3 / 100) ≤ (2 : ℝ) ^ (-51 : Int))))))
      ∧
    ((((((1 / 2 : ℝ) ≤ 1 - 3 * (2 : ℝ) ^ (-53 : Int)) ∧
    ((1 + 3 * (2 : ℝ) ^ (-53 : Int)) * (2 * (1716 / 10000 : ℝ)) ≤ 1)) ∧
    (((2 : ℝ) ^ (-53 : Int) * ((1 + 3 * (2 : ℝ) ^ (-53 : Int)) * (3 / 2)) ≤ 2 * (2 : ℝ) ^ (-53 :
      Int)) ∧
    ((3 * (2 : ℝ) ^ (-53 : Int)) * (3 / 2) + (2 : ℝ) ^ (-51 : Int) ≤ 9 * (2 : ℝ) ^ (-53 : Int)))) ∧
    (((2 * (2 : ℝ) ^ (-53 : Int) + 9 * (2 : ℝ) ^ (-53 : Int) + (3 / 100 : ℝ) ^ 8 / (97 / 100) ≤ 7
      / 10000000000000) ∧
    ((7 / 10000000000000 : ℝ) ≤ (2 : ℝ) ^ (-40 : Int))) ∧
    (((338 / 1000 : ℝ) + 355 / 1000 ≤ 693147 / 1000000) ∧
    ((355 / 1000 : ℝ) ≤ (11 / 10) * (338 / 1000))))) ∧
    (((((149 : ℝ) * (7382048951581815 / 38685626227668133590597632) ≤ (2 : ℝ) ^ (-24 : Int)) ∧
    ((2 : ℝ) ^ (-23 : Int) + 36 / 100 ≤ (2 : ℝ) ^ (-1 : Int))) ∧
    (((149 : ℝ) * (2977044471 / 4294967296) ≤ 105) ∧
    ((2 : ℝ) ^ (-46 : Int) + (2 : ℝ) ^ (-54 : Int) + (2 : ℝ) ^ (-77 : Int) + 149 * (2 : ℝ) ^ (-85
      : Int) ≤ ((2 : ℝ) ^ (-40 : Int) - (11 / 10 : ℝ) * (7 / 10000000000000 : ℝ)) * (338 /
      1000)))) ∧
    ((((0 : ℝ) ≤ (2 : ℝ) ^ (-40 : Int) - (11 / 10 : ℝ) * (7 / 10000000000000 : ℝ)) ∧
    ((2 : ℝ) ^ (16 : Int) = 65536)) ∧
    (((4294967296 : ℝ)⁻¹ = (2 : ℝ) ^ (-32 : Int)) ∧
    (((7 / 10000000000000 : ℝ) * (355 / 1000) + 355 / 1000 ≤ 36 / 100) ∧
    ((1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : Int)))))))) := by
  norm_num


private theorem ln_mantissa_div_id (m : ℝ) (hne : m + 1 ≠ 0) :
    (1 + (m - 1) / (m + 1)) / (1 - (m - 1) / (m + 1)) = m := by
  have h1 : 1 + (m - 1) / (m + 1) = (2 * m) / (m + 1) := by
    rw [one_add_div hne, add_add_sub_cancel, two_mul]
  have h2 : 1 - (m - 1) / (m + 1) = 2 / (m + 1) := by
    rw [one_sub_div hne, sub_sub_eq_add_sub, add_assoc m 1 1, add_sub_cancel_left,
      one_add_one_eq_two]
  rw [h1, h2, div_div_div_cancel_right₀ hne, mul_div_cancel_left₀ m two_r_ne]

private theorem lnMantissa_log_bound (m : ℝ)
    (hm_lo : (70710 / 100000 : ℝ) < m) (hm_hi : m < (141422 / 100000 : ℝ)) :
    let u := (m - 1) / (m + 1)
    0 < m + 1 ∧ |u| ≤ 1716 / 10000 ∧ (1 + u) / (1 - u) = m ∧ |Real.log m| ≤ 355 / 1000 := by
  dsimp only
  let u : ℝ := (m - 1) / (m + 1)
  have hden_pos : (0 : ℝ) < m + 1 := add_pos (rlt (rat_div_pos_r 70710 100000) hm_lo) zero_lt_one
  have hu_abs : |u| ≤ 1716 / 10000 := by
    dsimp only [u]
    rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos, abs_le]
    have hcp : (0 : ℝ) < 1 - 1716 / 10000 := sub_pos.mpr (rat_div_lt_one_r 1716 10000 rfl)
    have hca : (0 : ℝ) < 1 + 1716 / 10000 := add_pos zero_lt_one (rat_div_pos_r 1716 10000)
    constructor
    · have h2 := rle lnC.1.1.2.2.1 (rmul_l hm_lo.le hca.le)
      rw [add_mul, one_mul, sub_le_iff_le_add] at h2
      rw [mul_add, mul_one, le_sub_iff_add_le, neg_add_le_iff_le_add,
        add_comm (1716 / 10000 * m), add_assoc, add_comm (1716 / 10000 : ℝ),
        add_comm (1716 / 10000 * m) m]
      exact h2
    · have h2 := rle (rmul_l hm_hi.le hcp.le) lnC.1.1.2.2.2
      rw [sub_mul, one_mul, sub_le_iff_le_add] at h2
      rw [mul_add, mul_one, sub_le_iff_le_add, add_comm (1716 / 10000 * m + 1716 / 10000) 1,
        add_comm (1716 / 10000 * m) (1716 / 10000 : ℝ), ← add_assoc]
      exact h2
  have hu_lt1 : |u| < 1 := lt_of_le_of_lt hu_abs (rat_div_lt_one_r 1716 10000 rfl)
  have hu_sq_le : u ^ 2 ≤ 3 / 100 :=
    rle (sq_abs u ▸ rpow_le (abs_nonneg u) hu_abs 2) lnC.1.1.1.1.1
  have hm_eq_div : (1 + u) / (1 - u) = m := ln_mantissa_div_id m hden_pos.ne'
  have hlogm_abs : |Real.log m| ≤ 355 / 1000 := by
    have hb1 := (atanh_series_bounds u hu_lt1 1).2
    rw [hm_eq_div] at hb1
    simp only [Finset.range_one, Finset.sum_singleton, mul_zero, zero_add, pow_one,
      Nat.cast_zero, div_one] at hb1
    have hden1 : (97 / 100 : ℝ) ≤ 1 - u ^ 2 := lnC.1.2.1.1.1.symm ▸ sub_le_sub_left hu_sq_le 1
    have hcube : 2 * |u| ^ 3 / (1 - u ^ 2) ≤ 2 * (1716 / 10000 : ℝ) ^ 3 / (97 / 100) :=
      rle (div_le_div_of_nonneg_right (rmul_l (rpow_le (abs_nonneg u) hu_abs 3) two_r_nn)
          (lt_of_lt_of_le (rat_div_pos_r 97 100) hden1).le)
        (div_le_div_of_nonneg_left (mul_nonneg two_r_nn (pow_nonneg (rat_div_nn_r 1716 10000) 3))
          (rat_div_pos_r 97 100) hden1)
    have htri : |Real.log m| ≤ |Real.log m - 2 * u| + 2 * |u| := by
      have h := radd_sub_tri (a := Real.log m) (b := 2 * u)
      rwa [abs_mul, abs_of_pos two_r_pos] at h
    exact rle htri (rle (radd (rle hb1 hcube) (rmul_l hu_abs two_r_nn)) lnC.1.2.1.1.2)
  exact ⟨hden_pos, hu_abs, hm_eq_div, hlogm_abs⟩

private theorem ln_dyadic_shift_sub (q : Nat) :
    (q : ℝ) * (2 : ℝ) ^ (-24 : Int) - 1 =
      (((q : Int) - 2 ^ 24 : Int) : ℝ) * (2 : ℝ) ^ (-24 : Int) := by
  have h1 : (2 : ℝ) ^ (24 : Nat) * (2 : ℝ) ^ (-24 : Int) = 1 := by
    rw [← zpow_natCast (2 : ℝ) 24, two_zpow_mul_r (show ((24 : Nat) : Int) + -24 = 0 by decide),
      zpow_zero]
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat, sub_mul, h1]

private theorem ln_dyadic_shift_add (q : Nat) :
    (q : ℝ) * (2 : ℝ) ^ (-24 : Int) + 1 =
      (((q : Int) + 2 ^ 24 : Int) : ℝ) * (2 : ℝ) ^ (-24 : Int) := by
  have h1 : (2 : ℝ) ^ (24 : Nat) * (2 : ℝ) ^ (-24 : Int) = 1 := by
    rw [← zpow_natCast (2 : ℝ) 24, two_zpow_mul_r (show ((24 : Nat) : Int) + -24 = 0 by decide),
      zpow_zero]
  rw [Int.cast_add, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat, add_mul, h1]

private theorem lnMantissa_ratio_setup (mantissa : Binary64) (q : Nat)
    (hq_hi : q < 2 ^ 25) (hmantFin : mantissa.Finite)
    (hmantVal : numerical64 mantissa = (q : ℚ) * (2 : ℚ) ^ (-24 : Int))
    (hmantLo : numerical64 Portable.sqrt2 / 2 < numerical64 mantissa)
    (hmantHi : numerical64 mantissa ≤ numerical64 Portable.sqrt2) :
    let ratio := (mantissa.sub (Binary64.ofUInt64 1)).div
      (mantissa.add (Binary64.ofUInt64 1))
    let m : ℝ := (numerical64 mantissa : ℝ)
    (70710 / 100000 : ℝ) < m ∧ m < (141422 / 100000 : ℝ) ∧
      m = (q : ℝ) * (2 : ℝ) ^ (-24 : Int) ∧ ratio.Finite ∧
      (numerical64 ratio : ℝ) = roundNearestEven Format.binary64 ((m - 1) / (m + 1)) := by
  dsimp only
  let one := Binary64.ofUInt64 1
  let numerator := mantissa.sub one
  let denominator := mantissa.add one
  let ratio := numerator.div denominator
  let m : ℝ := (numerical64 mantissa : ℝ)
  have hm_lo_q : (70710 / 100000 : ℚ) < numerical64 mantissa :=
    lt_trans (sqrt2_value.symm ▸ lnQ.1.2.1.2.2) hmantLo
  have hm_hi_q : numerical64 mantissa < (141422 / 100000 : ℚ) :=
    lt_of_le_of_lt hmantHi (sqrt2_value.symm ▸ lnQ.1.2.2.1)
  have hm_lo : (70710 / 100000 : ℝ) < m := by
    have h := Rat.cast_lt (K := ℝ).mpr hm_lo_q
    rwa [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at h
  have hm_hi : m < (141422 / 100000 : ℝ) := by
    have h := Rat.cast_lt (K := ℝ).mpr hm_hi_q
    rwa [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at h
  have hm_dyad : m = (q : ℝ) * (2 : ℝ) ^ (-24 : Int) := by
    have hr := congrArg (fun x : ℚ => (x : ℝ)) hmantVal
    rwa [Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat] at hr
  have hnum_bound_q : |numerical64 mantissa - numerical64 one| ≤ 65536 := by
    rw [one64_value, abs_le]
    exact ⟨le_trans lnQ.1.2.2.2.1 (sub_le_sub_right hm_lo_q.le 1),
      le_trans (sub_le_sub_right hm_hi_q.le 1) lnQ.1.2.2.2.2⟩
  have hnumFin : numerator.Finite :=
    (binary64_sub_finite_error mantissa one hmantFin one64_finite hnum_bound_q).1
  have hnumVal : (numerical64 numerator : ℝ) = m - 1 := by
    have hr := binary64_sub_roundNearestEven mantissa one hmantFin one64_finite hnumFin
    rw [one64_value, Rat.cast_one] at hr
    have hdyad : m - 1 = (((q : Int) - 2 ^ 24 : Int) : ℝ) * (2 : ℝ) ^ (-24 : Int) :=
      hm_dyad.symm ▸ ln_dyadic_shift_sub q
    change (numerical64 numerator : ℝ) = roundNearestEven Format.binary64 (m - 1) at hr
    rw [hr, hdyad, roundNearestEven_dyadic_exact Format.binary64 ((q : Int) - 2 ^ 24) (-24)
      (by change ((q : Int) - 2 ^ 24).natAbs < 2 ^ 53; omega) (by decide), ← hdyad]
  have hden_bound_q : |numerical64 mantissa + numerical64 one| ≤ 65536 := by
    rw [one64_value, abs_le]
    exact ⟨le_trans lnQ.2.1.1.1 (add_le_add_left hm_lo_q.le 1),
      le_trans (add_le_add_left hm_hi_q.le 1) lnQ.2.1.1.2.1⟩
  have hdenFin : denominator.Finite :=
    (binary64_add_finite_error mantissa one hmantFin one64_finite hden_bound_q).1
  have hdenVal : (numerical64 denominator : ℝ) = m + 1 := by
    have hr := binary64_add_roundNearestEven mantissa one hmantFin one64_finite hdenFin
    rw [one64_value, Rat.cast_one] at hr
    have hdyad : m + 1 = (((q : Int) + 2 ^ 24 : Int) : ℝ) * (2 : ℝ) ^ (-24 : Int) :=
      hm_dyad.symm ▸ ln_dyadic_shift_add q
    change (numerical64 denominator : ℝ) = roundNearestEven Format.binary64 (m + 1) at hr
    rw [hr, hdyad, roundNearestEven_dyadic_exact Format.binary64 ((q : Int) + 2 ^ 24) (-24)
      (by change ((q : Int) + 2 ^ 24).natAbs < 2 ^ 53; omega) (by decide), ← hdyad]
  have hden_pos : (0 : ℝ) < m + 1 := add_pos (rlt (rat_div_pos_r 70710 100000) hm_lo) zero_lt_one
  have hden_ne_q : numerical64 denominator ≠ 0 := fun h0 =>
    hden_pos.ne (by rw [← hdenVal, h0, Rat.cast_zero])
  have hrat_bound_q : |numerical64 numerator / numerical64 denominator| ≤ 65536 :=
    (Rat.cast_le (K := ℝ)).mp (by
      rw [Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat, hnumVal, hdenVal]
      exact rle (lnMantissa_log_bound m hm_lo hm_hi).2.1 (rat_div_le_nat_r 1716 10000 65536 rfl))
  have hratFin : ratio.Finite :=
    (binary64_div_finite_error numerator denominator hnumFin hdenFin hden_ne_q hrat_bound_q).1
  have hratRound :
      (numerical64 ratio : ℝ) = roundNearestEven Format.binary64 ((m - 1) / (m + 1)) := by
    have hr := binary64_div_roundNearestEven numerator denominator hnumFin hdenFin hden_ne_q hratFin
    rwa [hnumVal, hdenVal] at hr
  exact ⟨hm_lo, hm_hi, hm_dyad, hratFin, hratRound⟩

private theorem lnMantissa_zero_case (ratio : Binary64)
    (hratFin : ratio.Finite) (hrat_zero : (numerical64 ratio : ℝ) = 0) :
    let ratioSq := ratio.mul ratio
    let polynomial := Binary64.hornerFrom ratioSq ⟨0⟩ Portable.lnCoefficients
    let lnMantissa := ((Binary64.ofUInt64 2).mul ratio).mul polynomial
    lnMantissa.Finite ∧ (numerical64 lnMantissa : ℝ) = 0 := by
  dsimp only
  let ratioSq := ratio.mul ratio
  let polynomial := Binary64.hornerFrom ratioSq ⟨0⟩ Portable.lnCoefficients
  let twiceRatio := (Binary64.ofUInt64 2).mul ratio
  let lnMantissa := twiceRatio.mul polynomial
  have h0_65536 : |(0 : ℚ)| ≤ 65536 := by rw [abs_zero]; exact Nat.cast_nonneg 65536
  have hrat_zero_q : numerical64 ratio = 0 :=
    (Rat.cast_inj (α := ℝ)).mp (by rw [hrat_zero, Rat.cast_zero])
  have hsqFin : ratioSq.Finite :=
    (binary64_mul_finite_error ratio ratio hratFin hratFin
      (by rw [hrat_zero_q, mul_zero]; exact h0_65536)).1
  have hsq_zero : (numerical64 ratioSq : ℝ) = 0 := by
    have hr := binary64_mul_roundNearestEven ratio ratio hratFin hratFin hsqFin
    rwa [hrat_zero_q, Rat.cast_zero, mul_zero, roundNearestEven_zero] at hr
  have hpoly := hornerFrom_error ratioSq 0 Portable.lnCoefficients lnExactCoeffs
    (3 / 100) (3 / 2) (1 + (2 : ℝ) ^ (-53 : Int)) 0 ((2 : ℝ) ^ (-53 : Int)) (-4) 1
    hsqFin lnC.1.1.1.1.2 lnC.1.1.1.2.1 (two_zpow_r_nonneg _)
    (by rw [hsq_zero, abs_zero]; exact rat_div_nn_r 3 100)
    (by rw [abs_zero]; exact rat_div_nn_r 3 100)
    (by rw [hsq_zero, sub_self, abs_zero])
    (by decide) (by decide) (by decide) (by decide)
    lnC.1.1.1.2.2 lnC.1.1.2.1.1 lnC.1.1.2.1.2 lnCoeffs_forall₂
  have htwiceFin : twiceRatio.Finite :=
    (binary64_mul_finite_error (Binary64.ofUInt64 2) ratio two64_finite hratFin
      (by rw [two64_value, hrat_zero_q, mul_zero]; exact h0_65536)).1
  have htwice_zero : (numerical64 twiceRatio : ℝ) = 0 := by
    have hr := binary64_mul_roundNearestEven (Binary64.ofUInt64 2) ratio two64_finite hratFin
      htwiceFin
    rwa [two64_value, hrat_zero_q, Rat.cast_zero, mul_zero, roundNearestEven_zero] at hr
  have htwice_zero_q : numerical64 twiceRatio = 0 :=
    (Rat.cast_inj (α := ℝ)).mp (by rw [htwice_zero, Rat.cast_zero])
  have hlnFin : lnMantissa.Finite :=
    (binary64_mul_finite_error twiceRatio polynomial htwiceFin hpoly.1
      (by rw [htwice_zero_q, zero_mul]; exact h0_65536)).1
  have hln_zero : (numerical64 lnMantissa : ℝ) = 0 := by
    have hr := binary64_mul_roundNearestEven twiceRatio polynomial htwiceFin hpoly.1 hlnFin
    rwa [htwice_zero_q, Rat.cast_zero, zero_mul, roundNearestEven_zero] at hr
  exact ⟨hlnFin, hln_zero⟩

private theorem lnMantissa_ratio_bounds (m r : ℝ) (q : Nat)
    (hq_ne : q ≠ 2 ^ 24) (hm_dyad : m = (q : ℝ) * (2 : ℝ) ^ (-24 : Int))
    (hm_pos : 0 < m + 1) (hm_hi : m < 141422 / 100000)
    (hu_abs : |(m - 1) / (m + 1)| ≤ 1716 / 10000)
    (hr_round : r = roundNearestEven Format.binary64 ((m - 1) / (m + 1))) :
    let u := (m - 1) / (m + 1)
    (2 : ℝ) ^ (-26 : Int) ≤ |u| ∧ |r - u| ≤ (2 : ℝ) ^ (-53 : Int) * |u| ∧
      |r| ≤ (1 + (2 : ℝ) ^ (-53 : Int)) * |u| ∧ |r| ≤ 1717 / 10000 ∧
      (2 : ℝ) ^ (-27 : Int) ≤ |r| := by
  dsimp only
  let u : ℝ := (m - 1) / (m + 1)
  have hm_diff_ge : (2 : ℝ) ^ (-24 : Int) ≤ |m - 1| := by
    have hdyad : m - 1 = (((q : Int) - 2 ^ 24 : Int) : ℝ) * (2 : ℝ) ^ (-24 : Int) :=
      hm_dyad.symm ▸ ln_dyadic_shift_sub q
    have habs_int : (1 : ℝ) ≤ |(((q : Int) - 2 ^ 24 : Int) : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, ← Nat.cast_one]
      exact Nat.cast_le.mpr (by omega : 1 ≤ ((q : Int) - 2 ^ 24).natAbs)
    rw [hdyad, abs_mul, abs_of_pos (two_zpow_r_pos (-24 : Int))]
    exact le_mul_of_one_le_left (two_zpow_r_nonneg _) habs_int
  have hu_lo : (2 : ℝ) ^ (-26 : Int) ≤ |u| := by
    dsimp only [u]
    rw [abs_div, abs_of_pos hm_pos, le_div_iff₀ hm_pos]
    have hm1_le4 : m + 1 ≤ 4 :=
      rle (add_le_add_left hm_hi.le 1)
        (lnC.1.2.1.2.1.symm ▸ add_le_add_left (rat_div_le_nat_r 141422 100000 3 rfl) 1)
    have h2 : (2 : ℝ) ^ (-26 : Int) * 4 = (2 : ℝ) ^ (-24 : Int) := by
      rw [lnC.1.2.1.2.2, two_zpow_mul_r (a := -26) (b := 2) (c := -24) rfl]
    exact rle (rle (rmul_l hm1_le4 (two_zpow_r_nonneg (-26 : Int))) h2.le) hm_diff_ge
  have hrat_err : |r - u| ≤ (2 : ℝ) ^ (-53 : Int) * |u| :=
    hr_round ▸ roundAt64_rel u (rle (two_zpow_le_r (by decide)) hu_lo)
  have hr_ub : |r| ≤ (1 + (2 : ℝ) ^ (-53 : Int)) * |u| := by
    rw [add_mul, one_mul, add_comm]
    exact rle radd_sub_tri (radd hrat_err le_rfl)
  have hr_lb : (1 - (2 : ℝ) ^ (-53 : Int)) * |u| ≤ |r| := by
    have htri : |u| ≤ |r - u| + |r| := abs_sub_comm u r ▸ radd_sub_tri
    rw [sub_mul, one_mul]
    exact sub_le_iff_le_add'.mpr (rle htri (radd hrat_err le_rfl))
  have hr_le_const : |r| ≤ 1717 / 10000 :=
    rle hr_ub (rle (rmul_l hu_abs (add_nonneg zero_le_one (two_zpow_r_nonneg (-53 : Int))))
      lnC.1.2.2.1.1)
  have hr_ge_pow : (2 : ℝ) ^ (-27 : Int) ≤ |r| := by
    have h1 := lnQ.2.1.1.2.2
    have h2 : (1 / 2 : ℝ) * (2 : ℝ) ^ (-26 : Int) ≤ (1 - (2 : ℝ) ^ (-53 : Int)) * |u| :=
      mul_le_mul h1 hu_lo (two_zpow_r_nonneg _) (rle (div_nonneg zero_le_one two_r_nn) h1)
    have h3 : (2 : ℝ) ^ (-27 : Int) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-26 : Int) := by
      rw [one_div, ← zpow_neg_one (2 : ℝ), two_zpow_mul_r (a := -1) (b := -26) (c := -27) rfl]
    exact rle (rle h3.le h2) hr_lb
  exact ⟨hu_lo, hrat_err, hr_ub, hr_le_const, hr_ge_pow⟩

private theorem lnMantissa_ratioSq_bounds (ratio : Binary64) (u : ℝ)
    (hratFin : ratio.Finite) (hu_abs : |u| ≤ 1716 / 10000)
    (hrat_err : |(numerical64 ratio : ℝ) - u| ≤ (2 : ℝ) ^ (-53 : Int) * |u|)
    (hr_ub : |(numerical64 ratio : ℝ)| ≤ (1 + (2 : ℝ) ^ (-53 : Int)) * |u|)
    (hr_le_const : |(numerical64 ratio : ℝ)| ≤ 1717 / 10000)
    (hr_ge_pow : (2 : ℝ) ^ (-27 : Int) ≤ |(numerical64 ratio : ℝ)|) :
    let ratioSq := ratio.mul ratio
    ratioSq.Finite ∧ |(numerical64 ratioSq : ℝ) - u ^ 2| ≤ (2 : ℝ) ^ (-51 : Int) * (3 / 100) ∧
      |(numerical64 ratioSq : ℝ)| ≤ 3 / 100 := by
  dsimp only
  let ratioSq := ratio.mul ratio
  let r : ℝ := (numerical64 ratio : ℝ)
  have hu2_tight : u ^ 2 ≤ (1716 / 10000 : ℝ) ^ 2 :=
    sq_abs u ▸ rpow_le (abs_nonneg u) hu_abs 2
  have hu_sq_le : u ^ 2 ≤ 3 / 100 := rle hu2_tight lnC.1.1.1.1.1
  have hsq_bound_q : |numerical64 ratio * numerical64 ratio| ≤ 65536 :=
    (Rat.cast_le (K := ℝ)).mp (by
      rw [Rat.cast_abs, Rat.cast_mul, Rat.cast_ofNat, abs_mul]
      have h1 : |r| ≤ 1 := rle hr_le_const (rat_div_lt_one_r 1717 10000 rfl).le
      exact rle (mul_le_mul h1 h1 (abs_nonneg r) zero_le_one)
        (by rw [mul_one, ← Nat.cast_one]; exact Nat.cast_le.mpr (by decide)))
  have hsqFin : ratioSq.Finite :=
    (binary64_mul_finite_error ratio ratio hratFin hratFin hsq_bound_q).1
  have hsqRound : (numerical64 ratioSq : ℝ) = roundNearestEven Format.binary64 (r ^ 2) := by
    have hr := binary64_mul_roundNearestEven ratio ratio hratFin hratFin hsqFin
    rwa [sq]
  have hr2_ge_min : (2 : ℝ) ^ (-1022 : Int) ≤ |r ^ 2| := by
    rw [abs_pow]
    refine rle ?_ (rpow_le (two_zpow_r_nonneg _) hr_ge_pow 2)
    rw [← zpow_natCast ((2 : ℝ) ^ (-27 : Int)) 2, ← zpow_mul]
    exact two_zpow_le_r (by decide)
  have hsq_round_err : |(numerical64 ratioSq : ℝ) - r ^ 2| ≤ (2 : ℝ) ^ (-53 : Int) * r ^ 2 := by
    rw [hsqRound]
    have h := roundAt64_rel (r ^ 2) hr2_ge_min
    rwa [abs_of_nonneg (sq_nonneg r)] at h
  have hr2_diff :
      |r ^ 2 - u ^ 2| ≤ (2 + (2 : ℝ) ^ (-53 : Int)) * (2 : ℝ) ^ (-53 : Int) * u ^ 2 := by
    have hsum : |r + u| ≤ (2 + (2 : ℝ) ^ (-53 : Int)) * |u| := by
      rw [show (2 + (2 : ℝ) ^ (-53 : Int)) * |u| = (1 + (2 : ℝ) ^ (-53 : Int)) * |u| + |u| by
        rw [add_mul, add_mul, one_mul, add_right_comm, ← two_mul]]
      exact rle (rtri r u) (radd hr_ub le_rfl)
    rw [show r ^ 2 - u ^ 2 = (r - u) * (r + u) by rw [sq_sub_sq, mul_comm], abs_mul]
    have hmul := mul_le_mul hrat_err hsum (abs_nonneg _)
      (mul_nonneg (two_zpow_r_nonneg _) (abs_nonneg u))
    have hrearr :
        ((2 : ℝ) ^ (-53 : Int) * |u|) * ((2 + (2 : ℝ) ^ (-53 : Int)) * |u|) =
          (2 + (2 : ℝ) ^ (-53 : Int)) * (2 : ℝ) ^ (-53 : Int) * u ^ 2 := by
      rw [mul_mul_mul_comm, ← sq, sq_abs, mul_comm ((2 : ℝ) ^ (-53 : Int))]
    exact hrearr ▸ hmul
  have hr2_ub : r ^ 2 ≤ (1 + (2 : ℝ) ^ (-53 : Int)) ^ 2 * u ^ 2 := by
    have h1 := rpow_le (abs_nonneg r) hr_ub 2
    rwa [sq_abs, mul_pow, sq_abs] at h1
  have hsq_err : |(numerical64 ratioSq : ℝ) - u ^ 2| ≤ (2 : ℝ) ^ (-51 : Int) * u ^ 2 := by
    have hcomb := rmul_r lnC.1.2.2.1.2 (sq_nonneg u)
    rw [add_mul, mul_assoc] at hcomb
    exact rle rsub_tri (rle (radd (rle hsq_round_err (rmul_l hr2_ub (two_zpow_r_nonneg _)))
      hr2_diff) hcomb)
  have hsq_err_const :
      |(numerical64 ratioSq : ℝ) - u ^ 2| ≤ (2 : ℝ) ^ (-51 : Int) * (3 / 100) :=
    rle hsq_err (rmul_l hu_sq_le (two_zpow_r_nonneg _))
  have hsq_abs : |(numerical64 ratioSq : ℝ)| ≤ 3 / 100 := by
    have ht : |(numerical64 ratioSq : ℝ)| ≤ |(numerical64 ratioSq : ℝ) - u ^ 2| + |u ^ 2| :=
      radd_sub_tri
    rw [abs_of_nonneg (sq_nonneg u)] at ht
    exact rle ht (rle (radd hsq_err_const hu2_tight) lnC.1.2.2.2.1)
  exact ⟨hsqFin, hsq_err_const, hsq_abs⟩

private theorem lnMantissa_poly_bounds (ratioSq : Binary64) (u : ℝ)
    (hsqFin : ratioSq.Finite) (hu_sq_le : u ^ 2 ≤ 3 / 100)
    (hsq_abs : |(numerical64 ratioSq : ℝ)| ≤ 3 / 100)
    (hsq_err_const : |(numerical64 ratioSq : ℝ) - u ^ 2| ≤ (2 : ℝ) ^ (-51 : Int) * (3 / 100)) :
    let polynomial := Binary64.hornerFrom ratioSq ⟨0⟩ Portable.lnCoefficients
    polynomial.Finite ∧ |(numerical64 polynomial : ℝ)| ≤ 3 / 2 ∧
      |(numerical64 polynomial : ℝ) - evalHorner (u ^ 2) 0 lnExactCoeffs| ≤
        (2 : ℝ) ^ (-51 : Int) ∧
      (1 / 2 : ℝ) ≤ |(numerical64 polynomial : ℝ)| := by
  dsimp only
  let polynomial := Binary64.hornerFrom ratioSq ⟨0⟩ Portable.lnCoefficients
  have hpoly := hornerFrom_error ratioSq (u ^ 2) Portable.lnCoefficients lnExactCoeffs
    (3 / 100) (3 / 2) (1 + (2 : ℝ) ^ (-53 : Int))
    ((2 : ℝ) ^ (-51 : Int) * (3 / 100)) ((2 : ℝ) ^ (-53 : Int)) (-4) 1
    hsqFin lnC.1.1.1.1.2 lnC.1.1.1.2.1 (two_zpow_r_nonneg _)
    hsq_abs (by rw [abs_of_nonneg (sq_nonneg u)]; exact hu_sq_le) hsq_err_const
    (by decide) (by decide) (by decide) (by decide)
    lnC.1.1.1.2.2 lnC.1.1.2.1.1 lnC.1.1.2.1.2 lnCoeffs_forall₂
  have hpoly_err : |(numerical64 polynomial : ℝ) - evalHorner (u ^ 2) 0 lnExactCoeffs| ≤
      (2 : ℝ) ^ (-51 : Int) := rle hpoly.2.2 lnC.1.2.2.2.2
  have hpoly_lb : (1 / 2 : ℝ) ≤ |(numerical64 polynomial : ℝ)| := by
    have h2 : evalHorner (u ^ 2) 0 lnExactCoeffs - (numerical64 polynomial : ℝ) ≤ 1 / 2 :=
      rle (abs_sub_le_iff.mp hpoly_err).2 lnQ.2.1.2.1
    have h3 : (1 / 2 : ℝ) ≤ (numerical64 polynomial : ℝ) := by
      rw [← add_le_add_iff_right (1 / 2 : ℝ), add_halves]
      exact rle (evalHorner_lnExact_ge_one u) (sub_le_iff_le_add'.mp h2)
    exact rle h3 (le_abs_self _)
  exact ⟨hpoly.1, hpoly.2.1, hpoly_err, hpoly_lb⟩

private theorem lnMantissa_twice_bounds (ratio : Binary64) (u : ℝ)
    (hratFin : ratio.Finite) (hu_lo : (2 : ℝ) ^ (-26 : Int) ≤ |u|)
    (hrat_err : |(numerical64 ratio : ℝ) - u| ≤ (2 : ℝ) ^ (-53 : Int) * |u|)
    (hr_ub : |(numerical64 ratio : ℝ)| ≤ (1 + (2 : ℝ) ^ (-53 : Int)) * |u|)
    (hr_le_const : |(numerical64 ratio : ℝ)| ≤ 1717 / 10000)
    (hr_ge_pow : (2 : ℝ) ^ (-27 : Int) ≤ |(numerical64 ratio : ℝ)|) :
    let twiceRatio := (Binary64.ofUInt64 2).mul ratio
    twiceRatio.Finite ∧
      |(numerical64 twiceRatio : ℝ) - 2 * u| ≤ 3 * (2 : ℝ) ^ (-53 : Int) * (2 * |u|) ∧
      |(numerical64 twiceRatio : ℝ)| ≤ (1 + 3 * (2 : ℝ) ^ (-53 : Int)) * (2 * |u|) ∧
      (2 : ℝ) ^ (-26 : Int) ≤ |(numerical64 twiceRatio : ℝ)| := by
  dsimp only
  let two := Binary64.ofUInt64 2
  let twiceRatio := two.mul ratio
  let r : ℝ := (numerical64 ratio : ℝ)
  have htwice_bound_q : |numerical64 two * numerical64 ratio| ≤ 65536 :=
    (Rat.cast_le (K := ℝ)).mp (by
      rw [two64_value, Rat.cast_abs, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_ofNat, abs_mul,
        abs_of_pos two_r_pos]
      exact rle (rmul_l (rle hr_le_const (rat_div_lt_one_r 1717 10000 rfl).le) two_r_nn)
        (by rw [mul_one, ← Nat.cast_ofNat (n := 2)]; exact Nat.cast_le.mpr (by decide)))
  have htwiceFin : twiceRatio.Finite :=
    (binary64_mul_finite_error two ratio two64_finite hratFin htwice_bound_q).1
  have htwiceRound : (numerical64 twiceRatio : ℝ) = roundNearestEven Format.binary64 (2 * r) := by
    have hr := binary64_mul_roundNearestEven two ratio two64_finite hratFin htwiceFin
    rwa [two64_value, Rat.cast_ofNat] at hr
  have h2r_ge_min : (2 : ℝ) ^ (-1022 : Int) ≤ |2 * r| := by
    rw [abs_mul, abs_of_pos two_r_pos]
    exact rle (rle (two_zpow_le_r (by decide)) hr_ge_pow)
      (le_mul_of_one_le_left (abs_nonneg r) two_r_one_le)
  have htwice_round_err :
      |(numerical64 twiceRatio : ℝ) - 2 * r| ≤ (2 : ℝ) ^ (-53 : Int) * |2 * r| :=
    htwiceRound ▸ roundAt64_rel (2 * r) h2r_ge_min
  have htwice_err :
      |(numerical64 twiceRatio : ℝ) - 2 * u| ≤ 3 * (2 : ℝ) ^ (-53 : Int) * (2 * |u|) := by
    have h1 : |2 * r - 2 * u| ≤ (2 : ℝ) ^ (-53 : Int) * (2 * |u|) := by
      rw [← mul_sub, abs_mul, abs_of_pos two_r_pos, mul_left_comm]
      exact rmul_l hrat_err two_r_nn
    have h2 : |2 * r| ≤ (1 + (2 : ℝ) ^ (-53 : Int)) * (2 * |u|) := by
      rw [abs_mul, abs_of_pos two_r_pos, mul_left_comm]
      exact rmul_l hr_ub two_r_nn
    have h4 := lnQ.2.1.2.2.1
    have h5 := rmul_r h4 (mul_nonneg two_r_nn (abs_nonneg u))
    rw [add_mul, mul_assoc] at h5
    exact rle rsub_tri (rle (radd (rle htwice_round_err (rmul_l h2 (two_zpow_r_nonneg _))) h1) h5)
  have htwice_ub :
      |(numerical64 twiceRatio : ℝ)| ≤ (1 + 3 * (2 : ℝ) ^ (-53 : Int)) * (2 * |u|) := by
    have htri : |(numerical64 twiceRatio : ℝ)| ≤ |(numerical64 twiceRatio : ℝ) - 2 * u| + 2 * |u| :=
      by have h := radd_sub_tri (a := (numerical64 twiceRatio : ℝ)) (b := 2 * u)
         rwa [abs_mul, abs_of_pos two_r_pos] at h
    rw [add_mul, one_mul, add_comm]
    exact rle htri (radd htwice_err le_rfl)
  have htwice_lo : (2 : ℝ) ^ (-26 : Int) ≤ |(numerical64 twiceRatio : ℝ)| := by
    have htri : 2 * |u| ≤ |(numerical64 twiceRatio : ℝ) - 2 * u| + |(numerical64 twiceRatio : ℝ)| :=
      by have h := radd_sub_tri (a := 2 * u) (b := (numerical64 twiceRatio : ℝ))
         rwa [abs_sub_comm, abs_mul, abs_of_pos two_r_pos] at h
    have htwice_lb :
        (1 - 3 * (2 : ℝ) ^ (-53 : Int)) * (2 * |u|) ≤ |(numerical64 twiceRatio : ℝ)| := by
      rw [sub_mul, one_mul]
      exact sub_le_iff_le_add'.mpr (rle htri (radd htwice_err le_rfl))
    have h2 := mul_le_mul lnC.2.1.1.1.1 (rmul_l hu_lo two_r_nn)
      (mul_nonneg two_r_nn (two_zpow_r_nonneg _))
      (rle (div_nonneg zero_le_one two_r_nn) lnC.2.1.1.1.1)
    have h3 : (2 : ℝ) ^ (-26 : Int) = (1 / 2 : ℝ) * (2 * (2 : ℝ) ^ (-26 : Int)) := by
      rw [← mul_assoc, one_div_mul_cancel two_r_ne, one_mul]
    exact rle (rle h3.le h2) htwice_lb
  exact ⟨htwiceFin, htwice_err, htwice_ub, htwice_lo⟩

private theorem lnMantissa_prod_bounds (twiceRatio polynomial : Binary64) (m u : ℝ)
    (htwiceFin : twiceRatio.Finite) (hpolyFin : polynomial.Finite)
    (hu_abs : |u| ≤ 1716 / 10000) (hm_eq_div : (1 + u) / (1 - u) = m)
    (htwice_err : |(numerical64 twiceRatio : ℝ) - 2 * u| ≤ 3 * (2 : ℝ) ^ (-53 : Int) * (2 * |u|))
    (htwice_ub : |(numerical64 twiceRatio : ℝ)| ≤ (1 + 3 * (2 : ℝ) ^ (-53 : Int)) * (2 * |u|))
    (htwice_lo : (2 : ℝ) ^ (-26 : Int) ≤ |(numerical64 twiceRatio : ℝ)|)
    (hpoly_abs : |(numerical64 polynomial : ℝ)| ≤ 3 / 2)
    (hpoly_err :
      |(numerical64 polynomial : ℝ) - evalHorner (u ^ 2) 0 lnExactCoeffs| ≤ (2 : ℝ) ^ (-51 : Int))
    (hpoly_lb : (1 / 2 : ℝ) ≤ |(numerical64 polynomial : ℝ)|) :
    let lnMantissa := twiceRatio.mul polynomial
    lnMantissa.Finite ∧
      |(numerical64 lnMantissa : ℝ) - Real.log m| ≤
        (7 / 10000000000000 : ℝ) * |Real.log m| := by
  dsimp only
  let lnMantissa := twiceRatio.mul polynomial
  have h2u_nn : 0 ≤ 2 * |u| := mul_nonneg two_r_nn (abs_nonneg u)
  have hu_lt1 : |u| < 1 := lt_of_le_of_lt hu_abs (rat_div_lt_one_r 1716 10000 rfl)
  have hu_sq_le : u ^ 2 ≤ 3 / 100 := rle (sq_abs u ▸ rpow_le (abs_nonneg u) hu_abs 2) lnC.1.1.1.1.1
  have h13_nn : (0 : ℝ) ≤ 1 + 3 * (2 : ℝ) ^ (-53 : Int) :=
    add_nonneg zero_le_one (mul_nonneg (ofNat_nn_r 3) (two_zpow_r_nonneg _))
  have hln_bound_q : |numerical64 twiceRatio * numerical64 polynomial| ≤ 65536 :=
    (Rat.cast_le (K := ℝ)).mp (by
      rw [Rat.cast_abs, Rat.cast_mul, Rat.cast_ofNat, abs_mul]
      have ht1 : |(numerical64 twiceRatio : ℝ)| ≤ 1 :=
        rle htwice_ub (rle (rmul_l (rmul_l hu_abs two_r_nn) h13_nn) lnC.2.1.1.1.2)
      have hmul := mul_le_mul ht1 hpoly_abs (abs_nonneg _) zero_le_one
      rw [one_mul] at hmul
      exact rle hmul (rat_div_le_nat_r 3 2 65536 rfl))
  have hlnFin : lnMantissa.Finite :=
    (binary64_mul_finite_error twiceRatio polynomial htwiceFin hpolyFin hln_bound_q).1
  have hlnRound := binary64_mul_roundNearestEven twiceRatio polynomial htwiceFin hpolyFin hlnFin
  have htp_ge_min : (2 : ℝ) ^ (-1022 : Int) ≤
      |(numerical64 twiceRatio : ℝ) * (numerical64 polynomial : ℝ)| := by
    rw [abs_mul]
    refine rle ?_ (mul_le_mul htwice_lo hpoly_lb (div_nonneg zero_le_one two_r_nn) (abs_nonneg _))
    rw [one_div, ← zpow_neg_one (2 : ℝ), two_zpow_mul_r (a := -26) (b := -1) (c := -27) rfl]
    exact two_zpow_le_r (by decide)
  have hln_round_err :
      |(numerical64 lnMantissa : ℝ) -
        (numerical64 twiceRatio : ℝ) * (numerical64 polynomial : ℝ)| ≤
      2 * (2 : ℝ) ^ (-53 : Int) * (2 * |u|) := by
    have h1 :=
      roundAt64_rel ((numerical64 twiceRatio : ℝ) * (numerical64 polynomial : ℝ)) htp_ge_min
    rw [← hlnRound, abs_mul] at h1
    have h2 := mul_le_mul htwice_ub hpoly_abs (abs_nonneg _) (mul_nonneg h13_nn h2u_nn)
    have hm := rmul_r lnC.2.1.1.2.1 h2u_nn
    rw [mul_assoc ((2 : ℝ) ^ (-53 : Int)),
      mul_right_comm (1 + 3 * (2 : ℝ) ^ (-53 : Int)) (3 / 2)] at hm
    exact rle h1 (rle (rmul_l h2 (two_zpow_r_nonneg _)) hm)
  have hln_alg_err :
      |(numerical64 twiceRatio : ℝ) * (numerical64 polynomial : ℝ) -
        2 * u * evalHorner (u ^ 2) 0 lnExactCoeffs| ≤
      9 * (2 : ℝ) ^ (-53 : Int) * (2 * |u|) := by
    have hsplit :
        (numerical64 twiceRatio : ℝ) * (numerical64 polynomial : ℝ) -
          2 * u * evalHorner (u ^ 2) 0 lnExactCoeffs =
        ((numerical64 twiceRatio : ℝ) - 2 * u) * (numerical64 polynomial : ℝ) +
          (2 * u) * ((numerical64 polynomial : ℝ) - evalHorner (u ^ 2) 0 lnExactCoeffs) := by
      rw [sub_mul, mul_sub, sub_add_sub_cancel]
    have htri := rtri
      (((numerical64 twiceRatio : ℝ) - 2 * u) * (numerical64 polynomial : ℝ))
      ((2 * u) * ((numerical64 polynomial : ℝ) - evalHorner (u ^ 2) 0 lnExactCoeffs))
    rw [← hsplit, abs_mul, abs_mul, abs_mul, abs_of_pos two_r_pos] at htri
    have ht1 := mul_le_mul htwice_err hpoly_abs (abs_nonneg _)
      (mul_nonneg (mul_nonneg (ofNat_nn_r 3) (two_zpow_r_nonneg _)) h2u_nn)
    have ht2 := rmul_l hpoly_err h2u_nn
    have hm := rmul_r lnC.2.1.1.2.2 h2u_nn
    rw [add_mul, mul_right_comm (3 * (2 : ℝ) ^ (-53 : Int)), mul_comm ((2 : ℝ) ^ (-51 : Int))] at hm
    exact rle (rle htri (radd ht1 ht2)) hm
  have hseries := atanh_series_bounds u hu_lt1 8
  rw [hm_eq_div, ← evalHorner_lnExact u] at hseries
  have htrunc :
      |Real.log m - 2 * u * evalHorner (u ^ 2) 0 lnExactCoeffs| ≤
        ((3 / 100 : ℝ) ^ 8 / (97 / 100)) * (2 * |u|) := by
    refine rle hseries.2 ?_
    have hpow17 : 2 * |u| ^ (2 * 8 + 1) / (1 - u ^ 2) =
        ((u ^ 2) ^ 8 / (1 - u ^ 2)) * (2 * |u|) := by
      rw [show |u| ^ (2 * 8 + 1) = (u ^ 2) ^ 8 * |u| by rw [pow_succ, pow_mul, sq_abs],
        div_mul_eq_mul_div, mul_left_comm ((u ^ 2) ^ 8) 2 |u|]
    rw [hpow17]
    have hden1 : (97 / 100 : ℝ) ≤ 1 - u ^ 2 := lnC.1.2.1.1.1.symm ▸ sub_le_sub_left hu_sq_le 1
    exact rmul_r (rle (div_le_div_of_nonneg_right (rpow_le (sq_nonneg u) hu_sq_le 8)
        (lt_of_lt_of_le (rat_div_pos_r 97 100) hden1).le)
      (div_le_div_of_nonneg_left (pow_nonneg (rat_div_nn_r 3 100) 8)
        (rat_div_pos_r 97 100) hden1)) h2u_nn
  have htotal :
      |(numerical64 lnMantissa : ℝ) - Real.log m| ≤
        (7 / 10000000000000 : ℝ) * (2 * |u|) := by
    have ht1 : |(numerical64 lnMantissa : ℝ) - Real.log m| ≤
        |(numerical64 lnMantissa : ℝ) - 2 * u * evalHorner (u ^ 2) 0 lnExactCoeffs| +
          |Real.log m - 2 * u * evalHorner (u ^ 2) 0 lnExactCoeffs| := by
      have h := rsub_tri (a := (numerical64 lnMantissa : ℝ))
        (b := 2 * u * evalHorner (u ^ 2) 0 lnExactCoeffs) (c := Real.log m)
      rwa [abs_sub_comm (2 * u * evalHorner (u ^ 2) 0 lnExactCoeffs)] at h
    have hm := rmul_r lnC.2.1.2.1.1 h2u_nn
    rw [add_mul, add_mul] at hm
    exact rle (rle ht1 (radd (rle rsub_tri (radd hln_round_err hln_alg_err)) htrunc)) hm
  exact ⟨hlnFin, rle htotal (rmul_l hseries.1 (rat_div_nn_r 7 10000000000000))⟩

private theorem lnMantissa_rel_error (mantissa : Binary64) (q : Nat)
    (_hq_lo : 2 ^ 23 ≤ q) (hq_hi : q < 2 ^ 25)
    (hmantFin : mantissa.Finite)
    (hmantVal : numerical64 mantissa = (q : ℚ) * (2 : ℚ) ^ (-24 : Int))
    (hmantLo : numerical64 Portable.sqrt2 / 2 < numerical64 mantissa)
    (hmantHi : numerical64 mantissa ≤ numerical64 Portable.sqrt2) :
    let ratio := (mantissa.sub (Binary64.ofUInt64 1)).div
      (mantissa.add (Binary64.ofUInt64 1))
    let ratioSq := ratio.mul ratio
    let polynomial := Binary64.hornerFrom ratioSq ⟨0⟩ Portable.lnCoefficients
    let lnMantissa := ((Binary64.ofUInt64 2).mul ratio).mul polynomial
    lnMantissa.Finite ∧
      |Real.log (numerical64 mantissa : ℝ)| ≤ 355 / 1000 ∧
      |(numerical64 lnMantissa : ℝ) - Real.log (numerical64 mantissa : ℝ)| ≤
        (7 / 10000000000000 : ℝ) * |Real.log (numerical64 mantissa : ℝ)| := by
  dsimp only
  obtain ⟨hm_lo, hm_hi, hm_dyad, hratFin, hratRound⟩ :=
    lnMantissa_ratio_setup mantissa q hq_hi hmantFin hmantVal hmantLo hmantHi
  obtain ⟨hden_pos, hu_abs, hm_eq_div, hlogm_abs⟩ :=
    lnMantissa_log_bound (numerical64 mantissa : ℝ) hm_lo hm_hi
  let m : ℝ := (numerical64 mantissa : ℝ)
  let u : ℝ := (m - 1) / (m + 1)
  let ratio := (mantissa.sub (Binary64.ofUInt64 1)).div (mantissa.add (Binary64.ofUInt64 1))
  by_cases hq_one : q = 2 ^ 24
  · have hm_one : (numerical64 mantissa : ℝ) = 1 := by
      rw [hm_dyad, hq_one, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) 24,
        two_zpow_mul_r (show ((24 : Nat) : Int) + -24 = 0 by decide), zpow_zero]
    have hrat_zero : (numerical64 ratio : ℝ) = 0 := by
      rw [hratRound, hm_one, sub_self, zero_div, roundNearestEven_zero]
    have hz := lnMantissa_zero_case ratio hratFin hrat_zero
    refine ⟨hz.1, hlogm_abs, ?_⟩
    rw [hz.2, hm_one, Real.log_one, sub_self, abs_zero, mul_zero]
  · obtain ⟨hu_lo, hrat_err, hr_ub, hr_le_const, hr_ge_pow⟩ :=
      lnMantissa_ratio_bounds m (numerical64 ratio : ℝ) q hq_one hm_dyad hden_pos hm_hi
        hu_abs hratRound
    obtain ⟨hsqFin, hsq_err_const, hsq_abs⟩ :=
      lnMantissa_ratioSq_bounds ratio u hratFin hu_abs hrat_err hr_ub hr_le_const hr_ge_pow
    have hu_sq_le : u ^ 2 ≤ 3 / 100 :=
      rle (sq_abs u ▸ rpow_le (abs_nonneg u) hu_abs 2) lnC.1.1.1.1.1
    obtain ⟨hpolyFin, hpoly_abs, hpoly_err, hpoly_lb⟩ :=
      lnMantissa_poly_bounds (ratio.mul ratio) u hsqFin hu_sq_le hsq_abs hsq_err_const
    obtain ⟨htwiceFin, htwice_err, htwice_ub, htwice_lo⟩ :=
      lnMantissa_twice_bounds ratio u hratFin hu_lo hrat_err hr_ub hr_le_const hr_ge_pow
    have hprod := lnMantissa_prod_bounds ((Binary64.ofUInt64 2).mul ratio)
      (Binary64.hornerFrom (ratio.mul ratio) ⟨0⟩ Portable.lnCoefficients) m u
      htwiceFin hpolyFin hu_abs hm_eq_div htwice_err htwice_ub htwice_lo
      hpoly_abs hpoly_err hpoly_lb
    exact ⟨hprod.1, hlogm_abs, hprod.2⟩

private theorem mul_ln2Hi_exact (exponent : Binary64) (k : Int)
    (hexpFin : exponent.Finite) (hk : k.natAbs ≤ 149) (hexpVal : numerical64 exponent = (k : ℚ)) :
    (exponent.mul Portable.ln2Hi).Finite ∧
      (numerical64 (exponent.mul Portable.ln2Hi) : ℝ) =
        (k : ℝ) * (numerical64 Portable.ln2Hi : ℝ) := by
  have hHiFin : Portable.ln2Hi.Finite := reduction_constants.2.1
  have hbound : |numerical64 exponent * numerical64 Portable.ln2Hi| ≤ 65536 := by
    rw [hexpVal, ln2Hi_value, abs_mul]
    have h1 : |(k : ℚ)| ≤ 149 := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact Nat.cast_le.mpr hk
    have h2 : |(2977044471 / 4294967296 : ℚ)| ≤ 1 :=
      (abs_of_nonneg lnQ.2.1.2.2.2).symm ▸
        lnQ.2.2.1.1
    exact le_trans (mul_le_mul h1 h2 (abs_nonneg _) lnQ.2.2.1.2.1)
      lnQ.2.2.1.2.2
  have hmulFin : (exponent.mul Portable.ln2Hi).Finite :=
    (binary64_mul_finite_error exponent Portable.ln2Hi hexpFin hHiFin hbound).1
  refine ⟨hmulFin, ?_⟩
  have hround := binary64_mul_roundNearestEven exponent Portable.ln2Hi hexpFin hHiFin hmulFin
  rw [hexpVal, ln2Hi_value] at hround
  have hdyad : ((k : ℚ) : ℝ) * ((2977044471 / 4294967296 : ℚ) : ℝ) =
      (((k * 2977044471 : Int) : ℝ)) * (2 : ℝ) ^ (-32 : Int) := by
    rw [Rat.cast_intCast, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat, Int.cast_mul,
      Int.cast_ofNat, mul_div_assoc', div_eq_mul_inv, lnC.2.2.2.2.1]
  have hmant : (k * 2977044471 : Int).natAbs < 2 ^ Format.binary64.mantissaBits := by
    rw [Int.natAbs_mul]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hk) (by decide)
  rw [hdyad, roundNearestEven_dyadic_exact Format.binary64 (k * 2977044471) (-32) hmant
    (by decide), ← hdyad, ← ln2Hi_value, Rat.cast_intCast] at hround
  exact hround

private theorem ln_recombine_zero (exponent lnMantissa : Binary64) (logM : ℝ)
    (hexpFin : exponent.Finite) (hlnFin : lnMantissa.Finite)
    (hexp0 : numerical64 exponent = 0)
    (hlnAbs : |(numerical64 lnMantissa : ℝ)| ≤ 36 / 100)
    (hlnErr : |(numerical64 lnMantissa : ℝ) - logM| ≤ (7 / 10000000000000 : ℝ) * |logM|) :
    let high := exponent.mul Portable.ln2Hi
    let low := exponent.mul Portable.ln2Lo
    let tailValue := low.add lnMantissa
    let result := high.add tailValue
    result.Finite ∧
      |(numerical64 result : ℝ) - ((0 : Int) * Real.log 2 + logM)| ≤
        (2 : ℝ) ^ (-40 : Int) * |(0 : Int) * Real.log 2 + logM| := by
  dsimp only
  let high := exponent.mul Portable.ln2Hi
  let low := exponent.mul Portable.ln2Lo
  let tailValue := low.add lnMantissa
  let result := high.add tailValue
  have hHiFin : Portable.ln2Hi.Finite := reduction_constants.2.1
  have hLoFin : Portable.ln2Lo.Finite := reduction_constants.2.2.1
  have h0_65536 : |(0 : ℚ)| ≤ 65536 := by rw [abs_zero]; exact Nat.cast_nonneg 65536
  have hhighFin : high.Finite :=
    (binary64_mul_finite_error exponent Portable.ln2Hi hexpFin hHiFin
      (by rw [hexp0, zero_mul]; exact h0_65536)).1
  have hhighVal_q : numerical64 high = 0 :=
    (Rat.cast_inj (α := ℝ)).mp (by
      have hr := binary64_mul_roundNearestEven exponent Portable.ln2Hi hexpFin hHiFin hhighFin
      rwa [hexp0, Rat.cast_zero, zero_mul, roundNearestEven_zero, ← Rat.cast_zero (α := ℝ)] at hr)
  have hlowFin : low.Finite :=
    (binary64_mul_finite_error exponent Portable.ln2Lo hexpFin hLoFin
      (by rw [hexp0, zero_mul]; exact h0_65536)).1
  have hlowVal_q : numerical64 low = 0 :=
    (Rat.cast_inj (α := ℝ)).mp (by
      have hr := binary64_mul_roundNearestEven exponent Portable.ln2Lo hexpFin hLoFin hlowFin
      rwa [hexp0, Rat.cast_zero, zero_mul, roundNearestEven_zero, ← Rat.cast_zero (α := ℝ)] at hr)
  have hln_65536 : |numerical64 lnMantissa| ≤ 65536 :=
    (Rat.cast_le (K := ℝ)).mp (by
      rw [Rat.cast_abs, Rat.cast_ofNat]; exact rle hlnAbs (rat_div_le_nat_r 36 100 65536 rfl))
  have htailFin : tailValue.Finite :=
    (binary64_add_finite_error low lnMantissa hlowFin hlnFin
      (by rwa [hlowVal_q, zero_add])).1
  have htailVal_q : numerical64 tailValue = numerical64 lnMantissa :=
    (Rat.cast_inj (α := ℝ)).mp (by
      have hr := binary64_add_roundNearestEven low lnMantissa hlowFin hlnFin htailFin
      rwa [hlowVal_q, Rat.cast_zero, zero_add, roundNearestEven_exact64 lnMantissa hlnFin] at hr)
  have hresFin : result.Finite :=
    (binary64_add_finite_error high tailValue hhighFin htailFin
      (by rwa [hhighVal_q, zero_add, htailVal_q])).1
  have hresVal : (numerical64 result : ℝ) = (numerical64 lnMantissa : ℝ) := by
    have hr := binary64_add_roundNearestEven high tailValue hhighFin htailFin hresFin
    rwa [hhighVal_q, htailVal_q, Rat.cast_zero, zero_add,
      roundNearestEven_exact64 lnMantissa hlnFin] at hr
  refine ⟨hresFin, ?_⟩
  rw [hresVal, Int.cast_zero, zero_mul, zero_add]
  exact rle hlnErr (rmul_r lnC.2.1.2.1.2 (abs_nonneg logM))

private theorem ln_recombine_decomp (res hi tail lo mant k l2hi l2lo log2 logM : ℝ)
    (hhi : hi = k * l2hi) :
    res - (k * log2 + logM) =
      (res - (hi + tail)) + (tail - (lo + mant)) + (lo - k * l2lo) +
        (k * (l2hi + l2lo - log2)) + (mant - logM) := by
  have h1 : (res - (hi + tail)) + (tail - (lo + mant)) = res - hi - (lo + mant) := by
    rw [sub_add_eq_sub_sub, sub_add_sub_cancel]
  have h2 : res - hi - (lo + mant) + (lo - k * l2lo) = res - hi - k * l2lo - mant := by
    rw [sub_add_eq_sub_sub (res - hi) lo mant, sub_right_comm _ lo mant, sub_add_sub_cancel,
      sub_right_comm _ mant]
  have h3 : res - hi - k * l2lo - mant + k * (l2hi + l2lo - log2) =
      res - k * log2 - mant := by
    rw [hhi, mul_sub, mul_add, ← sub_add_eq_sub_sub res (k * l2hi) (k * l2lo),
      sub_add_eq_add_sub (res - _) mant, sub_add_sub_cancel]
  rw [h1, h2, h3, sub_add_sub_cancel, sub_add_eq_sub_sub]

private theorem ln_recombine_nonzero (exponent lnMantissa : Binary64) (k : Int) (logM : ℝ)
    (hexpFin : exponent.Finite) (hlnFin : lnMantissa.Finite)
    (hk0 : k ≠ 0) (hkAbs : k.natAbs ≤ 149)
    (hexpVal : numerical64 exponent = (k : ℚ))
    (hlogM_abs : |logM| ≤ 355 / 1000)
    (hlnAbs : |(numerical64 lnMantissa : ℝ)| ≤ 36 / 100)
    (hlnErr : |(numerical64 lnMantissa : ℝ) - logM| ≤ (7 / 10000000000000 : ℝ) * |logM|) :
    let high := exponent.mul Portable.ln2Hi
    let low := exponent.mul Portable.ln2Lo
    let tailValue := low.add lnMantissa
    let result := high.add tailValue
    result.Finite ∧
      |(numerical64 result : ℝ) - ((k : ℝ) * Real.log 2 + logM)| ≤
        (2 : ℝ) ^ (-40 : Int) * |(k : ℝ) * Real.log 2 + logM| := by
  dsimp only
  let high := exponent.mul Portable.ln2Hi
  let low := exponent.mul Portable.ln2Lo
  let tailValue := low.add lnMantissa
  let result := high.add tailValue
  have hLoFin : Portable.ln2Lo.Finite := reduction_constants.2.2.1
  have hhigh := mul_ln2Hi_exact exponent k hexpFin hkAbs hexpVal
  have hk_ge1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, ← Nat.cast_one]
    exact Nat.cast_le.mpr (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0))
  have hk_le149 : |(k : ℝ)| ≤ 149 := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact Nat.cast_le.mpr hkAbs
  have hlog2 := log2_bounds
  have hlogx_lb : (338 / 1000 : ℝ) ≤ |(k : ℝ) * Real.log 2 + logM| := by
    have htri := rtri ((k : ℝ) * Real.log 2 + logM) (-logM)
    rw [add_neg_cancel_right, abs_neg, abs_mul,
      abs_of_pos (rlt (rat_div_pos_r 693147 1000000) hlog2.1)] at htri
    have h1 : (693147 / 1000000 : ℝ) ≤ |(k : ℝ)| * Real.log 2 := by
      have h2 := mul_le_mul hk_ge1 hlog2.1.le (rat_div_nn_r 693147 1000000) (abs_nonneg _)
      rwa [one_mul] at h2
    exact le_of_add_le_add_right (rle (rle lnC.2.1.2.2.1 h1) (rle htri (radd le_rfl hlogM_abs)))
  have hlogM_rel : |logM| ≤ (11 / 10 : ℝ) * |(k : ℝ) * Real.log 2 + logM| :=
    rle hlogM_abs (rle lnC.2.1.2.2.2 (rmul_l hlogx_lb (rat_div_nn_r 11 10)))
  have hlow_exact_abs : |(k : ℝ) * (numerical64 Portable.ln2Lo : ℝ)| ≤ (2 : ℝ) ^ (-24 : Int) := by
    rw [abs_mul, ln2Lo_real,
      abs_of_pos (rat_div_pos_r 7382048951581815 38685626227668133590597632)]
    exact rle (rmul_r hk_le149 (rat_div_nn_r 7382048951581815 38685626227668133590597632))
      lnC.2.2.1.1.1
  have hlow_bound_q : |numerical64 exponent * numerical64 Portable.ln2Lo| ≤ 65536 :=
    (Rat.cast_le (K := ℝ)).mp (by
      rw [Rat.cast_abs, Rat.cast_mul, Rat.cast_ofNat, hexpVal, Rat.cast_intCast]
      exact rle hlow_exact_abs (rle (two_zpow_le_r (by decide)) lnC.2.2.2.1.2.le))
  have hlowFin : low.Finite :=
    (binary64_mul_finite_error exponent Portable.ln2Lo hexpFin hLoFin hlow_bound_q).1
  have hlowErr : |(numerical64 low : ℝ) - (k : ℝ) * (numerical64 Portable.ln2Lo : ℝ)| ≤
      (2 : ℝ) ^ (-77 : Int) := by
    have hr := binary64_mul_roundNearestEven exponent Portable.ln2Lo hexpFin hLoFin hlowFin
    rw [hexpVal, Rat.cast_intCast] at hr
    rw [hr]
    have hloc := roundAt64_local ((k : ℝ) * (numerical64 Portable.ln2Lo : ℝ)) (-24)
      hlow_exact_abs (by decide)
    rwa [div_eq_mul_inv, ← zpow_neg_one (2 : ℝ),
      two_zpow_mul_r (c := (-77 : Int)) (by decide)] at hloc
  have hlowAbs : |(numerical64 low : ℝ)| ≤ (2 : ℝ) ^ (-23 : Int) :=
    rle radd_sub_tri (rle (radd hlowErr hlow_exact_abs)
      lnQ.2.2.2.1.1)
  have htail_exact_abs :
      |(numerical64 low : ℝ) + (numerical64 lnMantissa : ℝ)| ≤ (2 : ℝ) ^ (-1 : Int) :=
    rle (rtri _ _) (rle (radd hlowAbs hlnAbs) lnC.2.2.1.1.2)
  have htail_bound_q : |numerical64 low + numerical64 lnMantissa| ≤ 65536 :=
    (Rat.cast_le (K := ℝ)).mp (by
      rw [Rat.cast_abs, Rat.cast_add, Rat.cast_ofNat]
      exact rle htail_exact_abs (rle (two_zpow_le_r (by decide)) lnC.2.2.2.1.2.le))
  have htailFin : tailValue.Finite :=
    (binary64_add_finite_error low lnMantissa hlowFin hlnFin htail_bound_q).1
  have htailErr :
      |(numerical64 tailValue : ℝ) - ((numerical64 low : ℝ) + (numerical64 lnMantissa : ℝ))| ≤
        (2 : ℝ) ^ (-54 : Int) := by
    rw [binary64_add_roundNearestEven low lnMantissa hlowFin hlnFin htailFin]
    have hloc := roundAt64_local ((numerical64 low : ℝ) + (numerical64 lnMantissa : ℝ)) (-1)
      htail_exact_abs (by decide)
    rwa [div_eq_mul_inv, ← zpow_neg_one (2 : ℝ),
      two_zpow_mul_r (c := (-54 : Int)) (by decide)] at hloc
  have htailAbs : |(numerical64 tailValue : ℝ)| ≤ 1 :=
    rle radd_sub_tri (rle (radd htailErr htail_exact_abs)
      lnQ.2.2.2.1.2)
  have hhighAbs : |(numerical64 high : ℝ)| ≤ 105 := by
    rw [hhigh.2, abs_mul, ln2Hi_real, abs_of_pos (rat_div_pos_r 2977044471 4294967296)]
    exact rle (rmul_r hk_le149 (rat_div_nn_r 2977044471 4294967296)) lnC.2.2.1.2.1
  have hres_exact_abs :
      |(numerical64 high : ℝ) + (numerical64 tailValue : ℝ)| ≤ (2 : ℝ) ^ (7 : Int) :=
    rle (rtri _ _) (rle (radd hhighAbs htailAbs)
      lnQ.2.2.2.2.1)
  have hres_bound_q : |numerical64 high + numerical64 tailValue| ≤ 65536 :=
    (Rat.cast_le (K := ℝ)).mp (by
      rw [Rat.cast_abs, Rat.cast_add, Rat.cast_ofNat]
      exact rle hres_exact_abs (rle (two_zpow_le_r (by decide)) lnC.2.2.2.1.2.le))
  have hresFin : result.Finite :=
    (binary64_add_finite_error high tailValue hhigh.1 htailFin hres_bound_q).1
  have hresErr :
      |(numerical64 result : ℝ) - ((numerical64 high : ℝ) + (numerical64 tailValue : ℝ))| ≤
        (2 : ℝ) ^ (-46 : Int) := by
    rw [binary64_add_roundNearestEven high tailValue hhigh.1 htailFin hresFin]
    have hloc := roundAt64_local ((numerical64 high : ℝ) + (numerical64 tailValue : ℝ)) 7
      hres_exact_abs (by decide)
    rwa [div_eq_mul_inv, ← zpow_neg_one (2 : ℝ),
      two_zpow_mul_r (c := (-46 : Int)) (by decide)] at hloc
  have hconst_err :
      |(k : ℝ) * ((numerical64 Portable.ln2Hi : ℝ) + (numerical64 Portable.ln2Lo : ℝ) -
        Real.log 2)| ≤ 149 * (2 : ℝ) ^ (-85 : Int) := by
    rw [abs_mul]
    exact mul_le_mul hk_le149 ln2_constants_error (abs_nonneg _) (Nat.cast_nonneg 149)
  have htot_abs :
      |(numerical64 result : ℝ) - ((k : ℝ) * Real.log 2 + logM)| ≤
        (2 : ℝ) ^ (-46 : Int) + (2 : ℝ) ^ (-54 : Int) + (2 : ℝ) ^ (-77 : Int) +
        149 * (2 : ℝ) ^ (-85 : Int) + (7 / 10000000000000 : ℝ) * |logM| := by
    rw [ln_recombine_decomp (numerical64 result : ℝ) (numerical64 high : ℝ)
      (numerical64 tailValue : ℝ) (numerical64 low : ℝ) (numerical64 lnMantissa : ℝ)
      (k : ℝ) (numerical64 Portable.ln2Hi : ℝ) (numerical64 Portable.ln2Lo : ℝ)
      (Real.log 2) logM hhigh.2]
    exact rle (rtri _ _) (radd (rle (rtri _ _) (radd
      (rle (rtri _ _) (radd (rle (rtri _ _) (radd hresErr htailErr)) hlowErr))
      hconst_err)) hlnErr)
  have hfixed_rel :
      (2 : ℝ) ^ (-46 : Int) + (2 : ℝ) ^ (-54 : Int) + (2 : ℝ) ^ (-77 : Int) +
        149 * (2 : ℝ) ^ (-85 : Int) ≤
      ((2 : ℝ) ^ (-40 : Int) - (11 / 10 : ℝ) * (7 / 10000000000000 : ℝ)) *
        |(k : ℝ) * Real.log 2 + logM| :=
    rle lnC.2.2.1.2.2 (rmul_l hlogx_lb lnC.2.2.2.1.1)
  refine ⟨hresFin, ?_⟩
  have hmul_logM :
      (7 / 10000000000000 : ℝ) * |logM| ≤
        (11 / 10 : ℝ) * (7 / 10000000000000 : ℝ) * |(k : ℝ) * Real.log 2 + logM| := by
    have h := rmul_l hlogM_rel (rat_div_nn_r 7 10000000000000)
    rwa [← mul_assoc, mul_comm (7 / 10000000000000 : ℝ) (11 / 10 : ℝ)] at h
  have hsum := radd hfixed_rel hmul_logM
  rw [← add_mul, sub_add_cancel] at hsum
  exact rle htot_abs hsum

private theorem ln_recombine_error (exponent lnMantissa : Binary64) (k : Int) (logM : ℝ)
    (hexpFin : exponent.Finite) (hlnFin : lnMantissa.Finite)
    (hkLo : -149 ≤ k) (hkHi : k ≤ 128)
    (hexpVal : numerical64 exponent = (k : ℚ))
    (hlogM_abs : |logM| ≤ 355 / 1000)
    (hlnErr : |(numerical64 lnMantissa : ℝ) - logM| ≤ (7 / 10000000000000 : ℝ) * |logM|) :
    let high := exponent.mul Portable.ln2Hi
    let low := exponent.mul Portable.ln2Lo
    let tailValue := low.add lnMantissa
    let result := high.add tailValue
    result.Finite ∧
      |(numerical64 result : ℝ) - ((k : ℝ) * Real.log 2 + logM)| ≤
        (2 : ℝ) ^ (-40 : Int) * |(k : ℝ) * Real.log 2 + logM| := by
  have hkAbs : k.natAbs ≤ 149 := by omega
  have hlnAbs : |(numerical64 lnMantissa : ℝ)| ≤ 36 / 100 :=
    rle radd_sub_tri (rle (radd (rle hlnErr (rmul_l hlogM_abs (rat_div_nn_r 7 10000000000000)))
      hlogM_abs) lnC.2.2.2.2.2.1)
  by_cases hk0 : k = 0
  · subst hk0
    exact ln_recombine_zero exponent lnMantissa logM hexpFin hlnFin
      (by rwa [Int.cast_zero] at hexpVal) hlnAbs hlnErr
  · exact ln_recombine_nonzero exponent lnMantissa k logM hexpFin hlnFin hk0 hkAbs hexpVal
      hlogM_abs hlnAbs hlnErr

theorem ln_error (value : Binary32) (finite : value.Finite)
    (positive : 0 < numerical32 value) :
    (Portable.ln value).Finite ∧
      |(numerical32 (Portable.ln value) : ℝ) - Real.log (numerical32 value : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-15 : Int)) *
          ulp Format.binary32 (Real.log (numerical32 value : ℝ)) ∧
      ulp Format.binary32 (Real.log (numerical32 value : ℝ)) ≤
        ulp Format.binary32 (numerical32 (Portable.ln value) : ℝ) ∧
      |(numerical32 (Portable.ln value) : ℝ) - Real.log (numerical32 value : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-15 : Int)) *
          ulp Format.binary32 (numerical32 (Portable.ln value) : ℝ) := by
  have hbody := ln_positive_body value finite positive
  dsimp only at hbody
  have hfin : (Portable.ln value).Finite :=
    hbody.symm ▸ ln_body_finite (Conversion.widen value).bits
  refine ⟨hfin, ?_⟩
  obtain ⟨k, q, hkLo, hkHi, hqLo, hqHi, hmantFin, hexpFin, hmantVal, hexpVal, hmantLo, hmantHi,
    hlog⟩ := ln_center_exact value finite positive
  let bits := (Conversion.widen value).bits
  let exponent₀ := Conversion.ofInt ((((bits >>> 52) &&& 0x7ff).toNat : Int) - 1023)
  let mantissa₀ : Binary64 :=
    ⟨(bits &&& (0xfffffffffffff : UInt64)) ||| ((1023 : UInt64) <<< 52)⟩
  let centered := Portable.sqrt2.less mantissa₀
  let mantissa := if centered then mantissa₀.mul ⟨0x3fe0000000000000⟩ else mantissa₀
  let exponent := if centered then exponent₀.add (Binary64.ofUInt64 1) else exponent₀
  let ratio := (mantissa.sub (Binary64.ofUInt64 1)).div
    (mantissa.add (Binary64.ofUInt64 1))
  let ratioSq := ratio.mul ratio
  let polynomial := Binary64.hornerFrom ratioSq ⟨0⟩ Portable.lnCoefficients
  let lnMantissa := ((Binary64.ofUInt64 2).mul ratio).mul polynomial
  let result := (exponent.mul Portable.ln2Hi).add ((exponent.mul Portable.ln2Lo).add lnMantissa)
  have hmant := lnMantissa_rel_error mantissa q hqLo hqHi hmantFin hmantVal hmantLo hmantHi
  have hrec := ln_recombine_error exponent lnMantissa k (Real.log (numerical64 mantissa : ℝ))
    hexpFin hmant.1 hkLo hkHi hexpVal hmant.2.1 hmant.2.2
  rw [← hlog] at hrec
  have hnarrow : (numerical32 (Portable.ln value) : ℝ) =
      roundNearestEven Format.binary32 (numerical64 result : ℝ) :=
    hbody.symm ▸ narrow_roundNearestEven result hrec.1 (hbody ▸ hfin)
  have hulp_err :
      |(numerical64 result : ℝ) - Real.log (numerical32 value : ℝ)| ≤
        (2 : ℝ) ^ (-15 : Int) * ulp Format.binary32 (Real.log (numerical32 value : ℝ)) := by
    have h2 := rmul_l (abs_le_two_pow_24_mul_ulp32 (Real.log (numerical32 value : ℝ)))
      (two_zpow_r_nonneg (-40 : Int))
    have h3 : (2 : ℝ) ^ (-40 : Int) * (2 : ℝ) ^ (24 : Nat) ≤ (2 : ℝ) ^ (-15 : Int) := by
      rw [← zpow_natCast (2 : ℝ) 24, two_zpow_mul_r rfl]; exact two_zpow_le_r (by decide)
    have h4 := rmul_r h3 (ulp_pos Format.binary32 (Real.log (numerical32 value : ℝ))).le
    exact rle (rle hrec.2 h2) (by rwa [← mul_assoc])
  rw [hnarrow]
  exact roundNearestEven_perturbed_ulp Format.binary32 (numerical64 result : ℝ)
    (Real.log (numerical32 value : ℝ)) ((2 : ℝ) ^ (-15 : Int))
    (two_zpow_r_nonneg _)
    (lnC.2.2.2.2.2.2.symm ▸
      (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).mpr (by decide)) hulp_err

theorem ln_error_one_ulp (value : Binary32) (finite : value.Finite)
    (positive : 0 < numerical32 value) :
    (Portable.ln value).Finite ∧
      |(numerical32 (Portable.ln value) : ℝ) - Real.log (numerical32 value : ℝ)| ≤
        ulp Format.binary32 (numerical32 (Portable.ln value) : ℝ) :=
  let h := ln_error value finite positive
  ⟨h.1, rle h.2.2.2 (mul_le_of_le_one_left (ulp_pos Format.binary32 _).le
    lnQ.2.2.2.2.2)⟩

end AcornVerif.PortableLnError
