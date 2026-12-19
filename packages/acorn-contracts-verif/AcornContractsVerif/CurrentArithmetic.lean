module

public import AcornContractsVerif.CurrentPower
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

open Acorn
open Float.Model (Format totalExponent UnpackedFloat)
open Float.Model.UnpackedFloat
open AcornVerif.CurrentFloat AcornVerif.CurrentPower
namespace AcornVerif.CurrentArithmetic
theorem model_shift_residual (mantissa shift : Nat) :
    let shifted := ExtendedMantissa.ofMantissaAndAccuracy mantissa .exact >>> shift
    (shifted.roundBit || shifted.stickyBit) = (mantissa % 2^shift != 0) := by
  dsimp only
  induction shift with
  | zero => simp only [Nat.pow_zero, Nat.mod_one]; rfl
  | succ shift ih =>
    change ((ExtendedMantissa.shiftRightOne (ExtendedMantissa.ofMantissaAndAccuracy mantissa
      .exact >>> shift)).roundBit ||
      (ExtendedMantissa.shiftRightOne (ExtendedMantissa.ofMantissaAndAccuracy mantissa .exact >>>
        shift)).stickyBit) = _
    simp only [ExtendedMantissa.shiftRightOne, model_shift_mantissa, ih]
    change ((mantissa / 2^shift % 2 != 0) || (mantissa % 2^shift != 0)) = _
    rw [Nat.pow_succ, Nat.mod_mul]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.or_eq_true, bne_iff_ne, bne_iff_ne, bne_iff_ne]
    have hp := Nat.ne_of_gt (Nat.two_pow_pos shift)
    constructor
    · rintro (h | h) heq
      · exact h ((Nat.mul_eq_zero.mp (Nat.add_eq_zero_iff.mp heq).2).resolve_left hp)
      · exact h (Nat.add_eq_zero_iff.mp heq).1
    · intro h
      by_cases h1 : mantissa % 2 ^ shift = 0
      · left; intro h2; exact h (by rw [h1, h2, Nat.mul_zero])
      · exact Or.inr h1

theorem model_round_shift_exact (mantissa shift : Nat) :
    (ExtendedMantissa.ofMantissaAndAccuracy mantissa .exact >>> shift).roundedMantissa =
      Rounding.nearestEven mantissa (2 ^ shift) := by
  cases shift with
  | zero =>
    change mantissa = Rounding.nearestEven mantissa 1
    unfold Rounding.nearestEven
    rw [Nat.div_one, Nat.mod_one]
    dsimp only
    rw [Nat.mul_zero,
      ite_eq_right (fun h => h.elim (Nat.not_lt_zero _) (fun ⟨h1, _⟩ => Nat.one_ne_zero h1))]
  | succ shift =>
    let old := ExtendedMantissa.ofMantissaAndAccuracy mantissa .exact >>> shift
    have hm : old.mantissa = mantissa / 2^shift := model_shift_mantissa _ _
    have hr : (old.roundBit || old.stickyBit) = (mantissa % 2^shift != 0) := model_shift_residual
      _ _
    change (ExtendedMantissa.shiftRightOne old).roundedMantissa = _
    have hb : (mantissa / 2^shift) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hp := Nat.two_pow_pos shift
    have hremainder := Nat.mod_lt mantissa hp
    have hquot : mantissa / 2^(shift+1) = mantissa / 2^shift / 2 := by
      rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    have hrem : mantissa % 2^(shift+1) = mantissa % 2^shift + 2^shift*(mantissa / 2^shift % 2) :=
      by
      rw [Nat.pow_succ, Nat.mod_mul]
    have hmodel : ExtendedMantissa.shiftRightOne old =
        ⟨mantissa/2^shift/2, (mantissa/2^shift%2 != 0), (mantissa%2^shift != 0)⟩ := by
      unfold ExtendedMantissa.shiftRightOne
      rw [hm, hr]
    rw [hmodel]
    unfold Rounding.nearestEven
    rw [hquot, hrem]
    by_cases bit : mantissa/2^shift%2 = 0
    · rw [bit]
      simp only [Nat.mul_zero, Nat.add_zero, bne_self_eq_false]
      have hcond : ¬ (2^(shift+1) < 2*(mantissa%2^shift) ∨
          (2^(shift+1) = 2*(mantissa%2^shift) ∧ (mantissa/2^shift/2)%2 = 1)) := by
        rw [Nat.pow_succ]
        omega
      rw [ite_eq_right hcond]
      by_cases residual : mantissa%2^shift = 0
      · rw [residual]; rfl
      · rw [bne_iff_ne.mpr residual]; rfl
    · have bitone : mantissa/2^shift%2 = 1 := by omega
      rw [bitone]
      simp only [Nat.mul_one]
      by_cases residual : mantissa%2^shift = 0
      · rw [residual]
        simp only [Nat.zero_add]
        have heq : 2^(shift+1) = 2*2^shift := by rw [Nat.pow_succ]; omega
        simp only [heq, Nat.lt_irrefl, false_or, true_and]
        change mantissa/2^shift/2 + (mantissa/2^shift/2)%2 =
          if (mantissa/2^shift/2)%2 = 1 then mantissa/2^shift/2+1 else mantissa/2^shift/2
        rcases Nat.mod_two_eq_zero_or_one (mantissa / 2 ^ shift / 2) with h0 | h1
        · rw [h0, ite_eq_right (by decide), Nat.add_zero]
        · rw [h1, ite_eq_left rfl]
      · have hcond : 2^(shift+1) < 2*(mantissa%2^shift+2^shift) ∨
          (2^(shift+1) = 2*(mantissa%2^shift+2^shift) ∧ (mantissa/2^shift/2)%2 = 1) := by
          left
          rw [Nat.pow_succ]
          omega
        rw [ite_eq_left hcond, bne_iff_ne.mpr residual]
        rfl
theorem model_round_shift_distance (mantissa shift : Nat) :
    let rounded := (ExtendedMantissa.ofMantissaAndAccuracy mantissa .exact >>>
      shift).roundedMantissa
    2*mantissa ≤ 2*(rounded*2^shift)+2^shift ∧ 2*(rounded*2^shift) ≤ 2*mantissa+2^shift := by
  dsimp only
  rw [model_round_shift_exact]
  exact Rounding.nearestEven_distance _ _ (Nat.two_pow_pos shift)

theorem model_first_mantissa_format (spec : Format) (mantissa : Nat) (exponent : Int) (accuracy :
  Accuracy) :
    (shiftToTargetExponent spec mantissa exponent accuracy).1.mantissa < 2 ^ spec.mantissaBits := by
  unfold shiftToTargetExponent shiftToExponent
  rw [model_shift_mantissa]
  have hinitial : (ExtendedMantissa.ofMantissaAndAccuracy mantissa accuracy).mantissa = mantissa
    := by
    cases accuracy with
    | exact => rfl
    | inexact order => cases order <;> rfl
  rw [hinitial]
  by_cases hz : mantissa = 0
  · rw [hz]
    simp only [Nat.zero_div]
    exact Nat.two_pow_pos _
  · let shift := (spec.targetExponent (totalExponent mantissa exponent)-exponent).toNat
    have hlo : mantissa.log2+1 ≤ spec.mantissaBits+shift := by
      simp only [shift, Format.targetExponent, totalExponent]
      omega
    have hm := ((Nat.log2_eq_iff hz).mp rfl).2
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos shift)).mpr
    rw [← Nat.pow_add]
    exact Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hlo)

theorem model_second_shift_format (spec : Format) (mantissa : Nat) (exponent : Int)
    (hm : mantissa ≤ 2 ^ spec.mantissaBits) (he : spec.minExponent ≤ exponent) :
    shiftToTargetExponent spec mantissa exponent .exact =
      if mantissa = 2 ^ spec.mantissaBits then
        (ExtendedMantissa.ofMantissaAndAccuracy (2 ^ spec.mantissaBitsWithoutImplicit) .exact,
          exponent + 1)
      else (ExtendedMantissa.ofMantissaAndAccuracy mantissa .exact, exponent) := by
  by_cases carry : mantissa = 2^spec.mantissaBits
  · rw [ite_eq_left carry, carry]
    have hl : (2 ^ spec.mantissaBits : Nat).log2 = spec.mantissaBits :=
      (Nat.log2_eq_iff (Nat.ne_of_gt (Nat.two_pow_pos _))).mpr
        ⟨Nat.le_refl _, Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)⟩
    have ht : spec.targetExponent (totalExponent (2 ^ spec.mantissaBits) exponent) = exponent+1 :=
      by
      simp only [Format.targetExponent, totalExponent, hl]
      omega
    simp only [shiftToTargetExponent, ht, shiftToExponent]
    have hd : (exponent+1-exponent).toNat = 1 := by omega
    rw [hd]
    change (ExtendedMantissa.shiftRightOne (ExtendedMantissa.ofMantissaAndAccuracy
      (2^spec.mantissaBits) .exact), exponent+1) = _
    have hp : 2^spec.mantissaBits = 2^spec.mantissaBitsWithoutImplicit*2 := by
      rw [Format.mantissaBits, Nat.add_comm, Nat.pow_succ]
    unfold ExtendedMantissa.shiftRightOne ExtendedMantissa.ofMantissaAndAccuracy
    rw [hp, Nat.mul_div_cancel _ (by decide : 0 < 2), Nat.mul_mod_left]
    rfl
  · rw [ite_eq_right carry]
    have hl : mantissa.log2+1 ≤ spec.mantissaBits := by
      by_cases hz : mantissa = 0
      · rw [hz, Format.mantissaBits, Nat.log2_zero, Nat.zero_add]
        exact Nat.le_add_right 1 _
      · have ht : mantissa < 2^spec.mantissaBits := by omega
        have hh := (Nat.log2_lt hz).mpr ht
        omega
    have ht : spec.targetExponent (totalExponent mantissa exponent) ≤ exponent := by
      simp only [Format.targetExponent, totalExponent]
      omega
    simp only [shiftToTargetExponent, shiftToExponent]
    have hd : (spec.targetExponent (totalExponent mantissa exponent)-exponent).toNat = 0 := by
      omega
    rw [hd, Int.ofNat_zero, Int.add_zero]
    rfl

theorem model_round_accuracy_components (spec : Format) (sign : Sign) (mantissa : Nat)
    (exponent : Int) (accuracy : Accuracy) :
    let first := shiftToTargetExponent spec mantissa exponent accuracy
    let rounded := first.1.roundedMantissa
    let outExponent := first.2
    roundWithAccuracy spec sign mantissa exponent accuracy =
      if rounded = 2 ^ spec.mantissaBits then
        .finite sign (2 ^ spec.mantissaBitsWithoutImplicit) (outExponent+1) (Nat.two_pow_pos _)
      else if h : rounded = 0 then .zero sign
      else .finite sign rounded outExponent (Nat.pos_of_ne_zero h) := by
  dsimp only
  let first := shiftToTargetExponent spec mantissa exponent accuracy
  have hr : first.1.roundedMantissa ≤ 2 ^ spec.mantissaBits := by
    have hlo := model_first_mantissa_format spec mantissa exponent accuracy
    have hhi := model_round_mantissa_ceiling first.1
    change first.1.mantissa < 2 ^ spec.mantissaBits at hlo
    omega
  have he : spec.minExponent ≤ first.2 := by
    simp only [first, shiftToTargetExponent, shiftToExponent, Format.targetExponent]
    omega
  rw [roundWithAccuracy]
  change (let final := shiftToTargetExponent spec first.1.roundedMantissa first.2 .exact
    if h : final.1.mantissa = 0 then UnpackedFloat.zero sign
    else UnpackedFloat.finite sign final.1.mantissa final.2 (Nat.pos_of_ne_zero h)) = _
  rw [model_second_shift_format spec _ _ hr he]
  by_cases hc : first.1.roundedMantissa = 2 ^ spec.mantissaBits
  · rw [ite_eq_left hc, ite_eq_left hc]
    dsimp only [ExtendedMantissa.ofMantissaAndAccuracy]
    rw [dite_eq_right (Nat.ne_of_gt (Nat.two_pow_pos _))]
  · rw [ite_eq_right hc, ite_eq_right hc]
    rfl

theorem model_round_exact_components (spec : Format) (sign : Sign) (mantissa : Nat) (exponent :
  Int) :
    let shift := (spec.targetExponent (totalExponent mantissa exponent) - exponent).toNat
    let rounded := Rounding.nearestEven mantissa (2^shift)
    let outExponent := exponent+shift
    roundWithAccuracy spec sign mantissa exponent .exact =
      if rounded = 2^spec.mantissaBits then
        .finite sign (2^spec.mantissaBitsWithoutImplicit) (outExponent+1) (Nat.two_pow_pos _)
      else if h : rounded = 0 then .zero sign else .finite sign rounded outExponent
        (Nat.pos_of_ne_zero h) := by
  rw [model_round_accuracy_components]
  simp only [shiftToTargetExponent, shiftToExponent, model_round_shift_exact]

def signCoefficient : Sign → ℚ
  | .positive => 1
  | .negative => - 1

def unpackedValue : UnpackedFloat → ℚ
  | .zero _ => 0
  | .finite sign mantissa exponent _ => signCoefficient sign * mantissa * (2 : ℚ) ^ exponent
  | _ => 0

theorem model_round_exact_value (spec : Format) (sign : Sign) (mantissa : Nat) (exponent : Int) :
    let shift := (spec.targetExponent (totalExponent mantissa exponent) - exponent).toNat
    unpackedValue (roundWithAccuracy spec sign mantissa exponent .exact) =
      signCoefficient sign * (Rounding.nearestEven mantissa (2^shift) : ℚ) *
        (2:ℚ)^(exponent+shift) := by
  dsimp only
  rw [model_round_exact_components]
  by_cases hc : Rounding.nearestEven mantissa (2^(spec.targetExponent (totalExponent mantissa
    exponent)-exponent).toNat) = 2^spec.mantissaBits
  · rw [ite_eq_left hc, hc]
    simp only [unpackedValue, Nat.cast_pow, Nat.cast_ofNat, Format.mantissaBits]
    rw [zpow_add₀ two_ne_zero _ 1, zpow_one, pow_add, pow_one, mul_comm (2 : ℚ) _,
      mul_comm ((2 : ℚ) ^ _) 2, ← mul_assoc, mul_assoc (signCoefficient sign)]
  · rw [ite_eq_right hc]
    split
    · rename_i hz
      simp only [unpackedValue, hz, Nat.cast_zero, mul_zero, zero_mul]
    · rfl

theorem model_round_exact_error (spec : Format) (sign : Sign) (mantissa : Nat) (exponent : Int) :
    let shift := (spec.targetExponent (totalExponent mantissa exponent) - exponent).toNat
    |unpackedValue (roundWithAccuracy spec sign mantissa exponent .exact) -
      signCoefficient sign * mantissa * (2:ℚ)^exponent| ≤ (2:ℚ)^(exponent+shift)/2 := by
  dsimp only
  rw [model_round_exact_value]
  let shift := (spec.targetExponent (totalExponent mantissa exponent)-exponent).toNat
  have distance := Rounding.nearestEven_distance mantissa (2^shift) (Nat.two_pow_pos shift)
  have hlo : 2*(mantissa:ℚ) ≤ 2*((Rounding.nearestEven mantissa
    (2^shift):ℚ)*(2:ℚ)^shift)+(2:ℚ)^shift := by
    have h := (Nat.cast_le (α := ℚ)).mpr distance.1
    rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  have hhi : 2*((Rounding.nearestEven mantissa (2^shift):ℚ)*(2:ℚ)^shift) ≤
    2*(mantissa:ℚ)+(2:ℚ)^shift := by
    have h := (Nat.cast_le (α := ℚ)).mpr distance.2
    rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  have hp : (0 : ℚ) < (2 : ℚ) ^ exponent := zpow_pos zero_lt_two _
  have he : (2 : ℚ) ^ (exponent + shift) = (2 : ℚ) ^ exponent * (2 : ℚ) ^ shift := by
    rw [zpow_add₀ two_ne_zero, zpow_natCast]
  have hhalf : (0 : ℚ) ≤ (2 : ℚ) ^ exponent / 2 := div_nonneg hp.le zero_le_two
  have hl := mul_le_mul_of_nonneg_right hlo hhalf
  have hh := mul_le_mul_of_nonneg_right hhi hhalf
  have h1 : ∀ a : ℚ, 2 * a * ((2 : ℚ) ^ exponent / 2) = a * (2 : ℚ) ^ exponent := fun a => by
    rw [mul_div_assoc', mul_assoc (2 : ℚ), mul_div_cancel_left₀ _ two_ne_zero]
  have h2 : (2 : ℚ) ^ shift * ((2 : ℚ) ^ exponent / 2) = (2 : ℚ) ^ (exponent + shift) / 2 := by
    rw [he, mul_div_assoc', mul_comm ((2 : ℚ) ^ shift)]
  rw [add_mul, h1, h1, h2] at hl hh
  rw [mul_assoc ((Rounding.nearestEven mantissa (2 ^ shift) : ℚ)), mul_comm ((2 : ℚ) ^ shift),
    ← he] at hl hh
  have habs :
      |(Rounding.nearestEven mantissa (2 ^ shift) : ℚ) * (2 : ℚ) ^ (exponent + shift) -
        (mantissa : ℚ) * (2 : ℚ) ^ exponent| ≤ (2 : ℚ) ^ (exponent + shift) / 2 := by
    rw [abs_le]
    refine ⟨?_, sub_le_iff_le_add'.mpr hh⟩
    have hneg := sub_le_sub_right hl ((mantissa : ℚ) * (2 : ℚ) ^ exponent +
      (2 : ℚ) ^ (exponent + shift) / 2)
    rw [sub_add_eq_sub_sub, sub_self, zero_sub, add_sub_add_right_eq_sub] at hneg
    exact hneg
  change |signCoefficient sign * (Rounding.nearestEven mantissa (2 ^ shift) : ℚ) *
    (2 : ℚ) ^ (exponent + shift) -
    signCoefficient sign * mantissa * (2 : ℚ) ^ exponent| ≤ (2 : ℚ) ^ (exponent + shift) / 2
  cases sign with
  | positive =>
    simp only [signCoefficient, one_mul]
    exact habs
  | negative =>
    simp only [signCoefficient, neg_mul, one_mul]
    rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, abs_sub_comm]
    exact habs
theorem dyadic_padding_exact (sign : Sign) (mantissa shift : Nat) (exponent : Int) :
    signCoefficient sign * ((mantissa * 2 ^ shift : Nat) : ℚ) * (2 : ℚ) ^ (exponent - shift) =
      signCoefficient sign * mantissa * (2 : ℚ) ^ exponent := by
  have hp : (2 : ℚ) ^ shift * (2 : ℚ) ^ (exponent - shift) = (2 : ℚ) ^ exponent := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
    congr 1
    omega
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← hp]
  ring

theorem model_roundWithAccuracy_zero (spec : Format) (sign : Sign) (exponent : Int) :
    roundWithAccuracy spec sign 0 exponent .exact = .zero sign := by
  rw [model_round_exact_components]
  have hp := Nat.two_pow_pos spec.mantissaBits
  have hzero : Rounding.nearestEven 0
      (2 ^ (spec.targetExponent (totalExponent 0 exponent) - exponent).toNat) = 0 := by
    unfold Rounding.nearestEven
    dsimp only
    rw [Nat.zero_div, Nat.zero_mod, Nat.mul_zero,
      ite_eq_right (fun h => h.elim (Nat.not_lt_zero _)
        (fun ⟨h1, _⟩ => Nat.ne_of_gt (Nat.two_pow_pos _) h1))]
  rw [hzero, ite_eq_right (Nat.ne_of_gt hp).symm, dite_eq_left rfl]

theorem model_round_zero (spec : Format) (sign : Sign) (exponent : Int) :
    round spec sign 0 exponent = .zero sign := by
  simp only [round, decreaseExponent, Nat.zero_shiftLeft]
  exact model_roundWithAccuracy_zero spec sign _

theorem model_round_error (spec : Format) (sign : Sign) (mantissa : Nat) (exponent : Int) :
    |unpackedValue (round spec sign mantissa exponent) - signCoefficient sign * mantissa *
      (2 : ℚ) ^ exponent| ≤
      (2 : ℚ) ^ (spec.targetExponent (totalExponent mantissa exponent)) / 2 := by
  by_cases hz : mantissa = 0
  · rw [hz, model_round_zero]
    simp only [unpackedValue, Nat.cast_zero, mul_zero, zero_mul, sub_self, abs_zero]
    exact div_nonneg (zpow_pos zero_lt_two _).le zero_le_two
  · let target := spec.targetExponent (totalExponent mantissa exponent)
    let shift := (exponent-target).toNat
    have hp : 0 < mantissa := by omega
    have htotal : totalExponent (mantissa*2^shift) (exponent-shift) = totalExponent mantissa
      exponent := by
      simp only [totalExponent, model_log2_scaled_positive mantissa shift hp]
      omega
    have he : exponent-shift ≤ target := by dsimp [shift]; omega
    have hout : exponent-shift+(target-(exponent-shift)).toNat = target := by omega
    have error := model_round_exact_error spec sign (mantissa*2^shift) (exponent-shift)
    dsimp only at error
    rw [htotal, hout, dyadic_padding_exact] at error
    change |unpackedValue (roundWithAccuracy spec sign (mantissa*2^shift) (exponent-shift) .exact)
      -
      signCoefficient sign * mantissa * (2:ℚ)^exponent| ≤ (2:ℚ)^target/2 at error
    unfold round decreaseExponent
    dsimp only
    rw [Nat.shiftLeft_eq]
    exact error

def ModelNormalized (spec : Format) : UnpackedFloat → Prop
  | .zero _ => True
  | .finite _ mantissa exponent _ =>
      mantissa < 2 ^ spec.mantissaBits ∧ spec.minExponent ≤ exponent ∧
      (exponent = spec.minExponent ∨ 2 ^ spec.mantissaBitsWithoutImplicit ≤ mantissa)
  | _ => False

theorem model_rounded_not_below (em : ExtendedMantissa) : em.mantissa ≤ em.roundedMantissa := by
  rcases em with ⟨mantissa, r, s⟩
  cases r <;> cases s
  · exact Nat.le_refl _
  · exact Nat.le_refl _
  · exact Nat.le_add_right _ _
  · exact Nat.le_succ _

theorem model_first_normalized_lower (spec : Format) (mantissa : Nat) (exponent : Int)
    (accuracy : Accuracy) (hp : 0 < mantissa)
    (he : exponent ≤ spec.targetExponent (totalExponent mantissa exponent)) :
    let first := shiftToTargetExponent spec mantissa exponent accuracy
    first.2 = spec.minExponent ∨
      2 ^ spec.mantissaBitsWithoutImplicit ≤ first.1.mantissa := by
  dsimp only
  let target := spec.targetExponent (totalExponent mantissa exponent)
  let shift := (target - exponent).toNat
  have hexp : exponent + shift = target := by omega
  have heq : (shiftToTargetExponent spec mantissa exponent accuracy).2 = target := by
    change exponent + shift = target
    exact hexp
  rw [heq]
  by_cases hmin : target = spec.minExponent
  · exact Or.inl hmin
  · right
    have ht : target = mantissa.log2 + exponent - spec.mantissaBitsWithoutImplicit := by
      simp only [target, Format.targetExponent, totalExponent, Format.mantissaBits] at *
      omega
    have hshift : spec.mantissaBitsWithoutImplicit + shift = mantissa.log2 := by omega
    have hlo := ((Nat.log2_eq_iff (by omega : mantissa ≠ 0)).mp rfl).1
    change 2 ^ spec.mantissaBitsWithoutImplicit ≤
      (ExtendedMantissa.ofMantissaAndAccuracy mantissa accuracy >>> shift).mantissa
    rw [model_shift_mantissa]
    have hmantissa : (ExtendedMantissa.ofMantissaAndAccuracy mantissa accuracy).mantissa =
        mantissa := by cases accuracy with
      | exact => rfl
      | inexact order => cases order <;> rfl
    rw [hmantissa]
    apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos shift)).mpr
    rw [← Nat.pow_add, hshift]
    exact hlo

theorem model_round_accuracy_normalized (spec : Format) (sign : Sign) (mantissa : Nat)
    (exponent : Int) (accuracy : Accuracy) (hp : 0 < mantissa)
    (he : exponent ≤ spec.targetExponent (totalExponent mantissa exponent)) :
    ModelNormalized spec (roundWithAccuracy spec sign mantissa exponent accuracy) := by
  rw [model_round_accuracy_components]
  let first := shiftToTargetExponent spec mantissa exponent accuracy
  have hb : first.1.roundedMantissa ≤ 2 ^ spec.mantissaBits := by
    have hlo := model_first_mantissa_format spec mantissa exponent accuracy
    have hhi := model_round_mantissa_ceiling first.1
    change first.1.mantissa < 2 ^ spec.mantissaBits at hlo
    omega
  have hlow := model_first_normalized_lower spec mantissa exponent accuracy hp he
  have hrounded := model_rounded_not_below first.1
  have hemin : spec.minExponent ≤ first.2 := by
    simp only [first, shiftToTargetExponent, shiftToExponent, Format.targetExponent]
    omega
  change ModelNormalized spec (if first.1.roundedMantissa = 2 ^ spec.mantissaBits then
    .finite sign (2 ^ spec.mantissaBitsWithoutImplicit) (first.2+1) (Nat.two_pow_pos _)
    else if h : first.1.roundedMantissa = 0 then .zero sign
    else .finite sign first.1.roundedMantissa first.2 (Nat.pos_of_ne_zero h))
  by_cases carry : first.1.roundedMantissa = 2 ^ spec.mantissaBits
  · rw [ite_eq_left carry]
    dsimp only [ModelNormalized]
    have hpows : 2 ^ spec.mantissaBitsWithoutImplicit < 2 ^ spec.mantissaBits := by
      rw [Format.mantissaBits, Nat.add_comm, Nat.pow_succ]
      have := Nat.two_pow_pos spec.mantissaBitsWithoutImplicit
      omega
    exact ⟨hpows, by omega, Or.inr (Nat.le_refl _)⟩
  · rw [ite_eq_right carry]
    split
    · trivial
    · dsimp only [ModelNormalized]
      refine ⟨by omega, hemin, ?_⟩
      rcases hlow with h | h
      · exact Or.inl h
      · exact Or.inr (Nat.le_trans h hrounded)

theorem model_round_normalized (spec : Format) (sign : Sign) (mantissa : Nat) (exponent : Int) :
    ModelNormalized spec (round spec sign mantissa exponent) := by
  by_cases hz : mantissa = 0
  · rw [hz, model_round_zero]
    trivial
  · let target := spec.targetExponent (totalExponent mantissa exponent)
    let shift := (exponent-target).toNat
    have hp : 0 < mantissa := by omega
    have htotal : totalExponent (mantissa*2^shift) (exponent-shift) =
        totalExponent mantissa exponent := by
      simp only [totalExponent, model_log2_scaled_positive mantissa shift hp]
      omega
    change ModelNormalized spec (roundWithAccuracy spec sign
      (mantissa <<< shift) (exponent - shift) .exact)
    rw [Nat.shiftLeft_eq]
    apply model_round_accuracy_normalized
    · exact Nat.mul_pos hp (Nat.two_pow_pos _)
    · rw [htotal]
      change exponent-shift ≤ target
      dsimp [shift]
      omega

def ModelFits (spec : Format) : UnpackedFloat → Prop
  | .zero _ => True
  | .finite _ _ exponent _ =>
      (exponent + spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat + 1 <
        2 ^ spec.exponentBits
  | _ => False

theorem model_format_min_bias (spec : Format) :
    spec.minExponent + spec.exponentBias + spec.mantissaBitsWithoutImplicit = 1 := by
  have hp := Nat.two_pow_pos (spec.exponentBits - 1)
  simp only [Format.minExponent, Format.exponentBias, Format.mantissaBits,
    Int.natCast_add, Int.natCast_one, Int.natCast_sub (by omega : 1 ≤ 2 ^ (spec.exponentBits-1)),
    Int.natCast_pow, Nat.cast_ofNat]
  omega

theorem model_unpack_sign_components (spec : Format) (sign : Sign)
    (exponent : BitVec spec.exponentBits) (mantissa : BitVec spec.mantissaBitsWithoutImplicit) :
    unpackSign (packComponents spec sign exponent mantissa) = sign.toBitVec := by
  ext i hi
  have hz : i = 0 := by omega
  subst i
  simp [unpackSign, packComponents, BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append,
    BitVec.getElem_append]

theorem model_unpack_components (spec : Format) (sign : Sign)
    (exponent : BitVec spec.exponentBits) (mantissa : BitVec spec.mantissaBitsWithoutImplicit) :
    unpack spec (packComponents spec sign exponent mantissa) =
      if exponent = - 1#_ then
        if mantissa = 0#_ then .infinity sign else .notANumber
      else if exponent = 0#_ then
        if h : mantissa = 0#_ then .zero sign else
          .finite sign mantissa.toNat
            (exponent.toNat - (spec.exponentBias + spec.mantissaBitsWithoutImplicit) + 1)
            (by simpa [BitVec.toNat_pos, BitVec.pos_iff_ne_zero])
      else .finite sign (1#1 ++ mantissa).toNat
        (exponent.toNat - (spec.exponentBias + spec.mantissaBitsWithoutImplicit)) (by simp) := by
  simp only [unpack, unpackMantissa_packComponents, unpackExponent_packComponents,
    model_unpack_sign_components]
  cases sign <;> rfl

theorem model_unpack_pack_normalized (spec : Format) (value : UnpackedFloat)
    (normal : ModelNormalized spec value) (fits : ModelFits spec value) :
    unpack spec (pack spec value) = value := by
  cases value with
  | notANumber => contradiction
  | infinity sign => contradiction
  | zero sign =>
    rw [pack, packedZero, model_unpack_components]
    have hn : (0 : BitVec spec.exponentBits) ≠ -1#spec.exponentBits := by
      have hp := Nat.one_lt_two_pow (Nat.ne_of_gt (Nat.zero_lt_of_lt spec.he))
      intro h
      have := congrArg BitVec.toNat h
      rw [show (0 : BitVec spec.exponentBits).toNat = 0 from rfl, BitVec.neg_one_eq_allOnes,
        BitVec.toNat_allOnes] at this
      omega
    have h0e : (0 : BitVec spec.exponentBits) = 0#spec.exponentBits := rfl
    have h0m : (0 : BitVec spec.mantissaBitsWithoutImplicit) =
        0#spec.mantissaBitsWithoutImplicit := rfl
    rw [ite_eq_right hn, ite_eq_left h0e, dite_eq_left h0m]
  | finite sign mantissa exponent positive =>
    rcases normal with ⟨hbound, hemin, hleading⟩
    change (exponent + spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat + 1 <
      2 ^ spec.exponentBits at fits
    let biased := (exponent + spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat
    have hpositive : 0 < biased := by
      have hmin := model_format_min_bias spec
      dsimp [biased]
      omega
    have hfit : biased < 2 ^ spec.exponentBits := by omega
    have hinf : (BitVec.ofNat spec.exponentBits biased) ≠ -1#spec.exponentBits := by
      intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit, BitVec.neg_one_eq_allOnes,
        BitVec.toNat_allOnes] at this
      omega
    have hzero : (BitVec.ofNat spec.exponentBits biased) ≠ 0#spec.exponentBits := by
      intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit, Nat.zero_mod] at this
      omega
    have heval : (biased : Int) - (spec.exponentBias + spec.mantissaBitsWithoutImplicit) =
        exponent := by dsimp [biased]; omega
    unfold pack
    rw [ite_eq_right (by omega)]
    by_cases leading : 2 ^ spec.mantissaBitsWithoutImplicit ≤ mantissa
    · have logeq : mantissa.log2 = spec.mantissaBitsWithoutImplicit := by
        apply (Nat.log2_eq_iff (by omega : mantissa ≠ 0)).mpr
        exact ⟨leading, by rw [Format.mantissaBits, Nat.add_comm] at hbound; exact hbound⟩
      have hnormal : mantissa.log2 + 1 = spec.mantissaBits := by
        rw [logeq, Format.mantissaBits]
        omega
      rw [ite_eq_left hnormal, model_unpack_components, ite_eq_right hinf, ite_eq_right hzero]
      have hmvec : (1#1 ++ BitVec.ofNat spec.mantissaBitsWithoutImplicit mantissa).toNat =
          2 ^ spec.mantissaBitsWithoutImplicit + mantissa % 2 ^ spec.mantissaBitsWithoutImplicit
            := by
        simp only [BitVec.toNat_append, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
          show 1 % 2 ^ 1 = 1 from rfl, Nat.one_mul]
        rw [Nat.or_comm, Nat.or_two_pow_eq_add_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)),
          Nat.add_comm]
      have hquot : mantissa / 2 ^ spec.mantissaBitsWithoutImplicit = 1 := by
        apply Nat.div_eq_of_lt_le
        · rw [Nat.one_mul]; exact leading
        · rw [Format.mantissaBits, Nat.add_comm, Nat.pow_succ, Nat.mul_comm] at hbound
          exact hbound
      have hreconstruct : 2 ^ spec.mantissaBitsWithoutImplicit +
          mantissa % 2 ^ spec.mantissaBitsWithoutImplicit = mantissa := by
        have h := Nat.div_add_mod mantissa (2 ^ spec.mantissaBitsWithoutImplicit)
        rw [hquot] at h
        omega
      dsimp only [biased] at hfit heval
      simp only [hmvec, hreconstruct, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit, heval]
    · have hsmall : mantissa < 2 ^ spec.mantissaBitsWithoutImplicit := by omega
      have heq : exponent = spec.minExponent := hleading.resolve_right leading
      have hnormal : ¬ mantissa.log2 + 1 = spec.mantissaBits := by
        have hl := (Nat.log2_lt (by omega : mantissa ≠ 0)).mpr hsmall
        simp only [Format.mantissaBits]
        omega
      rw [ite_eq_right hnormal, model_unpack_components]
      have hn : (0#spec.exponentBits) ≠ -1#spec.exponentBits := by
        have hp := Nat.one_lt_two_pow (Nat.ne_of_gt (Nat.zero_lt_of_lt spec.he))
        intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.zero_mod, BitVec.neg_one_eq_allOnes,
          BitVec.toNat_allOnes] at this
        omega
      rw [ite_eq_right hn, ite_eq_left rfl]
      have hmzero : BitVec.ofNat spec.mantissaBitsWithoutImplicit mantissa ≠ 0#_ := by
        intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsmall, Nat.zero_mod] at this
        omega
      rw [dite_eq_right hmzero]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsmall, Nat.zero_mod, Int.natCast_zero]
      have hbias := model_format_min_bias spec
      have hout : (0 : Int) - (spec.exponentBias + spec.mantissaBitsWithoutImplicit) + 1 =
          exponent := by omega
      rw [hout]

theorem model_unpack_format (spec : Format) (exponentWidth : 1 < spec.exponentBits)
    (bits : BitVec spec.numBits) (finite : (unpack spec bits).isFinite = true) :
    ModelNormalized spec (unpack spec bits) ∧ ModelFits spec (unpack spec bits) := by
  let ev := unpackExponent bits
  let mv := unpackMantissa bits
  let sv := Sign.ofBitVec (unpackSign bits)
  have he := ev.isLt
  have hm := mv.isLt
  have hbias := model_format_min_bias spec
  have unpackEq : unpack spec bits =
      (if ev = -1#_ then if mv = 0#_ then .infinity sv else .notANumber
      else if ev = 0#_ then if h : mv = 0#_ then .zero sv else
        .finite sv mv.toNat (ev.toNat-(spec.exponentBias+spec.mantissaBitsWithoutImplicit)+1)
          (by simpa [BitVec.toNat_pos, BitVec.pos_iff_ne_zero])
      else .finite sv (1#1 ++ mv).toNat
        (ev.toNat-(spec.exponentBias+spec.mantissaBitsWithoutImplicit)) (by simp)) := rfl
  by_cases inf : ev = -1#_
  · rw [unpackEq, ite_eq_left inf] at finite
    split at finite <;> contradiction
  · have hev : ev.toNat + 1 < 2 ^ spec.exponentBits := by
      have hn : ev.toNat ≠ 2 ^ spec.exponentBits-1 := by
        intro h
        apply inf
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes]
        exact h
      omega
    rw [ite_eq_right inf] at unpackEq
    by_cases ez : ev = 0#_
    · rw [ite_eq_left ez] at unpackEq
      have ezn : ev.toNat = 0 := congrArg BitVec.toNat ez
      have eout : (ev.toNat : Int) - (spec.exponentBias+spec.mantissaBitsWithoutImplicit)+1 =
          spec.minExponent := by rw [ezn]; omega
      by_cases mz : mv = 0#_
      · rw [dite_eq_left mz] at unpackEq
        rw [unpackEq]
        exact ⟨True.intro, True.intro⟩
      · rw [dite_eq_right mz] at unpackEq
        rw [unpackEq]
        dsimp only [ModelNormalized, ModelFits]
        rw [eout]
        have hprecision : 2 ^ spec.mantissaBitsWithoutImplicit ≤ 2 ^ spec.mantissaBits := by
          apply Nat.pow_le_pow_right (by decide)
          simp only [Format.mantissaBits]
          omega
        refine ⟨⟨Nat.lt_of_lt_of_le hm hprecision, Int.le_refl _, Or.inl rfl⟩, ?_⟩
        rw [hbias]
        change 2 < 2 ^ spec.exponentBits
        exact Nat.pow_lt_pow_right (by decide : 1 < 2) exponentWidth
    · rw [ite_eq_right ez] at unpackEq
      rw [unpackEq]
      dsimp only [ModelNormalized, ModelFits]
      have ezn : 0 < ev.toNat := by
        apply Nat.pos_of_ne_zero
        intro h
        exact ez (BitVec.eq_of_toNat_eq h)
      have eout : spec.minExponent ≤
          (ev.toNat : Int) - (spec.exponentBias+spec.mantissaBitsWithoutImplicit) := by omega
      have hmantissa : (1#1 ++ mv).toNat = 2 ^ spec.mantissaBitsWithoutImplicit + mv.toNat := by
        simp only [BitVec.toNat_append, show (1#1).toNat = 1 from rfl, Nat.shiftLeft_eq,
          Nat.one_mul]
        rw [Nat.or_comm, Nat.or_two_pow_eq_add_of_lt hm, Nat.add_comm]
      rw [hmantissa]
      have hpows : 2 ^ spec.mantissaBits = 2 * 2 ^ spec.mantissaBitsWithoutImplicit := by
        rw [Format.mantissaBits, Nat.pow_add]
      refine ⟨⟨by omega, eout, Or.inr (by omega)⟩, ?_⟩
      have heq : ((ev.toNat : Int)-(spec.exponentBias+spec.mantissaBitsWithoutImplicit)+
          spec.exponentBias+spec.mantissaBitsWithoutImplicit).toNat = ev.toNat := by omega
      rw [heq]
      exact hev

theorem model_finite_abs (sign : Sign) (mantissa : Nat) (exponent : Int)
    (positive : 0 < mantissa) :
    |unpackedValue (.finite sign mantissa exponent positive)| = mantissa * (2 : ℚ) ^ exponent := by
  have hp : (0 : ℚ) ≤ (mantissa : ℚ) * (2 : ℚ) ^ exponent :=
    mul_nonneg (Nat.cast_nonneg _) (zpow_pos zero_lt_two _).le
  cases sign <;> simp only [unpackedValue, signCoefficient, one_mul, neg_mul, abs_neg] <;>
    exact abs_of_nonneg hp

theorem model_fits_of_value_bound (spec : Format) (value : UnpackedFloat)
    (finite : value.isFinite = true) (limit : Int)
    (range : (limit + spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat + 1 <
      2 ^ spec.exponentBits)
    (bound : |unpackedValue value| ≤ (2 : ℚ) ^ limit) : ModelFits spec value := by
  cases value with
  | notANumber => contradiction
  | infinity sign => contradiction
  | zero sign => trivial
  | finite sign mantissa exponent positive =>
    rw [model_finite_abs] at bound
    have hm : (1 : ℚ) ≤ mantissa := by
      have h := (Nat.cast_le (α := ℚ)).mpr positive
      rwa [Nat.cast_one] at h
    have hp : (0 : ℚ) < (2 : ℚ) ^ exponent := zpow_pos zero_lt_two _
    have he : exponent ≤ limit := by
      apply (zpow_le_zpow_iff_right₀ (one_lt_two : (1 : ℚ) < 2)).mp
      have h1 := mul_le_mul_of_nonneg_right hm hp.le
      rw [one_mul] at h1
      exact h1.trans bound
    dsimp only [ModelFits]
    have hcast : (exponent + spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat ≤
        (limit + spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat := by omega
    omega

theorem model_normalized_finite (spec : Format) (value : UnpackedFloat)
    (normal : ModelNormalized spec value) : value.isFinite = true := by
  cases value <;> first | rfl | contradiction

theorem model_positive_dyadic_window (mantissa : Nat) (exponent : Int) (positive : 0 < mantissa) :
    (2 : ℚ) ^ (totalExponent mantissa exponent - 1) ≤ mantissa * (2 : ℚ) ^ exponent ∧
      mantissa * (2 : ℚ) ^ exponent < (2 : ℚ) ^ (totalExponent mantissa exponent) := by
  have hlog := (Nat.log2_eq_iff (by omega : mantissa ≠ 0)).mp rfl
  have hlo : (2 : ℚ) ^ mantissa.log2 ≤ mantissa := by
    have h := (Nat.cast_le (α := ℚ)).mpr hlog.1
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  have hhi : (mantissa : ℚ) < (2 : ℚ) ^ (mantissa.log2 + 1) := by
    have h := (Nat.cast_lt (α := ℚ)).mpr hlog.2
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  have hp : (0 : ℚ) < (2 : ℚ) ^ exponent := zpow_pos zero_lt_two _
  have low := mul_le_mul_of_nonneg_right hlo hp.le
  have high := mul_lt_mul_of_pos_right hhi hp
  have ht : totalExponent mantissa exponent - 1 = (mantissa.log2 : Int) + exponent := by
    simp only [totalExponent]
    omega
  rw [ht, zpow_add₀ two_ne_zero, zpow_natCast]
  constructor
  · exact low
  · have ht' : totalExponent mantissa exponent = ((mantissa.log2 + 1 : Nat) : Int) + exponent := by
      simp only [totalExponent, Nat.cast_add, Nat.cast_one]
    rw [ht', zpow_add₀ two_ne_zero, zpow_natCast]
    exact high

theorem model_totalExponent_mono (left right : Nat) (leftExponent rightExponent : Int)
    (leftPositive : 0 < left) (rightPositive : 0 < right)
    (ordered : (left : ℚ) * (2 : ℚ) ^ leftExponent ≤ right * (2 : ℚ) ^ rightExponent) :
    totalExponent left leftExponent ≤ totalExponent right rightExponent := by
  have hlo := (model_positive_dyadic_window left leftExponent leftPositive).1
  have hhi := (model_positive_dyadic_window right rightExponent rightPositive).2
  have hp := lt_of_le_of_lt (le_trans hlo ordered) hhi
  have he := (zpow_lt_zpow_iff_right₀ (one_lt_two : (1 : ℚ) < 2)).mp hp
  omega

theorem model_normalized_target (spec : Format) (sign : Sign) (mantissa : Nat)
    (exponent : Int) (positive : 0 < mantissa)
    (normal : ModelNormalized spec (.finite sign mantissa exponent positive)) :
    spec.targetExponent (totalExponent mantissa exponent) = exponent := by
  rcases normal with ⟨bound, floor, leading⟩
  have hlo := (Nat.log2_lt (by omega : mantissa ≠ 0)).mpr bound
  rcases leading with he | hm
  · simp only [Format.targetExponent, totalExponent]
    omega
  · have logeq : mantissa.log2 = spec.mantissaBitsWithoutImplicit := by
      apply (Nat.log2_eq_iff (by omega : mantissa ≠ 0)).mpr
      exact ⟨hm, by rw [Format.mantissaBits, Nat.add_comm] at bound; exact bound⟩
    simp only [Format.targetExponent, totalExponent, logeq, Format.mantissaBits]
    omega

theorem model_round_uniform_error (spec : Format) (sign : Sign) (mantissa : Nat)
    (exponent limit : Int)
    (bound : |signCoefficient sign * mantissa * (2 : ℚ) ^ exponent| ≤ (2 : ℚ) ^ limit) :
    |unpackedValue (round spec sign mantissa exponent) -
      signCoefficient sign * mantissa * (2 : ℚ) ^ exponent| ≤
      (2 : ℚ) ^ (max (limit + 1 - spec.mantissaBits) spec.minExponent) / 2 := by
  by_cases hz : mantissa = 0
  · rw [hz, model_round_zero]
    simp only [unpackedValue, Nat.cast_zero, mul_zero, zero_mul, sub_self, abs_zero]
    exact div_nonneg (zpow_pos zero_lt_two _).le zero_le_two
  · have hp : 0 < mantissa := by omega
    have habs : |signCoefficient sign * mantissa * (2 : ℚ) ^ exponent| =
        mantissa * (2 : ℚ) ^ exponent := model_finite_abs sign mantissa exponent hp
    rw [habs] at bound
    have hlo := (model_positive_dyadic_window mantissa exponent hp).1
    have htotal : totalExponent mantissa exponent ≤ limit + 1 := by
      have he := (zpow_le_zpow_iff_right₀ (one_lt_two : (1 : ℚ) < 2)).mp (le_trans hlo bound)
      omega
    have htarget : spec.targetExponent (totalExponent mantissa exponent) ≤
        max (limit + 1 - spec.mantissaBits) spec.minExponent := by
      dsimp only [Format.targetExponent]
      omega
    apply le_trans (model_round_error spec sign mantissa exponent)
    exact div_le_div_of_nonneg_right
      (zpow_le_zpow_right₀ (one_le_two : (1 : ℚ) ≤ 2) htarget) zero_le_two

theorem model_sign_apply_value (sign : Sign) (mantissa : Nat) :
    (sign.apply mantissa : ℚ) = signCoefficient sign * mantissa := by
  cases sign with
  | positive =>
    change ((mantissa : Int) : ℚ) = 1 * mantissa
    rw [Int.cast_natCast, one_mul]
  | negative =>
    change ((-(mantissa : Int) : Int) : ℚ) = -1 * mantissa
    rw [Int.cast_neg, Int.cast_natCast, neg_one_mul]

theorem model_sign_product_value (left right : Sign) :
    signCoefficient (left * right) = signCoefficient left * signCoefficient right := by
  cases left <;> cases right <;> decide +kernel

theorem model_signed_round_value (spec : Format) (mantissa : Int) (exponent : Int) (zeroSign : Sign)
    (limit : Int) (bound : |(mantissa : ℚ) * (2 : ℚ) ^ exponent| ≤ (2 : ℚ) ^ limit) :
    ModelNormalized spec (normalize spec mantissa exponent zeroSign) ∧
      |unpackedValue (normalize spec mantissa exponent zeroSign) -
        (mantissa : ℚ) * (2 : ℚ) ^ exponent| ≤
        (2 : ℚ) ^ (max (limit + 1 - spec.mantissaBits) spec.minExponent) / 2 := by
  unfold normalize
  split
  · rename_i negative
    have hn : mantissa < 0 := (Int.compare_eq_lt).mp negative
    have hs : (signCoefficient Sign.negative * (-mantissa).toNat : ℚ) = mantissa := by
      simp only [signCoefficient]
      have he : ((-mantissa).toNat : Int) = -mantissa := Int.toNat_of_nonneg (by omega)
      have hc : ((-mantissa).toNat : ℚ) = -(mantissa : ℚ) := by
        rw [← Int.cast_natCast, he, Int.cast_neg]
      rw [hc, neg_one_mul, neg_neg]
    refine ⟨model_round_normalized _ _ _ _, ?_⟩
    have proof := model_round_uniform_error spec .negative (-mantissa).toNat exponent limit
      (by rw [hs]; exact bound)
    rw [hs] at proof
    exact proof
  · rename_i zero
    have hn : mantissa = 0 := (Int.compare_eq_eq).mp zero
    subst mantissa
    refine ⟨True.intro, ?_⟩
    simp only [unpackedValue, Int.cast_zero, zero_mul, sub_self, abs_zero]
    exact div_nonneg (zpow_pos zero_lt_two _).le zero_le_two
  · rename_i positive
    have hn : 0 < mantissa := (Int.compare_eq_gt).mp positive
    have hs : (signCoefficient Sign.positive * mantissa.toNat : ℚ) = mantissa := by
      simp only [signCoefficient, one_mul]
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ mantissa)]
    refine ⟨model_round_normalized _ _ _ _, ?_⟩
    have proof := model_round_uniform_error spec .positive mantissa.toNat exponent limit
      (by rw [hs]; exact bound)
    rw [hs] at proof
    exact proof

theorem model_format_min_nonpositive (spec : Format) : spec.minExponent ≤ 0 := by
  have hm := spec.hm
  have hp := Nat.two_pow_pos (spec.exponentBits-1)
  simp only [Format.minExponent, Format.mantissaBits]
  have hpower : (1 : Int) ≤ 2 ^ (spec.exponentBits - 1) := by
    have h := Int.ofNat_le.mpr hp
    rwa [Int.natCast_pow] at h
  omega

theorem model_product_exponent_ready (spec : Format) (left right : Nat)
    (leftExponent rightExponent : Int) (leftSign rightSign : Sign)
    (leftPositive : 0 < left) (rightPositive : 0 < right)
    (leftNormal : ModelNormalized spec (.finite leftSign left leftExponent leftPositive))
    (rightNormal : ModelNormalized spec (.finite rightSign right rightExponent rightPositive)) :
    leftExponent + rightExponent ≤
      spec.targetExponent (totalExponent (left * right) (leftExponent + rightExponent)) := by
  rcases leftNormal with ⟨_, _, leftLeading⟩
  rcases rightNormal with ⟨_, _, rightLeading⟩
  by_cases hl : 2 ^ spec.mantissaBitsWithoutImplicit ≤ left
  · have hp : 2 ^ spec.mantissaBitsWithoutImplicit ≤ left * right :=
      Nat.le_trans hl (Nat.le_mul_of_pos_right left rightPositive)
    have hlog : spec.mantissaBitsWithoutImplicit ≤ (left * right).log2 := by
      exact (Nat.le_log2 (Nat.ne_of_gt (Nat.mul_pos leftPositive rightPositive))).mpr hp
    simp only [Format.targetExponent, totalExponent, Format.mantissaBits]
    omega
  · by_cases hr : 2 ^ spec.mantissaBitsWithoutImplicit ≤ right
    · have hp : 2 ^ spec.mantissaBitsWithoutImplicit ≤ left * right :=
        Nat.le_trans hr (Nat.le_mul_of_pos_left right leftPositive)
      have hlog : spec.mantissaBitsWithoutImplicit ≤ (left*right).log2 := by
        exact (Nat.le_log2 (Nat.ne_of_gt (Nat.mul_pos leftPositive rightPositive))).mpr hp
      simp only [Format.targetExponent, totalExponent, Format.mantissaBits]
      omega
    · have he1 := leftLeading.resolve_right hl
      have he2 := rightLeading.resolve_right hr
      have hmin := model_format_min_nonpositive spec
      simp only [Format.targetExponent]
      omega

theorem model_round_without_padding (spec : Format) (sign : Sign) (mantissa : Nat)
    (exponent : Int) (ready : exponent ≤ spec.targetExponent (totalExponent mantissa exponent)) :
    round spec sign mantissa exponent = roundWithAccuracy spec sign mantissa exponent .exact := by
  simp only [round, decreaseExponent]
  have hz : (exponent-spec.targetExponent (totalExponent mantissa exponent)).toNat = 0 := by omega
  rw [hz]
  simp only [Nat.shiftLeft_zero, Int.ofNat_zero, sub_zero]

theorem model_mul_dyadic_local (spec : Format) (left right : UnpackedFloat)
    (leftNormal : ModelNormalized spec left) (rightNormal : ModelNormalized spec right)
    (limit : Int)
    (bound : |unpackedValue left * unpackedValue right| ≤ (2 : ℚ) ^ limit) :
    ModelNormalized spec (UnpackedFloat.mul spec left right) ∧
      |unpackedValue (UnpackedFloat.mul spec left right) -
        unpackedValue left * unpackedValue right| ≤
        (2 : ℚ) ^ (max (limit + 1 - spec.mantissaBits) spec.minExponent) / 2 := by
  have epsilon : (0 : ℚ) ≤ (2 : ℚ) ^ (max (limit + 1 - spec.mantissaBits) spec.minExponent) / 2 :=
    div_nonneg (zpow_pos zero_lt_two _).le zero_le_two
  cases left with
  | notANumber => contradiction
  | infinity sign => contradiction
  | zero sign =>
    cases right <;> first | contradiction |
      exact ⟨True.intro, by
        change |(0 : ℚ) - 0 * _| ≤ _
        rw [zero_mul, sub_self, abs_zero]
        exact epsilon⟩
  | finite leftSign lm le lp =>
    cases right with
    | notANumber => contradiction
    | infinity sign => contradiction
    | zero rightSign =>
      exact ⟨True.intro, by
        change |(0 : ℚ) - _ * 0| ≤ _
        rw [mul_zero, sub_self, abs_zero]
        exact epsilon⟩
    | finite rightSign rm re rp =>
      have ready := model_product_exponent_ready spec lm rm le re leftSign rightSign lp rp
        leftNormal rightNormal
      simp only [UnpackedFloat.mul]
      rw [← model_round_without_padding spec _ _ _ ready]
      have heq : signCoefficient (leftSign * rightSign) * (lm * rm : Nat) * (2 : ℚ) ^ (le + re) =
          unpackedValue (.finite leftSign lm le lp) *
            unpackedValue (.finite rightSign rm re rp) := by
        rw [model_sign_product_value, zpow_add₀ two_ne_zero]
        simp only [unpackedValue, Nat.cast_mul]
        rw [mul_mul_mul_comm (signCoefficient leftSign), mul_mul_mul_comm]
      have hproof := model_round_uniform_error spec (leftSign * rightSign) (lm * rm) (le + re)
        limit (by rw [heq]; exact bound)
      rw [heq] at hproof
      exact ⟨model_round_normalized _ _ _ _, hproof⟩

theorem model_decrease_dyadic_value (sign : Sign) (mantissa : Nat) (exponent target : Int)
    (ordered : target ≤ exponent) :
    (sign.apply (decreaseExponent mantissa exponent target).1 : ℚ) * (2 : ℚ) ^ target =
      signCoefficient sign * mantissa * (2 : ℚ) ^ exponent := by
  let shift := (exponent-target).toNat
  have ht : exponent-shift = target := by omega
  simp only [model_sign_apply_value, decreaseExponent, Nat.shiftLeft_eq]
  have hp := dyadic_padding_exact sign mantissa shift exponent
  rw [ht] at hp
  exact hp

theorem model_add_dyadic_local (spec : Format) (left right : UnpackedFloat)
    (leftNormal : ModelNormalized spec left) (rightNormal : ModelNormalized spec right)
    (limit : Int)
    (bound : |unpackedValue left + unpackedValue right| ≤ (2 : ℚ) ^ limit) :
    ModelNormalized spec (UnpackedFloat.add spec left right) ∧
      |unpackedValue (UnpackedFloat.add spec left right) -
        (unpackedValue left + unpackedValue right)| ≤
        (2 : ℚ) ^ (max (limit + 1 - spec.mantissaBits) spec.minExponent) / 2 := by
  have epsilon : (0 : ℚ) ≤ (2 : ℚ) ^ (max (limit + 1 - spec.mantissaBits) spec.minExponent) / 2 :=
    div_nonneg (zpow_pos zero_lt_two _).le zero_le_two
  cases left with
  | notANumber => contradiction
  | infinity sign => contradiction
  | zero sign =>
    cases right with
    | notANumber => contradiction
    | infinity s => contradiction
    | zero s =>
      cases sign <;> cases s <;>
        exact ⟨True.intro, by
          change |(0 : ℚ) - (0 + 0)| ≤ _
          rw [add_zero, sub_self, abs_zero]
          exact epsilon⟩
    | finite s m e hp =>
      exact ⟨rightNormal, by
        change |unpackedValue (.finite s m e hp) - (0 + unpackedValue (.finite s m e hp))| ≤ _
        rw [zero_add, sub_self, abs_zero]
        exact epsilon⟩
  | finite leftSign lm le lp =>
    cases right with
    | notANumber => contradiction
    | infinity sign => contradiction
    | zero rightSign =>
      exact ⟨leftNormal, by
        change |unpackedValue (.finite leftSign lm le lp) -
          (unpackedValue (.finite leftSign lm le lp) + 0)| ≤ _
        rw [add_zero, sub_self, abs_zero]
        exact epsilon⟩
    | finite rightSign rm re rp =>
      simp only [UnpackedFloat.add]
      let target := min le re
      let lmantissa := (decreaseExponent lm le target).1
      let rmantissa := (decreaseExponent rm re target).1
      let sum := leftSign.apply lmantissa + rightSign.apply rmantissa
      have hl := model_decrease_dyadic_value leftSign lm le target (Int.min_le_left _ _)
      have hr := model_decrease_dyadic_value rightSign rm re target (Int.min_le_right _ _)
      have heq : (sum:ℚ)*(2:ℚ)^target =
          unpackedValue (.finite leftSign lm le lp)+unpackedValue (.finite rightSign rm re rp) := by
        change ((leftSign.apply lmantissa + rightSign.apply rmantissa : Int):ℚ)*(2:ℚ)^target = _
        rw [Int.cast_add, add_mul, hl, hr]
        rfl
      have proof := model_signed_round_value spec sum target .positive limit
        (by rw [heq]; exact bound)
      rw [heq] at proof
      exact proof

theorem model_unpack_finite_exponent (spec : Format) (bits : BitVec spec.numBits) :
    (unpack spec bits).isFinite =
      decide ((unpackExponent bits).toNat < 2 ^ spec.exponentBits - 1) := by
  let ev := unpackExponent bits
  have he := ev.isLt
  by_cases inf : ev = -1#_
  · have hn : ev.toNat = 2 ^ spec.exponentBits-1 := by
      rw [inf]
      simp only [BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes]
    have hfield : ¬ (unpackExponent bits).toNat < 2 ^ spec.exponentBits-1 := by
      change ¬ ev.toNat < _
      omega
    simp only [decide_eq_false hfield]
    unfold unpack
    rw [ite_eq_left inf]
    split <;> rfl
  · have hn : ev.toNat < 2 ^ spec.exponentBits-1 := by
      have hne : ev.toNat ≠ 2 ^ spec.exponentBits-1 := by
        intro h
        apply inf
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes]
        exact h
      omega
    rw [decide_eq_true hn]
    unfold unpack
    rw [ite_eq_right inf]
    split
    · split <;> rfl
    · rfl

def decoded64 (value : Binary64) : UnpackedFloat := unpack Format.binary64 value.bits.toBitVec

def numerical64 (value : Binary64) : ℚ := unpackedValue (decoded64 value)

def decoded32 (value : Binary32) : UnpackedFloat := unpack Format.binary32 value.bits.toBitVec

def numerical32 (value : Binary32) : ℚ := unpackedValue (decoded32 value)

theorem model_decoded64_finite (value : Binary64) :
    (decoded64 value).isFinite = true ↔ value.Finite := by
  rw [decoded64, model_unpack_finite_exponent, decide_eq_true_eq]
  rw [model_exponent_word]
  have fields := Conversion.fields64_decomposition value
  have fraction := Conversion.fraction64_bound value.bits
  change (((value.bits >>> 52) &&& 0x7ff).toNat < 2047) ↔
    value.magnitude < 0x7ff0000000000000
  omega

theorem model_decoded32_finite (value : Binary32) :
    (decoded32 value).isFinite = true ↔ value.Finite := by
  rw [decoded32, model_unpack_finite_exponent, decide_eq_true_eq]
  have hexp : (unpackExponent (spec := Format.binary32) value.bits.toBitVec).toNat =
      ((value.bits >>> 23) &&& 0xff).toNat := by
    change (value.bits.toNat >>> 23) % 2^8 = (value.bits.toNat >>> 23) &&& (2^8-1)
    rw [Nat.and_two_pow_sub_one_eq_mod]
  rw [hexp]
  have fields := Conversion.fields32_decomposition value
  have fraction := Conversion.fields32_bounds value
  change (((value.bits >>> 23) &&& 0xff).toNat < 255) ↔ value.magnitude < 0x7f800000
  omega

theorem model_ofBits64_decoded (value : Binary64) (finite : value.Finite) :
    (Float.Model.ofBits value.bits).unpack = decoded64 value := by
  have valid := model_unpack_format Format.binary64 (by decide) value.bits.toBitVec
    ((model_decoded64_finite value).mpr finite)
  change unpack Format.binary64 (pack Format.binary64 (decoded64 value)) = decoded64 value
  exact model_unpack_pack_normalized _ _ valid.1 valid.2

theorem model_ofBits32_decoded (value : Binary32) (finite : value.Finite) :
    (Float32.Model.ofBits value.bits).unpack = decoded32 value := by
  have valid := model_unpack_format Format.binary32 (by decide) value.bits.toBitVec
    ((model_decoded32_finite value).mpr finite)
  change unpack Format.binary32 (pack Format.binary32 (decoded32 value)) = decoded32 value
  exact model_unpack_pack_normalized _ _ valid.1 valid.2

theorem model_add64_decoded (left right : Binary64) (leftFinite : left.Finite)
    (rightFinite : right.Finite)
    (normal : ModelNormalized Format.binary64 (UnpackedFloat.add Format.binary64
      (decoded64 left) (decoded64 right)))
    (fits : ModelFits Format.binary64 (UnpackedFloat.add Format.binary64
      (decoded64 left) (decoded64 right))) :
    decoded64 (left.add right) =
      UnpackedFloat.add Format.binary64 (decoded64 left) (decoded64 right) := by
  change unpack Format.binary64 (pack Format.binary64
    (UnpackedFloat.add Format.binary64 (Float.Model.ofBits left.bits).unpack
      (Float.Model.ofBits right.bits).unpack)) = _
  rw [model_ofBits64_decoded left leftFinite, model_ofBits64_decoded right rightFinite]
  exact model_unpack_pack_normalized _ _ normal fits

theorem model_mul64_decoded (left right : Binary64) (leftFinite : left.Finite)
    (rightFinite : right.Finite)
    (normal : ModelNormalized Format.binary64 (UnpackedFloat.mul Format.binary64
      (decoded64 left) (decoded64 right)))
    (fits : ModelFits Format.binary64 (UnpackedFloat.mul Format.binary64
      (decoded64 left) (decoded64 right))) :
    decoded64 (left.mul right) =
      UnpackedFloat.mul Format.binary64 (decoded64 left) (decoded64 right) := by
  change unpack Format.binary64 (pack Format.binary64
    (UnpackedFloat.mul Format.binary64 (Float.Model.ofBits left.bits).unpack
      (Float.Model.ofBits right.bits).unpack)) = _
  rw [model_ofBits64_decoded left leftFinite, model_ofBits64_decoded right rightFinite]
  exact model_unpack_pack_normalized _ _ normal fits

theorem model_add32_decoded (left right : Binary32) (leftFinite : left.Finite)
    (rightFinite : right.Finite)
    (normal : ModelNormalized Format.binary32 (UnpackedFloat.add Format.binary32
      (decoded32 left) (decoded32 right)))
    (fits : ModelFits Format.binary32 (UnpackedFloat.add Format.binary32
      (decoded32 left) (decoded32 right))) :
    decoded32 (left.add right) =
      UnpackedFloat.add Format.binary32 (decoded32 left) (decoded32 right) := by
  change unpack Format.binary32 (pack Format.binary32
    (UnpackedFloat.add Format.binary32 (Float32.Model.ofBits left.bits).unpack
      (Float32.Model.ofBits right.bits).unpack)) = _
  rw [model_ofBits32_decoded left leftFinite, model_ofBits32_decoded right rightFinite]
  exact model_unpack_pack_normalized _ _ normal fits

private theorem q_pow16 : (2 : ℚ) ^ (16 : Int) = 65536 := by decide +kernel

private theorem q_b64_radius :
    (2 : ℚ) ^ (max ((16 : Int) + 1 - Format.binary64.mantissaBits)
      Format.binary64.minExponent) / 2 = 1 / 137438953472 := by decide +kernel

theorem model_local64_fits (value : UnpackedFloat) (exactValue : ℚ)
    (normal : ModelNormalized Format.binary64 value)
    (bound : |exactValue| ≤ 65536)
    (error : |unpackedValue value - exactValue| ≤ 1 / 137438953472) :
    ModelFits Format.binary64 value := by
  apply model_fits_of_value_bound Format.binary64 value
    (model_normalized_finite _ _ normal) 17 (by decide)
  have ht := abs_add_le (unpackedValue value - exactValue) exactValue
  rw [sub_add_cancel] at ht
  exact ht.trans ((add_le_add error bound).trans (by decide +kernel))

theorem binary64_add_finite_error (left right : Binary64) (leftFinite : left.Finite)
    (rightFinite : right.Finite)
    (bound : |numerical64 left + numerical64 right| ≤ 65536) :
    (left.add right).Finite ∧
      |numerical64 (left.add right) - (numerical64 left + numerical64 right)| ≤
        1 / 137438953472 := by
  have leftNormal := (model_unpack_format Format.binary64 (by decide) left.bits.toBitVec
    ((model_decoded64_finite left).mpr leftFinite)).1
  have rightNormal := (model_unpack_format Format.binary64 (by decide) right.bits.toBitVec
    ((model_decoded64_finite right).mpr rightFinite)).1
  have localProof := model_add_dyadic_local Format.binary64 (decoded64 left) (decoded64 right)
    leftNormal rightNormal 16 (q_pow16.symm ▸ bound)
  have error : |unpackedValue (UnpackedFloat.add Format.binary64 (decoded64 left) (decoded64
      right)) - (numerical64 left + numerical64 right)| ≤ 1 / 137438953472 :=
    q_b64_radius ▸ localProof.2
  have fits := model_local64_fits _ _ localProof.1 bound error
  have exactDecoded := model_add64_decoded left right leftFinite rightFinite localProof.1 fits
  constructor
  · apply (model_decoded64_finite _).mp
    rw [exactDecoded]
    exact model_normalized_finite _ _ localProof.1
  · change |unpackedValue (decoded64 (left.add right)) - _| ≤ _
    rw [exactDecoded]
    exact error

theorem binary64_mul_finite_error (left right : Binary64) (leftFinite : left.Finite)
    (rightFinite : right.Finite)
    (bound : |numerical64 left * numerical64 right| ≤ 65536) :
    (left.mul right).Finite ∧
      |numerical64 (left.mul right) - (numerical64 left * numerical64 right)| ≤
        1 / 137438953472 := by
  have leftNormal := (model_unpack_format Format.binary64 (by decide) left.bits.toBitVec
    ((model_decoded64_finite left).mpr leftFinite)).1
  have rightNormal := (model_unpack_format Format.binary64 (by decide) right.bits.toBitVec
    ((model_decoded64_finite right).mpr rightFinite)).1
  have localProof := model_mul_dyadic_local Format.binary64 (decoded64 left) (decoded64 right)
    leftNormal rightNormal 16 (q_pow16.symm ▸ bound)
  have error : |unpackedValue (UnpackedFloat.mul Format.binary64 (decoded64 left) (decoded64
      right)) - numerical64 left * numerical64 right| ≤ 1 / 137438953472 :=
    q_b64_radius ▸ localProof.2
  have fits := model_local64_fits _ _ localProof.1 bound error
  have exactDecoded := model_mul64_decoded left right leftFinite rightFinite localProof.1 fits
  constructor
  · apply (model_decoded64_finite _).mp
    rw [exactDecoded]
    exact model_normalized_finite _ _ localProof.1
  · change |unpackedValue (decoded64 (left.mul right)) - _| ≤ _
    rw [exactDecoded]
    exact error
end AcornVerif.CurrentArithmetic
